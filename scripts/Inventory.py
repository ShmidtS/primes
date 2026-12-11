#!/usr/bin/env python3
"""Declaration inventory (generated DATA, never a gate): elaborated Lean
statement hashes for every Hagi declaration are written to
`declarations.lock` (name, declaration hash, statement hash, kind); proof
bodies are ignored, hashes of structures/classes/inductives also cover
constructor and projection names.
Consumers: StatementDupCheck, DupLint (duplicate-statement detection).
Run `python scripts/Inventory.py` -> rewrites the lock unconditionally;
exit 1 only on an unreadable/elaboration failure. Statements may be edited
freely - the lock is always regenerated, nothing is blocked.
"""
import collections
import functools
import hashlib
import os
import re
import subprocess
import sys

from _shared import strip_comments  # re-exported

DECL_RE = re.compile(
    r'^(?:@\[[^\]]*\]\s*)?'
    r'(?:private\s+|protected\s+|noncomputable\s+)*'
    r'(theorem|lemma|def|structure|class|abbrev|instance|inductive|alias)\s+'
    r'([^\W\d][^\s:={}()\[\]<>]*)?',
    re.M,
)


@functools.lru_cache(maxsize=1)
def semantic_types():
    """Map (file, optional local name) to located, elaborated declarations."""
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    result = subprocess.run(['lake', 'env', 'lean', 'scripts/inventory.lean'],
                            cwd=root, capture_output=True,
                            text=True, encoding='utf-8')
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    result_by_key = {}
    for line in result.stdout.splitlines():
        fields = line.split('\t')
        if len(fields) != 9:
            raise RuntimeError(f'Malformed inventory row: {line!r}')
        name, user_name, module, start, finish, end, type_hash, constructors, alias = fields
        if int(start) <= 0 or int(finish) <= 0 or int(end) <= 0:
            continue
        key = module.replace('.', '/') + '.lean', user_name.rsplit('.', 1)[-1]
        value = (int(start), int(finish), int(end), user_name,
                 name != user_name, type_hash + '|' + constructors, name,
                 alias == 'true')
        result_by_key.setdefault(key, []).append(value)
    return result_by_key


def collect(root='Hagi', semantic=None):
    """Collect root declarations; semantic=False is only for unit fixtures."""
    if semantic is None:
        semantic = root == 'Hagi'
    environment = semantic_types() if semantic else {}
    by_file = collections.defaultdict(list)
    for (file, _), values in environment.items():
        by_file[file].extend(values)
    rows = []
    for directory, _, files in os.walk(root):
        for filename in files:
            if not filename.endswith('.lean'):
                continue
            path = os.path.join(directory, filename).replace(os.sep, '/')
            try:
                with open(path, encoding='utf-8', newline='') as fh:
                    code = strip_comments(fh.read())
            except OSError as e:
                print(f'INVENTORY: cannot read {path}: {e}')
                sys.exit(1)
            declarations = list(DECL_RE.finditer(code))
            for index, declaration in enumerate(declarations):
                kind, local_name = declaration.group(1), declaration.group(2)
                if local_name is None and kind != 'instance':
                    raise RuntimeError(f'Unnamed non-instance declaration in {path}')
                cursor = declaration.start(2) if local_name else declaration.start(1)
                source_line = code.count('\n', 0, cursor) + 1
                inventory_path = os.path.join(
                    os.path.basename(root), os.path.relpath(path, root)
                ).replace(os.sep, '/')
                if semantic:
                    key = (inventory_path,
                           local_name.rsplit('.', 1)[-1] if local_name else None)
                    candidates = (environment.get(key, []) if local_name
                                  else by_file[inventory_path])
                    matches = [value for start, finish, _, *value in candidates
                               if start <= source_line <= finish]
                    if len(matches) != 1:
                        raise RuntimeError(
                            f'Expected one elaborated declaration for '
                            f'{(path, source_line, local_name)!r}, found {len(matches)}')
                    user_name, private, stmt, _, is_alias = matches[0]
                    if is_alias != (kind == 'alias'):
                        raise RuntimeError(f'Alias marker mismatch for {user_name}')
                    name = f'{path}:{user_name}' if private else user_name
                else:
                    name = local_name or f'{path}:anonymous@{source_line}'
                    if re.search(r'\bprivate\s+', declaration.group(0)):
                        name = f'{path}:{name}'
                    rest = code[declaration.start():]
                    if kind in ('structure', 'inductive'):
                        end = (declarations[index + 1].start()
                               if index + 1 < len(declarations) else len(code))
                        stmt = code[declaration.start():end]
                    elif kind == 'alias':
                        stmt = rest
                    else:
                        proof = re.search(r':=\s*by\b', rest)
                        stmt = rest[:proof.start()] if proof else rest.split(':=', 1)[0]
                    if local_name:
                        offset = declaration.start(2) - declaration.start()
                        width = declaration.end(2) - declaration.start(2)
                        stmt = stmt[:offset] + stmt[offset + width:]
                    stmt = ' '.join(stmt.split())
                body = f'{kind}|{name}|{stmt}'.encode('utf-8')
                statement = f'{kind}|{stmt}'.encode('utf-8')
                rows.append((name, hashlib.sha256(body).hexdigest()[:16],
                             hashlib.sha256(statement).hexdigest()[:16], kind))
    rows.sort()
    return rows


def main():
    os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    lock = 'declarations.lock'
    try:
        rows = collect(semantic=True)
    except RuntimeError as error:
        print(f'INVENTORY: {error}')
        sys.exit(1)
    with open(lock, 'w', encoding='utf-8', newline=chr(10)) as fh:
        fh.write(chr(10).join(chr(9).join(row) for row in rows) + chr(10))
    print(f'INVENTORY: wrote {len(rows)} declarations to {lock}')


if __name__ == '__main__':
    main()
