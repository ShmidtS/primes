#!/usr/bin/env python3
"""Генератор STATUS.md — единый способ обновления.

Формат: раздел = папка (`## Hagi/Optimization/`), строка = файл корневого замыкания
`Hagi.lean`: `- [File.lean](путь) — что доказано — `имя``.

Источник описаний — ТЕКУЩИЙ STATUS.md: ручные строки и вложенные таблицы-дополнения
(`  | ...`) переносятся как есть; новые файлы получают docstring главной теоремы.
Единственный писатель STATUS.md. Перед коммитом проверять `git diff --stat STATUS.md`
(инцидент 999994a: сторонний скрипт удалил 508 строк).
"""
import os
import re
import sys

ROOT = 'Hagi'
STATUS = 'STATUS.md'


def closure():
    files = []
    for line in open('Hagi.lean', encoding='utf-8'):
        m = re.match(r'import (Hagi\.\S+)', line.strip())
        if m:
            files.append(m.group(1).replace('.', '/') + '.lean')
    return sorted(set(files))


def manual_descriptions(old):
    out = {}
    for m in re.finditer(r'^- \[(\w+\.lean)\]\((Hagi/[^)]+)\) — (.*)$', old, re.M):
        out[m.group(2)] = m.group(3).strip()
    return out


_DECL_IN = {}
_ROW_NAMES = re.compile(r"`([^`]+)`")
_NAME_TOK = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


def _names_in(path):
    """Имена, объявленные в файле (кэш): вложенная строка допустима только для своего файла."""
    if path not in _DECL_IN:
        try:
            src = open(path, encoding='utf-8', errors='ignore').read()
        except OSError:
            _DECL_IN[path] = set()
        else:
            _DECL_IN[path] = set(re.findall(
                r"^(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable )*"
                r"(?:theorem|lemma|def|abbrev|instance|structure|inductive) (\w+)",
                src, re.M))
    return _DECL_IN[path]


def _decl_index(files):
    """Глобальный индекс: имя объявления -> множество файлов, где оно объявлено."""
    idx = {}
    for f in files:
        for nm in _names_in(f):
            idx.setdefault(nm, set()).add(f)
    return idx


def nested_rows(old, files=()):
    """Строки '  | …' под строкой файла и секции '### Hagi/...lean (дополнение)'.

    Прежний код прикреплял строку к БЛИЖАЙШЕЙ предшествующей карточке без проверки имён,
    поэтому однажды неверно прикреплённая строка (`rec_bound`/`deq_noise_bound` из
    DEQContraction -> карточка DyadTree) размножалась при каждой регенерации.

    Теперь владелец строки определяется по ГЛОБАЛЬНОМУ индексу объявлений: это файл, где
    объявлено большинство имён строки (при равенстве — текущий, затем следующий за строкой).
    Строки-мосты ссылаются на имена из нескольких файлов, поэтому проверка на «все имена
    в файле» неверна; при равенстве голосов решает близость карточки.
    """
    idx = _decl_index(files)
    lines = old.split('\n')
    nxt, cur = [None] * len(lines), None
    sec_re = re.compile(r'^### (Hagi/\S+\.lean)')
    fil_re = re.compile(r'^- \[\w+\.lean\]\((Hagi/[^)]+)\)')
    for i in range(len(lines) - 1, -1, -1):
        nxt[i] = cur
        m = sec_re.match(lines[i]) or fil_re.match(lines[i])
        if m:
            cur = m.group(1)
    supp, curf = {}, None
    for i, line in enumerate(lines):
        m = sec_re.match(line) or fil_re.match(line)
        if m:
            curf = m.group(1)
            continue
        if line.startswith('## ') or line.startswith('### '):
            curf = None
            continue
        if not curf or not (line.startswith('  | `') or line.startswith('| `')):
            continue
        row = line if line.startswith('  ') else '  ' + line
        raw = _ROW_NAMES.findall(row)
        names = set(_NAME_TOK.findall(' '.join(raw)))
        if not names:
            continue
        votes = {}
        for nm in names:
            for f in idx.get(nm, ()):  # куда голосует каждое объявленное имя
                votes[f] = votes.get(f, 0) + 1
        if not votes:
            continue  # ни одно имя строки не является объявлением -- привязки нет
        best = max(votes.values())
        cands = [f for f, v in votes.items() if v == best]
        owner = curf if curf in cands else (nxt[i] if nxt[i] in cands else sorted(cands)[0])
        seen = supp.setdefault(owner, {})
        # ключ -- ПЕРВОЕ имя строки: дубли различаются хвостовыми именами, но начинаются одинаково
        first = _NAME_TOK.findall(raw[0]) if raw else []
        key = first[0] if first else frozenset(names)
        if key in seen:
            if len(row) > len(seen[key]):
                seen[key] = row  # более полная формулировка побеждает
        else:
            seen[key] = row
    # назад к списку строк: ключ уникален, порядок -- по первому появлению
    return {f: list(v.values()) for f, v in supp.items()}


def parse(path):
    s = open(path, encoding='utf-8', errors='ignore').read()
    items = []
    pat = re.compile(
        r'/--(.*?)-/\s*\n(?:@\[.*?\]\s*\n)*(?:private |protected |noncomputable )?'
        r'(?:theorem|lemma|def|abbrev|instance|structure) (\w+)', re.S)
    for m in pat.finditer(s):
        doc = ' '.join(x.strip() for x in m.group(1).strip().split('\n') if x.strip())
        doc = re.sub(r'\s+', ' ', doc)
        # авто-описание: бэктики только вокруг имён объявлений (StatusLint R4)
        doc = re.sub(r'`([^`]+)`', lambda m: m.group(1), doc)
        if len(doc) > 260:
            doc = doc[:257] + '…'
        items.append((m.group(2), doc))
    allth = re.findall(r'^(?:private |protected |noncomputable )?(?:theorem|lemma) (\w+)', s, re.M)
    return items, allth


def main():
    files = closure()
    old = open(STATUS, encoding='utf-8').read()
    manual = manual_descriptions(old)
    supp = nested_rows(old, files)
    out = [
        '# STATUS — доказанные результаты по файлам', '',
        'Формат: раздел = папка (относительный путь), строка = файл корневого замыкания `Hagi.lean`:',
        '- [File.lean](путь) — что доказано (главная теорема словами, из docstring) — `имя_доказательства`.',
        'Для файлов с несколькими результатами перечислены дополнительные теоремы (вложенные строки).',
        'Всё — без `sorry` (SyntaxGuard), CI `scripts/ci.sh`: BUILD, LAYERLINT, DOCLINT, STATUSLINT,',
        'TRIVIALLINT, DOCANCHORS, AssumptionScan. Вне замыкания: `Hagi/Research/`, `Hagi/Benchmarks/`.',
        'Генерация: `python scripts/gen_status.py` (единственный писатель STATUS.md).', '',
        'Три уровня: 1. математическая база; 2. условные сертификаты; 3. мосты к HAGI_v2.',
        'Передача в код: `docs/THEORY-BOOK.md`; реестр предложений 1–51 — `ALGORITHMS.md` § 28.', '',
    ]
    bydir = {}
    for f in files:
        if os.path.exists(f):
            bydir.setdefault(os.path.dirname(f), []).append(f)
    for d in sorted(bydir):
        out += [f'## {d}/', '']
        for f in bydir[d]:
            items, allth = parse(f)
            name = os.path.basename(f)
            if f in manual:
                desc = manual[f]
            elif items:
                n, doc = items[-1]
                desc = f'{doc} — `{n}`'
            elif allth:
                desc = 'теоремы: ' + ', '.join(f'`{t}`' for t in allth[:6]) + (' …' if len(allth) > 6 else '')
            else:
                desc = 'определения/структуры без теорем'
            out.append(f'- [{name}]({f}) — {desc}')
            out += supp.get(f, [])
        out.append('')
    open(STATUS, 'w', encoding='utf-8', newline='\n').write('\n'.join(out))
    print(len(files), 'files;', sum(len(v) for v in bydir.values()), 'listed;', len(manual), 'manual')


if __name__ == '__main__':
    sys.exit(main())
