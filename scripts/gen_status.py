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


def nested_rows(old):
    """Строки '  | …' под строкой файла и секции '### Hagi/...lean (дополнение)'."""
    supp, curf = {}, None
    section_re = re.compile(r'^### (Hagi/\S+\.lean)')
    file_re = re.compile(r'^- \[\w+\.lean\]\((Hagi/[^)]+)\)')
    for line in old.split('\n'):
        m = section_re.match(line)
        if m:
            curf = m.group(1)
            continue
        m = file_re.match(line)
        if m:
            curf = m.group(1)
            continue
        if line.startswith('## ') or line.startswith('### '):
            curf = None
            continue
        if curf and line.startswith('  | `') or (curf and line.startswith('| `')):
            row = line if line.startswith('  ') else '  ' + line
            if row not in supp.setdefault(curf, []):
                supp[curf].append(row)
    return supp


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
    supp = nested_rows(old)
    out = [
        '# STATUS — доказанные результаты по файлам', '',
        'Формат: раздел = папка (относительный путь), строка = файл корневого замыкания `Hagi.lean`:',
        '- [File.lean](путь) — что доказано (главная теорема словами, из docstring) — `имя_доказательства`.',
        'Для файлов с несколькими результатами перечислены дополнительные теоремы (вложенные строки).',
        'Всё — без `sorry` (SyntaxGuard), CI `scripts/ci.sh`: BUILD, LAYERLINT, DOCLINT, STATUSLINT,',
        'TRIVIALLINT, DOCANCHORS, AssumptionScan. Вне замыкания: `Hagi/Research/`, `Hagi/Benchmarks/`.',
        'Генерация: `python scripts/gen_status.py` (единственный писатель STATUS.md).', '',
        'Три уровня: 1. математическая база; 2. условные сертификаты; 3. мосты к HAGI_v2.',
        'Передача в код: `docs/TO-CODE-AGENT-constants.md`; реестр предложений 1–51 — `ALGORITHMS.md` § 28.', '',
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
