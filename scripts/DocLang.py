#!/usr/bin/env python3
"""DocLang: проверка языка комментариев в Lean-файлах.

Правило проекта: ВСЕ docstrings и комментарии — на простом понятном русском.
Док-блоки с английским текстом (в том числе вперемешку) — ошибка, если файла
нет в `scripts/doclang.lock` (список файлов-долгов с числом английских блоков;
долг может только уменьшаться).

Как считается: из файла извлекаются комментарии (`/-- -/`, `/-! -/`, `/- -/`,
`--`), с учётом вложенности и строковых литералов. Блок считается английским,
если латинских букв в нём заметно больше, чем кириллических. Обратные кавычки
и всё, что внутри формул, остаются в тексте — они почти не влияют на счёт,
потому что в русском блоке кириллицы обычно больше.

Run:  python scripts/DocLang.py              # проверка
      python scripts/DocLang.py --update     # зафиксировать текущие долги
      python scripts/DocLang.py --list       # показать английские блоки файла
Выход: DOCLANG: PASS | DOCLANG: FAIL <причины>; exit 0/1."""
from __future__ import annotations

import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
LOCK = ROOT / "scripts" / "doclang.lock"
CYR = re.compile(r"[А-Яа-яЁё]")
LAT = re.compile(r"[A-Za-z]")
# Слово из латиницы длиной >= 3, не внутри обратных кавычек, - признак английской фразы.
# Одно- и двухбуквенные (x, ys, A, to) не считаем: это обозначения.
WORD = re.compile(r"(?<![A-Za-z`])[A-Za-z]{3,}(?![A-Za-z`])")
TICKS = re.compile(r"`[^`]*`")  # формулы в кавычках, в том числе разорванные переносом
IDENT = re.compile(r"\b[A-Za-z][A-Za-z0-9]*(?:_[A-Za-z0-9]+)+\b|\b[a-z]+[A-Z][A-Za-z0-9]*\b")
OPS = re.compile(r"[−+*/=<>≤≥⇐⇒→∑∫¬∈∉∧∨|()\[\]{}₀-₉⁰-⁹_ᵀ·×]+")
MARKER = re.compile(r"\b[A-Z]{1,3}\d{2,}_[A-Z0-9_]+\b")  # технические маркеры-якоря (C214_...)


def extract_comments(text: str) -> list[tuple[int, str]]:
    """Вернуть (номер_строки, текст) для каждого комментария. Строковые литералы
    пропускаются; вложенность `/- -/` учитывается; позиции строк сохраняются."""
    out: list[tuple[int, str]] = []
    i, n, line = 0, len(text), 1
    while i < n:
        two = text[i:i + 2]
        ch = text[i]
        if ch == "\n":
            line += 1
            i += 1
        elif ch == '"':
            # строковый литерал (без экранирования концовки)
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
        elif two == "/-" or two == "--":
            start_line = line
            if two == "/-":
                depth, j = 1, i + 2
                while j < n and depth:
                    if text[j] == '"':  # строка внутри комментария - пропустить
                        j += 1
                        while j < n and text[j] != '"':
                            j += 2 if text[j] == "\\" else 1
                    elif text[j:j + 2] == "/-":
                        depth += 1
                        j += 2
                        continue
                    elif text[j:j + 2] == "-/":
                        depth -= 1
                        j += 2
                        continue
                    if j < n and text[j] == "\n":
                        line += 1
                    j += 1
                out.append((start_line, text[i:j]))
                i = j
            else:
                j = text.find("\n", i)
                j = n if j == -1 else j
                out.append((start_line, text[i:j]))
                i = j
        else:
            i += 1
    return out


def is_english(comment: str) -> bool:
    if re.search(r"Copyright|licen[cs]e|All rights reserved|Authors:", comment):
        return False  # юридическая шапка - не переводится
    """Английский, если латинских слов >= 3 заметно больше, чем кириллицы."""
    body = TICKS.sub(" ", comment)
    body = MARKER.sub(" ", body)
    body = IDENT.sub(" ", body)  # имена Lean: с подчёркиванием или camelCase — не проза
    body = OPS.sub(" ", body)  # чистая формула: знаки, индексы, скобки — не проза
    body = re.sub(r"^/--|^/-!|^/-|^--|-\/$", " ", body)
    cyr = len(CYR.findall(body))
    words = WORD.findall(body)
    lat = sum(len(w) for w in words)
    if cyr == 0:
        return len(words) >= 3 and lat >= 12
    return lat > 3 * cyr and len(words) >= 4


def lean_files() -> list[pathlib.Path]:
    skip = {".lake", ".git", "node_modules", ".omc", ".tmp"}
    return sorted(p for p in ROOT.rglob("*.lean") if not (set(p.parts) & skip))


def english_blocks(path: pathlib.Path) -> list[tuple[int, str]]:
    text = path.read_text(encoding="utf-8", errors="replace")
    rel = str(path.relative_to(ROOT)).replace("\\", "/")
    if rel.startswith("scripts/") or rel.startswith("patch/"):
        return []
    return [(ln, c) for ln, c in extract_comments(text) if is_english(c)]


def load_lock() -> dict:
    return json.loads(LOCK.read_text(encoding="utf-8")) if LOCK.exists() else {}


def main() -> int:
    args = sys.argv[1:]
    files = lean_files()
    counts = {str(p.relative_to(ROOT)).replace("\\", "/"): len(english_blocks(p)) for p in files}
    bad = {k: v for k, v in counts.items() if v}
    if "--list" in args:
        target = args[args.index("--list") + 1]
        for ln, c in english_blocks(ROOT / target):
            first = c.strip().splitlines()[0][:100] if c.strip() else ""
            print(f"{target}:{ln}: {first}")
        return 0
    lock = load_lock()
    if "--update" in args:
        LOCK.write_text(json.dumps(dict(sorted(bad.items())), ensure_ascii=False, indent=1) + "\n",
                        encoding="utf-8")
        print(f"DOCLANG: wrote baseline ({len(bad)} files, {sum(bad.values())} English blocks)")
        return 0
    problems = []
    for f, c in bad.items():
        allowed = lock.get(f, 0)
        if c > allowed:
            problems.append(f"{f}: {c} English doc blocks (allowed {allowed})")
    relaxed = [f for f in lock if not bad.get(f)]
    if problems:
        print("DOCLANG: FAIL " + "; ".join(problems[:8])
              + (" ..." if len(problems) > 8 else ""))
        print("  переводить на русский; переведённые файлы убрать из scripts/doclang.lock (--update)")
        return 1
    if relaxed:
        print(f"DOCLANG: PASS ({len(bad)} debt files) - обнови scripts/doclang.lock (--update): "
              f"переведено {', '.join(relaxed[:5])}")
        return 0
    print(f"DOCLANG: PASS (English blocks {sum(bad.values())} in {len(bad)} debt files)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
