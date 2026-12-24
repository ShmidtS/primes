#!/usr/bin/env python3
"""DocTranslateCheck: инварианты перевода документации Lean-файла — до/после
не меняются множество бэктик-токенов (`x`, File.lean:N, пути), числа в коде,
имена объявлений и код вне комментариев.
Run: python scripts/DocTranslateCheck.py BEFORE AFTER   (BEFORE — файл или HEAD:<path>)
DOCTRANS: OK / DOCTRANS: FAIL <причина>; exit 0/1."""
import re
import subprocess
import sys

from _shared import strip_comments

TICK = re.compile(r"`[^`\n]+`")
# «Токен» из одних слов и лёгкой пунктуации с пробелом — не формула, а текст
# между бэктиками разорванной переносом формулы; при переводе связки не сравнивается.
LINK = re.compile(r"^`[A-Za-zА-Яа-яЁё ,;:'-]*`$")


def is_link(tok):
    return " " in tok and bool(LINK.match(tok))


def ticks(t):
    return sorted(x for x in TICK.findall(t) if not is_link(x))
NUM = re.compile(r"\d+(?:\.\d+)?")
DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(?:theorem|lemma|def|structure|abbrev|instance|inductive|class|alias)\s+"
    r"([A-Za-z_][A-Za-z0-9_'′?]*)(?=\s*[(:\[\n{]|\s+where\b)", re.M)
def code_only(text):
    """Код вне комментариев: прокомментированное вырезано (с сохранением позиций,
    поэтому переведённые docstring другой длины не меняют результат), пробельные
    строки отброшены."""
    return "\n".join(l.rstrip() for l in strip_comments(text).split("\n") if l.strip())


def load(spec):
    if spec.startswith("HEAD:"):
        return subprocess.run(["git", "show", spec], capture_output=True).stdout.decode("utf-8")
    return open(spec, encoding="utf-8").read()


def main():
    a, b = load(sys.argv[1]), load(sys.argv[2])
    errs = []
    if ticks(a) != ticks(b):
        errs.append("бэктик-токены изменились")
    ca, cb = strip_comments(a), strip_comments(b)
    if NUM.findall(ca) != NUM.findall(cb):
        errs.append("числа в коде изменились")
    if DECL.findall(ca) != DECL.findall(cb):
        errs.append("объявления изменились")
    if code_only(a) != code_only(b):
        errs.append("код вне комментариев изменился")
    for e in errs:
        print(f"DOCTRANS: FAIL — {e}")
    if not errs:
        print("DOCTRANS: OK")
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
