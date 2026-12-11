#!/usr/bin/env python3
"""DocTranslateCheck: инварианты перевода документации Lean-файла — до/после
не меняются множество бэктик-токенов (`x`, File.lean:N, пути), числа в коде,
имена объявлений и код вне комментариев.
Run: python scripts/DocTranslateCheck.py BEFORE AFTER   (BEFORE — файл или HEAD:<path>)
DOCTRANS: OK / DOCTRANS: FAIL <причина>; exit 0/1."""
import re
import subprocess
import sys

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
COMMENT = re.compile(r"/-.*?-/(?!\s*-/)|(?m:^[ \t]*--(?![-!])[^\n]*)|(?m:^[ \t]*--[^\n]*)", re.S)


def load(spec):
    if spec.startswith("HEAD:"):
        return subprocess.run(["git", "show", spec], capture_output=True).stdout.decode("utf-8")
    return open(spec, encoding="utf-8").read()


def strip_comments(t):
    return COMMENT.sub(lambda m: "\n" * m.group(0).count("\n"), t)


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
    if ca != cb:
        errs.append("код вне комментариев изменился")
    if ca.count("\n") != cb.count("\n"):
        errs.append("число строк изменилось")
    for e in errs:
        print(f"DOCTRANS: FAIL — {e}")
    if not errs:
        print("DOCTRANS: OK")
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
