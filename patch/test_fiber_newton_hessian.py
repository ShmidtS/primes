"""Тесты для patch/fiber_newton_hessian.diff (pytest). Прогон: python -m pytest patch -q"""
import ast
import pathlib
import re
import shutil
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent
DIFF = ROOT / "fiber_newton_hessian.diff"
SRC = pathlib.Path("C:/HAGI_v2/hagi/models/optimal_lm.py")
NEW = ('H = t.einsum("btv,ibtv,jbtv->ij", p, zk, zk) - t.einsum("bti,btj->ij", '
       't.einsum("btv,kbtv->btk", p, zk), t.einsum("btv,kbtv->btk", p, zk))')


def test_diff_headers_are_repo_paths():
    """Ловушка, в которую я попал: diff -u на Windows пишет заголовки с обратными слэшами и
    временными путями - git apply такой дифф не применяет, хотя тело верно."""
    lines = DIFF.read_text(encoding="utf-8").splitlines()
    assert lines[0] == "--- a/hagi/models/optimal_lm.py"
    assert lines[1] == "+++ b/hagi/models/optimal_lm.py"
    assert "\\tmp" not in "\n".join(lines) and ".tmp" not in "\n".join(lines)


def test_diff_is_exactly_one_changed_line():
    body = [l for l in DIFF.read_text(encoding="utf-8").splitlines()]
    minus = [l for l in body if l.startswith("-") and not l.startswith("---")]
    plus = [l for l in body if l.startswith("+") and not l.startswith("+++")]
    assert len(minus) == 1 and len(plus) == 1
    assert "- t.ger(Ez, Ez)" in minus[0]
    assert NEW in plus[0]
    assert body[2].startswith("@@ ")


def _load(src_text, names, torch_mod):
    ns = {"t": torch_mod}  # extracted functions use the module-global torch
    tree = ast.parse(src_text)
    for name in names:
        exec(ast.get_source_segment(src_text, next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name)), ns)
    return ns


def test_applies_to_real_file_and_fixes_the_hessian():
    """Главная проверка - по результату: применить к чистой копии настоящего файла HAGI_v2,
    проверить содержание и ИСПОЛНИТЬ пропатченную функцию (ловит пустой патч)."""
    if not SRC.exists():
        import pytest
        pytest.skip("HAGI_v2 not available")
    real = SRC.read_text(encoding="utf-8")
    if "- t.ger(Ez, Ez)" not in real:
        import pytest
        pytest.skip("target line already changed in HAGI_v2 (fix applied upstream?)")
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "hagi" / "models" / "optimal_lm.py"
        f.parent.mkdir(parents=True)
        shutil.copyfile(SRC, f)
        subprocess.run(["git", "init", "-q"], cwd=d, check=True)
        subprocess.run(["git", "apply", "--check", str(DIFF)], cwd=d, check=True)
        subprocess.run(["git", "apply", str(DIFF)], cwd=d, check=True)
        out = f.read_text(encoding="utf-8")
    assert out != real, "patch applied but file unchanged"
    ast.parse(out)
    assert "- t.ger(Ez, Ez)" not in out and NEW in out
    for kept in ("H = 0.5 * (H + H.T) + (1e-6 * t.diagonal(H).mean()",
                 "step = t.linalg.solve(H, Ez - Ey)",
                 "min(1.0, 4.0 / max(float(step.norm()), 1e-12))",
                 "for _ls in range(6):"):
        assert kept in out
    try:
        import torch as t
    except ImportError:
        return  # torch unavailable: the content checks above already ran
    ns = _load(out, ("_fiber_fields", "_fiber_joint_newton"), t)
    ns["_fiber_ce"] = lambda lg, by: float(t.nn.functional.cross_entropy(lg.reshape(-1, lg.shape[-1]), by.reshape(-1)))
    g = t.Generator().manual_seed(0)
    B, T, rank, J, d, V = 64, 16, 2, 4, 128, 256
    h = t.randn(B, T, d, generator=g); x = t.randint(0, 1000, (B, T), generator=g)
    u = [t.randn(d, generator=g) / d ** 0.5 for _ in range(rank)] + [t.randn(1000, generator=g) for _ in range(J)] + [None]
    v = t.randn(rank + J + 1, V, generator=g) * 0.5
    zk = ns["_fiber_fields"](u, h, x, v); lg = t.randn(B, T, V, generator=g); by = t.randint(0, V, (B, T), generator=g)
    a0 = t.ones(zk.shape[0]); c0 = ns["_fiber_ce"](lg + t.einsum("k,kbtv->btv", a0, zk), by)
    _, c1 = ns["_fiber_joint_newton"](zk, lg, by, a0.clone())
    assert c0 - c1 > 0.5, "patched Newton does not move (expected improvement ~0.85, got %.4f)" % (c0 - c1)
