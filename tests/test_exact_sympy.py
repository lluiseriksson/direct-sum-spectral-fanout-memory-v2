"""Pytest suite for exact zero-float symbolic verification (runs with pytest -W error)."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import verify_exact_sympy as vex  # noqa: E402


def test_zero_float_ast_audit() -> None:
    report = vex.audit_zero_float_ast(
        [ROOT / "src" / "verify_exact_sympy.py", Path(__file__).resolve()]
    )
    assert report["files_checked"] == 2
    assert report["float_literals"] == 0
    assert report["forbidden_imports"] == 0
    assert report["forbidden_calls"] == 0


def test_zero_schur_and_stein_nonorthogonal() -> None:
    res = vex.verify_zero_schur_and_stein_nonorthogonal()
    assert res["L3_k1_rankP"] == "2"
    assert res["L4_k1_rankP"] == "3"
    assert res["L3_k2_rankP"] == "4"


def test_exact_colligation_realization() -> None:
    res = vex.verify_exact_colligation_realization()
    assert res["target_span_rank"] == "3"
    assert res["pick_rank"] == "2"


def test_collision_family_exact() -> None:
    res = vex.verify_collision_family_exact()
    assert "L3_det" in res and "L4_det" in res and "L5_det" in res


def test_phase_diagram_L3_and_L4() -> None:
    res = vex.verify_three_line_and_four_line_phase_diagram()
    assert res["L4_CR_nodes"] == "2"
    assert res["L4_CR_feasible"] == "2"
    assert res["L4_CR_obstructed"] == "3"
