"""Standalone pytest verification suite for RefreshCoT (Refresh-Scheduled & CoT Transformers)."""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any

import pytest

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

from verify_refresh_cot import (  # noqa: E402
    EXPECTED_BARREL_BYTES,
    EXPECTED_BARREL_LINES,
    EXPECTED_BARREL_SHA256,
    EXPECTED_MASTER_SHA256,
    EXPECTED_MATHLIB_REV,
    EXPECTED_STATEMENT_SHA256,
    MASTER_THEOREMS,
    MODULE_MANIFEST,
    PRIMARY_SOURCE_SCOPE,
    back_loaded,
    causal_flt_out,
    ceil_half,
    decoder_cot_exec,
    disj_task,
    fc_decode_w,
    fc_encode_w,
    front_loaded,
    frozen_em,
    gate_verify_task,
    gv_score,
    hybar_ek,
    int_tiled_add,
    int_tiled_summary,
    inversion_deficit,
    k_cap,
    k_cot,
    pareto_delta,
    pareto_obj,
    pc_width9_query_out,
    r_min,
    round_nat,
    schedule_horizon,
    verify_all,
)

ALLOWED_ENGINE_IMPORTS = frozenset({
    "__future__", "dataclasses", "fractions", "hashlib", "itertools",
    "json", "math", "pathlib", "re", "time", "typing",
})


@pytest.fixture(scope="module")
def report() -> dict[str, Any]:
    """Run all 5 exact zero-error checks and the 11-module static Lean manifest audit."""
    return verify_all()


def test_01_pure_stdlib_ast_isolation() -> None:
    """Confirm verify_refresh_cot.py imports strictly from the Python standard library."""
    fp = VERIFY_DIR / "verify_refresh_cot.py"
    tree = ast.parse(fp.read_text(encoding="utf-8"), filename=str(fp))
    roots: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                roots.add(alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            roots.add(node.module.split(".")[0])
    assert roots.issubset(ALLOWED_ENGINE_IMPORTS), sorted(roots - ALLOWED_ENGINE_IMPORTS)


def test_02_manifest_11_modules_and_statement_purity(report: dict[str, Any]) -> None:
    """Verify exact SHA-256, line/byte counts, Lean 4.36 module headers, and zero-proof Statement.lean."""
    assert len(MODULE_MANIFEST) == 11
    assert len(MASTER_THEOREMS) == 6
    lean = report["lean_static_audit"]
    assert lean["passed"] is True, lean["violations"]
    assert lean["module_count"] == 11
    assert lean["total_lines"] == 10_118
    assert lean["total_bytes"] == 531_788
    assert lean["barrel_lines"] == EXPECTED_BARREL_LINES == 24
    assert lean["barrel_bytes"] == EXPECTED_BARREL_BYTES == 916
    assert lean["barrel_sha256"] == EXPECTED_BARREL_SHA256
    assert lean["max_module_lines"] == 1_860
    assert lean["total_src_theorems"] == 351
    assert lean["statement_sha256"] == EXPECTED_STATEMENT_SHA256
    assert lean["master_sha256"] == EXPECTED_MASTER_SHA256
    stmt = lean["statement_module_purity"]
    assert stmt["lines"] == 923
    assert stmt["bytes"] == 52_773
    assert stmt["import_count"] == 6
    assert stmt["mathlib_only_imports"] is True
    assert stmt["forbidden_statement_tokens"] == []
    assert stmt["zero_proofs"] is True
    assert lean["mathlib_manifest"]["rev"] == EXPECTED_MATHLIB_REV
    assert "heuristic" in PRIMARY_SOURCE_SCOPE["exploratory_solver_disclosure"]
    assert len(PRIMARY_SOURCE_SCOPE["open_boundaries"]) == 4


def test_03_main_thm1_hybar_frozen_towers_and_encode_w(report: dict[str, Any]) -> None:
    """Verify Main Theorem 1: HybAR tower, single-exponential r=0 frozen tower, fcEncodeW, & CoT parity."""
    t1 = report["checks"]["MainThm1_HybAR_Frozen_Towers"]
    assert t1["status"] == "PASS" and t1["passed"] is True
    assert t1["hybar_tower_checks"] == 756
    assert t1["hybar_min_margin"] > 0
    assert t1["frozen_r0_checks"] == 72
    assert Fraction(t1["frozen_max_ratio_le_16"]) <= 16
    assert t1["fc_encode_decode_roundtrips"] == 52
    assert t1["cot_hybar_epoch_parities"] == 72

    assert hybar_ek(3, 16) % 4 == 0
    assert frozen_em(4, 16) == 168 <= 16 * (16 + 4 * 4)
    assert fc_encode_w((2, 2), (0, 1)) == 2
    assert fc_decode_w((2, 2), 2, 0) == 0 and fc_decode_w((2, 2), 2, 1) == 1


def test_04_main_thm2_schedule_pointer_closure_and_pareto(report: dict[str, Any]) -> None:
    """Verify Main Theorem 2: interleaved schedule calculus, Pointer-Closure IFF, CoT dominance, Pareto/SLA."""
    t2 = report["checks"]["MainThm2_Schedule_PointerClosure_Pareto"]
    assert t2["status"] == "PASS" and t2["passed"] is True
    assert t2["exhaustive_schedules"] == 2_046
    assert t2["swap_checks"] == 4_097
    assert t2["deficit_checks"] == 2_046
    assert t2["pointer_closure_sim_checks"] == 18
    assert t2["cot_dominance_checks"] == 132
    assert t2["pareto_checks"] == 1_280
    assert t2["sla_checks"] == 2_008

    s_mid = ("R", "F", "R")
    assert schedule_horizon(s_mid) == k_cap(s_mid) == 5
    assert k_cap(front_loaded(2, 1)) == k_cap(s_mid) + inversion_deficit(s_mid) == 7
    assert k_cap(back_loaded(2, 1)) == 4
    assert k_cap(front_loaded(1, 3)) == k_cot(2, 1) + 1 == 7
    assert pareto_delta(Fraction(2), 10, 1) == Fraction(2) - Fraction(ceil_half(5)) == Fraction(-1)
    assert pareto_obj(Fraction(2), 10, 2) == Fraction(6) and r_min(15, 6) == 2


def test_05_main_thm3_fooling_sparse_bridge_and_gate_verify(report: dict[str, Any]) -> None:
    """Verify Main Theorem 3: exhaustive 2^m fooling set (m=1..8), sparse-bridge bound, & causal/bidir gvScore."""
    t3 = report["checks"]["MainThm3_Fooling_SparseBridge_GateVerify"]
    assert t3["status"] == "PASS" and t3["passed"] is True
    assert t3["fooling_m_max"] == 8
    assert t3["fooling_pairs_verified"] == 43_435
    assert t3["sparse_bridge_checks"] == 48
    assert t3["disj_to_gv_embed_checks"] == 5_460
    assert t3["gv_score_runs"] == 3_228
    assert t3["min_gv_margin"] >= 0.25

    assert disj_task(0b0101, 0b1010) is True
    assert gate_verify_task(4, 0b0101, 0b1010, 0b1111) is True
    assert gv_score(4, 0b0101, 0b1010, 0b1111, True) < 0.25
    assert gv_score(4, 0b0101, 0b1010, 0b1110, False) > 0.75


def test_06_main_thm4_tiled_softmax_pc_and_funccomp(report: dict[str, Any]) -> None:
    """Verify Main Theorem 4: additive merge M_{A u B} = M_A + M_B, width-9 PC, CausalFLT, & DecoderCoT."""
    t4 = report["checks"]["MainThm4_TiledSoftmax_PC_FuncComp"]
    assert t4["status"] == "PASS" and t4["passed"] is True
    assert t4["int_tiled_merge_checks"] == 20
    assert t4["real_tiled_merge_checks"] == 20
    assert t4["pc_width9_runs"] == 318
    assert t4["pc_neg_cap_runs"] == 37
    assert t4["pc_max_abs_err"] <= 0.25
    assert t4["fc_causal_cot_runs"] == 20
    assert t4["fc_max_abs_err"] <= 0.25

    w = (3, 5, 7, 11)
    v = ((1, 2), (3, 4), (5, 6), (7, 8))
    assert int_tiled_summary(w, v, (0, 1, 2, 3)) == int_tiled_add(
        int_tiled_summary(w, v, (0, 2)), int_tiled_summary(w, v, (1, 3))
    )
    out_pc = pc_width9_query_out(7, 2, [[1, 0] for _ in range(7)], 0, ("R", "R", "F"), True)
    assert round_nat(out_pc) == 15
    zf3 = [[(idx + 1) % (2 << ell) for idx in range(2 << ell)] for ell in range(3)]
    assert round_nat(causal_flt_out(2, (2, 2), 0, (0, 1), zf3)) == 7
    cot_val, cot_ok = decoder_cot_exec(2, 1, 2, (2, 2), 0, (0, 1), zf3)
    assert round_nat(cot_val) == 7 and cot_ok is True


def test_07_nonvacuity_and_zero_error_json_report(report: dict[str, Any]) -> None:
    """Verify NV1-NV5 kernel witnesses and structured JSON serialization with max_abs_error == 0."""
    nv = report["checks"]["NonVacuity_5_Witnesses"]
    assert nv["status"] == "PASS" and nv["passed"] is True
    assert nv["witness_count"] == 5
    w = nv["witnesses"]
    assert w["NV1_nv1FlipInst"]["answer"] == 1 and w["NV1_nv1FlipInst"]["readout"] == 15
    assert w["NV2_cot_dominance"]["k_cap_R1F3"] == 7 and w["NV2_cot_dominance"]["k_cot_2_1"] == 6
    assert w["NV3_pareto_sla"]["r_star"] == 2 and w["NV3_pareto_sla"]["r_min_15_6"] == 2
    assert w["NV4_gate_verify_m4"]["fooling_card"] == 16
    assert w["NV5_funcCompShiftInst"]["answers"] == {"T=1": 1, "T=2": 2, "T=3": 7}
    assert w["NV5_funcCompShiftInst"]["fc_encode_w_T3"] == 2

    assert report["status"] == "PASS"
    assert report["passed"] is True
    assert report["max_abs_error"] == "0"
    assert report["fast_checks_passed"] == 5
    assert report["fast_checks_total"] == 5

    decoded = json.loads(json.dumps(report))
    assert decoded["status"] == "PASS" and decoded["max_abs_error"] == "0"
