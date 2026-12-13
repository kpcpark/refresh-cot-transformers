# Refresh-Scheduled and Chain-of-Thought Transformers: Unconditional Multi-Layer CoT Lower Bounds, Exact Schedule Optimality, and Verification–Generation Phase Transitions

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Human Audit: Statement.lean (923 lines)](https://img.shields.io/badge/Human%20Audit-Statement.lean%20(923%20lines)-blueviolet)](RefreshCoT/Statement.lean)
[![Verify CI](https://github.com/kpcpark/refresh-cot-transformers/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/refresh-cot-transformers/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25143843.svg)](https://doi.org/10.5281/zenodo.25143843)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`10,118` lines across `11` strictly acyclic Lean 4.36 `module`-header declaration modules plus `24`-line zero-declaration thin root barrel `RefreshCoT.lean` = `10,142` total lines in independent namespace `RefreshCoT`; `351` source theorems / `383` non-internal kernel theorems / `1,996` total kernel declarations; `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides; fail-closed `scripts/check_axioms.lean` with Tier 0 `.olean` isolation on `RefreshCoT.Statement`, Tier 1a/1b computability audit on `92` definitions [`60` strictly choice-free inside `[propext, Quot.sound]`, `32` under standard three axioms], Tier 2 audit on `74` principal theorems across all `10` proof modules strictly inside `[propext, Classical.choice, Quot.sound]`, Tier 3 compiler-override & `unsafe` source guard across all `12` exported `.lean` files, machine-checked `scripts/specification_checks.lean`, and required sequential `lake env leanchecker -v` `.olean` replay) paired with a **proof-free human-auditable specification [`RefreshCoT/Statement.lean`](RefreshCoT/Statement.lean) (`923` lines, `6` Mathlib-only public imports; mapped 1:1 to canonical anchors and the manuscript in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md))**, a **pure Python 3.10+ standard-library** exact verification suite (`verify/verify_refresh_cot.py` & `verify/test_verify.py`, `max_abs_error = 0`), a self-contained full-proof standalone original manuscript (`paper/Main.tex`), and structured project metadata (`formalization.yaml` v0.4).

> **Refresh-Scheduled and Chain-of-Thought Transformers: Unconditional Multi-Layer CoT Lower Bounds, Exact Schedule Optimality, and Verification–Generation Phase Transitions**
> Yoon-Jong Lee (2026) — Standalone original study conservatively extending Sanford–Hsu–Telgarsky (ICML 2024 Spotlight, [`arXiv:2402.09268v1`](https://arxiv.org/abs/2402.09268)), Chen–Peng–Wu (Dec 2024, [`arXiv:2412.02975v1`](https://arxiv.org/abs/2412.02975)), and Xie–Niu–He–Qiu–Zheng–Wu–Chong–He (Dec 2026, [`arXiv:2612.12433v1`](https://arxiv.org/abs/2612.12433)).

- **Zenodo Archive (Concept DOI, all versions):** [`10.5281/zenodo.25143843`](https://doi.org/10.5281/zenodo.25143843)
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25143844`](https://doi.org/10.5281/zenodo.25143844)
- **Repository:** [`kpcpark/refresh-cot-transformers`](https://github.com/kpcpark/refresh-cot-transformers)
- **Manuscript:** [`paper/Main.pdf`](paper/Main.pdf) ([`paper/Main.tex`](paper/Main.tex))
- **Proof-free specification & audit map:** [`RefreshCoT/Statement.lean`](RefreshCoT/Statement.lean) · [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)
- **Formalization metadata:** [`formalization.yaml`](formalization.yaml)

---

## What a Human Must Check

Machine checking guarantees that every derivation obeys Lean 4's kernel rules, but human inspection is essential to confirm that the formal definitions faithfully capture multi-layer causal decoding with chain-of-thought, interleaved KV-refresh schedules, Known-Vertex Pointer-Closure, sparse-bridge communication, and tiled-softmax constructions. Inspect the single proof-free file **[`RefreshCoT/Statement.lean`](RefreshCoT/Statement.lean)** (`923` lines, `52,773` bytes) together with **[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)** (notation table, three-column boundary sheet, specification sanity checks, mutation audit table, and implicit conventions):

1. **Zero proof code & Mathlib-only isolation (Tier 0 `.olean` check):** `RefreshCoT/Statement.lean` carries a Lean 4.36 `module` header, declares `6` explicit `public import Mathlib.*` lines (`L3–L8`; `8` direct header imports including Lean 4's `2` implicit `Init` entries), `0` local imports (`0` other `RefreshCoT.*` modules), `0` user `theorem`/`lemma`/`example`/`by` proofs (`29` Lean 4 compiler-auxiliary lemmas filtered by `isCompilerAuxName`), and `344` non-internal / `517` total kernel declarations.
2. **Conservative three-parameter extension & model fidelity:** Three free parameters $`(r, f, B)`$ unify and extend A1/A2/A3: full-context KV-refresh steps $`r`$, frozen-KV / decode steps $`f`$, and per-token bit-bandwidth $`B \ge 1`$. Setting $`f = 0`$ recovers full-refresh looped/multi-layer models (`A1`/`A2`/`A3`); setting $`r = 0`$ recovers frozen-KV looped transformers `FLT_p(f)` and 1-layer CoT; and `FinPrecCausalDecoderCoT` includes full prompt $`w`$ decode KV history `Fin (c + 1) → Emb`.
3. **Fail-closed kernel, computability, metadata & source audit (`scripts/check_axioms.lean` & `.github/workflows/verify.yml`):**
   - **Compile-time specification locks:** definitional equality between `refreshCoTMaster` (`RefreshCoT/Master.lean`) + all `5` sub-specification theorems and the `: Prop` specs in `RefreshCoT/Statement.lean`.
   - **Tier 0:** standalone `.olean` isolation of `RefreshCoT.Statement` (`trustLevel := 0, loadExts := false`).
   - **Tier 1a (`32` defs) & Tier 1b (`60` defs):** `92` exported computable definitions checked `!isNoncomputable && !isUnsafe`; `60` discrete definitions (schedule dynamics, pointer chasing, `CommTree`, `SparseBridgeProto`, `HybARProtocol`, `FinPrecCausalDecoderCoT`, `intTiledSummary`, `fcEncodeW`/`fcDecodeW`) are strictly free of `Classical.choice` (`[propext, Quot.sound]`), while `32` real/`Finset`/specification definitions use standard `[propext, Classical.choice, Quot.sound]`.
   - **Tier 2 (`74` theorems):** principal theorems spanning all `10` proof modules strictly inside `[propext, Classical.choice, Quot.sound]` with `!isUnsafe`.
   - **Tier 3 & Lean 4.36 `module` guard (`12` exported `.lean` files + `scripts/*.lean`):** verifies Lean 4.36 `module` headers, line/byte caps, zero `unsafe`/`implemented_by`/`extern`/`csimp`, pure-stdlib `formalization.yaml` v0.4 cross-check, machine-checked `scripts/specification_checks.lean`, and required sequential `lake env leanchecker -v` `.olean` replay.

---

## 1. Summary of Main Results

| Result | Scope & Exact Statement | Lean Spec Theorem |
| :--- | :--- | :--- |
| **Main Theorem 1 (Multi-Layer CoT Lower Bounds & Single-Exp $`r=0`$ Frozen ID)** | **(1a)** Zero-loss reductions: `FinPrecCausalDecoderCoT(L, C, B)` → `HybAR(R^{L-1} F^{CL+1}, B)`, `FinPrecCausalHybrid(σ, B)` → `HybAR(σ, B)`, `FinPrecBidirectionalFLT(f, B)` → `HybAR(F^f, B)`; **(1b)** Full $`T \ge 1, B \ge 1`$ unconditional Indistinguishable Decomposition on `T-FuncComp` yielding the exact Depth × CoT product separation $`(C_1 + 1)L_1 < (C_2 + 1)L_2`$ (resolving `A1 §5.4` open problem, matched by explicit `causal = true` `decoderCoTExec`); **(1c)** New axiom-free single-exponential $`r = 0`$ Frozen ID ($`E_m \le 16(f^2 + f \max(1, \lceil\log_2 B\rceil))`$) on equal-domain un-gated `PC_{f,m}` (Conv A) and `PC_{f+1,m}` (Conv B), establishing `FLT_p(f) ⊊ FLT_p(f+1)` with zero external NW93 axiom | `mainTheorem1Spec` (`Master.lean` / `HybARReductions.lean` / `CausalCoTBound.lean` / `FrozenPCBound.lean` / `IndistDecompCore.lean`) |
| **Main Theorem 2 (Interleaved Schedule Optimality, Pointer-Closure `IFF`, CoT Dominance & Pareto/SLA)** | **(2a)** Exact closed-form capacity $`K_{\mathrm{cap}}(\sigma) = (2^r - 1) + \sum_{\sigma_t = F} 2^{r_{<t}}`$, `FR → RF` swap gain $`+2^{r_{<t}}`$, inversion deficit, and unique extremal sandwich $`f + 2^r - 1 \le K_{\mathrm{cap}}(\sigma) \le (f+1)2^r - 1`$; **(2b)** Exact Known-Vertex Pointer-Closure `IFF` for both `KVAlgorithm` ($`k \le K_{\mathrm{cap}}(\sigma)`$) and `PerLayerCoTAlgorithm` ($`k \le K_{\mathrm{CoT}}(L, C) = (C+1)(2^L - 1)`$), exact tie at $`C = 0`$, and strict $`\Theta(L)`$ dominance of Top-Layer Frozen Looping `R^{L-1} F^{CL+1}` over Per-Layer CoT for all $`L \ge 2, C \ge 1`$ by exact excess $`C((L-2)2^{L-1} + 1) > 0`$ (slope ratio $`> L/2`$) at identical $`(L-1, CL+1)`$ FLOPs and $`L\times`$ less KV memory; **(2c)** Exact discrete-convex Pareto optimality $`\mathrm{Obj}_\lambda(r; k) = \lambda r + \lfloor k / 2^r \rfloor`$ ($`r^* = 0 \iff \lambda \ge \lceil k/2 \rceil`$) and latency-SLA minimum refresh law $`r_{\min}(k, L_{\max})`$ | `mainTheorem2Spec` (`Master.lean` / `ScheduleCalculus.lean` / `PointerClosure.lean` / `ParetoFrontier.lean`) |
| **Main Theorem 3 (Constant-1 Fooling Set, Sparse-Bridge Bound & Causal $`r = 0 \to 1`$ Verification Collapse)** | **(3a)** Self-contained $`2^m`$ fooling-set lower bound $`d \ge m`$ on `DISJ_m` and exact $`c`$-bridge hybrid bound $`((2c + 1)r + f) B_{\mathrm{msg}} \ge m`$ ($`r = 0 \implies f B_{\mathrm{msg}} \ge m`$) for both `DISJ_m` and `GateVerify_m`; **(3b)** Explicit parametric width-11 `R^1 F^1` tiled-softmax construction `gvScore` solving `GateVerify_m` in BOTH `causal = true` and `causal = false` modes for all $`m \ge 1`$ with uniform margin $`\lvert 1/2 - \mathrm{gvScore}\rvert \ge 1/4`$, proving a sharp $`\Theta(m/B) \to 2`$ verification collapse at $`r = 0 \to 1`$ contrasting with un-transcripted generation in Theorem 1 | `mainTheorem3Spec` (`Master.lean` / `FoolingVerify.lean` / `ExplicitConstructions.lean`) |
| **Main Theorem 4 (Zero-`encode` Parametric Tiled-Softmax Constructions & Additive Merge)** | Explicit width-9 single-head `pcWidth9QueryOut` ($`k \le K_{\mathrm{cap}}(\sigma)`$, both `causal = true/false`, err $`\le 1/4`$), explicit `causal = true` `causalFLTOut` and `decoderCoTExec` ($`T + 1 \le (C + 1)L`$, vocab `Fin (N_{T-1})`, Head-2 `wPos` recovery, err $`\le 1/4`$), and exact order-independent additive partition merge $`M_{A \sqcup B} = M_A + M_B`$ for both integer (`intTiledSummary`) and real (`tiledSummary`) summaries | `mainTheorem4Spec` (`Master.lean` / `ExplicitConstructions.lean`) |
| **Non-Vacuity (`NV1`–`NV5`)** | Concrete non-trivial kernel witnesses: `RRF=7 > RFR=5 > FRR=4` + `nv1FlipInst` (`answer = 1`), `7 > 6` CoT dominance, `r* = 2 / Obj = 6 / r_min(15, 6) = 2`, `causal = true` `GateVerify_4` `< 1/4` / `> 3/4` + $`2^4 = 16`$ fooling set, and `funcCompShiftInst` ($`T = 1, 2, 3`$, `answer = 1, 2, 7`, `fcEncodeW = 2`, `decoderCoTExec 2 1`) | `nonVacuitySpec` (`Master.lean` / `ParetoFrontier.lean` / `ExplicitConstructions.lean`) |

---

## 2. Lean-vs-Prose & Transparency Boundaries

Full details are tabulated in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) §5:

- **Strongest-attack scope (`r ≥ 1` vs. `r = 0` & Pointer-Closure vs. `TC^0`):** Main Theorem 1(b)'s $`r \ge 1`$ causal bandwidth threshold remains doubly-exponential ($`n^{2^{-O(T)}}`$) on query-gated `T-FuncComp`, whereas Main Theorem 1(c) eliminates the doubly-exponential tower for $`r = 0`$ on equal-domain un-gated `PC_{f,m}` via an axiom-free single-exponential proof (`B = Ω(m^{Ω(1/f)} / 2^f)` rather than NW93's linear `Ω(m / f^2)`). Main Theorem 2(b)'s exact `IFF` for $`r \ge 2`$ holds under content-addressed Known-Vertex Pointer-Closure (avoiding the `TC^0` barrier for unrestricted multi-layer bidirectional encoders).
- **Finite-precision lower bounds vs. real tiled-softmax upper bounds:** Main Theorems 1 and 3 prove lower bounds for finite-precision bit-budget models (`FinPrecCausalDecoderCoT`, `FinPrecCausalHybrid`, `FinPrecBidirectionalFLT`, `SparseBridgeProto`), while Main Theorem 4 proves real tiled-softmax upper bounds (`pcWidth9QueryOut`, `gvScore`, `causalFLTOut`, `decoderCoTExec`) with uniform `1/4` margin. Fixed-point $`O(\log n)`$-bit quantization and partition-summary simulation are supported by the exact additive merge `intTiledSummary (A ∪ B) = (intTiledSummary A).add (intTiledSummary B)` and the uniform `1/4` rounding margin.
- **Compiler linter note:** Building `RefreshCoT` emits 4 harmless Lean 4.36 deprecation hints (`if_pos`/`if_neg` on `RefreshCoT/HybARReductions.lean:538,541`) and 1 harmless unused-variable linter hint (`hi1` on `RefreshCoT/CausalCoTBound.lean:936`), with `0` errors, `0` `sorry`, and `0` custom axioms.

---

## 3. Standalone Python Verification Suite & Exploratory Solver Disclosure

The standalone verifier in [`verify/verify_refresh_cot.py`](verify/verify_refresh_cot.py) (`verify/test_verify.py`, `7` pytest tests, `~1s`) uses **100% Python 3.10+ standard library only** (`fractions.Fraction` and arbitrary-precision integers with `max_abs_error = "0"` for all discrete checks, plus stdlib `math.exp`/`math.log` float spot-checks for real tiled-softmax constructions whose exact ℝ proofs live in Lean 4; `pytest` is used solely as the optional test runner; see [`verify/requirements.txt`](verify/requirements.txt)).

- **Exploratory solver disclosure:** During preliminary hypothesis discovery (not shipped as proof evidence), exact rational and symbolic algebra scripts were used solely as heuristic candidate-parameter search prior to exact verification. Every check in `verify/verify_refresh_cot.py` is 100% pure-stdlib (exact `int`/`Fraction` discrete arithmetic + stdlib `math` real spot-checks), and every theorem in the paper is proved in the Lean 4.36.0 kernel.

---

## 4. Open Boundaries Preserved

The following four questions remain **open** and are not claimed:

1. **Tightening $`r \ge 1`$ causal thresholds and sharpening axiom-free $`r = 0`$ bounds:** Narrowing the doubly-exponential $`n^{2^{-O(T)}}`$ threshold on query-gated `T-FuncComp` for $`r \ge 1`$ toward single-exponential or polynomial $`n^{\Omega(1/T)}`$, and sharpening axiom-free deterministic $`r = 0`$ ID from $`B = \Omega(m^{\Omega(1/f)} / 2^f)`$ toward linear $`\Omega(m / f^2)`$.
2. **Unconditional multi-layer bidirectional ($`r \ge 2`$) lower bounds on un-gated `PC_{k,m}`** without content-addressed Known-Vertex Pointer-Closure (blocked by the $`\mathsf{TC}^0`$ circuit lower bound barrier).
3. **Bounded-error randomized (public-coin) multi-layer causal communication:** Extending deterministic Indistinguishable Decomposition to randomized protocols with public randomness.
4. **Continuous/soft KV compression and SGD learnability:** Characterizing capacity laws for continuous KV compression (token merging, low-rank value quantization) and gradient-based trainability of hybrid schedules `R^{L-1} F^{CL+1}`.

---

## 5. Repository Layout

```text
refresh-cot-transformers/
├── RefreshCoT.lean                     # Thin 0-declaration root barrel (24L, module header)
├── RefreshCoT/
│   ├── Statement.lean                  # Proof-free Mathlib-only spec (923L, 0 user thms)
│   ├── ScheduleCalculus.lean           # Thm 2(a) K_cap, swaps, deficit, sandwich & CoT algebra (606L)
│   ├── PointerClosure.lean             # Thm 2(b) KVAlgorithm & PerLayerCoTAlgorithm IFF (731L)
│   ├── ParetoFrontier.lean             # Thm 2(c) Pareto convexity, SLA r_min & NV2-NV3 (314L)
│   ├── FoolingVerify.lean              # Thm 3(a)-(b) constant-1 fooling set & c-bridge bounds (620L)
│   ├── IndistDecompCore.lean           # Pure-Nat combinatorial rectangle-extraction engine (839L)
│   ├── FrozenPCBound.lean              # Thm 1(c) single-exp r=0 Frozen ID & Conv B->A (936L)
│   ├── HybARReductions.lean            # Thm 1(a) HybAR reductions & power-of-2 tower (1,357L)
│   ├── CausalCoTBound.lean             # Thm 1(b) full T>=1, B>=1 ID & (C+1)L separation (1,860L)
│   ├── ExplicitConstructions.lean      # Thm 4 width-9/11, CausalFLT/DecoderCoT, merge & NV1,4,5 (1,826L)
│   └── Master.lean                     # All 5 headline specs & refreshCoTMaster (106L)
├── scripts/
│   ├── check_axioms.lean               # Fail-closed Tier 0 / 1a / 1b / 2 / 3 audit (module header)
│   └── specification_checks.lean       # Machine-checked SpecSanity & edge-case checks (module header)
├── verify/
│   ├── verify_refresh_cot.py           # Pure-stdlib verifier (exact int/Fraction + math real spot-checks)
│   ├── test_verify.py                  # 7 pytest verification checks (~1s)
│   └── requirements.txt                # Zero external runtime dependencies
├── paper/
│   ├── Main.tex                        # Self-contained full-proof standalone manuscript
│   └── Main.pdf                        # Compiled manuscript (pdflatex 2-pass, 0 warnings)
├── .github/workflows/verify.yml        # Serial build, module/YAML guards, check_axioms, leanchecker, pytest
├── formalization.yaml                  # Mathlib-initiative v0.4 formalization metadata
├── REVIEW_GUIDE.md                     # Notation, 3-col boundary sheet, SpecSanity, checksums
├── CITATION.cff                        # Machine-readable citation metadata
├── lakefile.toml / lake-manifest.json / lean-toolchain
└── LICENSE                             # MIT License
```

---

## AI-Assistance and Methodology Disclosure

In the spirit of full scientific transparency, proof exploration, exact Python verification coding, Lean 4 formalization, and manuscript drafting were predominantly AI-assisted using Google Antigravity under the author's direction. The human author directed problem selection, model minimalism and canonical-anchor fidelity, soundness constraints, line-by-line auditing of `RefreshCoT/Statement.lean` against the canonical anchors (`arXiv:2402.09268v1`, `arXiv:2412.02975v1`, `arXiv:2612.12433v1`), prior-art attribution, and explicit preservation of Lean-vs-prose and open-problem boundaries. All mathematical claims are independently machine-checked by the Lean 4.36.0 kernel against pinned Mathlib4 `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) without `sorry`, custom axioms, or compiler-override hooks.

---

## License & Contact

Released under the [MIT License](LICENSE).

Open to research collaboration, specification reviews, and formal-verification inquiries: kpclee22@gmail.com | ORCID: https://orcid.org/0009-0003-8085-8815
