# Human Specification Review Guide (`REVIEW_GUIDE.md`)

This guide maps every mathematical definition, parameter, side condition, and headline theorem
of the accompanying manuscript (`paper/Main.tex`; the frozen archival Zenodo `v1.0.0` PDF
`paper/Main.pdf` is preserved unchanged without rebuilding) — declaring **source-based provenance**
combining adaptations/reproofs of prior work (`A2`/`A3`, motivated by `A1`) with original theorems:

> - **A1 (background):** Clayton Sanford, Daniel Hsu, and Matus Telgarsky, *Transformers, parallel computation, and logarithmic depth*, ICML 2024 Spotlight ([`arXiv:2402.09268v1`](https://arxiv.org/abs/2402.09268), Theorem 4.2, Definition 5.5, Corollary 5.6, and Section 5.4 open question on comparative powers of multi-layer chain-of-thought models; no full finite-precision resolution of Section 5.4 is claimed).
> - **A2 (adapts):** Lijie Chen, Binghui Peng, and Hongxun Wu, *Theoretical limitations of multi-layer Transformer*, Dec 2024 ([`arXiv:2412.02975v1`](https://arxiv.org/abs/2412.02975), Theorem 1.1, Corollary 1.4, Definition 2.1, Lemma 3.1, Theorem 4.1, and Lemmas 4.3–4.12; recovered at `C = 0` and adapted in `MainTheorem1Spec` cl. 1–2 & 4).
> - **A3 (adapts):** Qizhuo Xie, Fang Niu, Jiaxuan He, Hui Qiu, Qi Zheng, Xiangyu Wu, Bin Chong, and Tieke He, *Expressivity Gains and Frozen-KV Bottlenecks in Looped Transformers*, Dec 2026 ([`arXiv:2612.12433v1`](https://arxiv.org/abs/2612.12433), Definitions 1–3, Lemma 1, Theorems 4–6, and Corollaries 2–4; frozen lower bounds, `(f+1)2^r - 1`, `DISJ_m`, and width-9 `PC` reproved/adapted in `MainTheorem1Spec` cl. 3 & 6, `MainTheorem2Spec` cl. 4, `MainTheorem3Spec` cl. 1 & 3, and `MainTheorem4Spec` cl. 1).

one-to-one onto the **single proof-free Lean 4.36.0 `module` specification file**
[`RefreshCoT/Statement.lean`](RefreshCoT/Statement.lean) (`923` lines, `52,773` bytes, `sha256: 6ec528211a0281ad...`, `6` explicit `public import Mathlib.*` lines on lines `3–8`, `0` local imports, `0` user theorems/proofs).

A human referee does **not** need to read the `9,195` lines of downstream proofs across the other 10 modules to trust logical validity: once the definitions and `: Prop` statements in `RefreshCoT/Statement.lean` are accepted as faithful to the Refresh-CoT framework and anchors A1/A2/A3, the Lean 4.36.0 kernel, `scripts/check_axioms.lean`, `scripts/specification_checks.lean`, and sequential `lake env leanchecker -v` replay establish every theorem from the standard axioms `{propext, Classical.choice, Quot.sound}` alone.

---

## 1. Quick-Reference Audit Commands

```bash
# 1. Fetch prebuilt Mathlib4 v4.36.0 cache (no Mathlib source compilation)
lake exe cache get

# 2. Build all 11 acyclic Lean 4.36 module-header declaration modules + thin root barrel
lake build

# 3. Fail-closed Tier 0 (Statement .olean isolation), Tier 1a/1b (92 computable defs:
#    32 real/Finset/spec defs + 60 choice-free discrete defs), Tier 2 (74 principal
#    theorems across 10 proof modules), Tier 3 (12-file source guard)
lake env lean scripts/check_axioms.lean

# 4. Machine-checked specification sanity & edge-case checks
lake env lean scripts/specification_checks.lean

# 5. Independent sequential kernel replay (all 11 declaration modules; thin barrel excluded)
for mod in Statement ScheduleCalculus PointerClosure ParetoFrontier FoolingVerify \
           IndistDecompCore FrozenPCBound HybARReductions CausalCoTBound \
           ExplicitConstructions Master; do
  lake env leanchecker -v "RefreshCoT.$mod"
done

# 6. Pure-stdlib exact Python verification suite (max_abs_error = 0)
PYTHONDONTWRITEBYTECODE=1 pytest verify/test_verify.py -v
```

---

## 2. Compact Notation Table (Aligned with `paper/Main.tex`)

| Symbol | Lean Identifier (`RefreshCoT/Statement.lean`) | Meaning & Domain |
| :--- | :--- | :--- |
| $`\sigma \in \{R, F\}^{r+f}`$ | `StepKind`, `Schedule`, `refreshCount`, `frozenCount`, `frontLoaded`, `backLoaded` (`L46–L57`) | Refresh (`R`) vs. frozen-KV query (`F`) attention schedule with $`r`$ refreshes and $`f`$ frozen steps |
| $`K_{\mathrm{cap}}(\sigma),\; K_{\mathrm{CoT}}(L, C)`$ | `scheduleHorizon`, `frozenContribution`, `K_cap`, `inversionDeficit`, `K_CoT` (`L65–L77`) | Schedule hop capacity $`(2^r - 1) + \sum_{\sigma_t = F} 2^{r_{<t}}`$, inversion deficit, and Per-Layer CoT capacity $`(C+1)(2^L - 1)`$ |
| $`\mathrm{PC}_{k,m}`$ | `LayeredPC`, `LayeredPC.hop`, `LayeredPC.answer`, `PCVertex`, `PCEdgeId` (`L82–L93`) | Un-gated $`k`$-layer pointer chasing on $`[m]`$ (`A3 §2.3`) |
| `KVAlgorithm`, `PerLayerCoTAlgorithm` | `KVAlgorithm`, `KVAlgorithm.SolvesPC`, `PerLayerCoTAlgorithm`, `.SolvesPC` (`L96–L198`) | Arbitrary-head content-addressed Known-Vertex Pointer-Closure models over schedule $`\sigma`$ vs. $`L`$-layer $`C`$-CoT |
| $`\mathrm{Obj}_\lambda(r; k),\; r_{\min}(k, L_{\max})`$ | `ceilHalf`, `paretoObj`, `paretoDelta`, `IsParetoMin`, `slaCap`, `r_min` (`L203–L208`) | Discrete-convex compute–latency Pareto objective $`\lambda r + \lfloor k / 2^r \rfloor`$ and minimum-refresh latency-SLA law |
| $`\mathrm{DISJ}_m,\; \mathrm{GateVerify}_m`$ | `Bits`, `disjTask`, `gateVerifyTask`, `CommTree`, `SparseBridgeProto` (`L213–L295`) | Set disjointness, $`m`$-gate `NAND` transcript verification, two-party protocol tree, and $`c`$-bridge hybrid protocol |
| $`T\text{-}\mathsf{FuncComp}`$ | `FuncCompInst`, `funcCompDom`, `mixedRadixIdx`, `evalLayer`, `answer` (`L301–L325`) | Query-gated $`T`$-layer function composition (`A2 Def. 2.1`) |
| $`\mathrm{HybAR}(\sigma, B)`$ | `HybARProtocol`, `hybarM`, `hybarNs`, `frozenEx`, `frozenEm`, `frozenM` (`L328–L369`) | Hybrid autoregressive communication protocol and exact power-of-2 towers (doubly-exp $`r \ge 1`$ vs. single-exp $`r = 0`$) |
| `DecoderCoT`, `CausalHybrid`, `BidirFLT` | `FinPrecCausalDecoderCoT`, `FinPrecCausalHybrid`, `FinPrecBidirectionalFLT` (`L390–L513`) | Finite-precision tiled-softmax causal decoder with $`C`$ CoT tokens (full prompt-$`w`$ KV history), causal hybrid, and $`r=0`$ `FLT` |
| $`M_{A \sqcup B}`$, width-9/11, `decoderCoTExec` | `TiledSummary`, `IntTiledSummary`, `pcWidth9QueryOut`, `gvScore`, `causalFLTOut`, `decoderCoTExec` (`L518–L766`) | Exact real/integer tiled-softmax partition summaries and explicit zero-`encode` parametric constructions |

---

## 3. Three-Column Boundary Sheet (Anchors A1/A2/A3 & Manuscript ↔ Lean 4 ↔ Exact Side Conditions)

| Mathematical Concept / Anchor Ref | Lean Identifier (`Module:Line`) | Exact Inequality / Side Condition / Boundary |
| :--- | :--- | :--- |
| **Main Thm 1(a)** (Zero-loss reductions to `HybAR`; *adapts `A2 Lem. 3.1`*; `C ≥ 1` CoT + prompt-`w` KV history original) | `MainTheorem1Spec` clauses 1–3 (`Statement.lean:772–783`; `HybARReductions.lean:106,146,632,1341`) | $`\forall L \ge 1, C, B`$: `FinPrecCausalDecoderCoT(L, C, B)` (including prompt-$`w`$ decode KV history `Fin (c + 1) → Emb`) simulates identically in `HybAR(R^{L-1} F^{CL+1}, B)`; `FinPrecCausalHybrid(σ, B)` → `HybAR(σ, B)` *(block `i` reads `j > i` only, so `f = 0` recovers causal block refresh only)*; `FinPrecBidirectionalFLT(f, B)` → `HybAR(F^f, B)` |
| **Main Thm 1(b)** (Full $`T \ge 1, B \ge 1`$ finite-precision ID lower bound + separate exact-real `decoderCoTExec` upper bound; *recovers `A2 Thm. 1.1/4.1` at `C = 0`*; multi-layer pairing original; no common fixed-precision resolution of `A1 §5.4` claimed) | `MainTheorem1Spec` clauses 4–5 (`Statement.lean:784–800`; `CausalCoTBound.lean:31,1664,1818,1840`; `Master.lean:57`) | $`\forall T, B \ge 1, \lvert\sigma\rvert \le T`$: every finite-precision `HybAR(σ, B)` fails on `T-FuncComp` over `hybarM T B`, `hybarNs T B`; for $`L_1, L_2, B \ge 1`$ with $`(C_1+1)L_1 < (C_2+1)L_2`$, every finite-precision `DecoderCoT(L_1, C_1, B)` fails while the separate **exact-real (`ℝ`)** `causal = true` `decoderCoTExec L_2 C_2` (decode-pass budget `C_2`) achieves error $`\le 1/4`$ and active-pass vocab flag `true` |
| **Main Thm 1(c)** (Single-exponential $`r = 0`$ Frozen ID on un-gated `PC` without external NW93 axioms; *independently reproves/adapts `A3 Thm. 4, Cor. 2`*; Conv B→A & explicit single-exp bound original) | `MainTheorem1Spec` clause 6 (`Statement.lean:801–809`; `FrozenPCBound.lean:66,451,748,902,919`) | $`\forall f, B \ge 1`$: `frozenEm f B` $`\le 16(f^2 + f \max(1, \lceil\log_2 B\rceil))`$; every finite-precision `HybAR(F^f, B)` fails on equal-domain un-gated `PC_{f, 2^{frozenEm}}` (Conv A) and `PC_{f+1, 2^{frozenEm}}` (Conv B, $`u_0`$ at query). *(Lower bound only; `f+1`-step `pcWidth9QueryOut` in Thm 4 is exact-real, so no fixed-precision hierarchy `FLT_p(f) ⊊ FLT_p(f+1)` is proved)* |
| **Main Thm 2(a)** (Interleaved schedule hop-capacity calculus; *cl. 4 recovers `A3 Cor. 4` `(f+1)2^r - 1` & `A1 Thm. 4.2` `2^r - 1` formula*; cl. 1–3, 5 original) | `MainTheorem2Spec` clauses 1–5 (`Statement.lean:813–827`; `ScheduleCalculus.lean:243,270,330,442,462,579`) | $`\forall \sigma`$: `scheduleHorizon σ = K_cap σ`, `FR → RF` swap gain $`+2^{r_{<t}}`$, `K_cap(R^r F^f) = K_cap σ + inversionDeficit σ`, strict sandwich $`f + 2^r - 1 \le K_{\mathrm{cap}}(\sigma) \le (f+1)2^r - 1`$ (unique extrema when $`r, f \ge 1`$) |
| **Main Thm 2(b)** (Known-Vertex Pointer-Closure `IFF` & exact **hop-capacity** Top-Layer Loop vs. Per-Layer CoT dominance; *original*) | `MainTheorem2Spec` clauses 6–10 (`Statement.lean:828–837`; `PointerClosure.lean:410,704,711`; `ScheduleCalculus.lean:508,519,550`) | $`\forall k \ge 1, m \ge 2`$ (arbitrary `State : Type`): `KVAlgorithm` solves `PC_{k,m}` $`\iff k \le K_{\mathrm{cap}}(\sigma)`$; `PerLayerCoTAlgorithm` ($`L \ge 1`$) solves `PC_{k,m}` $`\iff k \le K_{\mathrm{CoT}}(L, C)`$; tie at $`C = 0`$; $`\forall L \ge 2, C \ge 1`$, `K_cap(R^{L-1} F^{CL+1}) = K_CoT(L, C) + C((L-2)2^{L-1}+1) > K_CoT(L, C)`, slope ratio $`> L/2`$ *(identical FLOPs and `L×` lower KV-cache memory are an informal analytical comparison under explicit uniform per-step/per-layer cost assumptions, not formalized in Lean)* |
| **Main Thm 2(c)** (Discrete-convex Pareto frontier & latency-SLA minimum refresh law; *original*) | `MainTheorem2Spec` clauses 11–15 (`Statement.lean:838–850`; `ParetoFrontier.lean:41,53,97,111,220,263`) | $`\forall \lambda > 0, k \ge 1`$: `paretoDelta` is monotone, $`r^* = 0 \iff \lambda \ge \lceil k/2 \rceil`$, interior $`r^* \ge 1 \iff \lceil\lfloor k/2^{r^*}\rfloor/2\rceil \le \lambda \le \lceil\lfloor k/2^{r^*-1}\rfloor/2\rceil`$; for $`k+1 \le 2^{L_{\max}}`$, `r_min k L_max` is minimum refresh count, $`r_{\min}=0 \iff k \le L_{\max}`$, and `frontLoaded` uniquely maximizes capacity |
| **Main Thm 3(a)–(b)** (Constant-1 fooling set, $`c`$-bridge deterministic lower bounds & separate exact-real `R^1 F^1` `gvScore`; *cl. 1 & 3 reprove `A3 Thm. 6`*; cl. 2, 4, 5 original) | `MainTheorem3Spec` (`Statement.lean:855–871`; `FoolingVerify.lean:177,485,507,595`; `ExplicitConstructions.lean:439`) | $`\forall m \ge 1`$: deterministic `CommTree` on `DISJ_m` needs $`d \ge m`$; deterministic `SparseBridgeProto(c, B_msg, σ)` on `DISJ_m` and `GateVerify_m` needs $`((2c+1)r + f) B_{\mathrm{msg}} \ge m`$ ($`r=0 \implies f B_{\mathrm{msg}} \ge m`$); separately, **exact-real (`ℝ`)** width-11 2-step (`R^1 F^1`) `gvScore` solves `GateVerify_m` for BOTH `causal = true` and `causal = false` with uniform margin $`\lvert 1/2 - \mathrm{gvScore}\rvert \ge 1/4`$ *(no matching frozen upper bound and no 2-step `SparseBridgeProto` simulation of `gvScore` are proved; any 2-step sparse-bridge simulation must satisfy `2(c+1)B_msg ≥ m`)* |
| **Main Thm 4(a)–(c)** (Explicit **exact-real** zero-`encode` tiled-softmax constructions & additive merge $`M_{A \sqcup B} = M_A + M_B`$; *cl. 1 adapts `A3 Thm. 5` to arbitrary `σ`*; cl. 2–4 original) | `MainTheorem4Spec` (`Statement.lean:875–891`; `ExplicitConstructions.lean:33,43,996,1564,1710,1777`) | Exact-real width-9 `pcWidth9QueryOut` ($`k, m \ge 1, k \le K_{\mathrm{cap}}(\sigma)`$, both `causal = true/false`, err $`\le 1/4`$, no intermediate fixed-point rounding analysis); exact-real `causal = true` `causalFLTOut` and `decoderCoTExec L C` ($`T, m \ge 1, \forall j, ns_j \ge 1, L \ge 1, T+1 \le (C+1)L`$, decode-pass budget `C`, active-pass vocab flag `true`, err $`\le 1/4`$); exact disjoint-union additivity for both `intTiledSummary` and `tiledSummary` |
| **Non-Vacuity (`NV1`–`NV5`)** | `NonVacuitySpec` (`Statement.lean:894–919`; `ExplicitConstructions.lean:554,1061,1802`; `ParetoFrontier.lean:291,299`) | `NV1` (`RRF=7 > RFR=5 > FRR=4` + `nv1FlipInst` `answer = 1 ≠ 0`, readout `15`); `NV2` (`7 > 6`); `NV3` (`r*=2, Obj=6 < 7, r_min(15,6)=2`); `NV4` (`m=4` `causal=true` `< 1/4` & `> 3/4` + $`2^4 = 16`$ fooling set); `NV5` (`funcCompShiftInst` $`T=1,2,3`$ `answer = 1, 2, 7 ≠ 0`, `fcEncodeW = 2 ≠ 0`, `decoderCoTExec 2 1` vocab `true`) |

---

## 4. Specification Sanity Checks (`SpecSanity`) & Implicit Conventions

Every check below is machine-checked in `RefreshCoT/Master.lean` (`nonVacuitySpec`) or in [`scripts/specification_checks.lean`](scripts/specification_checks.lean) (executed in CI).

### 4.1 Positive Examples & Negative Trap Counterexamples
- **Negative traps formally refuted (`scripts/specification_checks.lean` §1):** Non-extremal schedule `[R, F, R]` fails `PC_{6,2}` (`invalid_nonextremal_schedule_fails_pc6`); Per-Layer CoT `(L=2, C=1)` fails `PC_{7,2}` (`invalid_perLayerCoT_2_1_fails_pc7`); suboptimal refresh `r = 1` is not Pareto-minimal at `k = 10, λ = 2` (`invalid_pareto_suboptimal_r1`); `r = 0` 3-step `FLT` with `B_msg = 1` fails `DISJ_4` and `GateVerify_4` (`invalid_flt_3_steps_fails_disj4`, `invalid_flt_3_steps_fails_gateVerify4`); and flipping a single claimed gate output makes `gateVerifyTask = false` (`invalid_gateVerify4_corrupted_bit`).
- **Positive & worked-example checks (`scripts/specification_checks.lean` §2):** Top-Layer Frozen Loop `R^1 F^3` solves `PC_{7,2}` (`positive_topLayerLoop_solves_pc7`); CoT dominance exact pairs `(7 vs 6)`, `(31 vs 21)`, `(47 vs 30)` (`positive_cot_dominance_examples`); exact inversion deficits `2` and `3` (`positive_inversion_deficits`); single-exponential sample `frozenEm 4 16 = 168 ≤ 512` (`positive_frozenEm_single_exp_sample`); mixed-radix `fcEncodeW`/`fcDecodeW` round-trip (`positive_fcEncodeW_decode_roundtrip`); and concrete `N = 4` disjoint integer partition merge (`positive_intTiledSummary_merge`).

### 4.2 Dual-Definition & Derived Equivalences
- Exact dynamical vs. closed-form schedule horizon: `scheduleHorizon σ = K_cap σ` and `(scheduleRunState σ).1 = 2 ^ refreshCount σ` (`ScheduleCalculus.lean:239,243`).
- Exact inversion identity: `K_cap (frontLoaded r f) = K_cap σ + inversionDeficit σ` (`ScheduleCalculus.lean:330`).
- Exact `IFF` characterizations: `KVAlgorithm.SolvesPC ↔ k ≤ K_cap σ` and `PerLayerCoTAlgorithm.SolvesPC ↔ k ≤ K_CoT L C` (`PointerClosure.lean:410,704`).
- Exact `Conv B → Conv A` 1:1 reduction at $`r = 0`$ (`FrozenPCBound.lean:879,902`) and exact `DISJ_m → GateVerify_m` embedding (`FoolingVerify.lean:589`).

### 4.3 Prior-Work Clause Recovery & Original-Contribution Provenance Map
- **`A1` (`arXiv:2402.09268v1`, `background`):** Setting `f = 0` yields the shared hop-capacity formula `K_cap(R^r) = 2^r - 1` (`ScheduleCalculus.lean:277`); `MainTheorem1Spec` cl. 5 pairs a finite-precision lower bound with a separate exact-real upper bound for `(C_1+1)L_1 < (C_2+1)L_2` without claiming a common fixed-precision resolution of §5.4.
- **`A2` (`arXiv:2412.02975v1`, `adapts`):** Setting `C = 0` in `MainTheorem1Spec` cl. 1–2 & 4 recovers Chen–Peng–Wu's `L`-layer causal decoder lower bound on `L-FuncComp` (`HybARReductions.lean:632`, `CausalCoTBound.lean:1840`); `f = 0` in `FinPrecCausalHybrid` recovers **causal block refresh** (`i < j`) only. Original extensions: `C ≥ 1` causal CoT with full prompt-`w` KV history, arbitrary causal hybrid schedules, and exact-real `decoderCoTExec`.
- **`A3` (`arXiv:2612.12433v1`, `adapts`):** `MainTheorem1Spec` cl. 3 & 6 independently reprove/adapt the `r = 0` frozen-KV lower bound on `PC_{f,m}`/`PC_{f+1,m}` without external NW93 axioms (finite-precision lower bound only, no fixed-precision hierarchy claimed); `MainTheorem2Spec` cl. 4 recovers the front-loaded capacity formula `(f+1)2^r - 1` (`ScheduleCalculus.lean:295`); `MainTheorem3Spec` cl. 1 & 3 reprove `f · B_msg ≥ m` on `DISJ_m` via a constant-1 fooling set (`FoolingVerify.lean:507`); `MainTheorem4Spec` cl. 1 adapts the exact-real width-9 `PC_{k,m}` construction to arbitrary schedules (`ExplicitConstructions.lean:996`). Original contributions: arbitrary interleaved schedule calculus, Known-Vertex Pointer-Closure `IFF`, hop-capacity CoT dominance, Pareto/SLA laws, `c`-bridge & `GateVerify_m` extensions, exact-real `R^1 F^1` `gvScore`, exact-real `T-FuncComp` constructions, and additive partition merge.

### 4.4 Condition Mutation Audit Table

| Dropped / Weakened Hypothesis | What Breaks (Concrete Counterexample / Failure) |
| :--- | :--- |
| Drop `1 ≤ r` or `1 ≤ f` in strict extremal sandwich (`MainTheorem2Spec` cl. 5) | When `r = 0` or `f = 0`, `frontLoaded r f = backLoaded r f` so only a single schedule exists |
| Drop `2 ≤ m` in Known-Vertex Pointer-Closure `IFF` (`MainTheorem2Spec` cl. 6–7) | At `m = 1`, `Fin 1` is a singleton, so the trivial constant-`0` readout solves `PC_{k,1}` even for `k > K_cap σ` |
| Drop `2 ≤ L` or `1 ≤ C` in CoT strict dominance (`MainTheorem2Spec` cl. 9) | At `C = 0`, `K_cap(R^{L-1} F^1) = 2^L - 1 = K_CoT(L, 0)` (exact tie); at `L = 1`, `K_cap(F^{C+1}) = C + 1 = K_CoT(1, C)` |
| Drop `k + 1 ≤ 2 ^ L_max` in SLA minimum-refresh law (`MainTheorem2Spec` cl. 15) | Even `R^{L_max}` only reaches `2^{L_max} - 1 < k`, so no length-`≤ L_max` schedule is feasible |
| Drop `1 ≤ B` in `MainTheorem1Spec` cl. 4–6 | At `B = 0`, `ceilLog2 0 = 0` degenerates bit-bandwidth formulas (`2 * B = 0` bits) |
| Drop `Disjoint A B` in additive tiled-softmax merge (`MainTheorem4Spec` cl. 3–4) | Overlapping indices are double-counted in `(summary A).add (summary B)` vs. `summary (A ∪ B)` |

### 4.5 Implicit Conventions & Edge-Case Notes
1. **Zero-based indexing & prompt order:** All coordinates, layers, and token indices are `0`-indexed via `Fin`. Reverse-causal prompt layouts place downstream layers earlier: `[f_{k-1} | ... | f_0 | u_0]` for `pcWidth9QueryOut`, `[z_{T-1} | ... | z_1 | z_0 | w]` for `fcPromptToks` (storing `(-1, fcEncodeW inst)` at `wPos`), and `[Bob (0..m-1) | Alice (m..2m-1) | Query (2m)]` for `gvScore`.
2. **Causal decode KV history:** `FinPrecCausalDecoderCoT.decodeStep` (`Statement.lean:433`) passes the full prefix history `Fin (c.val + 1) → Emb` covering the prompt-`w` pass (`k = 0`) and all `c` prior CoT decode passes (`k = 1..c`), ensuring zero hidden restriction on causal CoT self-attention.
3. **Zero unconstrained `encode` & decode-pass budget `C`:** Every explicit construction (`pcWidth9QueryOut`, `gvScore`, `causalFLTOut`, `decoderCoTExec`) uses explicit parametric integer/real scales (`pcGamma`, `gvGamma`, `gvBeta`, `fcGamma`) and canonical mixed-radix key addressing with zero unconstrained input-encoding fields. In `decoderCoTExec L C` (`Statement.lean:726–766`), `C` is a **decode-pass budget**: passes while `hop < T` emit a discrete token `yTok`, record `yTok < N_{T-1}` in the Boolean flag `.2`, and execute Head 1 table lookup plus Head 2 `w`-recovery from `(-1, fcEncodeW inst)`; once `hop ≥ T` (for example `T = 1, L = 2, C = 1, m = 2`, where prefill already completes the task), remaining passes carry `(cur, ok)` forward without emitting a token, checking vocabulary membership, or executing attention lookups.
4. **Computable vs. noncomputable split:** Real transcendental definitions (`tiledSummary`, `pcGamma`, `pcWidth9Step`, `pcWidth9QueryOut`, `gvGamma`, `gvBeta`, `gvScore`, `fcGamma`, `fcCausalLookupOn`, `roundNat`, `fcHopLookupWithW`, `fcRunSeqHopsWithW`, `causalFLTOut`, `decoderCoTPasses`, `decoderCoTExec`) are `noncomputable def`, whereas `92` discrete/model/specification definitions (`32` Tier 1a using standard 3 axioms, `60` Tier 1b strictly free of `Classical.choice` inside `[propext, Quot.sound]`) are computable and audited in `scripts/check_axioms.lean`.
5. **Lean 4.36 `module` headers:** Every `.lean` file in the repository (all 11 library modules, `RefreshCoT.lean`, `scripts/check_axioms.lean`, and `scripts/specification_checks.lean`) carries a Lean 4.36 `module` header with `@[expose] public section` on exported definitions; `RefreshCoT/Statement.lean` is `923` lines / `52,773` bytes (`≤ 1,000` lines / `100 KiB`).

---

## 5. Lean-vs-Prose & Transparency Boundaries

1. **Strongest-attack scope (`r ≥ 1` vs. `r = 0`, Pointer-Closure vs. `TC^0`, & causal-only `f = 0`):** For `r ≥ 1` causal models, Main Theorem 1(b)'s unconditional bandwidth threshold remains doubly-exponential ($`n^{2^{-O(T)}}`$) on query-gated `T-FuncComp` (adapting `A2 Thm. 1.1`), whereas for `r = 0` Main Theorem 1(c) eliminates the doubly-exponential tower via a single-exponential (`E_m ≤ 16(f^2 + f max(1, ⌈log_2 B⌉))`) un-gated `PC_{f,m}` proof without external NW93 axioms (yielding `B = Ω(m^{Ω(1/f)} / 2^f)` rather than NW93's linear `Ω(m / f^2)`). For arbitrary interleaved schedules with `r ≥ 2`, Main Theorem 2(b)'s exact `IFF` holds under content-addressed Known-Vertex Pointer-Closure (arbitrary `State : Type`, avoiding the `TC^0` barrier for unrestricted bidirectional encoders, `A2 App. B`); FLOP and `L×` KV-cache figures are strictly an informal analytical comparison under explicit uniform per-step/per-layer cost assumptions, not formalized in Lean. In `FinPrecCausalHybrid`, block `i` reads only strictly higher-indexed blocks `j > i`, so setting `f = 0` recovers **causal block refresh** only, not bidirectional full refresh.
2. **Finite-precision lower bounds vs. exact-real (`ℝ`) tiled-softmax upper bounds:** Main Theorems 1 and 3 prove lower bounds for finite-precision bit-budget communication models (`FinPrecCausalDecoderCoT`, `FinPrecCausalHybrid`, `FinPrecBidirectionalFLT`, `SparseBridgeProto`), while Main Theorems 1(b) (right-hand side), 3(b), and 4 prove separate **exact-real (`ℝ`)** `tiledSummary` guarantees (`pcWidth9QueryOut`, `gvScore`, `causalFLTOut`, `decoderCoTExec`) with uniform `1/4` margin (`|out - truth| ≤ 1/4`). Exact additive merge `M_{A ⊔ B} = M_A + M_B` (`intTiledSummary`/`tiledSummary`) and the final `1/4` margin do **not** prove an end-to-end fixed-precision realization, intermediate-state rounding stability across steps in `pcWidth9QueryOut`, a common-model resolution of `A1 §5.4`, a fixed-precision frozen-loop hierarchy `FLT_p(f) ⊊ FLT_p(f+1)`, or a 2-step `SparseBridgeProto` simulation of `gvScore` (which would require `2(c+1)B_msg ≥ m`).
3. **Archival `v1.0.0` PDF preservation & compiler linter hints:** On the `palomar` branch, prose/metadata/docstrings in `formalization.yaml`, `README.md`, `REVIEW_GUIDE.md`, `Challenge.lean`, and `paper/Main.tex` were aligned to the exact Lean guarantees while keeping `RefreshCoT/Statement.lean`, all Lean proof modules, `main`/`v1.0.0`, and the archival Zenodo `v1.0.0` `paper/Main.pdf` unchanged. Building `RefreshCoT` emits 4 harmless Lean 4.36 deprecation hints (`if_pos`/`if_neg` on `RefreshCoT/HybARReductions.lean:538,541`) and 1 harmless unused-variable linter hint (`hi1` on `RefreshCoT/CausalCoTBound.lean:936`), with `0` errors, `0` `sorry`, and `0` custom axioms.

---

## 6. Module Manifest & SHA-256 Checksums (Lean 4.36.0 + Mathlib4 `v4.36.0`)

| # | File | Lines | Bytes | Source Thms | `sha256` (first 16 hex) | Role |
| :-: | :--- | ---: | ---: | ---: | :--- | :--- |
| 0 | `RefreshCoT/Statement.lean` | 923 | 52,773 | 0 | `6ec528211a0281ad` | Proof-free Mathlib-only specification (`6` public imports) |
| 1 | `RefreshCoT/ScheduleCalculus.lean` | 606 | 25,230 | 63 | `23f04c78bb25314c` | Main Thm 2(a): `K_cap`, swaps, deficit, sandwich, CoT algebra |
| 2 | `RefreshCoT/PointerClosure.lean` | 731 | 37,156 | 29 | `f9909cae2a8a682f` | Main Thm 2(b): `KVAlgorithm` & `PerLayerCoTAlgorithm` `IFF` |
| 3 | `RefreshCoT/ParetoFrontier.lean` | 314 | 13,695 | 20 | `f531f56932ab52de` | Main Thm 2(c): discrete-convex Pareto `r*`, SLA `r_min`, `NV2–3` |
| 4 | `RefreshCoT/FoolingVerify.lean` | 620 | 32,672 | 32 | `e237817c1ed9f106` | Main Thm 3(a)–(b): constant-1 fooling set & `c`-bridge bounds |
| 5 | `RefreshCoT/IndistDecompCore.lean` | 839 | 43,139 | 20 | `ef25244197df182b` | Pure-`ℕ` combinatorial rectangle-extraction engine |
| 6 | `RefreshCoT/FrozenPCBound.lean` | 936 | 45,767 | 30 | `54facf83c94a10d0` | Main Thm 1(c): single-exp `r=0` Frozen ID & `Conv B → Conv A` |
| 7 | `RefreshCoT/HybARReductions.lean` | 1,357 | 69,846 | 45 | `c4dd6559b2178a3c` | Main Thm 1(a) & exact power-of-2 `HybAR` parameter tower |
| 8 | `RefreshCoT/CausalCoTBound.lean` | 1,860 | 104,490 | 29 | `be5453af4f654623` | Main Thm 1(b): full `T ≥ 1, B ≥ 1` ID & `(C+1)L` separation |
| 9 | `RefreshCoT/ExplicitConstructions.lean` | 1,826 | 100,697 | 77 | `760bb8479696215b` | Main Thm 4, causal/bidir `gvScore`, additive merge & `NV1,4,5` |
| 10 | `RefreshCoT/Master.lean` | 106 | 6,323 | 6 | `1963c1a11f7ac2c1` | Thin master assembly discharging all 5 specs & `refreshCoTMaster` |
| — | `RefreshCoT.lean` | 24 | 916 | 0 | `334480eb28a12b43` | Thin 0-declaration root barrel |
| **Total** | **11 modules + barrel** | **10,142** | **532,704** | **351** | — | **`0` `sorry` / `axiom` / `native_decide` / `maxHeartbeats`** |
