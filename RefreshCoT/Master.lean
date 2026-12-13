module

public import RefreshCoT.Statement
public import RefreshCoT.ScheduleCalculus
public import RefreshCoT.PointerClosure
public import RefreshCoT.ParetoFrontier
public import RefreshCoT.FoolingVerify
public import RefreshCoT.IndistDecompCore
public import RefreshCoT.FrozenPCBound
public import RefreshCoT.HybARReductions
public import RefreshCoT.CausalCoTBound
public import RefreshCoT.ExplicitConstructions

/-!
# Refresh-Scheduled and Chain-of-Thought Transformers:
# Unconditional Multi-Layer CoT Lower Bounds, Exact Schedule Optimality,
# and Verification–Generation Phase Transitions
## Module 10: Thin Master Assembly (`RefreshCoT/Master.lean`)

Thin master assembly discharging all five top-level `: Prop` specifications exported by
`RefreshCoT/Statement.lean` (Module 0, Mathlib-only, proof-free) verbatim from Modules 1–9
with zero `sorry`, zero custom `axiom`, zero `native_decide`, and zero `maxHeartbeats` overrides:

1. `mainTheorem1Spec : MainTheorem1Spec` — Zero-loss reductions from `FinPrecCausalDecoderCoT(L, C, B)`,
   `FinPrecCausalHybrid(σ, B)`, and `FinPrecBidirectionalFLT(f, B)` into `HybAR(σ, B)`; full unconditional
   `HybAR` Indistinguishable Decomposition lower bound on `T-FuncComp` for all `T ≥ 1, B ≥ 1` and all
   schedules `σ` with `|σ| ≤ T`; tight `(C₁ + 1) * L₁ < (C₂ + 1) * L₂` Depth × CoT separation
   (matching lower bound vs explicit `causal = true` `DecoderCoT(L₂, C₂)` upper bound); and
   single-exponential (`E_m ≤ 16(f² + f log₂ B)`) `r = 0` frozen ID lower bounds on equal-domain
   un-gated `PC_{f,m}` (Conv A) and `PC_{f+1,m}` (Conv B).
2. `mainTheorem2Spec : MainTheorem2Spec` — Exact interleaved schedule capacity calculus
   (`scheduleHorizon = K_cap`, `FR → RF` swap gain `+2^{r_{<t}}`, exact inversion deficit, strict
   extremal sandwich `F^f R^r ≤ σ ≤ R^r F^f`), exact Known-Vertex Pointer-Closure `IFF` for both
   `KVAlgorithm` (`k ≤ K_cap σ`) and `PerLayerCoTAlgorithm` (`k ≤ K_CoT L C`), exact apples-to-apples
   Top-Layer Frozen Looping dominance over Per-Layer CoT, and discrete-convex Pareto & SLA minimum-refresh laws.
3. `mainTheorem3Spec : MainTheorem3Spec` — Exact constant-`1` fooling-set lower bounds for
   deterministic `CommTree` (`d ≥ m`), sparse-bridge hybrid protocols (`((2c+1)r + f) B_msg ≥ m`) on
   `DISJ_m` and `GateVerify_m` (including `r = 0` `f B_msg ≥ m`), and matching explicit width-11
   `R^1 F^1` `gvScore` verification collapse in BOTH `causal = true` and `causal = false` modes with
   uniform margin `≥ 1/4`.
4. `mainTheorem4Spec : MainTheorem4Spec` — Explicit zero-`encode` width-9 single-head tiled-softmax
   construction on `PC_{k,m}` for arbitrary schedules `σ` (`k ≤ K_cap σ`, both `causal = true/false`),
   explicit `causal = true` `CausalFLT(T + 1)` and `DecoderCoT(L, C)` (`T + 1 ≤ (C + 1) L`) on
   `T-FuncComp` with vocabulary `Fin (N_{T-1})`, and exact order-independent additive merge
   `M_{A ⊔ B} = M_A + M_B` for both integer and real tiled-softmax summaries.
5. `nonVacuitySpec : NonVacuitySpec` — Concrete kernel-verified witnesses `NV1`–`NV5`.
6. `refreshCoTMaster` — Conjunction of all five specifications.
-/

namespace RefreshCoT

@[expose] public section

/-- **Main Theorem 1**: Multi-layer CoT & Hybrid causal lower bounds (`HybAR` reductions,
full `T ≥ 1, B ≥ 1` `T-FuncComp` ID lower bound, tight Depth × CoT separation) and
single-exponential `r = 0` frozen ID lower bounds on equal-domain un-gated `PC_{f,m}`/`PC_{f+1,m}`. -/
theorem mainTheorem1Spec : MainTheorem1Spec := by
  have hsep : ∀ (L₁ L₂ C₁ C₂ B : ℕ), 1 ≤ L₁ → 1 ≤ L₂ → 1 ≤ B → (C₁ + 1) * L₁ < (C₂ + 1) * L₂ →
      let T := (C₁ + 1) * L₁
      ∀ hT : 1 ≤ T,
        (∀ (M : FinPrecCausalDecoderCoT (T + 1) (FuncCompCtxIn T (hybarM T B) (hybarNs T B))
            (FuncCompQIn T (hybarNs T B)) (Fin (funcCompDom (hybarM T B) (hybarNs T B) (T - 1)))
            (funcCompTokCount T (hybarM T B) (hybarNs T B)) L₁ C₁ B),
          ∃ inst : FuncCompInst T (hybarM T B) (hybarNs T B),
            M.eval inst.toCtx inst.w ≠ inst.answer hT) ∧
        (∀ inst : FuncCompInst T (hybarM T B) (hybarNs T B),
          |(decoderCoTExec L₂ C₂ inst).1 - ((inst.answer hT).val : ℝ)| ≤ (1 : ℝ) / 4 ∧
          (decoderCoTExec L₂ C₂ inst).2 = true) := by
    intro L₁ L₂ C₁ C₂ B hL₁ hL₂ hB hlt T hT
    exact ⟨decoderCoT_funcComp_lower_bound L₁ C₁ B hL₁ hB hT,
      fun inst => decoderCoTExec_exact hT (fun _ => Nat.one_le_pow _ _ (by decide)) L₂ C₂ hL₂ hlt inst⟩
  exact ⟨decoderCoT_to_hybar, causalHybrid_to_hybar, bidirFLT_to_hybar,
    hybar_funcComp_lower_bound, hsep, mainTheorem1c⟩

/-- **Main Theorem 2**: Exact interleaved refresh-schedule capacity calculus, Known-Vertex
Pointer-Closure `IFF` & CoT dominance, and discrete-convex Pareto/SLA optimality laws. -/
theorem mainTheorem2Spec : MainTheorem2Spec :=
  mainTheorem2

/-- **Main Theorem 3**: Exact constant-`1` fooling-set and `c`-bridge hybrid lower bounds on
`DISJ_m` / `GateVerify_m`, plus explicit width-11 `R^1 F^1` `r = 0 → 1` verification collapse
in both causal and bidirectional modes. -/
theorem mainTheorem3Spec : MainTheorem3Spec :=
  ⟨commTree_disj_lower_bound,
   sparseBridge_disj_lower_bound,
   sparseBridge_flt_disj_lower_bound,
   sparseBridge_gateVerify_lower_bound,
   fun m x y val causal hm => (gvScore_exact_and_margin m x y val causal hm).2.2⟩

/-- **Main Theorem 4**: Explicit zero-`encode` parametric tiled-softmax constructions on `PC_{k,m}`
and `T-FuncComp`, plus exact order-independent additive merge `M_{A ⊔ B} = M_A + M_B`. -/
theorem mainTheorem4Spec : MainTheorem4Spec :=
  mainTheorem4

/-- Concrete kernel-verified non-vacuity witnesses (`NV1`–`NV5`) across all four main theorems. -/
theorem nonVacuitySpec : NonVacuitySpec :=
  ⟨nv1_witness, nv2_witness, nv3_witness, nv4_witness, nv5_witness⟩

/-- Master conjunction discharging all four headline specifications and `NV1`–`NV5` verbatim. -/
theorem refreshCoTMaster :
    MainTheorem1Spec ∧ MainTheorem2Spec ∧ MainTheorem3Spec ∧ MainTheorem4Spec ∧ NonVacuitySpec :=
  ⟨mainTheorem1Spec, mainTheorem2Spec, mainTheorem3Spec, mainTheorem4Spec, nonVacuitySpec⟩

end

end RefreshCoT
