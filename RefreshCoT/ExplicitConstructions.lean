module

import Mathlib.Tactic
public import RefreshCoT.Statement
public import RefreshCoT.ScheduleCalculus
public import RefreshCoT.FoolingVerify

/-!
# Refresh-Scheduled and Chain-of-Thought Transformers
## Module 9: Explicit Finite-Precision Tiled-Softmax Constructions & Non-Vacuity (`RefreshCoT/ExplicitConstructions.lean`)

Proves **Main Theorem 4(a)–(c)** and the upper-bound half of **Main Theorem 3(b)**:
- Exact order-independent integer & real tiled-softmax additive merge (`M_{A ⊔ B} = M_A + M_B`),
- Unified quadratic-matching `Real.exp` softmax error lemma (with exact cancellation of `y² - y2`),
- Width-11 `R^1 F^1` `gvScore` exactness in BOTH `causal = true` and `causal = false` modes on
  `GateVerify_m`/`DISJ_m` with uniform margin `≥ 1/4` (`MainTheorem3Spec` clause 5),
- Width-9 single-head tiled-softmax construction for arbitrary schedule `σ` with `k ≤ K_cap σ`
  on `PC_{k,m}` in BOTH bidirectional and reverse-causal orders (`MainTheorem4Spec` clause 1),
- Explicit `causal = true` `CausalFLT(T + 1)` and `DecoderCoT(L, C)` (`T + 1 ≤ (C + 1) * L`)
  on `T-FuncComp` with vocabulary `Fin (N_{T-1})` (`MainTheorem4Spec` clause 2),
- Concrete `NV1`, `NV4`, `NV5` kernel witnesses.
-/

namespace RefreshCoT

@[expose] public section

open Finset

/-! ### 1. Exact Order-Independent Additive Merge (`M_{A ⊔ B} = M_A + M_B`) -/

/-- **Main Theorem 4, Clause 3:** Exact integer tiled-softmax additive merge over disjoint partitions. -/
theorem intTiledSummary_union_disjoint {N d_v : ℕ}
    (w : Fin N → ℤ) (V : Fin N → Fin d_v → ℤ) (A B : Finset (Fin N)) (hAB : Disjoint A B) :
    intTiledSummary w V (A ∪ B) = (intTiledSummary w V A).add (intTiledSummary w V B) := by
  unfold intTiledSummary IntTiledSummary.add
  congr 1
  · funext c
    exact Finset.sum_union hAB
  · exact Finset.sum_union hAB

/-- **Main Theorem 4, Clause 4:** Exact real tiled-softmax additive merge over disjoint partitions. -/
theorem tiledSummary_union_disjoint {N d_k d_v : ℕ}
    (q : Fin d_k → ℝ) (K : Fin N → Fin d_k → ℝ) (V : Fin N → Fin d_v → ℝ)
    (A B : Finset (Fin N)) (hAB : Disjoint A B) :
    tiledSummary q K V (A ∪ B) = (tiledSummary q K V A).add (tiledSummary q K V B) := by
  unfold tiledSummary TiledSummary.add
  congr 1
  · funext c
    exact Finset.sum_union hAB
  · exact Finset.sum_union hAB

/-! ### 2. Unified Quadratic-Matching Softmax Error Lemma & Nearest-Natural Readout -/

theorem pcQuad_dot_eq (γ y y2 k : ℝ) :
    ∑ a : Fin 3, pcQuadQuery γ y y2 a * pcQuadKey γ k a =
      γ ^ 2 * (y ^ 2 - y2) - γ ^ 2 * (y - k) ^ 2 := by
  simp only [Fin.sum_univ_three, pcQuadQuery, pcQuadKey, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Nearest-natural readout `roundNat x = ⌊x + 1/2⌋` recovers any `n : ℕ` whenever `|x - n| ≤ 1/4`. -/
theorem roundNat_eq_of_abs_le_quarter {x : ℝ} {n : ℕ} (h : |x - (n : ℝ)| ≤ (1 : ℝ) / 4) :
    roundNat x = n := by
  unfold roundNat
  have hlo : (n : ℝ) ≤ x + (1 : ℝ) / 2 := by
    have := (abs_le.mp h).1; linarith
  have hhi : x + (1 : ℝ) / 2 < (n : ℝ) + 1 := by
    have := (abs_le.mp h).2; linarith
  exact (Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])).mpr ⟨hlo, hhi⟩

/-- Generic positive-weight convex combination range preservation: if `V j ∈ [lo, hi]` for all `j ∈ S`
and `S` is nonempty, then `(∑ w_j V_j) / (∑ w_j) ∈ [lo, hi]`. -/
theorem weighted_avg_mem_Icc {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (w V : ι → ℝ) (hw : ∀ j ∈ S, 0 < w j) (lo hi : ℝ)
    (hV : ∀ j ∈ S, lo ≤ V j ∧ V j ≤ hi) :
    lo ≤ (∑ j ∈ S, w j * V j) / (∑ j ∈ S, w j) ∧
      (∑ j ∈ S, w j * V j) / (∑ j ∈ S, w j) ≤ hi := by
  have hden_pos : 0 < ∑ j ∈ S, w j := Finset.sum_pos hw hS
  constructor
  · rw [le_div_iff₀ hden_pos, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hwj := le_of_lt (hw j hj)
    have hVj := (hV j hj).1
    nlinarith
  · rw [div_le_iff₀ hden_pos, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hwj := le_of_lt (hw j hj)
    have hVj := (hV j hj).2
    nlinarith

/-- Generic sharp-peak softmax error bound: if `jStar ∈ S`, `w j > 0`, `w j ≤ r * w jStar` for all
`j ∈ S \ {jStar}`, and `|V j - V jStar| ≤ M`, then `|avg - V jStar| ≤ (S.card - 1) * M * r`. -/
theorem softmax_peak_error {ι : Type*} [DecidableEq ι] (S : Finset ι) (jStar : ι) (hjStar : jStar ∈ S)
    (w V : ι → ℝ) (hw : ∀ j ∈ S, 0 < w j) (r M : ℝ) (hM : 0 ≤ M)
    (hr : ∀ j ∈ S.erase jStar, w j ≤ r * w jStar)
    (hV : ∀ j ∈ S.erase jStar, |V j - V jStar| ≤ M) :
    |(∑ j ∈ S, w j * V j) / (∑ j ∈ S, w j) - V jStar| ≤ ((S.card - 1 : ℕ) : ℝ) * M * r := by
  have hden_pos : 0 < ∑ j ∈ S, w j := Finset.sum_pos hw ⟨jStar, hjStar⟩
  have hwStar_pos : 0 < w jStar := hw jStar hjStar
  have hwStar_le_den : w jStar ≤ ∑ j ∈ S, w j :=
    Finset.single_le_sum (fun j hj => le_of_lt (hw j hj)) hjStar
  have hdiff_eq :
      (∑ j ∈ S, w j * V j) / (∑ j ∈ S, w j) - V jStar =
        (∑ j ∈ S.erase jStar, w j * (V j - V jStar)) / (∑ j ∈ S, w j) := by
    rw [div_sub' (ne_of_gt hden_pos), Finset.sum_mul]
    congr 1
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ S, w j * V j - w j * V jStar = w j * (V j - V jStar) := fun j _ => by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase S _ hjStar]
    ring
  rw [hdiff_eq, abs_div, abs_of_pos hden_pos]
  have hnum_le : |∑ j ∈ S.erase jStar, w j * (V j - V jStar)| ≤
      ((S.erase jStar).card : ℝ) * (M * r * w jStar) := by
    calc |∑ j ∈ S.erase jStar, w j * (V j - V jStar)|
        ≤ ∑ j ∈ S.erase jStar, |w j * (V j - V jStar)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S.erase jStar, (M * r * w jStar) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hwj := hw j (Finset.mem_of_mem_erase hj)
          rw [abs_mul, abs_of_pos hwj]
          have h1 := hr j hj
          have h2 := hV j hj
          have hwr : 0 ≤ r * w jStar := le_trans (le_of_lt hwj) h1
          calc w j * |V j - V jStar|
              ≤ (r * w jStar) * M := mul_le_mul h1 h2 (abs_nonneg _) hwr
            _ = M * r * w jStar := by ring
      _ = ((S.erase jStar).card : ℝ) * (M * r * w jStar) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : (S.erase jStar).card = S.card - 1 := Finset.card_erase_of_mem hjStar
  rw [hcard_eq] at hnum_le
  rw [div_le_iff₀ hden_pos]
  have hnonneg : 0 ≤ ((S.card - 1 : ℕ) : ℝ) * M * r := by
    have hS0 : (0 : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    by_cases he : (S.erase jStar).Nonempty
    · rcases he with ⟨j0, hj0⟩
      have hr0 : 0 ≤ r := by
        have h1 := hr j0 hj0
        have h2 := hw j0 (Finset.mem_of_mem_erase hj0)
        nlinarith
      exact mul_nonneg (mul_nonneg hS0 hM) hr0
    · have hc0 : (S.erase jStar).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he)
      rw [hcard_eq] at hc0
      simp [hc0]
  calc |∑ j ∈ S.erase jStar, w j * (V j - V jStar)|
      ≤ ((S.card - 1 : ℕ) : ℝ) * (M * r * w jStar) := hnum_le
    _ = (((S.card - 1 : ℕ) : ℝ) * M * r) * w jStar := by ring
    _ ≤ (((S.card - 1 : ℕ) : ℝ) * M * r) * (∑ j ∈ S, w j) :=
        mul_le_mul_of_nonneg_left hwStar_le_den hnonneg

/-- Unified quadratic-matching `tiledSummary` error bound (`y2` cancels out identically!).
Works for both exact integer queries (`δ = 0`, ratio `exp(-γ²)`) and perturbed queries
(`|y - key jStar| ≤ 1/4`, ratio `exp(-γ² / 2)`). -/
theorem pcQuad_tiledSummary_error {N d_v : ℕ}
    (γ y y2 : ℝ) (key : Fin N → ℝ) (V : Fin N → Fin d_v → ℝ) (S : Finset (Fin N))
    (jStar : Fin N) (hjStar : jStar ∈ S) (c : Fin d_v)
    (hnear : |y - key jStar| ≤ (1 : ℝ) / 4)
    (hsep : ∀ j ∈ S.erase jStar, (1 : ℝ) ≤ |key j - key jStar|)
    (M : ℝ) (hM : 0 ≤ M)
    (hV : ∀ j ∈ S.erase jStar, |V j c - V jStar c| ≤ M) :
    |(tiledSummary (pcQuadQuery γ y y2) (fun j => pcQuadKey γ (key j)) V S).normalize c - V jStar c| ≤
      ((S.card - 1 : ℕ) : ℝ) * M * Real.exp (-(γ ^ 2) / 2) := by
  unfold tiledSummary TiledSummary.normalize
  dsimp only
  let C : ℝ := γ ^ 2 * (y ^ 2 - y2)
  have hdot : ∀ j : Fin N,
      Real.exp (∑ a : Fin 3, pcQuadQuery γ y y2 a * pcQuadKey γ (key j) a) =
        Real.exp C * Real.exp (-(γ ^ 2) * (y - key j) ^ 2) := by
    intro j
    rw [pcQuad_dot_eq, sub_eq_add_neg, Real.exp_add]
    congr 2; ring
  have hnum_eq :
      ∑ j ∈ S, Real.exp (∑ a : Fin 3, pcQuadQuery γ y y2 a * pcQuadKey γ (key j) a) * V j c =
        Real.exp C * ∑ j ∈ S, Real.exp (-(γ ^ 2) * (y - key j) ^ 2) * V j c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by rw [hdot j, mul_assoc])
  have hden_eq :
      ∑ j ∈ S, Real.exp (∑ a : Fin 3, pcQuadQuery γ y y2 a * pcQuadKey γ (key j) a) =
        Real.exp C * ∑ j ∈ S, Real.exp (-(γ ^ 2) * (y - key j) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => hdot j)
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos C))]
  refine softmax_peak_error S jStar hjStar
    (fun j => Real.exp (-(γ ^ 2) * (y - key j) ^ 2)) (fun j => V j c)
    (fun _ _ => Real.exp_pos _) (Real.exp (-(γ ^ 2) / 2)) M hM ?_ hV
  intro j hj
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsepj := hsep j hj
  have htri : (3 : ℝ) / 4 ≤ |y - key j| := by
    have h1 : |key j - key jStar| ≤ |key j - y| + |y - key jStar| := by
      have : key j - key jStar = (key j - y) + (y - key jStar) := by ring
      rw [this]; exact abs_add_le _ _
    have hsym : |key j - y| = |y - key j| := abs_sub_comm _ _
    linarith
  have hsq_near : (y - key jStar) ^ 2 ≤ (1 : ℝ) / 16 := by
    have h1 := abs_le.mp hnear
    nlinarith
  have hsq_far : (9 : ℝ) / 16 ≤ (y - key j) ^ 2 := by
    rcases le_abs.mp htri with h | h <;> nlinarith
  have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  nlinarith

/-! ### 3. Main Theorem 3(b) Upper Bound: Width-11 `R^1 F^1` on `GateVerify_m` / `DISJ_m` -/

theorem gvGamma_exp_bound (m : ℕ) :
    Real.exp (-((gvGamma m : ℝ) ^ 2)) ≤ 1 / (8 * (m : ℝ) + 8) := by
  have hpos : (0 : ℝ) < 8 * (m : ℝ) + 8 := by positivity
  have hlog_nonneg : 0 ≤ Real.log (8 * (m : ℝ) + 8) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith)
  have hγ_ge : Real.sqrt (Real.log (8 * (m : ℝ) + 8)) ≤ (gvGamma m : ℝ) := by
    unfold gvGamma
    push_cast
    have hc := Nat.le_ceil (Real.sqrt (Real.log (8 * (m : ℝ) + 8)))
    linarith
  have hγ2 : Real.log (8 * (m : ℝ) + 8) ≤ (gvGamma m : ℝ) ^ 2 := by
    have hsq : (Real.sqrt (Real.log (8 * (m : ℝ) + 8))) ^ 2 ≤ (gvGamma m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hγ_ge 2
    rwa [Real.sq_sqrt hlog_nonneg] at hsq
  calc Real.exp (-((gvGamma m : ℝ) ^ 2))
      ≤ Real.exp (-Real.log (8 * (m : ℝ) + 8)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (Real.log (8 * (m : ℝ) + 8)))⁻¹ := Real.exp_neg _
    _ = 1 / (8 * (m : ℝ) + 8) := by rw [Real.exp_log hpos, one_div]

theorem gvBeta_exp_bound (m : ℕ) :
    6 * (m : ℝ) + 6 ≤ Real.exp (gvBeta m : ℝ) := by
  have hpos : (0 : ℝ) < 6 * (m : ℝ) + 6 := by positivity
  have hβ : Real.log (6 * (m : ℝ) + 6) ≤ (gvBeta m : ℝ) := by
    unfold gvBeta
    exact Nat.le_ceil _
  calc 6 * (m : ℝ) + 6 = Real.exp (Real.log (6 * (m : ℝ) + 6)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (gvBeta m : ℝ) := Real.exp_le_exp.mpr hβ

theorem gvKey_sep {m : ℕ} (u : Fin m) (j : Fin (2 * m + 1)) (hne : j ≠ ⟨u.val, by omega⟩) :
    (1 : ℝ) ≤ |gvKey m j - ((2 * u.val + 1 : ℕ) : ℝ)| := by
  unfold gvKey
  by_cases h1 : j.val < m
  · simp only [h1, ↓reduceIte]
    have hne_val : j.val ≠ u.val := fun heq => hne (Fin.ext heq)
    have hcast : ((2 * j.val + 1 : ℕ) : ℝ) - ((2 * u.val + 1 : ℕ) : ℝ) =
        2 * ((j.val : ℝ) - (u.val : ℝ)) := by push_cast; ring
    rw [hcast, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have : (j.val : ℝ) + 1 ≤ (u.val : ℝ) := by exact_mod_cast hlt
      have : 1 ≤ |(j.val : ℝ) - (u.val : ℝ)| := by rw [abs_of_neg (by linarith)]; linarith
      linarith
    · have : (u.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
      have : 1 ≤ |(j.val : ℝ) - (u.val : ℝ)| := by rw [abs_of_pos (by linarith)]; linarith
      linarith
  · by_cases h2 : j.val < 2 * m
    · simp only [h1, h2, ↓reduceIte]
      have hne_nat : 2 * (j.val - m) ≠ 2 * u.val + 1 := by omega
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have hltR : ((2 * (j.val - m) : ℕ) : ℝ) + 1 ≤ ((2 * u.val + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hgtR : ((2 * u.val + 1 : ℕ) : ℝ) + 1 ≤ ((2 * (j.val - m) : ℕ) : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    · simp only [h1, h2, ↓reduceIte]
      have hnonneg : (0 : ℝ) ≤ (u.val : ℝ) := Nat.cast_nonneg _
      push_cast
      rw [abs_of_neg (by linarith)]
      linarith

/-- Step-1 attention of Alice token `m + u` in `gvScore` recovers `y u` within `< 1/4`
in BOTH `causal = true` and `causal = false` modes. -/
theorem gvScore_step1_att_error {m : ℕ} (y : Bits m) (causal : Bool) (u : Fin m) :
    let γ : ℝ := (gvGamma m : ℝ)
    let tgt : ℝ := ((2 * u.val + 1 : ℕ) : ℝ)
    let keys1 : Fin (2 * m + 1) → Fin 4 → ℝ := fun j => let kj := gvKey m j; ![1, γ * kj, γ * γ * kj * kj, 0]
    let vals1 : Fin (2 * m + 1) → Fin 1 → ℝ := fun j => ![gvInitY y j]
    let idx : Fin (2 * m + 1) := ⟨m + u.val, by omega⟩
    |(tiledSummary ![-(γ * γ) * tgt * tgt, 2 * γ * tgt, -1, 0] keys1 vals1 (visibleSet causal idx)).normalize 0 -
      (if y u then (1 : ℝ) else 0)| < (1 : ℝ) / 4 := by
  intro γ tgt keys1 vals1 idx
  let jStar : Fin (2 * m + 1) := ⟨u.val, by omega⟩
  have hjStar : jStar ∈ visibleSet causal idx := by
    unfold visibleSet
    cases causal
    · simp
    · simp [jStar, idx]
  have hvalStar : vals1 jStar 0 = (if y u then (1 : ℝ) else 0) := by
    simp [vals1, gvInitY, jStar, u.isLt]
  have hdot : ∀ j : Fin (2 * m + 1),
      ∑ a : Fin 4, (![-(γ * γ) * tgt * tgt, 2 * γ * tgt, -1, 0] : Fin 4 → ℝ) a * keys1 j a =
        -(γ ^ 2) * (gvKey m j - tgt) ^ 2 := by
    intro j
    simp only [Fin.sum_univ_four, keys1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hkeyStar : gvKey m jStar = tgt := by
    simp [gvKey, jStar, u.isLt, tgt]
  rw [← hvalStar]
  unfold tiledSummary TiledSummary.normalize
  dsimp only
  have hnum :
      ∑ j ∈ visibleSet causal idx,
        Real.exp (∑ a : Fin 4, (![-(γ * γ) * tgt * tgt, 2 * γ * tgt, -1, 0] : Fin 4 → ℝ) a * keys1 j a) *
          vals1 j 0 =
      ∑ j ∈ visibleSet causal idx, Real.exp (-(γ ^ 2) * (gvKey m j - tgt) ^ 2) * vals1 j 0 :=
    Finset.sum_congr rfl (fun j _ => by rw [hdot j])
  have hden :
      ∑ j ∈ visibleSet causal idx,
        Real.exp (∑ a : Fin 4, (![-(γ * γ) * tgt * tgt, 2 * γ * tgt, -1, 0] : Fin 4 → ℝ) a * keys1 j a) =
      ∑ j ∈ visibleSet causal idx, Real.exp (-(γ ^ 2) * (gvKey m j - tgt) ^ 2) :=
    Finset.sum_congr rfl (fun j _ => by rw [hdot j])
  rw [hnum, hden]
  have hpeak := softmax_peak_error (visibleSet causal idx) jStar hjStar
    (fun j => Real.exp (-(γ ^ 2) * (gvKey m j - tgt) ^ 2)) (fun j => vals1 j 0)
    (fun _ _ => Real.exp_pos _) (Real.exp (-(γ ^ 2))) 1 (by norm_num) ?_ ?_
  · have hcard : ((visibleSet causal idx).card - 1 : ℕ) ≤ 2 * m := by
      have hle : (visibleSet causal idx).card ≤ 2 * m + 1 := by
        simpa using Finset.card_le_univ (visibleSet causal idx)
      omega
    have hcardR : (((visibleSet causal idx).card - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hcard
    have hexp := gvGamma_exp_bound m
    have hexp_pos : 0 ≤ Real.exp (-(γ ^ 2)) := le_of_lt (Real.exp_pos _)
    have hpos : (0 : ℝ) < 8 * (m : ℝ) + 8 := by positivity
    have hbound : (((visibleSet causal idx).card - 1 : ℕ) : ℝ) * 1 * Real.exp (-(γ ^ 2)) < (1 : ℝ) / 4 := by
      calc (((visibleSet causal idx).card - 1 : ℕ) : ℝ) * 1 * Real.exp (-(γ ^ 2))
          = (((visibleSet causal idx).card - 1 : ℕ) : ℝ) * Real.exp (-(γ ^ 2)) := by ring
        _ ≤ (2 * (m : ℝ)) * (1 / (8 * (m : ℝ) + 8)) :=
            mul_le_mul hcardR hexp hexp_pos (by positivity)
        _ < (1 : ℝ) / 4 := by
            rw [mul_one_div, div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
            linarith
    exact lt_of_le_of_lt hpeak hbound
  · intro j hj
    have hne : j ≠ jStar := (Finset.mem_erase.mp hj).1
    have hsep := gvKey_sep u j hne
    have hsq : (1 : ℝ) ≤ (gvKey m j - tgt) ^ 2 := by
      rcases le_abs.mp hsep with h | h <;> nlinarith
    have hstar : Real.exp (-(γ ^ 2) * (gvKey m jStar - tgt) ^ 2) = 1 := by
      rw [hkeyStar, sub_self]; simp
    rw [hstar, mul_one]
    refine Real.exp_le_exp.mpr ?_
    have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
    nlinarith
  · intro j _
    dsimp only [vals1, gvInitY, Matrix.cons_val_zero]
    split_ifs <;> norm_num

private noncomputable def gvStep1Flags (m : ℕ) (x y val : Bits m) (causal : Bool) :
    Fin (2 * m + 1) → ℝ :=
  let γ : ℝ := (gvGamma m : ℝ)
  let keys1 : Fin (2 * m + 1) → Fin 4 → ℝ := fun j => let kj := gvKey m j; ![1, γ * kj, γ * γ * kj * kj, 0]
  let vals1 : Fin (2 * m + 1) → Fin 1 → ℝ := fun j => ![gvInitY y j]
  fun idx =>
    if h1 : idx.val < m then 0
    else if h2 : idx.val < 2 * m then
      let u : Fin m := ⟨idx.val - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (Nat.two_mul m ▸ h2)⟩
      let tgt : ℝ := ((2 * u.val + 1 : ℕ) : ℝ)
      let att := (tiledSummary ![-(γ * γ) * tgt * tgt, 2 * γ * tgt, -1, 0] keys1 vals1 (visibleSet causal idx)).normalize 0
      if val u = !(x u && decide ((1 : ℝ) / 2 ≤ att)) then 0 else 1
    else 0

private theorem gvStep1Flags_eq (m : ℕ) (x y val : Bits m) (causal : Bool) (idx : Fin (2 * m + 1)) :
    gvStep1Flags m x y val causal idx =
      if h1 : idx.val < m then 0
      else if h2 : idx.val < 2 * m then
        let u : Fin m := ⟨idx.val - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (Nat.two_mul m ▸ h2)⟩
        if val u = !(x u && y u) then 0 else 1
      else 0 := by
  unfold gvStep1Flags
  dsimp only
  by_cases h1 : idx.val < m
  · simp [h1]
  · by_cases h2 : idx.val < 2 * m
    · simp only [h1, h2, ↓reduceDIte]
      let u : Fin m := ⟨idx.val - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (Nat.two_mul m ▸ h2)⟩
      have hidx_eq : idx = ⟨m + u.val, by omega⟩ := Fin.ext (by dsimp only [u]; omega)
      have herr := gvScore_step1_att_error y causal u
      change (if val u = !(x u && decide ((1 : ℝ) / 2 ≤
          (tiledSummary ![-((gvGamma m : ℝ) * (gvGamma m : ℝ)) * ((2 * u.val + 1 : ℕ) : ℝ) * ((2 * u.val + 1 : ℕ) : ℝ),
            2 * (gvGamma m : ℝ) * ((2 * u.val + 1 : ℕ) : ℝ), -1, 0]
            (fun j => ![1, (gvGamma m : ℝ) * gvKey m j, (gvGamma m : ℝ) * (gvGamma m : ℝ) * gvKey m j * gvKey m j, 0])
            (fun j => ![gvInitY y j]) (visibleSet causal idx)).normalize 0)) then 0 else 1) =
        if val u = !(x u && y u) then 0 else 1
      have hdec : decide ((1 : ℝ) / 2 ≤
          (tiledSummary ![-((gvGamma m : ℝ) * (gvGamma m : ℝ)) * ((2 * u.val + 1 : ℕ) : ℝ) * ((2 * u.val + 1 : ℕ) : ℝ),
            2 * (gvGamma m : ℝ) * ((2 * u.val + 1 : ℕ) : ℝ), -1, 0]
            (fun j => ![1, (gvGamma m : ℝ) * gvKey m j, (gvGamma m : ℝ) * (gvGamma m : ℝ) * gvKey m j * gvKey m j, 0])
            (fun j => ![gvInitY y j]) (visibleSet causal idx)).normalize 0) = y u := by
        rw [hidx_eq]
        cases hy : y u
        · simp only [hy, Bool.false_eq_true, ↓reduceIte] at herr
          have hlt : (tiledSummary ![-((gvGamma m : ℝ) * (gvGamma m : ℝ)) * ((2 * u.val + 1 : ℕ) : ℝ) * ((2 * u.val + 1 : ℕ) : ℝ),
              2 * (gvGamma m : ℝ) * ((2 * u.val + 1 : ℕ) : ℝ), -1, 0]
              (fun j => ![1, (gvGamma m : ℝ) * gvKey m j, (gvGamma m : ℝ) * (gvGamma m : ℝ) * gvKey m j * gvKey m j, 0])
              (fun j => ![gvInitY y j]) (visibleSet causal ⟨m + u.val, by omega⟩)).normalize 0 < (1 : ℝ) / 2 := by
            have := (abs_lt.mp herr).2; linarith
          exact decide_eq_false (not_le.mpr hlt)
        · simp only [hy, ↓reduceIte] at herr
          have hge : (1 : ℝ) / 2 ≤ (tiledSummary ![-((gvGamma m : ℝ) * (gvGamma m : ℝ)) * ((2 * u.val + 1 : ℕ) : ℝ) * ((2 * u.val + 1 : ℕ) : ℝ),
              2 * (gvGamma m : ℝ) * ((2 * u.val + 1 : ℕ) : ℝ), -1, 0]
              (fun j => ![1, (gvGamma m : ℝ) * gvKey m j, (gvGamma m : ℝ) * (gvGamma m : ℝ) * gvKey m j * gvKey m j, 0])
              (fun j => ![gvInitY y j]) (visibleSet causal ⟨m + u.val, by omega⟩)).normalize 0 := by
            have := (abs_lt.mp herr).1; linarith
          exact decide_eq_true hge
      rw [hdec]
    · simp [h1, h2]

private theorem gvScore_eq_ratio (m : ℕ) (x y val : Bits m) (causal : Bool) :
    gvScore m x y val causal =
      (∑ j : Fin (2 * m + 1), Real.exp ((gvBeta m : ℝ) * gvStep1Flags m x y val causal j) *
        gvStep1Flags m x y val causal j) /
      (∑ j : Fin (2 * m + 1), Real.exp ((gvBeta m : ℝ) * gvStep1Flags m x y val causal j)) := by
  have hvis : visibleSet causal ⟨2 * m, Nat.lt_succ_self _⟩ = Finset.univ := by
    unfold visibleSet
    cases causal
    · rfl
    · ext j; simp; omega
  have hdef : gvScore m x y val causal =
      (tiledSummary ![0, 0, 0, 1]
        (fun j => let kj := gvKey m j
          ![1, (gvGamma m : ℝ) * kj, (gvGamma m : ℝ) * (gvGamma m : ℝ) * kj * kj,
            (gvBeta m : ℝ) * gvStep1Flags m x y val causal j])
        (fun j => ![gvStep1Flags m x y val causal j])
        (visibleSet causal ⟨2 * m, Nat.lt_succ_self _⟩)).normalize 0 := rfl
  rw [hdef, hvis]
  unfold tiledSummary TiledSummary.normalize
  dsimp only
  have hdot2 : ∀ j : Fin (2 * m + 1),
      ∑ a : Fin 4, (![0, 0, 0, 1] : Fin 4 → ℝ) a *
        (![1, (gvGamma m : ℝ) * gvKey m j,
          (gvGamma m : ℝ) * (gvGamma m : ℝ) * gvKey m j * gvKey m j,
          (gvBeta m : ℝ) * gvStep1Flags m x y val causal j] : Fin 4 → ℝ) a =
        (gvBeta m : ℝ) * gvStep1Flags m x y val causal j := by
    intro j
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  refine congrArg₂ (· / ·) ?_ ?_
  · refine Finset.sum_congr rfl (fun j _ => by rw [hdot2 j]; simp)
  · refine Finset.sum_congr rfl (fun j _ => by rw [hdot2 j])

/-- **Main Theorem 3(b), Upper Bound (`MainTheorem3Spec` clause 5):** For ALL `m ≥ 1`, ALL
`x, y, val : Bits m`, and BOTH `causal = true` and `causal = false`, the explicit width-11
`R^1 F^1` construction `gvScore` computes `GateVerify_m` with uniform margin `≥ 1/4`
(`gvScore = 0` when valid, `gvScore > 3/4` when invalid). -/
theorem gvScore_exact_and_margin (m : ℕ) (x y val : Bits m) (causal : Bool) (_hm : 1 ≤ m) :
    (gateVerifyTask x y val = true → gvScore m x y val causal = 0) ∧
    (gateVerifyTask x y val = false → (3 : ℝ) / 4 < gvScore m x y val causal) ∧
    ((gvScore m x y val causal < (1 : ℝ) / 2 ↔ gateVerifyTask x y val = true) ∧
     (1 : ℝ) / 4 ≤ |(1 : ℝ) / 2 - gvScore m x y val causal|) := by
  let β : ℝ := (gvBeta m : ℝ)
  let flags : Fin (2 * m + 1) → ℝ := gvStep1Flags m x y val causal
  have hflag_eq : ∀ idx : Fin (2 * m + 1),
      flags idx =
        if h1 : idx.val < m then 0
        else if h2 : idx.val < 2 * m then
          let u : Fin m := ⟨idx.val - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (Nat.two_mul m ▸ h2)⟩
          if val u = !(x u && y u) then 0 else 1
        else 0 := gvStep1Flags_eq m x y val causal
  have hscore_eq : gvScore m x y val causal =
      (∑ j : Fin (2 * m + 1), Real.exp (β * flags j) * flags j) /
      (∑ j : Fin (2 * m + 1), Real.exp (β * flags j)) := gvScore_eq_ratio m x y val causal
  have hvalid : gateVerifyTask x y val = true → gvScore m x y val causal = 0 := by
    intro ht
    have hall : ∀ u : Fin m, val u = !(x u && y u) := of_decide_eq_true ht
    have hzero : ∀ j : Fin (2 * m + 1), flags j = 0 := by
      intro j
      rw [hflag_eq j]
      by_cases h1 : j.val < m
      · simp [h1]
      · by_cases h2 : j.val < 2 * m
        · simp only [h1, h2, ↓reduceDIte]
          exact ite_eq_left_iff.mpr (fun h => absurd (hall _) h)
        · simp [h1, h2]
    rw [hscore_eq]
    have hnum0 : ∑ j : Fin (2 * m + 1), Real.exp (β * flags j) * flags j = 0 :=
      Finset.sum_eq_zero (fun j _ => by simp [hzero j])
    rw [hnum0, zero_div]
  have hinvalid : gateVerifyTask x y val = false → (3 : ℝ) / 4 < gvScore m x y val causal := by
    intro hf
    have hex : ∃ u : Fin m, val u ≠ !(x u && y u) := by
      by_contra hnot
      push Not at hnot
      have ht : gateVerifyTask x y val = true := decide_eq_true hnot
      rw [ht] at hf
      exact Bool.noConfusion hf
    rcases hex with ⟨uStar, huStar⟩
    let jBad : Fin (2 * m + 1) := ⟨m + uStar.val, by omega⟩
    have hjBad_flag : flags jBad = 1 := by
      rw [hflag_eq jBad]
      have h1 : ¬ jBad.val < m := by dsimp only [jBad]; omega
      have h2 : jBad.val < 2 * m := by dsimp only [jBad]; omega
      simp only [h1, h2, ↓reduceDIte]
      have huEq : (⟨jBad.val - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (Nat.two_mul m ▸ h2)⟩ : Fin m) = uStar :=
        Fin.ext (by dsimp only [jBad]; omega)
      change (if val ⟨jBad.val - m, _⟩ = !(x ⟨jBad.val - m, _⟩ && y ⟨jBad.val - m, _⟩) then (0 : ℝ) else 1) = 1
      rw [huEq]
      exact ite_eq_right_iff.mpr (fun h => absurd h huStar)
    have hflag01 : ∀ j : Fin (2 * m + 1), flags j = 0 ∨ flags j = 1 := by
      intro j
      rw [hflag_eq j]
      by_cases h1 : j.val < m
      · simp [h1]
      · by_cases h2 : j.val < 2 * m
        · simp only [h1, h2, ↓reduceDIte]
          let u : Fin m := ⟨j.val - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (Nat.two_mul m ▸ h2)⟩
          change (if val u = !(x u && y u) then (0 : ℝ) else 1) = 0 ∨
            (if val u = !(x u && y u) then (0 : ℝ) else 1) = 1
          by_cases h3 : val u = !(x u && y u)
          · exact Or.inl (ite_eq_left_iff.mpr (fun h => absurd h3 h))
          · exact Or.inr (ite_eq_right_iff.mpr (fun h => absurd h h3))
        · simp [h1, h2]
    let num := ∑ j : Fin (2 * m + 1), Real.exp (β * flags j) * flags j
    let den := ∑ j : Fin (2 * m + 1), Real.exp (β * flags j)
    have hden_pos : 0 < den := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    have hnum_ge : Real.exp β ≤ num := by
      have hterm : Real.exp (β * flags jBad) * flags jBad = Real.exp β := by
        rw [hjBad_flag, mul_one, mul_one]
      rw [← hterm]
      dsimp only [num]
      refine Finset.single_le_sum (f := fun j => Real.exp (β * flags j) * flags j)
        (fun j _ => ?_) (Finset.mem_univ jBad)
      rcases hflag01 j with h0 | h1
      · simp [h0]
      · simp [h1, le_of_lt (Real.exp_pos _)]
    have hdiff_le : den - num ≤ 2 * (m : ℝ) := by
      have hsub : den - num = ∑ j : Fin (2 * m + 1), Real.exp (β * flags j) * (1 - flags j) := by
        dsimp only [den, num]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [hsub, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jBad), hjBad_flag]
      simp only [sub_self, mul_zero, zero_add]
      calc ∑ j ∈ Finset.univ.erase jBad, Real.exp (β * flags j) * (1 - flags j)
          ≤ ∑ _j ∈ Finset.univ.erase jBad, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            rcases hflag01 j with h0 | h1
            · simp [h0]
            · simp [h1]
        _ = ((Finset.univ.erase jBad).card : ℝ) := by simp
        _ = 2 * (m : ℝ) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ jBad), Finset.card_univ, Fintype.card_fin]
            push_cast; ring
    have hβ_bound : 6 * (m : ℝ) + 6 ≤ Real.exp β := gvBeta_exp_bound m
    rw [hscore_eq]
    change (3 : ℝ) / 4 < num / den
    rw [lt_div_iff₀ hden_pos]
    linarith
  refine ⟨hvalid, hinvalid, ?_, ?_⟩
  · constructor
    · intro hlt
      cases hg : gateVerifyTask x y val
      · exfalso; linarith [hinvalid hg]
      · rfl
    · intro ht; rw [hvalid ht]; norm_num
  · cases hg : gateVerifyTask x y val
    · have hgt := hinvalid hg
      rw [abs_of_neg (by linarith)]; linarith
    · rw [hvalid hg]; norm_num

/-- Concrete **`NV4`** witnesses combining `gvScore_exact_and_margin` with `nv4_fooling_card`. -/
theorem nv4_witness :
    (∃ x y val : Bits 4, gateVerifyTask x y val = true ∧ gvScore 4 x y val true < (1 : ℝ) / 4) ∧
    (∃ x y val : Bits 4, gateVerifyTask x y val = false ∧ (3 : ℝ) / 4 < gvScore 4 x y val true) ∧
    (Finset.univ : Finset (Bits 4)).card = 16 := by
  refine ⟨?_, ?_, nv4_fooling_card⟩
  · refine ⟨fun _ => false, fun _ => false, fun _ => true, by decide, ?_⟩
    rw [(gvScore_exact_and_margin 4 (fun _ => false) (fun _ => false) (fun _ => true) true (by decide)).1 (by decide)]
    norm_num
  · refine ⟨fun _ => true, fun _ => true, fun _ => true, by decide, ?_⟩
    exact (gvScore_exact_and_margin 4 (fun _ => true) (fun _ => true) (fun _ => true) true (by decide)).2.1 (by decide)

/-! ### 4. Main Theorem 4(a): Width-9 Single-Head Tiled-Softmax on `PC_{k,m}` & `NV1` -/

theorem pcGamma_exp_bound (k m L : ℕ) :
    Real.exp (-((pcGamma k m L : ℝ) ^ 2) / 2) ≤
      1 / (4 * (max 1 L : ℝ) * (((k + 1) * m + 1 : ℕ) : ℝ) ^ 2) := by
  let A : ℝ := 4 * (max 1 L : ℝ) * (((k + 1) * m + 1 : ℕ) : ℝ) ^ 2
  have hmax1 : (1 : ℝ) ≤ (max 1 L : ℝ) := by exact_mod_cast (le_max_left 1 L)
  have hN1 : (1 : ℝ) ≤ (((k + 1) * m + 1 : ℕ) : ℝ) := by
    have : 1 ≤ (k + 1) * m + 1 := Nat.succ_pos _
    exact_mod_cast this
  have hA_ge1 : (1 : ℝ) ≤ A := by
    dsimp only [A]
    have hsq : (1 : ℝ) ≤ (((k + 1) * m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have hlog_nonneg : 0 ≤ 2 * Real.log A := by
    have := Real.log_nonneg hA_ge1; linarith
  have hγ_ge : Real.sqrt (2 * Real.log A) ≤ (pcGamma k m L : ℝ) := by
    unfold pcGamma
    rw [Nat.cast_add, Nat.cast_one]
    have hc : Real.sqrt (2 * Real.log A) ≤ (Nat.ceil (Real.sqrt (2 * Real.log A)) : ℝ) := Nat.le_ceil _
    linarith
  have hγ2 : 2 * Real.log A ≤ (pcGamma k m L : ℝ) ^ 2 := by
    have hsq : (Real.sqrt (2 * Real.log A)) ^ 2 ≤ (pcGamma k m L : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hγ_ge 2
    rwa [Real.sq_sqrt hlog_nonneg] at hsq
  calc Real.exp (-((pcGamma k m L : ℝ) ^ 2) / 2)
      ≤ Real.exp (-Real.log A) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (Real.log A))⁻¹ := Real.exp_neg _
    _ = 1 / A := by rw [Real.exp_log hA_pos, one_div]

/-- Canonical reverse-causal token index of vertex `(layer, v)` in `PC_{k,m}`. -/
def pcVertexIdx (k m layer : ℕ) (_hlayer : layer ≤ k) (v : Fin m) : Fin ((k + 1) * m + 1) :=
  ⟨(k - layer) * m + v.val, by
    have h1 : (k - layer) * m ≤ k * m := Nat.mul_le_mul_right m (Nat.sub_le k layer)
    have h2 : k * m + m = (k + 1) * m := by ring
    omega⟩

theorem pcVertexIdx_lt (k m layer : ℕ) (hlayer : layer ≤ k) (v : Fin m) :
    (pcVertexIdx k m layer hlayer v).val < (k + 1) * m := by
  dsimp only [pcVertexIdx]
  have h1 : (k - layer) * m ≤ k * m := Nat.mul_le_mul_right m (Nat.sub_le k layer)
  have h2 : k * m + m = (k + 1) * m := by ring
  omega

theorem pcVertexIdx_div {k m layer : ℕ} (hm : 0 < m) (hlayer : layer ≤ k) (v : Fin m) :
    (pcVertexIdx k m layer hlayer v).val / m = k - layer := by
  dsimp only [pcVertexIdx]
  rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt v.isLt, Nat.add_zero]

theorem pcVertexIdx_mod {k m layer : ℕ} (hlayer : layer ≤ k) (v : Fin m) :
    (pcVertexIdx k m layer hlayer v).val % m = v.val := by
  dsimp only [pcVertexIdx]
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]

theorem pcWidth9Key_vertex {k m layer : ℕ} (hm : 0 < m) (hlayer : layer ≤ k) (v : Fin m) :
    pcWidth9Key k m (pcVertexIdx k m layer hlayer v) = ((layer * m + v.val : ℕ) : ℝ) := by
  unfold pcWidth9Key
  simp only [pcVertexIdx_lt k m layer hlayer v, ↓reduceIte, pcVertexIdx_div hm hlayer v, pcVertexIdx_mod hlayer v]
  have hsub : k - (k - layer) = layer := by omega
  rw [hsub]

theorem pcWidth9Key_sep {k m : ℕ} (hm : 0 < m) (j₁ j₂ : Fin ((k + 1) * m + 1)) (hne : j₁ ≠ j₂) :
    (1 : ℝ) ≤ |pcWidth9Key k m j₁ - pcWidth9Key k m j₂| := by
  unfold pcWidth9Key
  by_cases h1 : j₁.val < (k + 1) * m <;> by_cases h2 : j₂.val < (k + 1) * m
  · simp only [h1, h2, ↓reduceIte]
    set a₁ : ℕ := (k - j₁.val / m) * m + j₁.val % m
    set a₂ : ℕ := (k - j₂.val / m) * m + j₂.val % m
    have hne_a : a₁ ≠ a₂ := by
      intro ha
      have hdiv1 : a₁ / m = k - j₁.val / m := by
        dsimp only [a₁]; rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt _ hm), Nat.add_zero]
      have hdiv2 : a₂ / m = k - j₂.val / m := by
        dsimp only [a₂]; rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt _ hm), Nat.add_zero]
      have hmod1 : a₁ % m = j₁.val % m := by
        dsimp only [a₁]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hm)]
      have hmod2 : a₂ % m = j₂.val % m := by
        dsimp only [a₂]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hm)]
      have hq1 : j₁.val / m ≤ k := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr h1)
      have hq2 : j₂.val / m ≤ k := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr h2)
      have hqeq : j₁.val / m = j₂.val / m := by
        have hsubeq : k - j₁.val / m = k - j₂.val / m := by rw [← hdiv1, ← hdiv2, ha]
        omega
      have hmeq : j₁.val % m = j₂.val % m := by rw [← hmod1, ← hmod2, ha]
      have hj : j₁.val = j₂.val := by
        rw [← Nat.div_add_mod j₁.val m, ← Nat.div_add_mod j₂.val m, hqeq, hmeq]
      exact hne (Fin.ext hj)
    rcases lt_or_gt_of_ne hne_a with hlt | hgt
    · have : (a₁ : ℝ) + 1 ≤ (a₂ : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (a₂ : ℝ) + 1 ≤ (a₁ : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  · simp only [h1, h2, ↓reduceIte]
    have hnn : (0 : ℝ) ≤ (((k - j₁.val / m) * m + j₁.val % m : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_of_pos (by linarith)]; linarith
  · simp only [h1, h2, ↓reduceIte]
    have hnn : (0 : ℝ) ≤ (((k - j₂.val / m) * m + j₂.val % m : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_of_neg (by linarith)]; linarith
  · exfalso
    exact hne (Fin.ext (by omega))

/-- Clamped `d`-hop forward walk on `LayeredPC k m` starting from `(layer, v)`. -/
def pcWalk {k m : ℕ} (inst : LayeredPC k m) (layer : ℕ) (v : Fin m) : ℕ → Fin m
  | 0 => v
  | d + 1 => if h : layer < k then pcWalk inst (layer + 1) (inst.funcs ⟨layer, h⟩ v) d else v

theorem pcWalk_at_k {k m : ℕ} (inst : LayeredPC k m) (v : Fin m) (d : ℕ) :
    pcWalk inst k v d = v := by
  cases d <;> simp [pcWalk]

theorem pcWalk_add {k m : ℕ} (inst : LayeredPC k m) :
    ∀ (d₁ d₂ layer : ℕ), layer ≤ k → ∀ (v : Fin m),
      pcWalk inst layer v (d₁ + d₂) = pcWalk inst (min k (layer + d₁)) (pcWalk inst layer v d₁) d₂
  | 0, d₂, layer, hlayer, v => by
    simp only [Nat.zero_add, Nat.add_zero, pcWalk, Nat.min_eq_right hlayer]
  | d₁ + 1, d₂, layer, hlayer, v => by
    by_cases hlt : layer < k
    · have heq : d₁ + 1 + d₂ = (d₁ + d₂) + 1 := by omega
      rw [heq]
      simp only [pcWalk, hlt, ↓reduceDIte]
      rw [pcWalk_add inst d₁ d₂ (layer + 1) hlt (inst.funcs ⟨layer, hlt⟩ v)]
      have hadd : layer + 1 + d₁ = layer + (d₁ + 1) := by omega
      rw [hadd]
    · have hlk : layer = k := by omega
      rw [hlk]
      simp only [pcWalk_at_k, Nat.min_eq_left (Nat.le_add_right k (d₁ + 1))]

theorem pcWalk_zero_hop {k m : ℕ} (inst : LayeredPC k m) :
    ∀ (t : ℕ) (ht : t ≤ k), pcWalk inst 0 inst.u0 t = inst.hop t ht
  | 0, _ => rfl
  | t + 1, ht => by
    have ht0 : t ≤ k := Nat.le_of_succ_le ht
    have hlt : t < k := ht
    rw [pcWalk_add inst t 1 0 (Nat.zero_le k) inst.u0, Nat.zero_add, Nat.min_eq_right ht0,
      pcWalk_zero_hop inst t ht0]
    simp [pcWalk, hlt, LayeredPC.hop]

theorem pcWalk_zero_ge {k m : ℕ} (inst : LayeredPC k m) {d : ℕ} (hd : k ≤ d) :
    pcWalk inst 0 inst.u0 d = inst.answer := by
  have heq : d = k + (d - k) := by omega
  rw [heq, pcWalk_add inst k (d - k) 0 (Nat.zero_le k) inst.u0, Nat.zero_add, Nat.min_self,
    pcWalk_at_k, pcWalk_zero_hop inst k (Nat.le_refl k)]
  rfl

/-- Ideal pointer target token index for token `i` at dynamical schedule state `(c, q)`. -/
def pcIdealTarget {k m : ℕ} (inst : LayeredPC k m) (hm : 0 < m) (c q : ℕ)
    (i : Fin ((k + 1) * m + 1)) : Fin ((k + 1) * m + 1) :=
  if i.val < (k + 1) * m then
    let layer := k - i.val / m
    let v : Fin m := ⟨i.val % m, Nat.mod_lt i.val hm⟩
    pcVertexIdx k m (min k (layer + c)) (Nat.min_le_left _ _) (pcWalk inst layer v c)
  else
    pcVertexIdx k m (min k q) (Nat.min_le_left _ _) (pcWalk inst 0 inst.u0 q)

theorem pcIdealTarget_lt {k m : ℕ} (inst : LayeredPC k m) (hm : 0 < m) (c q : ℕ)
    (i : Fin ((k + 1) * m + 1)) : (pcIdealTarget inst hm c q i).val < (k + 1) * m := by
  unfold pcIdealTarget
  split_ifs <;> exact pcVertexIdx_lt _ _ _ _ _

theorem pcIdealTarget_mem_visible {k m : ℕ} (inst : LayeredPC k m) (hm : 0 < m)
    {c : ℕ} (hc : 1 ≤ c) (q : ℕ) (causal : Bool) (i : Fin ((k + 1) * m + 1)) :
    pcIdealTarget inst hm c q i ∈ visibleSet causal i := by
  unfold visibleSet
  cases causal
  · simp
  · simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold pcIdealTarget
    by_cases hi : i.val < (k + 1) * m
    · simp only [hi, ↓reduceIte]
      by_cases hsink : i.val < m
      · have hdiv0 : i.val / m = 0 := Nat.div_eq_of_lt hsink
        dsimp only [pcVertexIdx]
        rw [hdiv0, Nat.sub_zero, Nat.min_eq_left (Nat.le_add_right k c), Nat.sub_self,
          Nat.zero_mul, Nat.zero_add, pcWalk_at_k]
        exact Nat.mod_le i.val m
      · have hdiv_pos : 1 ≤ i.val / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
        have hdiv_le : i.val / m ≤ k := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr hi)
        have hlayer_lt : k - i.val / m < min k (k - i.val / m + c) := by omega
        have hsub_lt : k - min k (k - i.val / m + c) + 1 ≤ i.val / m := by omega
        dsimp only [pcVertexIdx]
        have hmul1 : (k - min k (k - i.val / m + c) + 1) * m ≤ (i.val / m) * m :=
          Nat.mul_le_mul_right m hsub_lt
        have hmul2 : (i.val / m) * m ≤ i.val := Nat.div_mul_le_self i.val m
        have hvlt : (pcWalk inst (k - i.val / m) ⟨i.val % m, Nat.mod_lt i.val hm⟩ c).val < m :=
          (pcWalk _ _ _ _).isLt
        have hexp : (k - min k (k - i.val / m + c) + 1) * m =
            (k - min k (k - i.val / m + c)) * m + m := by ring
        omega
    · simp only [hi, ↓reduceIte]
      have hlt := pcVertexIdx_lt k m (min k q) (Nat.min_le_left _ _) (pcWalk inst 0 inst.u0 q)
      omega

theorem pcWidth9InitY_eq_ideal {k m : ℕ} (inst : LayeredPC k m) (hm : 0 < m)
    (i : Fin ((k + 1) * m + 1)) :
    pcWidth9InitY inst i = pcWidth9Key k m (pcIdealTarget inst hm 1 0 i) := by
  unfold pcWidth9InitY pcIdealTarget
  by_cases hsink : i.val < m
  · have hi : i.val < (k + 1) * m := by nlinarith
    simp only [hsink, hi, ↓reduceIte]
    rw [pcWidth9Key_vertex hm]
    have hdiv0 : i.val / m = 0 := Nat.div_eq_of_lt hsink
    have hmod : i.val % m = i.val := Nat.mod_eq_of_lt hsink
    simp [hdiv0, pcWalk_at_k, hmod]
  · by_cases hi : i.val < (k + 1) * m
    · simp only [hsink, hi, ↓reduceIte]
      have hdiv_pos : 1 ≤ i.val / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
      have hdiv_le : i.val / m ≤ k := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr hi)
      have hL : k - i.val / m < k := by omega
      simp only [hL, hm, ↓reduceDIte]
      rw [pcWidth9Key_vertex hm]
      have hmin : min k (k - i.val / m + 1) = k - i.val / m + 1 := Nat.min_eq_right hL
      have hwalk : pcWalk inst (k - i.val / m) ⟨i.val % m, Nat.mod_lt i.val hm⟩ 1 =
          inst.funcs ⟨k - i.val / m, hL⟩ ⟨i.val % m, Nat.mod_lt i.val hm⟩ := by
        simp [pcWalk, hL]
      rw [hmin, hwalk]
    · simp only [hsink, hi, ↓reduceIte]
      rw [pcWidth9Key_vertex hm]
      simp [pcWalk]

theorem pcIdealTarget_of_vertex {k m : ℕ} (inst : LayeredPC k m) (hm : 0 < m)
    (c q layer : ℕ) (hlayer : layer ≤ k) (v : Fin m) :
    pcIdealTarget inst hm c q (pcVertexIdx k m layer hlayer v) =
      pcVertexIdx k m (min k (layer + c)) (Nat.min_le_left _ _) (pcWalk inst layer v c) := by
  unfold pcIdealTarget
  simp only [pcVertexIdx_lt k m layer hlayer v, ↓reduceIte]
  have hdiv : ((k - layer) * m + v.val) / m = k - layer := pcVertexIdx_div hm hlayer v
  have hmod : ((k - layer) * m + v.val) % m = v.val := pcVertexIdx_mod hlayer v
  have hsub : k - ((k - layer) * m + v.val) / m = layer := by rw [hdiv]; omega
  have hv : (⟨((k - layer) * m + v.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = v := Fin.ext hmod
  apply Fin.ext
  dsimp only [pcVertexIdx]
  rw [hsub, hv]

theorem pcIdealTarget_comp_edge {k m : ℕ} (inst : LayeredPC k m) (hm : 0 < m)
    (c q : ℕ) (i : Fin ((k + 1) * m + 1)) (hi : i.val < (k + 1) * m) :
    pcIdealTarget inst hm c q (pcIdealTarget inst hm c q i) =
      pcIdealTarget inst hm (2 * c) (q + c) i := by
  have hinner : pcIdealTarget inst hm c q i =
      pcVertexIdx k m (min k (k - i.val / m + c)) (Nat.min_le_left _ _)
        (pcWalk inst (k - i.val / m) ⟨i.val % m, Nat.mod_lt i.val hm⟩ c) := by
    simp only [pcIdealTarget, hi, ↓reduceIte]
  have hrhs : pcIdealTarget inst hm (2 * c) (q + c) i =
      pcVertexIdx k m (min k (k - i.val / m + 2 * c)) (Nat.min_le_left _ _)
        (pcWalk inst (k - i.val / m) ⟨i.val % m, Nat.mod_lt i.val hm⟩ (2 * c)) := by
    simp only [pcIdealTarget, hi, ↓reduceIte]
  rw [hinner, hrhs, pcIdealTarget_of_vertex inst hm]
  have hwalk := (pcWalk_add inst c c (k - i.val / m) (Nat.sub_le k _) ⟨i.val % m, Nat.mod_lt i.val hm⟩).symm
  have hmin : min k (min k (k - i.val / m + c) + c) = min k (k - i.val / m + 2 * c) := by omega
  have h2c : c + c = 2 * c := by omega
  apply Fin.ext
  dsimp only [pcVertexIdx]
  rw [hmin, ← h2c, ← hwalk]

theorem pcIdealTarget_comp_query {k m : ℕ} (inst : LayeredPC k m) (hm : 0 < m)
    (c c' q : ℕ) (i : Fin ((k + 1) * m + 1)) (hi : ¬ i.val < (k + 1) * m) :
    pcIdealTarget inst hm c q (pcIdealTarget inst hm c q i) =
      pcIdealTarget inst hm c' (q + c) i := by
  have hinner : pcIdealTarget inst hm c q i =
      pcVertexIdx k m (min k q) (Nat.min_le_left _ _) (pcWalk inst 0 inst.u0 q) := by
    simp only [pcIdealTarget, hi, ↓reduceIte]
  have hrhs : pcIdealTarget inst hm c' (q + c) i =
      pcVertexIdx k m (min k (q + c)) (Nat.min_le_left _ _) (pcWalk inst 0 inst.u0 (q + c)) := by
    simp only [pcIdealTarget, hi, ↓reduceIte]
  rw [hinner, hrhs, pcIdealTarget_of_vertex inst hm]
  have hwalk := (pcWalk_add inst q c 0 (Nat.zero_le k) inst.u0).symm
  rw [Nat.zero_add] at hwalk
  have hmin : min k (min k q + c) = min k (q + c) := by omega
  apply Fin.ext
  dsimp only [pcVertexIdx]
  rw [hmin, ← hwalk]

theorem pcWidth9Step_invariant {k m L : ℕ} (inst : LayeredPC k m) (hm : 0 < m)
    (causal : Bool) (s : StepKind) (st : Fin ((k + 1) * m + 1) → ℝ × ℝ)
    (c q t : ℕ) (hc : 1 ≤ c) (ht : t < L)
    (hRange : ∀ i, 0 ≤ (st i).1 ∧ (st i).1 ≤ (((k + 1) * m + 1 : ℕ) : ℝ))
    (hErr : ∀ i, |(st i).1 - pcWidth9Key k m (pcIdealTarget inst hm c q i)| ≤
      (t : ℝ) / (4 * (max 1 L : ℝ))) :
    let γ : ℝ := (pcGamma k m L : ℝ)
    let st' := pcWidth9Step γ causal s st
    let cq' := scheduleStepState (c, q) s
    (∀ i, 0 ≤ (st' i).1 ∧ (st' i).1 ≤ (((k + 1) * m + 1 : ℕ) : ℝ)) ∧
    (∀ i, |(st' i).1 - pcWidth9Key k m (pcIdealTarget inst hm cq'.1 cq'.2 i)| ≤
      ((t + 1 : ℕ) : ℝ) / (4 * (max 1 L : ℝ))) := by
  intro γ st' cq'
  have hmax1 : (1 : ℝ) ≤ (max 1 L : ℝ) := by exact_mod_cast (le_max_left 1 L)
  have hL_le : (L : ℝ) ≤ (max 1 L : ℝ) := by exact_mod_cast (le_max_right 1 L)
  have hden_pos : (0 : ℝ) < 4 * (max 1 L : ℝ) := by linarith
  have ht_le_quarter : (t : ℝ) / (4 * (max 1 L : ℝ)) ≤ (1 : ℝ) / 4 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
    have htR : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.le_of_lt ht)
    nlinarith
  let keys : Fin ((k + 1) * m + 1) → Fin 3 → ℝ := fun j => pcQuadKey γ (pcWidth9Key k m j)
  let vals : Fin ((k + 1) * m + 1) → Fin 2 → ℝ := fun j => ![(st j).1, (st j).2]
  have hupd_range : ∀ i : Fin ((k + 1) * m + 1),
      0 ≤ (tiledSummary (pcQuadQuery γ (st i).1 (st i).2) keys vals (visibleSet causal i)).normalize 0 ∧
      (tiledSummary (pcQuadQuery γ (st i).1 (st i).2) keys vals (visibleSet causal i)).normalize 0 ≤
        (((k + 1) * m + 1 : ℕ) : ℝ) := by
    intro i
    unfold tiledSummary TiledSummary.normalize
    dsimp only
    exact weighted_avg_mem_Icc (visibleSet causal i)
      ⟨pcIdealTarget inst hm c q i, pcIdealTarget_mem_visible inst hm hc q causal i⟩
      (fun j => Real.exp (∑ a : Fin 3, pcQuadQuery γ (st i).1 (st i).2 a * keys j a))
      (fun j => vals j 0)
      (fun _ _ => Real.exp_pos _) 0 (((k + 1) * m + 1 : ℕ) : ℝ)
      (fun j _ => by simpa [vals] using hRange j)
  have hupd_err : ∀ i : Fin ((k + 1) * m + 1),
      |(tiledSummary (pcQuadQuery γ (st i).1 (st i).2) keys vals (visibleSet causal i)).normalize 0 -
        (st (pcIdealTarget inst hm c q i)).1| ≤ 1 / (4 * (max 1 L : ℝ)) := by
    intro i
    let jStar := pcIdealTarget inst hm c q i
    have hjStar : jStar ∈ visibleSet causal i := pcIdealTarget_mem_visible inst hm hc q causal i
    have hnear : |(st i).1 - pcWidth9Key k m jStar| ≤ (1 : ℝ) / 4 :=
      le_trans (hErr i) ht_le_quarter
    have hpeak := pcQuad_tiledSummary_error γ (st i).1 (st i).2 (pcWidth9Key k m) vals
      (visibleSet causal i) jStar hjStar 0 hnear
      (fun j hj => pcWidth9Key_sep hm j jStar (Finset.mem_erase.mp hj).1)
      (((k + 1) * m + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
      (fun j _ => by
        dsimp only [vals, Matrix.cons_val_zero]
        have h1 := hRange j; have h2 := hRange jStar
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
    have hcard : ((visibleSet causal i).card - 1 : ℕ) ≤ (k + 1) * m + 1 := by
      have hle : (visibleSet causal i).card ≤ (k + 1) * m + 1 := by
        simpa using Finset.card_le_univ (visibleSet causal i)
      omega
    have hcardR : (((visibleSet causal i).card - 1 : ℕ) : ℝ) ≤ (((k + 1) * m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have hN_pos : (0 : ℝ) < (((k + 1) * m + 1 : ℕ) : ℝ) := by positivity
    have hexp := pcGamma_exp_bound k m L
    have hexp_nn : 0 ≤ Real.exp (-(γ ^ 2) / 2) := le_of_lt (Real.exp_pos _)
    have hstep : (((visibleSet causal i).card - 1 : ℕ) : ℝ) * (((k + 1) * m + 1 : ℕ) : ℝ) *
        Real.exp (-(γ ^ 2) / 2) ≤ 1 / (4 * (max 1 L : ℝ)) := by
      calc (((visibleSet causal i).card - 1 : ℕ) : ℝ) * (((k + 1) * m + 1 : ℕ) : ℝ) *
            Real.exp (-(γ ^ 2) / 2)
          ≤ ((((k + 1) * m + 1 : ℕ) : ℝ) * (((k + 1) * m + 1 : ℕ) : ℝ)) *
            (1 / (4 * (max 1 L : ℝ) * (((k + 1) * m + 1 : ℕ) : ℝ) ^ 2)) := by
            have hmul1 : (((visibleSet causal i).card - 1 : ℕ) : ℝ) * (((k + 1) * m + 1 : ℕ) : ℝ) ≤
                (((k + 1) * m + 1 : ℕ) : ℝ) * (((k + 1) * m + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hcardR (le_of_lt hN_pos)
            exact mul_le_mul hmul1 hexp hexp_nn (by positivity)
        _ = 1 / (4 * (max 1 L : ℝ)) := by
            have hN2 : ((((k + 1) * m + 1 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
            field_simp [ne_of_gt hden_pos, hN2]
    exact le_trans hpeak hstep
  have hadd_bound : 1 / (4 * (max 1 L : ℝ)) + (t : ℝ) / (4 * (max 1 L : ℝ)) =
      ((t + 1 : ℕ) : ℝ) / (4 * (max 1 L : ℝ)) := by
    push_cast; ring
  have hmono_bound : (t : ℝ) / (4 * (max 1 L : ℝ)) ≤ ((t + 1 : ℕ) : ℝ) / (4 * (max 1 L : ℝ)) := by
    rw [div_le_div_iff₀ hden_pos hden_pos]; push_cast; nlinarith
  constructor
  · intro i
    dsimp only [st', pcWidth9Step]
    cases hs : s.isRefresh
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hq : i.val = (k + 1) * m
      · simp only [hq, ↓reduceIte]; exact hupd_range i
      · simp only [hq, ↓reduceIte]; exact hRange i
    · simp only [↓reduceIte]; exact hupd_range i
  · intro i
    dsimp only [st', cq', pcWidth9Step, scheduleStepState]
    cases hs : s.isRefresh
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hq : i.val = (k + 1) * m
      · simp only [hq, ↓reduceIte]
        have hnotlt : ¬ i.val < (k + 1) * m := by omega
        rw [← pcIdealTarget_comp_query inst hm c c q i hnotlt]
        have h1 := hupd_err i
        have h2 := hErr (pcIdealTarget inst hm c q i)
        have htri := abs_sub_le
          ((tiledSummary (pcQuadQuery γ (st i).1 (st i).2) keys vals (visibleSet causal i)).normalize 0)
          (st (pcIdealTarget inst hm c q i)).1
          (pcWidth9Key k m (pcIdealTarget inst hm c q (pcIdealTarget inst hm c q i)))
        linarith
      · simp only [hq, ↓reduceIte]
        have hilt : i.val < (k + 1) * m := by omega
        have heq : pcIdealTarget inst hm c (q + c) i = pcIdealTarget inst hm c q i := by
          simp [pcIdealTarget, hilt]
        rw [heq]
        exact le_trans (hErr i) hmono_bound
    · simp only [↓reduceIte]
      by_cases hilt : i.val < (k + 1) * m
      · rw [← pcIdealTarget_comp_edge inst hm c q i hilt]
        have h1 := hupd_err i
        have h2 := hErr (pcIdealTarget inst hm c q i)
        have htri := abs_sub_le
          ((tiledSummary (pcQuadQuery γ (st i).1 (st i).2) keys vals (visibleSet causal i)).normalize 0)
          (st (pcIdealTarget inst hm c q i)).1
          (pcWidth9Key k m (pcIdealTarget inst hm c q (pcIdealTarget inst hm c q i)))
        linarith
      · rw [← pcIdealTarget_comp_query inst hm c (2 * c) q i hilt]
        have h1 := hupd_err i
        have h2 := hErr (pcIdealTarget inst hm c q i)
        have htri := abs_sub_le
          ((tiledSummary (pcQuadQuery γ (st i).1 (st i).2) keys vals (visibleSet causal i)).normalize 0)
          (st (pcIdealTarget inst hm c q i)).1
          (pcWidth9Key k m (pcIdealTarget inst hm c q (pcIdealTarget inst hm c q i)))
        linarith

private theorem pcWidth9_foldl_invariant {k m L : ℕ} (inst : LayeredPC k m) (hm : 0 < m)
    (causal : Bool) :
    ∀ (τ : Schedule) (st : Fin ((k + 1) * m + 1) → ℝ × ℝ) (c q t : ℕ),
      1 ≤ c → t + τ.length ≤ L →
      (∀ i, 0 ≤ (st i).1 ∧ (st i).1 ≤ (((k + 1) * m + 1 : ℕ) : ℝ)) →
      (∀ i, |(st i).1 - pcWidth9Key k m (pcIdealTarget inst hm c q i)| ≤
        (t : ℝ) / (4 * (max 1 L : ℝ))) →
      let stF := τ.foldl (fun s knd => pcWidth9Step (pcGamma k m L : ℝ) causal knd s) st
      let cqF := τ.foldl scheduleStepState (c, q)
      ∀ i, |(stF i).1 - pcWidth9Key k m (pcIdealTarget inst hm cqF.1 cqF.2 i)| ≤
        ((t + τ.length : ℕ) : ℝ) / (4 * (max 1 L : ℝ))
  | [], st, c, q, t, _, _, _, hErr => by
    simpa using hErr
  | s :: τ, st, c, q, t, hc, hlen, hRange, hErr => by
    simp only [List.length_cons] at hlen ⊢
    have ht : t < L := by omega
    have hstep := pcWidth9Step_invariant inst hm causal s st c q t hc ht hRange hErr
    have hc' : 1 ≤ (scheduleStepState (c, q) s).1 := by
      unfold scheduleStepState; split_ifs <;> omega
    have hih := pcWidth9_foldl_invariant inst hm causal τ
      (pcWidth9Step (pcGamma k m L : ℝ) causal s st)
      (scheduleStepState (c, q) s).1 (scheduleStepState (c, q) s).2 (t + 1)
      hc' (by omega) hstep.1 hstep.2
    have hadd : t + 1 + τ.length = t + (τ.length + 1) := by omega
    rw [hadd] at hih
    simpa [List.foldl_cons] using hih

/-- **Main Theorem 4(a) (`MainTheorem4Spec` clause 1):** For ALL `k ≥ 1`, `m ≥ 1`, ALL
`inst : LayeredPC k m`, ALL schedules `σ` with `k ≤ K_cap σ`, and BOTH `causal = true`
(reverse-causal) and `causal = false` (bidirectional), the explicit zero-`encode` width-9
single-head tiled-softmax network `pcWidth9QueryOut` recovers `k * m + inst.answer` within `≤ 1/4`. -/
theorem pcWidth9QueryOut_exact (k m : ℕ) (inst : LayeredPC k m) (σ : Schedule) (causal : Bool)
    (_hk : 1 ≤ k) (hm : 1 ≤ m) (hcap : k ≤ K_cap σ) :
    |pcWidth9QueryOut k m inst σ causal - ((k * m + inst.answer.val : ℕ) : ℝ)| ≤ (1 : ℝ) / 4 := by
  have hm0 : 0 < m := hm
  let init : Fin ((k + 1) * m + 1) → ℝ × ℝ := fun i => let y := pcWidth9InitY inst i; (y, y * y)
  have hRange0 : ∀ i, 0 ≤ (init i).1 ∧ (init i).1 ≤ (((k + 1) * m + 1 : ℕ) : ℝ) := by
    intro i
    dsimp only [init]
    rw [pcWidth9InitY_eq_ideal inst hm0 i]
    unfold pcIdealTarget
    split_ifs
    · rw [pcWidth9Key_vertex hm0]
      constructor
      · exact Nat.cast_nonneg _
      · have hle : min k (k - i.val / m + 1) * m +
            (pcWalk inst (k - i.val / m) ⟨i.val % m, Nat.mod_lt i.val hm0⟩ 1).val ≤ (k + 1) * m + 1 := by
          have h1 : min k (k - i.val / m + 1) * m ≤ k * m :=
            Nat.mul_le_mul_right m (Nat.min_le_left _ _)
          have h2 := (pcWalk inst (k - i.val / m) ⟨i.val % m, Nat.mod_lt i.val hm0⟩ 1).isLt
          have h3 : k * m + m = (k + 1) * m := by ring
          omega
        exact_mod_cast hle
    · rw [pcWidth9Key_vertex hm0]
      constructor
      · exact Nat.cast_nonneg _
      · have hle : min k 0 * m + (pcWalk inst 0 inst.u0 0).val ≤ (k + 1) * m + 1 := by
          have h2 := (pcWalk inst 0 inst.u0 0).isLt
          have h3 : k * m + m = (k + 1) * m := by ring
          simp only [Nat.min_zero, Nat.zero_mul, Nat.zero_add]
          nlinarith
        exact_mod_cast hle
  have hErr0 : ∀ i, |(init i).1 - pcWidth9Key k m (pcIdealTarget inst hm0 1 0 i)| ≤
      ((0 : ℕ) : ℝ) / (4 * (max 1 σ.length : ℝ)) := by
    intro i
    dsimp only [init]
    rw [pcWidth9InitY_eq_ideal inst hm0 i, sub_self, abs_zero, Nat.cast_zero, zero_div]
  have hfold := pcWidth9_foldl_invariant (L := σ.length) inst hm0 causal σ init 1 0 0 (le_refl 1) (by omega) hRange0 hErr0
    ⟨(k + 1) * m, Nat.lt_succ_self _⟩
  have hq_ge : k ≤ (σ.foldl scheduleStepState (1, 0)).2 := by
    change k ≤ scheduleHorizon σ
    rw [scheduleHorizon_eq_K_cap]
    exact hcap
  have hkey_ans : pcWidth9Key k m (pcIdealTarget inst hm0
      (σ.foldl scheduleStepState (1, 0)).1 (σ.foldl scheduleStepState (1, 0)).2
      ⟨(k + 1) * m, Nat.lt_succ_self _⟩) = ((k * m + inst.answer.val : ℕ) : ℝ) := by
    unfold pcIdealTarget
    simp only [lt_irrefl, ↓reduceIte]
    rw [pcWidth9Key_vertex hm0, Nat.min_eq_left hq_ge, pcWalk_zero_ge inst hq_ge]
  rw [hkey_ans] at hfold
  have hmax_pos : (0 : ℝ) < 4 * (max 1 σ.length : ℝ) := by
    have h1 : (1 : ℝ) ≤ (max 1 σ.length : ℝ) := by exact_mod_cast (le_max_left 1 σ.length)
    linarith
  have hlen_le : ((0 + σ.length : ℕ) : ℝ) / (4 * (max 1 σ.length : ℝ)) ≤ (1 : ℝ) / 4 := by
    rw [Nat.zero_add, div_le_div_iff₀ hmax_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 : (σ.length : ℝ) ≤ (max 1 σ.length : ℝ) := by exact_mod_cast (le_max_right 1 σ.length)
    nlinarith
  exact le_trans hfold hlen_le

private def nv1FlipInst : LayeredPC 7 2 where
  funcs _ v := ⟨(v.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
  u0 := ⟨0, by decide⟩

/-- Concrete **`NV1`** witnesses: `K_cap [R,R,F] = 7`, `K_cap [R,F,R] = 5`, `K_cap [F,R,R] = 4`,
and explicit non-constant `causal = true` width-9 tiled-softmax witness on `LayeredPC 7 2`
(`inst.answer = 1 ≠ 0 = inst.u0`). -/
theorem nv1_witness :
    K_cap [StepKind.R, StepKind.R, StepKind.F] = 7 ∧
    K_cap [StepKind.R, StepKind.F, StepKind.R] = 5 ∧
    K_cap [StepKind.F, StepKind.R, StepKind.R] = 4 ∧
    ∃ inst : LayeredPC 7 2,
      inst.answer ≠ inst.u0 ∧
      |pcWidth9QueryOut 7 2 inst [StepKind.R, StepKind.R, StepKind.F] true -
        ((7 * 2 + inst.answer.val : ℕ) : ℝ)| ≤ (1 : ℝ) / 4 := by
  have h1 : K_cap [StepKind.R, StepKind.R, StepKind.F] = 7 := by decide
  have h2 : K_cap [StepKind.R, StepKind.F, StepKind.R] = 5 := by decide
  have h3 : K_cap [StepKind.F, StepKind.R, StepKind.R] = 4 := by decide
  have hne : nv1FlipInst.answer ≠ nv1FlipInst.u0 := by decide
  refine ⟨h1, h2, h3, nv1FlipInst, hne, ?_⟩
  exact pcWidth9QueryOut_exact 7 2 nv1FlipInst
    [StepKind.R, StepKind.R, StepKind.F] true (by decide) (by decide) (by rw [h1])

/-! ### 5. Main Theorem 4(b): Explicit `causal = true` `CausalFLT(T + 1)` & `DecoderCoT(L, C)` on `T-FuncComp` + `NV5` -/

theorem fcBase_mono {m : ℕ} {ns : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b) :
    fcBase m ns a ≤ fcBase m ns b := by
  induction hab with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (Nat.le_add_right _ _)

theorem funcCompDom_mono {m : ℕ} {ns : ℕ → ℕ} (hns : ∀ j, 1 ≤ ns j) {a b : ℕ} (hab : a ≤ b) :
    funcCompDom m ns a ≤ funcCompDom m ns b := by
  induction hab with
  | refl => exact le_refl _
  | @step d _ ih =>
    calc funcCompDom m ns a ≤ funcCompDom m ns d := ih
      _ = 1 * funcCompDom m ns d := (Nat.one_mul _).symm
      _ ≤ ns d * funcCompDom m ns d := Nat.mul_le_mul_right _ (hns d)

theorem fcTableToks_length {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ T), (fcTableToks inst ℓ hℓ).length = fcBase m ns ℓ
  | 0, _ => rfl
  | ℓ + 1, hℓ => by
    simp only [fcTableToks, fcBase, List.length_append, List.length_map, List.length_finRange,
      fcTableToks_length inst ℓ (Nat.le_of_succ_le hℓ)]
    omega

theorem fcPromptToks_length {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) :
    (fcPromptToks inst).length = fcBase m ns T + 2 := by
  simp [fcPromptToks, fcTableToks_length]

theorem fcTableToks_key_nat {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ T) (p : ℝ × ℝ), p ∈ fcTableToks inst ℓ hℓ →
      ∃ k : ℕ, k < fcBase m ns ℓ ∧ p.1 = (k : ℝ)
  | 0, _, _, hp => by simp [fcTableToks] at hp
  | ℓ + 1, hℓ, p, hp => by
    simp only [fcTableToks, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨idx, _, rfl⟩ | hp'
    · exact ⟨fcBase m ns ℓ + idx.val, by simp [fcBase, idx.isLt], rfl⟩
    · rcases fcTableToks_key_nat inst ℓ (Nat.le_of_succ_le hℓ) p hp' with ⟨k, hk, hpk⟩
      exact ⟨k, lt_of_lt_of_le hk (Nat.le_add_right _ _), hpk⟩

theorem fcTableToks_val_le {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ T) (p : ℝ × ℝ), p ∈ fcTableToks inst ℓ hℓ →
      0 ≤ p.2 ∧ p.2 ≤ (fcBase m ns ℓ : ℝ)
  | 0, _, _, hp => by simp [fcTableToks] at hp
  | ℓ + 1, hℓ, p, hp => by
    simp only [fcTableToks, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨idx, _, rfl⟩ | hp'
    · refine ⟨Nat.cast_nonneg _, ?_⟩
      have hlt : (inst.zf ⟨ℓ, hℓ⟩ idx).val < funcCompDom m ns ℓ := (inst.zf ⟨ℓ, hℓ⟩ idx).isLt
      have hle : (inst.zf ⟨ℓ, hℓ⟩ idx).val ≤ fcBase m ns (ℓ + 1) := by
        dsimp only [fcBase]; omega
      dsimp only
      exact_mod_cast hle
    · rcases fcTableToks_val_le inst ℓ (Nat.le_of_succ_le hℓ) p hp' with ⟨h0, h1⟩
      refine ⟨h0, le_trans h1 ?_⟩
      exact_mod_cast (Nat.le_add_right (fcBase m ns ℓ) (funcCompDom m ns ℓ))

theorem fcTableToks_keys_nodup {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ T), ((fcTableToks inst ℓ hℓ).map Prod.fst).Nodup
  | 0, _ => by simp [fcTableToks]
  | ℓ + 1, hℓ => by
    simp only [fcTableToks, List.map_append, List.map_map]
    rw [List.nodup_append]
    refine ⟨?_, fcTableToks_keys_nodup inst ℓ (Nat.le_of_succ_le hℓ), ?_⟩
    · refine (List.nodup_finRange (funcCompDom m ns ℓ)).map ?_
      intro i j hij
      dsimp only [Function.comp_apply] at hij
      have hnat : fcBase m ns ℓ + i.val = fcBase m ns ℓ + j.val := Nat.cast_injective hij
      exact Fin.ext (by omega)
    · intro a ha1 b ha2 hab
      simp only [List.mem_map, Function.comp_apply] at ha1 ha2
      rcases ha1 with ⟨idx, _, hidx⟩
      rcases ha2 with ⟨p, hp, hpb⟩
      rcases fcTableToks_key_nat inst ℓ (Nat.le_of_succ_le hℓ) p hp with ⟨k, hk, hpk⟩
      have hEq : (k : ℝ) = ((fcBase m ns ℓ + idx.val : ℕ) : ℝ) := by
        rw [← hpk, hpb, ← hab, ← hidx]
      have hnat : k = fcBase m ns ℓ + idx.val := Nat.cast_injective hEq
      omega

theorem fcPromptToks_keys_nodup {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) :
    ((fcPromptToks inst).map Prod.fst).Nodup := by
  simp only [fcPromptToks, List.map_append, List.map_cons, List.map_nil]
  rw [List.nodup_append]
  refine ⟨fcTableToks_keys_nodup inst T (le_refl T), ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true]
    intro heq
    have hnn : (0 : ℝ) ≤ ((fcBase m ns T : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · intro a ha1 b ha2 hab
    simp only [List.mem_map] at ha1
    rcases ha1 with ⟨p, hp, hpa⟩
    rcases fcTableToks_key_nat inst T (le_refl T) p hp with ⟨k, hk, hpk⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2
    have hka : (k : ℝ) = b := by rw [← hpk, hpa, hab]
    rcases ha2 with rfl | rfl
    · have hnat : k = fcBase m ns T := Nat.cast_injective hka
      omega
    · have hnn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      linarith

theorem fcPromptToks_key_int {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns)
    (p : ℝ × ℝ) (hp : p ∈ fcPromptToks inst) : ∃ z : ℤ, p.1 = (z : ℝ) := by
  simp only [fcPromptToks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h1 | rfl | rfl
  · rcases fcTableToks_key_nat inst T (le_refl T) p h1 with ⟨k, _, hpk⟩
    exact ⟨(k : ℤ), by simpa using hpk⟩
  · exact ⟨(fcBase m ns T : ℤ), by simp⟩
  · exact ⟨-1, by simp⟩

theorem fcPromptToks_key_sep {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns)
    (j₁ j₂ : Fin (fcPromptToks inst).length) (hne : j₁ ≠ j₂) :
    (1 : ℝ) ≤ |((fcPromptToks inst).get j₁).1 - ((fcPromptToks inst).get j₂).1| := by
  have hnodup := List.nodup_iff_injective_get.mp (fcPromptToks_keys_nodup inst)
  have hne_key : ((fcPromptToks inst).get j₁).1 ≠ ((fcPromptToks inst).get j₂).1 := by
    intro heq
    have hfin : (⟨j₁.val, by simp [j₁.isLt]⟩ : Fin ((fcPromptToks inst).map Prod.fst).length) =
        ⟨j₂.val, by simp [j₂.isLt]⟩ := hnodup (by simpa using heq)
    have hval : j₁.val = j₂.val :=
      congrArg (fun x : Fin ((fcPromptToks inst).map Prod.fst).length => x.val) hfin
    exact hne (Fin.ext hval)
  rcases fcPromptToks_key_int inst _ (List.get_mem _ j₁) with ⟨z₁, hz₁⟩
  rcases fcPromptToks_key_int inst _ (List.get_mem _ j₂) with ⟨z₂, hz₂⟩
  rw [hz₁, hz₂] at hne_key ⊢
  have hne_z : z₁ ≠ z₂ := fun h => hne_key (by rw [h])
  rcases lt_or_gt_of_ne hne_z with hlt | hgt
  · have : (z₁ : ℝ) + 1 ≤ (z₂ : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; linarith
  · have : (z₂ : ℝ) + 1 ≤ (z₁ : ℝ) := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]; linarith

theorem fcWProd_pos {ns : ℕ → ℕ} : ∀ {k : ℕ}, (∀ j < k, 0 < ns j) → 0 < fcWProd ns k
  | 0, _ => Nat.one_pos
  | k + 1, h =>
    Nat.mul_pos (h k (Nat.lt_succ_self k)) (fcWProd_pos (fun j hj => h j (Nat.lt_succ_of_lt hj)))

theorem fcWProd_dvd_of_le {ns : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b) :
    fcWProd ns a ∣ fcWProd ns b := by
  induction hab with
  | refl => exact dvd_refl _
  | step _ ih => exact dvd_mul_of_dvd_right ih _

theorem fcWProd_le_funcCompDom {m : ℕ} (hm : 1 ≤ m) (ns : ℕ → ℕ) :
    ∀ k : ℕ, fcWProd ns k ≤ funcCompDom m ns k
  | 0 => hm
  | k + 1 => Nat.mul_le_mul_left (ns k) (fcWProd_le_funcCompDom hm ns k)

theorem fcEncodeWAux_lt {T : ℕ} {ns : ℕ → ℕ} (w : (j : Fin (T - 1)) → Fin (ns j.val)) :
    ∀ (k : ℕ) (hk : k ≤ T - 1), fcEncodeWAux T ns w k hk < fcWProd ns k
  | 0, _ => Nat.zero_lt_one
  | k + 1, hk => by
    have h1 := fcEncodeWAux_lt w k (Nat.le_of_succ_le hk)
    have h2 := (w ⟨k, hk⟩).isLt
    calc (w ⟨k, hk⟩).val * fcWProd ns k + fcEncodeWAux T ns w k (Nat.le_of_succ_le hk)
        < (w ⟨k, hk⟩).val * fcWProd ns k + fcWProd ns k := Nat.add_lt_add_left h1 _
      _ = ((w ⟨k, hk⟩).val + 1) * fcWProd ns k := by rw [Nat.succ_mul]
      _ ≤ ns k * fcWProd ns k := Nat.mul_le_mul_right _ h2

theorem fcEncodeW_lt_fcBase {T m : ℕ} {ns : ℕ → ℕ} (hT : 1 ≤ T) (inst : FuncCompInst T m ns) :
    fcEncodeW inst < fcBase m ns T := by
  have hm : 1 ≤ m := by
    have hz0 := inst.z0.isLt
    dsimp only [funcCompDom] at hz0
    omega
  have h1 : fcEncodeW inst < fcWProd ns (T - 1) := fcEncodeWAux_lt inst.w (T - 1) (le_refl _)
  have h2 : fcWProd ns (T - 1) ≤ funcCompDom m ns (T - 1) := fcWProd_le_funcCompDom hm ns (T - 1)
  have h3 : funcCompDom m ns (T - 1) ≤ fcBase m ns T := by
    cases T with
    | zero => omega
    | succ r => exact Nat.le_add_left _ _
  exact lt_of_lt_of_le h1 (le_trans h2 h3)

theorem fcDecodeW_fcEncodeWAux {T : ℕ} {ns : ℕ → ℕ} (w : (j : Fin (T - 1)) → Fin (ns j.val)) :
    ∀ (k : ℕ) (hk : k ≤ T - 1) (r : ℕ) (hr : r < k),
      fcDecodeW ns (fcEncodeWAux T ns w k hk) r = (w ⟨r, lt_of_lt_of_le hr hk⟩).val
  | 0, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | k + 1, hk, r, hr => by
    unfold fcDecodeW fcEncodeWAux
    have hpos_r : 0 < fcWProd ns r :=
      fcWProd_pos (fun j hj => Nat.lt_of_le_of_lt (Nat.zero_le _)
        (w ⟨j, lt_of_lt_of_le (lt_trans hj hr) hk⟩).isLt)
    by_cases hrk : r = k
    · subst hrk
      have hacc : fcEncodeWAux T ns w r (Nat.le_of_succ_le hk) < fcWProd ns r :=
        fcEncodeWAux_lt w r (Nat.le_of_succ_le hk)
      have hdiv : ((w ⟨r, hk⟩).val * fcWProd ns r + fcEncodeWAux T ns w r (Nat.le_of_succ_le hk)) /
          fcWProd ns r = (w ⟨r, hk⟩).val := by
        rw [mul_comm (w ⟨r, hk⟩).val (fcWProd ns r), Nat.mul_add_div hpos_r,
          Nat.div_eq_of_lt hacc, Nat.add_zero]
      rw [hdiv, Nat.mod_eq_of_lt (w ⟨r, hk⟩).isLt]
    · have hrlt : r < k := by omega
      rcases fcWProd_dvd_of_le (ns := ns) (Nat.succ_le_of_lt hrlt) with ⟨q, hq⟩
      have hfac : (w ⟨k, hk⟩).val * fcWProd ns k = fcWProd ns r * ((w ⟨k, hk⟩).val * q * ns r) := by
        rw [hq, fcWProd]
        ring
      rw [hfac, Nat.mul_add_div hpos_r]
      have hmod_mul : ((w ⟨k, hk⟩).val * q * ns r +
          fcEncodeWAux T ns w k (Nat.le_of_succ_le hk) / fcWProd ns r) % ns r =
          (fcEncodeWAux T ns w k (Nat.le_of_succ_le hk) / fcWProd ns r) % ns r := by
        rw [mul_comm ((w ⟨k, hk⟩).val * q) (ns r), Nat.mul_add_mod]
      rw [hmod_mul]
      exact fcDecodeW_fcEncodeWAux w k (Nat.le_of_succ_le hk) r hrlt

theorem fcDecodeW_fcEncodeW {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns)
    (r : ℕ) (hr : r < T - 1) :
    fcDecodeW ns (fcEncodeW inst) r = (inst.w ⟨r, hr⟩).val :=
  fcDecodeW_fcEncodeWAux inst.w (T - 1) (le_refl _) r hr

theorem fcPromptToks_val_bound {T m : ℕ} {ns : ℕ → ℕ} (hT : 1 ≤ T) (inst : FuncCompInst T m ns)
    (j : Fin (fcPromptToks inst).length) :
    0 ≤ ((fcPromptToks inst).get j).2 ∧
      ((fcPromptToks inst).get j).2 ≤ ((fcPromptToks inst).length : ℝ) := by
  have hmem := List.get_mem (fcPromptToks inst) j
  rw [fcPromptToks_length]
  generalize (fcPromptToks inst).get j = p at hmem ⊢
  simp only [fcPromptToks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h1 | rfl | rfl
  · rcases fcTableToks_val_le inst T (le_refl T) p h1 with ⟨h0, hle⟩
    refine ⟨h0, le_trans hle ?_⟩
    exact_mod_cast (Nat.le_add_right (fcBase m ns T) 2)
  · refine ⟨Nat.cast_nonneg _, ?_⟩
    have hlt : inst.z0.val < fcBase m ns 1 := by simpa [fcBase, funcCompDom] using inst.z0.isLt
    have hmono : fcBase m ns 1 ≤ fcBase m ns T := fcBase_mono hT
    dsimp only
    exact_mod_cast (show inst.z0.val ≤ fcBase m ns T + 2 by omega)
  · refine ⟨Nat.cast_nonneg _, ?_⟩
    have hwlt : fcEncodeW inst < fcBase m ns T := fcEncodeW_lt_fcBase hT inst
    dsimp only
    exact_mod_cast (show fcEncodeW inst ≤ fcBase m ns T + 2 by omega)

theorem fcTableToks_mem_entry {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ T) (ℓ₀ : ℕ) (h0 : ℓ₀ < ℓ) (idx : Fin (funcCompDom m ns ℓ₀)),
      (((fcBase m ns ℓ₀ + idx.val : ℕ) : ℝ), ((inst.zf ⟨ℓ₀, lt_of_lt_of_le h0 hℓ⟩ idx).val : ℝ)) ∈
        fcTableToks inst ℓ hℓ
  | 0, _, _, h0, _ => absurd h0 (Nat.not_lt_zero _)
  | ℓ + 1, hℓ, ℓ₀, h0, idx => by
    simp only [fcTableToks, List.mem_append, List.mem_map]
    by_cases heq : ℓ₀ = ℓ
    · subst heq
      left
      exact ⟨idx, List.mem_finRange idx, rfl⟩
    · right
      exact fcTableToks_mem_entry inst ℓ (Nat.le_of_succ_le hℓ) ℓ₀ (by omega) idx

theorem fcPromptToks_exists_table {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns)
    (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ < T) (idx : Fin (funcCompDom m ns ℓ₀)) :
    ∃ j : Fin (fcPromptToks inst).length, j.val < fcBase m ns T ∧
      (fcPromptToks inst).get j =
        (((fcBase m ns ℓ₀ + idx.val : ℕ) : ℝ), ((inst.zf ⟨ℓ₀, hℓ₀⟩ idx).val : ℝ)) := by
  rcases List.mem_iff_get.mp (fcTableToks_mem_entry inst T (le_refl T) ℓ₀ hℓ₀ idx) with ⟨i, hi⟩
  have hilt : i.val < fcBase m ns T := by
    have h1 := i.isLt
    have h2 := fcTableToks_length inst T (le_refl T)
    omega
  refine ⟨⟨i.val, by rw [fcPromptToks_length]; omega⟩, hilt, ?_⟩
  change (fcTableToks inst T (le_refl T) ++ _)[i.val]'(by rw [← fcPromptToks, fcPromptToks_length]; omega) = _
  rw [List.getElem_append_left i.isLt]
  exact hi

theorem fcPromptToks_get_z0 {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) :
    ∃ j : Fin (fcPromptToks inst).length, j.val = fcBase m ns T ∧
      (fcPromptToks inst).get j = (((fcBase m ns T : ℕ) : ℝ), (inst.z0.val : ℝ)) := by
  refine ⟨⟨fcBase m ns T, by rw [fcPromptToks_length]; omega⟩, rfl, ?_⟩
  have hlen : (fcTableToks inst T (le_refl T)).length = fcBase m ns T := fcTableToks_length inst T (le_refl T)
  change (fcTableToks inst T (le_refl T) ++
    [(((fcBase m ns T : ℕ) : ℝ), (inst.z0.val : ℝ)), (-1, (fcEncodeW inst : ℝ))])[fcBase m ns T]'(by
    rw [List.length_append, hlen]; simp) = _
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

theorem fcPromptToks_get_w {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) :
    ∃ j : Fin (fcPromptToks inst).length, j.val = fcBase m ns T + 1 ∧
      (fcPromptToks inst).get j = (-1, (fcEncodeW inst : ℝ)) := by
  refine ⟨⟨fcBase m ns T + 1, by rw [fcPromptToks_length]; omega⟩, rfl, ?_⟩
  have hlen : (fcTableToks inst T (le_refl T)).length = fcBase m ns T := fcTableToks_length inst T (le_refl T)
  change (fcTableToks inst T (le_refl T) ++
    [(((fcBase m ns T : ℕ) : ℝ), (inst.z0.val : ℝ)), (-1, (fcEncodeW inst : ℝ))])[fcBase m ns T + 1]'(by
    rw [List.length_append, hlen]; simp) = _
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

theorem fcPrefill1Toks_length {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) (z0Val : ℕ) :
    (fcPrefill1Toks inst z0Val).length = fcBase m ns T + 2 := by
  simp [fcPrefill1Toks, fcTableToks_length]

theorem fcPrefill1Toks_map_fst {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) (z0Val : ℕ) :
    (fcPrefill1Toks inst z0Val).map Prod.fst = (fcPromptToks inst).map Prod.fst := by
  simp [fcPrefill1Toks, fcPromptToks]

theorem fcPrefill1Toks_key_sep {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) (z0Val : ℕ)
    (j₁ j₂ : Fin (fcPrefill1Toks inst z0Val).length) (hne : j₁ ≠ j₂) :
    (1 : ℝ) ≤ |((fcPrefill1Toks inst z0Val).get j₁).1 - ((fcPrefill1Toks inst z0Val).get j₂).1| := by
  have hlen : (fcPrefill1Toks inst z0Val).length = (fcPromptToks inst).length := by
    rw [fcPrefill1Toks_length, fcPromptToks_length]
  have hfst : ∀ j : Fin (fcPrefill1Toks inst z0Val).length,
      ((fcPrefill1Toks inst z0Val).get j).1 = ((fcPromptToks inst).get (j.cast hlen)).1 := by
    intro j
    have h1 : ((fcPrefill1Toks inst z0Val).map Prod.fst)[j.val]'(by simp [j.isLt]) =
        ((fcPromptToks inst).map Prod.fst)[j.val]'(by simp [← hlen, j.isLt]) := by
      simp only [fcPrefill1Toks_map_fst]
    simpa [List.get_eq_getElem] using h1
  rw [hfst j₁, hfst j₂]
  exact fcPromptToks_key_sep inst (j₁.cast hlen) (j₂.cast hlen)
    (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))

theorem fcPrefill1Toks_val_bound {T m : ℕ} {ns : ℕ → ℕ} (hT : 1 ≤ T)
    (inst : FuncCompInst T m ns) (z0Val : ℕ) (hz0 : z0Val ≤ fcBase m ns T + 2)
    (j : Fin (fcPrefill1Toks inst z0Val).length) :
    0 ≤ ((fcPrefill1Toks inst z0Val).get j).2 ∧
      ((fcPrefill1Toks inst z0Val).get j).2 ≤ ((fcPrefill1Toks inst z0Val).length : ℝ) := by
  have hmem := List.get_mem (fcPrefill1Toks inst z0Val) j
  rw [fcPrefill1Toks_length]
  generalize (fcPrefill1Toks inst z0Val).get j = p at hmem ⊢
  simp only [fcPrefill1Toks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h1 | rfl | rfl
  · rcases fcTableToks_val_le inst T (le_refl T) p h1 with ⟨h0, hle⟩
    refine ⟨h0, le_trans hle ?_⟩
    exact_mod_cast (Nat.le_add_right (fcBase m ns T) 2)
  · refine ⟨Nat.cast_nonneg _, ?_⟩
    dsimp only
    exact_mod_cast hz0
  · refine ⟨Nat.cast_nonneg _, ?_⟩
    have hwlt : fcEncodeW inst < fcBase m ns T := fcEncodeW_lt_fcBase hT inst
    dsimp only
    exact_mod_cast (show fcEncodeW inst ≤ fcBase m ns T + 2 by omega)

theorem fcPrefill1Toks_get_z0 {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) (z0Val : ℕ) :
    ∃ j : Fin (fcPrefill1Toks inst z0Val).length, j.val = fcBase m ns T ∧
      (fcPrefill1Toks inst z0Val).get j = (((fcBase m ns T : ℕ) : ℝ), (z0Val : ℝ)) := by
  refine ⟨⟨fcBase m ns T, by rw [fcPrefill1Toks_length]; omega⟩, rfl, ?_⟩
  have hlen : (fcTableToks inst T (le_refl T)).length = fcBase m ns T := fcTableToks_length inst T (le_refl T)
  change (fcTableToks inst T (le_refl T) ++
    [(((fcBase m ns T : ℕ) : ℝ), (z0Val : ℝ)), (-1, (fcEncodeW inst : ℝ))])[fcBase m ns T]'(by
    rw [List.length_append, hlen]; simp) = _
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

theorem fcGamma_exp_bound (n : ℕ) :
    Real.exp (-((fcGamma n : ℝ) ^ 2) / 2) ≤ 1 / (4 * ((n + 2 : ℕ) : ℝ) ^ 2) := by
  let A : ℝ := 4 * ((n + 2 : ℕ) : ℝ) ^ 2
  have hN1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
  have hA_ge1 : (1 : ℝ) ≤ A := by
    dsimp only [A]
    have hsq : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have hlog_nn : 0 ≤ 2 * Real.log A := by have := Real.log_nonneg hA_ge1; linarith
  have hγ_ge : Real.sqrt (2 * Real.log A) ≤ (fcGamma n : ℝ) := by
    unfold fcGamma
    rw [Nat.cast_add, Nat.cast_one]
    have hc : Real.sqrt (2 * Real.log A) ≤ (Nat.ceil (Real.sqrt (2 * Real.log A)) : ℝ) := Nat.le_ceil _
    linarith
  have hγ2 : 2 * Real.log A ≤ (fcGamma n : ℝ) ^ 2 := by
    have hsq : (Real.sqrt (2 * Real.log A)) ^ 2 ≤ (fcGamma n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hγ_ge 2
    rwa [Real.sq_sqrt hlog_nn] at hsq
  calc Real.exp (-((fcGamma n : ℝ) ^ 2) / 2)
      ≤ Real.exp (-Real.log A) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (Real.log A))⁻¹ := Real.exp_neg _
    _ = 1 / A := by rw [Real.exp_log hA_pos, one_div]

theorem fcCausalLookupOn_exact (toks : List (ℝ × ℝ))
    (hsep : ∀ j₁ j₂ : Fin toks.length, j₁ ≠ j₂ → (1 : ℝ) ≤ |(toks.get j₁).1 - (toks.get j₂).1|)
    (hval : ∀ j : Fin toks.length, 0 ≤ (toks.get j).2 ∧ (toks.get j).2 ≤ (toks.length : ℝ))
    (jStar : Fin toks.length) (maxIdx : ℕ) (hvis : jStar.val ≤ maxIdx) :
    |fcCausalLookupOn toks (toks.get jStar).1 maxIdx - (toks.get jStar).2| ≤ (1 : ℝ) / 4 := by
  unfold fcCausalLookupOn
  let S : Finset (Fin toks.length) := Finset.univ.filter (fun j : Fin toks.length => j.val ≤ maxIdx)
  have hjStar : jStar ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ jStar, hvis⟩
  have hpeak := pcQuad_tiledSummary_error (fcGamma toks.length : ℝ)
    (toks.get jStar).1 ((toks.get jStar).1 * (toks.get jStar).1)
    (fun j => (toks.get j).1) (fun j => ![(toks.get j).2]) S jStar hjStar 0
    (by rw [sub_self, abs_zero]; norm_num)
    (fun j hj => hsep j jStar (Finset.mem_erase.mp hj).1)
    (toks.length : ℝ) (Nat.cast_nonneg _)
    (fun j _ => by
      dsimp only [Matrix.cons_val_zero]
      have h1 := hval j
      have h2 := hval jStar
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hcard : (S.card - 1 : ℕ) ≤ toks.length + 2 := by
    have hle : S.card ≤ toks.length := by simpa using Finset.card_le_univ S
    omega
  have hcardR : ((S.card - 1 : ℕ) : ℝ) ≤ ((toks.length + 2 : ℕ) : ℝ) := by exact_mod_cast hcard
  have hlenR : (toks.length : ℝ) ≤ ((toks.length + 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right toks.length 2)
  have hexp := fcGamma_exp_bound toks.length
  have hexp_nn : 0 ≤ Real.exp (-((fcGamma toks.length : ℝ) ^ 2) / 2) := le_of_lt (Real.exp_pos _)
  have hbound : ((S.card - 1 : ℕ) : ℝ) * (toks.length : ℝ) *
      Real.exp (-((fcGamma toks.length : ℝ) ^ 2) / 2) ≤ (1 : ℝ) / 4 := by
    calc ((S.card - 1 : ℕ) : ℝ) * (toks.length : ℝ) * Real.exp (-((fcGamma toks.length : ℝ) ^ 2) / 2)
        ≤ (((toks.length + 2 : ℕ) : ℝ) * ((toks.length + 2 : ℕ) : ℝ)) *
          (1 / (4 * ((toks.length + 2 : ℕ) : ℝ) ^ 2)) := by
          have hmul : ((S.card - 1 : ℕ) : ℝ) * (toks.length : ℝ) ≤
              ((toks.length + 2 : ℕ) : ℝ) * ((toks.length + 2 : ℕ) : ℝ) :=
            mul_le_mul hcardR hlenR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          exact mul_le_mul hmul hexp hexp_nn (by positivity)
      _ = (1 : ℝ) / 4 := by
          have hpos : (((toks.length + 2 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
          field_simp [hpos]
  exact le_trans hpeak hbound

theorem fcCausalLookup_exact {T m : ℕ} {ns : ℕ → ℕ} (hT : 1 ≤ T) (inst : FuncCompInst T m ns)
    (jStar : Fin (fcPromptToks inst).length) (maxIdx : ℕ) (hvis : jStar.val ≤ maxIdx) :
    |fcCausalLookupOn (fcPromptToks inst) ((fcPromptToks inst).get jStar).1 maxIdx -
      ((fcPromptToks inst).get jStar).2| ≤ (1 : ℝ) / 4 :=
  fcCausalLookupOn_exact (fcPromptToks inst) (fcPromptToks_key_sep inst)
    (fcPromptToks_val_bound hT inst) jStar maxIdx hvis

/-- Exact integer target after `h ≤ T` hops of `T-FuncComp` (`h = 0`: `z0`, `h = r + 1`: `evalLayer r`). -/
def fcTargetVal {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) : (h : ℕ) → h ≤ T → ℕ
  | 0, _ => inst.z0.val
  | r + 1, hr => (inst.evalLayer r hr).val

theorem fcTargetVal_T {T m : ℕ} {ns : ℕ → ℕ} (hT : 1 ≤ T) (inst : FuncCompInst T m ns) :
    fcTargetVal inst T (le_refl T) = (inst.answer hT).val := by
  cases T with
  | zero => omega
  | succ r => rfl

theorem fcTargetVal_congr {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns)
    {h₁ h₂ : ℕ} (hh₁ : h₁ ≤ T) (hh₂ : h₂ ≤ T) (heq : h₁ = h₂) :
    fcTargetVal inst h₁ hh₁ = fcTargetVal inst h₂ hh₂ := by
  subst heq; rfl

theorem fcHopLookupWithW_exact {T m : ℕ} {ns : ℕ → ℕ} (hT : 1 ≤ T) (inst : FuncCompInst T m ns)
    (h : ℕ) (hh : h < T) :
    let wPos := (fcPromptToks inst).length - 1
    |fcHopLookupWithW T m ns (fcPromptToks inst) wPos (fcEncodeW inst) h
        (fcTargetVal inst h (le_of_lt hh)) -
      (fcTargetVal inst (h + 1) hh : ℝ)| ≤ (1 : ℝ) / 4 := by
  intro wPos
  have hwPos : wPos = fcBase m ns T + 1 := by
    dsimp only [wPos]; rw [fcPromptToks_length]; omega
  cases h with
  | zero =>
    rcases fcPromptToks_exists_table inst 0 hh inst.z0 with ⟨jStar, hjlt, hjget⟩
    have hkey : ((fcPromptToks inst).get jStar).1 = ((fcBase m ns 0 + inst.z0.val : ℕ) : ℝ) := by
      rw [hjget]
    have hval : ((fcPromptToks inst).get jStar).2 = (fcTargetVal inst 1 hh : ℝ) := by
      rw [hjget]; rfl
    have hex := fcCausalLookup_exact hT inst jStar wPos (by omega)
    rw [hkey, hval] at hex
    simpa [fcHopLookupWithW, fcTargetVal] using hex
  | succ r =>
    have hr : r < T - 1 := by omega
    let idx := mixedRadixIdx r (inst.w ⟨r, hr⟩) (inst.evalLayer r (Nat.lt_of_succ_lt hh))
    rcases fcPromptToks_exists_table inst (r + 1) hh idx with ⟨jStar, hjlt, hjget⟩
    have hkey : ((fcPromptToks inst).get jStar).1 =
        ((fcBase m ns (r + 1) + (inst.w ⟨r, hr⟩).val * funcCompDom m ns r +
          (inst.evalLayer r (Nat.lt_of_succ_lt hh)).val : ℕ) : ℝ) := by
      rw [hjget]; dsimp only [idx, mixedRadixIdx]; rw [Nat.add_assoc]
    have hval : ((fcPromptToks inst).get jStar).2 = (fcTargetVal inst (r + 2) hh : ℝ) := by
      rw [hjget]; rfl
    have hex := fcCausalLookup_exact hT inst jStar wPos (by omega)
    rw [hkey, hval] at hex
    have hdec : fcDecodeW ns (fcEncodeW inst) r = (inst.w ⟨r, hr⟩).val := fcDecodeW_fcEncodeW inst r hr
    simpa [fcHopLookupWithW, fcTargetVal, hr, hdec] using hex

theorem fcRunSeqHopsWithW_exact {T m : ℕ} {ns : ℕ → ℕ} (hT : 1 ≤ T) (inst : FuncCompInst T m ns) :
    ∀ (n h : ℕ) (cur : ℝ),
      |cur - (fcTargetVal inst (min T h) (Nat.min_le_left _ _) : ℝ)| ≤ (1 : ℝ) / 4 →
      |fcRunSeqHopsWithW T m ns (fcPromptToks inst) ((fcPromptToks inst).length - 1) (fcEncodeW inst) h n cur -
        (fcTargetVal inst (min T (h + n)) (Nat.min_le_left _ _) : ℝ)| ≤ (1 : ℝ) / 4
  | 0, h, cur, hcur => by simpa [fcRunSeqHopsWithW] using hcur
  | n + 1, h, cur, hcur => by
    dsimp only [fcRunSeqHopsWithW]
    have hadd : h + 1 + n = h + (n + 1) := by omega
    rw [← hadd]
    by_cases hh : h < T
    · simp only [hh, ↓reduceIte]
      have hmin : min T h = h := Nat.min_eq_right (le_of_lt hh)
      rw [fcTargetVal_congr inst (Nat.min_le_left T h) (le_of_lt hh) hmin] at hcur
      have hround : roundNat cur = fcTargetVal inst h (le_of_lt hh) :=
        roundNat_eq_of_abs_le_quarter hcur
      rw [hround]
      have hnext := fcHopLookupWithW_exact hT inst h hh
      have hmin' : min T (h + 1) = h + 1 := Nat.min_eq_right hh
      rw [← fcTargetVal_congr inst (Nat.min_le_left T (h + 1)) hh hmin'] at hnext
      exact fcRunSeqHopsWithW_exact hT inst n (h + 1) _ hnext
    · simp only [hh, ↓reduceIte]
      have hmin1 : min T h = T := Nat.min_eq_left (by omega)
      have hmin2 : min T (h + 1) = T := Nat.min_eq_left (by omega)
      rw [fcTargetVal_congr inst (Nat.min_le_left T h) (Nat.min_le_left T (h + 1)) (by omega)] at hcur
      exact fcRunSeqHopsWithW_exact hT inst n (h + 1) cur hcur

/-- **Main Theorem 4(b), Part 1:** Explicit `causal = true` `CausalFLT(T + 1)` solves `T-FuncComp`
within `≤ 1/4` for ALL `T ≥ 1, m ≥ 1, ns`. -/
theorem causalFLTOut_exact {T m : ℕ} {ns : ℕ → ℕ} (hT : 1 ≤ T) (inst : FuncCompInst T m ns) :
    |causalFLTOut inst - ((inst.answer hT).val : ℝ)| ≤ (1 : ℝ) / 4 := by
  unfold causalFLTOut
  let wPos := (fcPromptToks inst).length - 1
  have hwPos : wPos = fcBase m ns T + 1 := by dsimp only [wPos]; rw [fcPromptToks_length]; omega
  rcases fcPromptToks_get_z0 inst with ⟨jZ0, hjZ0_val, hjZ0_get⟩
  have hz0 := fcCausalLookup_exact hT inst jZ0 wPos (by omega)
  have hkey : ((fcPromptToks inst).get jZ0).1 = ((fcBase m ns T : ℕ) : ℝ) := by rw [hjZ0_get]
  have hval : ((fcPromptToks inst).get jZ0).2 = (fcTargetVal inst (min T 0) (Nat.min_le_left _ _) : ℝ) := by
    rw [hjZ0_get, fcTargetVal_congr inst (Nat.min_le_left T 0) (Nat.zero_le T) (Nat.min_zero T)]
    rfl
  rw [hkey, hval] at hz0
  have hrun := fcRunSeqHopsWithW_exact hT inst T 0 _ hz0
  have hmin : min T (0 + T) = T := by omega
  rw [fcTargetVal_congr inst (Nat.min_le_left _ _) (le_refl T) hmin, fcTargetVal_T hT] at hrun
  exact hrun

private noncomputable def fcYTokW (T m : ℕ) (ns : ℕ → ℕ) (prevWState hop : ℕ) (cur : ℝ) : ℕ :=
  match hop with
  | 0 => roundNat cur
  | r + 1 =>
    let wVal := if r < T - 1 then fcDecodeW ns prevWState r else 0
    wVal * funcCompDom m ns r + roundNat cur

private theorem decoderCoTPasses_succ_lt (T m : ℕ) (ns : ℕ → ℕ) (toks : List (ℝ × ℝ))
    (wPos L hop rem : ℕ) (cur : ℝ) (prevWState : ℕ) (ok : Bool) (hhop : hop < T) :
    decoderCoTPasses T m ns toks wPos L hop (rem + 1) cur prevWState ok =
      let yTok := fcYTokW T m ns prevWState hop cur
      let cur1 := fcCausalLookupOn toks ((fcBase m ns hop + yTok : ℕ) : ℝ) wPos
      let wState' := roundNat (fcCausalLookupOn toks (-1) wPos)
      decoderCoTPasses T m ns toks wPos L (hop + L) rem
        (fcRunSeqHopsWithW T m ns toks wPos wState' (hop + 1) (L - 1) cur1)
        wState' (ok && decide (yTok < funcCompDom m ns (T - 1))) := by
  conv_lhs => unfold decoderCoTPasses
  simp only [hhop, ↓reduceIte]
  rfl

private theorem decoderCoTPasses_succ_ge (T m : ℕ) (ns : ℕ → ℕ) (toks : List (ℝ × ℝ))
    (wPos L hop rem : ℕ) (cur : ℝ) (prevWState : ℕ) (ok : Bool) (hhop : ¬ hop < T) :
    decoderCoTPasses T m ns toks wPos L hop (rem + 1) cur prevWState ok =
      decoderCoTPasses T m ns toks wPos L (hop + L) rem cur prevWState ok := by
  conv_lhs => unfold decoderCoTPasses
  simp only [hhop, ↓reduceIte]

theorem decoderCoTPasses_exact {T m : ℕ} {ns : ℕ → ℕ} (hT : 1 ≤ T) (hns : ∀ j, 1 ≤ ns j)
    (inst : FuncCompInst T m ns) (L : ℕ) (hL : 1 ≤ L) :
    ∀ (rem hop : ℕ) (cur : ℝ),
      |cur - (fcTargetVal inst (min T hop) (Nat.min_le_left _ _) : ℝ)| ≤ (1 : ℝ) / 4 →
      |(decoderCoTPasses T m ns (fcPromptToks inst) ((fcPromptToks inst).length - 1) L hop rem cur (fcEncodeW inst) true).1 -
        (fcTargetVal inst (min T (hop + rem * L)) (Nat.min_le_left _ _) : ℝ)| ≤ (1 : ℝ) / 4 ∧
        (decoderCoTPasses T m ns (fcPromptToks inst) ((fcPromptToks inst).length - 1) L hop rem cur (fcEncodeW inst) true).2 = true
  | 0, hop, cur, hcur => by simpa [decoderCoTPasses] using hcur
  | rem + 1, hop, cur, hcur => by
    have hmul : hop + (rem + 1) * L = hop + L + rem * L := by ring
    rw [hmul]
    by_cases hhop : hop < T
    · have hmin : min T hop = hop := Nat.min_eq_right (le_of_lt hhop)
      rw [fcTargetVal_congr inst (Nat.min_le_left T hop) (le_of_lt hhop) hmin] at hcur
      have hround : roundNat cur = fcTargetVal inst hop (le_of_lt hhop) :=
        roundNat_eq_of_abs_le_quarter hcur
      have hwPos : (fcPromptToks inst).length - 1 = fcBase m ns T + 1 := by
        rw [fcPromptToks_length]; omega
      have hhead2 : roundNat (fcCausalLookupOn (fcPromptToks inst) (-1) ((fcPromptToks inst).length - 1)) =
          fcEncodeW inst := by
        rcases fcPromptToks_get_w inst with ⟨jW, hjW_val, hjW_get⟩
        have hwx := fcCausalLookup_exact hT inst jW ((fcPromptToks inst).length - 1) (by omega)
        have hwk : ((fcPromptToks inst).get jW).1 = -1 := by rw [hjW_get]
        have hwv : ((fcPromptToks inst).get jW).2 = (fcEncodeW inst : ℝ) := by rw [hjW_get]
        rw [hwk, hwv] at hwx
        exact roundNat_eq_of_abs_le_quarter hwx
      have hstep1 :
          fcYTokW T m ns (fcEncodeW inst) hop cur < funcCompDom m ns (T - 1) ∧
          |fcCausalLookupOn (fcPromptToks inst)
              ((fcBase m ns hop + fcYTokW T m ns (fcEncodeW inst) hop cur : ℕ) : ℝ)
              ((fcPromptToks inst).length - 1) -
            (fcTargetVal inst (min T (hop + 1)) (Nat.min_le_left _ _) : ℝ)| ≤ (1 : ℝ) / 4 := by
        cases hop with
        | zero =>
          have hy : fcYTokW T m ns (fcEncodeW inst) 0 cur = inst.z0.val := by
            unfold fcYTokW; rw [hround]; rfl
          rw [hy]
          have hvoc : inst.z0.val < funcCompDom m ns (T - 1) :=
            lt_of_lt_of_le inst.z0.isLt (funcCompDom_mono hns (Nat.zero_le _))
          rcases fcPromptToks_exists_table inst 0 hhop inst.z0 with ⟨jStar, hjlt, hjget⟩
          have hkey : ((fcPromptToks inst).get jStar).1 = ((fcBase m ns 0 + inst.z0.val : ℕ) : ℝ) := by
            rw [hjget]
          have hval : ((fcPromptToks inst).get jStar).2 =
              (fcTargetVal inst (min T 1) (Nat.min_le_left _ _) : ℝ) := by
            rw [hjget]
            have hmin1 : min T 1 = 1 := Nat.min_eq_right hT
            rw [fcTargetVal_congr inst (Nat.min_le_left T 1) hT hmin1]
            rfl
          have hex := fcCausalLookup_exact hT inst jStar ((fcPromptToks inst).length - 1) (by omega)
          rw [hkey, hval] at hex
          exact ⟨hvoc, hex⟩
        | succ r =>
          have hr : r < T - 1 := by omega
          let idx := mixedRadixIdx r (inst.w ⟨r, hr⟩) (inst.evalLayer r (Nat.lt_of_succ_lt hhop))
          have hy : fcYTokW T m ns (fcEncodeW inst) (r + 1) cur = idx.val := by
            unfold fcYTokW
            dsimp only [idx, mixedRadixIdx]
            simp only [hr, ↓reduceIte, fcDecodeW_fcEncodeW inst r hr]
            rw [hround]; rfl
          rw [hy]
          have hvoc : idx.val < funcCompDom m ns (T - 1) :=
            lt_of_lt_of_le idx.isLt (funcCompDom_mono hns (by omega))
          rcases fcPromptToks_exists_table inst (r + 1) hhop idx with ⟨jStar, hjlt, hjget⟩
          have hkey : ((fcPromptToks inst).get jStar).1 = ((fcBase m ns (r + 1) + idx.val : ℕ) : ℝ) := by
            rw [hjget]
          have hval : ((fcPromptToks inst).get jStar).2 =
              (fcTargetVal inst (min T (r + 2)) (Nat.min_le_left _ _) : ℝ) := by
            rw [hjget]
            have hmin2 : min T (r + 2) = r + 2 := Nat.min_eq_right hhop
            rw [fcTargetVal_congr inst (Nat.min_le_left T (r + 2)) hhop hmin2]
            rfl
          have hex := fcCausalLookup_exact hT inst jStar ((fcPromptToks inst).length - 1) (by omega)
          rw [hkey, hval] at hex
          exact ⟨hvoc, hex⟩
      have hdec : (true && decide (fcYTokW T m ns (fcEncodeW inst) hop cur < funcCompDom m ns (T - 1))) = true := by
        simp [hstep1.1]
      let cur1 := fcCausalLookupOn (fcPromptToks inst)
        ((fcBase m ns hop + fcYTokW T m ns (fcEncodeW inst) hop cur : ℕ) : ℝ)
        ((fcPromptToks inst).length - 1)
      let curL := fcRunSeqHopsWithW T m ns (fcPromptToks inst) ((fcPromptToks inst).length - 1)
        (fcEncodeW inst) (hop + 1) (L - 1) cur1
      have hcurL : |curL - (fcTargetVal inst (min T (hop + L)) (Nat.min_le_left _ _) : ℝ)| ≤ (1 : ℝ) / 4 := by
        have h1 := fcRunSeqHopsWithW_exact hT inst (L - 1) (hop + 1) cur1 hstep1.2
        have hsumL : hop + 1 + (L - 1) = hop + L := by omega
        rwa [fcTargetVal_congr inst (Nat.min_le_left _ _) (Nat.min_le_left T (hop + L)) (by rw [hsumL])] at h1
      have hstep_eq : decoderCoTPasses T m ns (fcPromptToks inst) ((fcPromptToks inst).length - 1)
            L hop (rem + 1) cur (fcEncodeW inst) true =
          decoderCoTPasses T m ns (fcPromptToks inst) ((fcPromptToks inst).length - 1)
            L (hop + L) rem curL (fcEncodeW inst) true := by
        rw [decoderCoTPasses_succ_lt T m ns (fcPromptToks inst) _ L hop rem cur (fcEncodeW inst) true hhop]
        dsimp only
        rw [hhead2, hdec]
      rw [hstep_eq]
      exact decoderCoTPasses_exact hT hns inst L hL rem (hop + L) curL hcurL
    · rw [decoderCoTPasses_succ_ge T m ns (fcPromptToks inst) _ L hop rem cur (fcEncodeW inst) true hhop]
      have hmin_eq : min T hop = min T (hop + L) := by omega
      rw [fcTargetVal_congr inst (Nat.min_le_left T hop) (Nat.min_le_left T (hop + L)) hmin_eq] at hcur
      exact decoderCoTPasses_exact hT hns inst L hL rem (hop + L) cur hcur

/-- **Main Theorem 4(b), Part 2:** Explicit `causal = true` `DecoderCoT(L, C)` solves `T-FuncComp`
within `≤ 1/4` with verified vocabulary `Fin (N_{T-1})`, explicit Layer-2 `z0` KV lookup (`L ≥ 2`),
and explicit Head-2 `wPos` recovery on every CoT pass whenever `L ≥ 1` and `T + 1 ≤ (C + 1) * L`. -/
theorem decoderCoTExec_exact {T m : ℕ} {ns : ℕ → ℕ} (hT : 1 ≤ T) (hns : ∀ j, 1 ≤ ns j)
    (L C : ℕ) (hL : 1 ≤ L) (hLC : T + 1 ≤ (C + 1) * L) (inst : FuncCompInst T m ns) :
    |(decoderCoTExec L C inst).1 - ((inst.answer hT).val : ℝ)| ≤ (1 : ℝ) / 4 ∧
      (decoderCoTExec L C inst).2 = true := by
  unfold decoderCoTExec
  let wPos := (fcPromptToks inst).length - 1
  have hwPos : wPos = fcBase m ns T + 1 := by dsimp only [wPos]; rw [fcPromptToks_length]; omega
  by_cases hL1 : L ≤ 1
  · simp only [hL1, ↓reduceIte]
    rcases fcPromptToks_get_z0 inst with ⟨jZ0, hjZ0_val, hjZ0_get⟩
    have hz0 := fcCausalLookup_exact hT inst jZ0 wPos (by omega)
    have hkey : ((fcPromptToks inst).get jZ0).1 = ((fcBase m ns T : ℕ) : ℝ) := by rw [hjZ0_get]
    have hval : ((fcPromptToks inst).get jZ0).2 = (fcTargetVal inst (min T 0) (Nat.min_le_left _ _) : ℝ) := by
      rw [hjZ0_get, fcTargetVal_congr inst (Nat.min_le_left T 0) (Nat.zero_le T) (Nat.min_zero T)]
      rfl
    rw [hkey, hval] at hz0
    have hres := decoderCoTPasses_exact hT hns inst 1 (le_refl 1) C 0 _ hz0
    have hminT : min T (0 + C * 1) = T := by
      have hLeq : L = 1 := by omega
      rw [hLeq, mul_one] at hLC
      omega
    rw [fcTargetVal_congr inst (Nat.min_le_left _ _) (le_refl T) hminT, fcTargetVal_T hT] at hres
    exact hres
  · simp only [hL1, ↓reduceIte]
    rcases fcPromptToks_exists_table inst 0 hT inst.z0 with ⟨jStar, hjlt, hjget⟩
    have hkey : ((fcPromptToks inst).get jStar).1 = ((fcBase m ns 0 + inst.z0.val : ℕ) : ℝ) := by
      rw [hjget]
    have hval : ((fcPromptToks inst).get jStar).2 = (fcTargetVal inst (min T 1) (Nat.min_le_left _ _) : ℝ) := by
      rw [hjget]
      have hmin1 : min T 1 = 1 := Nat.min_eq_right hT
      rw [fcTargetVal_congr inst (Nat.min_le_left T 1) hT hmin1]; rfl
    have hpre1 := fcCausalLookup_exact hT inst jStar (wPos - 1) (by omega)
    rw [hkey, hval] at hpre1
    have hround1 : roundNat (fcCausalLookupOn (fcPromptToks inst) ((fcBase m ns 0 + inst.z0.val : ℕ) : ℝ) (wPos - 1)) =
        fcTargetVal inst (min T 1) (Nat.min_le_left _ _) :=
      roundNat_eq_of_abs_le_quarter hpre1
    have hmin1 : min T 1 = 1 := Nat.min_eq_right hT
    have hz0Val_le : roundNat (fcCausalLookupOn (fcPromptToks inst) ((fcBase m ns 0 + inst.z0.val : ℕ) : ℝ) (wPos - 1)) ≤
        fcBase m ns T + 2 := by
      rw [hround1, fcTargetVal_congr inst (Nat.min_le_left T 1) hT hmin1]
      have hlt0 : (inst.zf ⟨0, hT⟩ inst.z0).val < fcBase m ns 1 := by
        simpa [fcBase, funcCompDom] using (inst.zf ⟨0, hT⟩ inst.z0).isLt
      have hmono : fcBase m ns 1 ≤ fcBase m ns T := fcBase_mono hT
      change (inst.zf ⟨0, hT⟩ inst.z0).val ≤ fcBase m ns T + 2
      omega
    let pre1Val := roundNat (fcCausalLookupOn (fcPromptToks inst) ((fcBase m ns 0 + inst.z0.val : ℕ) : ℝ) (wPos - 1))
    rcases fcPrefill1Toks_get_z0 inst pre1Val with ⟨jP1, hjP1_val, hjP1_get⟩
    have hpre2 := fcCausalLookupOn_exact (fcPrefill1Toks inst pre1Val)
      (fcPrefill1Toks_key_sep inst pre1Val)
      (fcPrefill1Toks_val_bound hT inst pre1Val hz0Val_le)
      jP1 wPos (by omega)
    have hkey2 : ((fcPrefill1Toks inst pre1Val).get jP1).1 = ((fcBase m ns T : ℕ) : ℝ) := by rw [hjP1_get]
    have hval2 : ((fcPrefill1Toks inst pre1Val).get jP1).2 =
        (fcTargetVal inst (min T 1) (Nat.min_le_left _ _) : ℝ) := by
      rw [hjP1_get]; dsimp only [pre1Val]; rw [hround1]
    rw [hkey2, hval2] at hpre2
    have hpreL := fcRunSeqHopsWithW_exact hT inst (L - 2) 1 _ hpre2
    have hsum1 : 1 + (L - 2) = L - 1 := by omega
    rw [fcTargetVal_congr inst (Nat.min_le_left _ _) (Nat.min_le_left T (L - 1)) (by rw [hsum1])] at hpreL
    have hres := decoderCoTPasses_exact hT hns inst L hL C (L - 1) _ hpreL
    have hminT : min T ((L - 1) + C * L) = T := by
      have hCL : (C + 1) * L = L + C * L := by ring
      omega
    rw [fcTargetVal_congr inst (Nat.min_le_left _ _) (le_refl T) hminT, fcTargetVal_T hT] at hres
    exact hres

/-- Complete proof of **`MainTheorem4Spec`** matching `RefreshCoT/Statement.lean` verbatim. -/
theorem mainTheorem4 : MainTheorem4Spec := by
  unfold MainTheorem4Spec
  refine ⟨pcWidth9QueryOut_exact, ?_, ?_, ?_⟩
  · intro T m ns hT _hm hns inst
    refine ⟨causalFLTOut_exact hT inst, ?_⟩
    intro L C hL hLC
    exact decoderCoTExec_exact hT hns L C hL hLC inst
  · intro N d_v w V A B hAB
    exact intTiledSummary_union_disjoint w V A B hAB
  · intro N d_k d_v q K V A B hAB
    exact tiledSummary_union_disjoint q K V A B hAB

private theorem funcCompDom_two_pos (k : ℕ) : 0 < funcCompDom 2 (fun _ => 2) k := by
  induction k with
  | zero => decide
  | succ k ih => simpa [funcCompDom] using Nat.mul_pos (by decide : 0 < 2) ih

private def funcCompShiftInst (T : ℕ) : FuncCompInst T 2 (fun _ => 2) where
  z0 := ⟨0, by decide⟩
  w j := ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
  zf ℓ idx := ⟨(idx.val + 1) % funcCompDom 2 (fun _ => 2) ℓ.val, Nat.mod_lt _ (funcCompDom_two_pos ℓ.val)⟩

/-- Concrete non-constant **`NV5`** witnesses: explicit `causal = true` `CausalFLT(T + 1)` at
`T = 1, 2, 3` (`answer = 1, 2, 7 ≠ 0`) and `DecoderCoT(2, 1)` at `T = 3` (`fcEncodeW = 2 ≠ 0`,
exercising non-zero Head-2 `wPos` recovery and Layer-2 `z0` KV lookup). -/
theorem nv5_witness :
    (∃ inst : FuncCompInst 1 2 (fun _ => 2),
      (inst.answer (Nat.le_refl 1)).val ≠ 0 ∧
      |causalFLTOut inst - ((inst.answer (Nat.le_refl 1)).val : ℝ)| ≤ (1 : ℝ) / 4) ∧
    (∃ inst : FuncCompInst 2 2 (fun _ => 2),
      (inst.answer (Nat.le_succ 1)).val ≠ 0 ∧
      |causalFLTOut inst - ((inst.answer (Nat.le_succ 1)).val : ℝ)| ≤ (1 : ℝ) / 4) ∧
    (∃ inst : FuncCompInst 3 2 (fun _ => 2),
      (inst.answer (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2))).val ≠ 0 ∧
      fcEncodeW inst ≠ 0 ∧
      |causalFLTOut inst - ((inst.answer (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2))).val : ℝ)| ≤ (1 : ℝ) / 4 ∧
      |(decoderCoTExec 2 1 inst).1 - ((inst.answer (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2))).val : ℝ)| ≤ (1 : ℝ) / 4 ∧
      (decoderCoTExec 2 1 inst).2 = true) := by
  have h1 : ((funcCompShiftInst 1).answer (Nat.le_refl 1)).val ≠ 0 := by decide
  have h2 : ((funcCompShiftInst 2).answer (Nat.le_succ 1)).val ≠ 0 := by decide
  have h3 : ((funcCompShiftInst 3).answer (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2))).val ≠ 0 := by decide
  have hw3 : fcEncodeW (funcCompShiftInst 3) ≠ 0 := by decide
  refine ⟨⟨funcCompShiftInst 1, h1, causalFLTOut_exact (Nat.le_refl 1) (funcCompShiftInst 1)⟩,
    ⟨funcCompShiftInst 2, h2, causalFLTOut_exact (Nat.le_succ 1) (funcCompShiftInst 2)⟩,
    ⟨funcCompShiftInst 3, h3, hw3, causalFLTOut_exact (by decide) (funcCompShiftInst 3),
      decoderCoTExec_exact (by decide) (fun _ => by decide) 2 1 (by decide) (by decide) (funcCompShiftInst 3)⟩⟩

end

end RefreshCoT
