module

import Mathlib.Tactic
public import RefreshCoT.Statement
public import RefreshCoT.ScheduleCalculus
public import RefreshCoT.PointerClosure

/-!
# Refresh-Scheduled and Chain-of-Thought Transformers
## Module 3: Discrete-Convex Pareto Frontier & Minimum Refresh SLA (`RefreshCoT/ParetoFrontier.lean`)

Proves **Main Theorem 2(c)** and assembles the complete **`MainTheorem2Spec`**:
- Exact forward difference `paretoDelta lam k r = lam - ⌈⌊k / 2^r⌋ / 2⌉`,
- Discrete convexity (`Monotone (paretoDelta lam k)` on `ℕ`),
- Sharp pure-`FLT` threshold `IsParetoMin lam k 0 ↔ ⌈k / 2⌉ ≤ lam`,
- Exact interior optimality `IFF` for every `rStar ≥ 1`,
- Exact Latency-SLA minimum refresh law `r_min(k, L_max)` with uniqueness of front-loading,
- Complete `MainTheorem2Spec` assembly (`mainTheorem2`) and `NV2`/`NV3` kernel witnesses.
-/

namespace RefreshCoT

@[expose] public section

/-! ### 1. Exact Forward Difference & Discrete Convexity of `Obj_λ(r; k)` -/

theorem nat_div_pow_succ (k r : ℕ) : k / 2 ^ (r + 1) = (k / 2 ^ r) / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

theorem nat_sub_div_two_eq_ceilHalf (a : ℕ) : a - a / 2 = ceilHalf a := by
  unfold ceilHalf
  omega

theorem ceilHalf_mono {a b : ℕ} (h : a ≤ b) : ceilHalf a ≤ ceilHalf b := by
  unfold ceilHalf
  omega

theorem nat_div_pow_antitone (k : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : k / 2 ^ r₂ ≤ k / 2 ^ r₁ :=
  Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h) (Nat.pow_pos (by decide))

theorem paretoDelta_eq (lam : ℝ) (k r : ℕ) :
    paretoDelta lam k r = lam - (ceilHalf (k / 2 ^ r) : ℝ) := by
  unfold paretoDelta paretoObj
  have hdiv : k / 2 ^ (r + 1) = (k / 2 ^ r) / 2 := nat_div_pow_succ k r
  have hle : k / 2 ^ (r + 1) ≤ k / 2 ^ r := by rw [hdiv]; exact Nat.div_le_self _ _
  have hsub : k / 2 ^ r - k / 2 ^ (r + 1) = ceilHalf (k / 2 ^ r) := by
    rw [hdiv]; exact nat_sub_div_two_eq_ceilHalf (k / 2 ^ r)
  have hcast : ((k / 2 ^ r : ℕ) : ℝ) - ((k / 2 ^ (r + 1) : ℕ) : ℝ) = (ceilHalf (k / 2 ^ r) : ℝ) := by
    rw [← hsub, Nat.cast_sub hle]
  push_cast
  linarith

theorem paretoDelta_monotone (lam : ℝ) (k : ℕ) : Monotone (paretoDelta lam k) := by
  intro r₁ r₂ hle
  rw [paretoDelta_eq, paretoDelta_eq]
  have hch : ceilHalf (k / 2 ^ r₂) ≤ ceilHalf (k / 2 ^ r₁) :=
    ceilHalf_mono (nat_div_pow_antitone k hle)
  have hchR : (ceilHalf (k / 2 ^ r₂) : ℝ) ≤ (ceilHalf (k / 2 ^ r₁) : ℝ) := by exact_mod_cast hch
  linarith

/-! ### 2. Global Minimizer Characterizations (Pure-`FLT` & Interior `r* ≥ 1`) -/

theorem paretoObj_le_of_le_of_nonneg (lam : ℝ) (k r₀ : ℕ)
    (h0 : 0 ≤ paretoDelta lam k r₀) :
    ∀ r : ℕ, r₀ ≤ r → paretoObj lam k r₀ ≤ paretoObj lam k r := by
  intro r hr
  obtain ⟨d, rfl⟩ : ∃ d, r = r₀ + d := ⟨r - r₀, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : 0 ≤ paretoDelta lam k (r₀ + d) :=
      le_trans h0 (paretoDelta_monotone lam k (Nat.le_add_right r₀ d))
    have hle : paretoObj lam k (r₀ + d) ≤ paretoObj lam k (r₀ + d + 1) := by
      unfold paretoDelta at hstep
      linarith
    exact le_trans (ih (Nat.le_add_right r₀ d)) hle

theorem paretoObj_le_of_le_of_nonpos (lam : ℝ) (k r₀ : ℕ)
    (h0 : ∀ r : ℕ, r < r₀ → paretoDelta lam k r ≤ 0) :
    ∀ r : ℕ, r ≤ r₀ → paretoObj lam k r₀ ≤ paretoObj lam k r := by
  intro r hr
  obtain ⟨d, hd⟩ : ∃ d, r + d = r₀ := ⟨r₀ - r, by omega⟩
  induction d generalizing r with
  | zero =>
    have : r = r₀ := by omega
    subst this
    exact le_refl _
  | succ d ih =>
    have hrlt : r < r₀ := by omega
    have hstep : paretoDelta lam k r ≤ 0 := h0 r hrlt
    have hle : paretoObj lam k (r + 1) ≤ paretoObj lam k r := by
      unfold paretoDelta at hstep
      linarith
    have hih : paretoObj lam k r₀ ≤ paretoObj lam k (r + 1) := ih (r + 1) (by omega) (by omega)
    exact le_trans hih hle

theorem isParetoMin_zero_iff (lam : ℝ) (k : ℕ) :
    IsParetoMin lam k 0 ↔ (ceilHalf k : ℝ) ≤ lam := by
  constructor
  · intro hmin
    have h01 : paretoObj lam k 0 ≤ paretoObj lam k 1 := hmin 1
    have hdelta : 0 ≤ paretoDelta lam k 0 := by unfold paretoDelta; linarith
    rw [paretoDelta_eq, pow_zero, Nat.div_one] at hdelta
    linarith
  · intro hlam r
    have hdelta : 0 ≤ paretoDelta lam k 0 := by
      rw [paretoDelta_eq, pow_zero, Nat.div_one]
      linarith
    exact paretoObj_le_of_le_of_nonneg lam k 0 hdelta r (Nat.zero_le r)

theorem isParetoMin_pos_iff (lam : ℝ) (k rStar : ℕ) (hr : 1 ≤ rStar) :
    IsParetoMin lam k rStar ↔
      (ceilHalf (k / 2 ^ rStar) : ℝ) ≤ lam ∧ lam ≤ (ceilHalf (k / 2 ^ (rStar - 1)) : ℝ) := by
  constructor
  · intro hmin
    have hhi : paretoObj lam k rStar ≤ paretoObj lam k (rStar + 1) := hmin (rStar + 1)
    have hlo : paretoObj lam k rStar ≤ paretoObj lam k (rStar - 1) := hmin (rStar - 1)
    have hd1 : 0 ≤ paretoDelta lam k rStar := by unfold paretoDelta; linarith
    have hd0 : paretoDelta lam k (rStar - 1) ≤ 0 := by
      unfold paretoDelta
      have hsub : rStar - 1 + 1 = rStar := by omega
      rw [hsub]
      linarith
    rw [paretoDelta_eq] at hd1 hd0
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩ r
    by_cases hge : rStar ≤ r
    · have hd1 : 0 ≤ paretoDelta lam k rStar := by rw [paretoDelta_eq]; linarith
      exact paretoObj_le_of_le_of_nonneg lam k rStar hd1 r hge
    · have hlt : r ≤ rStar := by omega
      have hneg : ∀ j : ℕ, j < rStar → paretoDelta lam k j ≤ 0 := by
        intro j hj
        have hle : j ≤ rStar - 1 := by omega
        have hmono : paretoDelta lam k j ≤ paretoDelta lam k (rStar - 1) :=
          paretoDelta_monotone lam k hle
        have htop : paretoDelta lam k (rStar - 1) ≤ 0 := by
          rw [paretoDelta_eq]
          linarith
        exact le_trans hmono htop
      exact paretoObj_le_of_le_of_nonpos lam k rStar hneg r hlt

/-! ### 3. Exact Latency-SLA Minimum Refresh Law `r_min(k, L_max)` -/

@[simp] theorem slaCap_zero (L_max : ℕ) : slaCap L_max 0 = L_max := by
  simp [slaCap]

@[simp] theorem slaCap_self (L_max : ℕ) : slaCap L_max L_max = 2 ^ L_max - 1 := by
  simp [slaCap]

theorem slaCap_step_le {L_max r : ℕ} (hr : r < L_max) :
    slaCap L_max r ≤ slaCap L_max (r + 1) := by
  unfold slaCap
  set d := L_max - (r + 1)
  have hsub : L_max - r = d + 1 := by omega
  rw [hsub, pow_succ]
  have hp : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
  have hmul : (d + 1 + 1) * 2 ^ r ≤ (d + 1) * (2 ^ r * 2) := by
    have : (d + 1) * (2 ^ r * 2) = (2 * d + 2) * 2 ^ r := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem slaCap_mono_le {L_max r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ L_max) :
    slaCap L_max r₁ ≤ slaCap L_max r₂ := by
  obtain ⟨d, rfl⟩ : ∃ d, r₂ = r₁ + d := ⟨r₂ - r₁, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : r₁ + d < L_max := by omega
    exact le_trans (ih (by omega) (by omega)) (slaCap_step_le hlt)

theorem r_min_spec {k L_max : ℕ} (hfeas : k + 1 ≤ 2 ^ L_max) :
    r_min k L_max ≤ L_max ∧
    k ≤ slaCap L_max (r_min k L_max) ∧
    ∀ r : ℕ, r < r_min k L_max → slaCap L_max r < k := by
  set p : ℕ → Bool := fun r => decide (k ≤ slaCap L_max r)
  have hex : ∃ r ∈ List.range (L_max + 1), p r = true := by
    refine ⟨L_max, List.mem_range.mpr (Nat.lt_succ_self L_max), ?_⟩
    simp only [p, slaCap_self, decide_eq_true_eq]
    omega
  cases hfind : (List.range (L_max + 1)).find? p with
  | none =>
    rcases hex with ⟨r, hrMem, hrP⟩
    have hfalse := List.find?_eq_none.mp hfind r hrMem
    simp [hrP] at hfalse
  | some rS =>
    have hrEq : r_min k L_max = rS := by
      unfold r_min
      change ((List.range (L_max + 1)).find? p).getD L_max = rS
      rw [hfind]
      rfl
    rw [hrEq]
    rcases List.find?_eq_some_iff_append.mp hfind with ⟨hpTrue, xs, ys, hsplit, hnone⟩
    have hrMem : rS ∈ List.range (L_max + 1) := by
      rw [hsplit]
      simp
    have hrLe : rS ≤ L_max := Nat.le_of_lt_succ (List.mem_range.mp hrMem)
    have hkLe : k ≤ slaCap L_max rS := by
      simpa [p] using hpTrue
    refine ⟨hrLe, hkLe, ?_⟩
    intro r hrlt
    have hlen : xs.length = rS := by
      have hget : (List.range (L_max + 1))[xs.length]'(by rw [hsplit]; simp) = rS := by
        simp [hsplit]
      rw [List.getElem_range] at hget
      exact hget
    have hrInXs : r ∈ xs := by
      have hlenRange : (List.range (L_max + 1)).length = L_max + 1 := List.length_range
      have hget : xs[r]'(by omega) = r := by
        have h1 : (List.range (L_max + 1))[r]'(by omega) = xs[r]'(by omega) := by
          simp [hsplit, List.getElem_append_left (show r < xs.length by omega)]
        rw [List.getElem_range] at h1
        exact h1.symm
      rw [← hget]
      exact List.getElem_mem (by omega)
    have hfalse := hnone r hrInXs
    simp only [p, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hfalse
    exact hfalse

theorem sla_min_refresh_law (k L_max : ℕ) (_hk : 1 ≤ k) (hfeas : k + 1 ≤ 2 ^ L_max) :
    let rS := r_min k L_max
    rS ≤ L_max ∧
    k ≤ K_cap (frontLoaded rS (L_max - rS)) ∧
    (∀ σ : Schedule, σ.length ≤ L_max → k ≤ K_cap σ → rS ≤ refreshCount σ) ∧
    (rS = 0 ↔ k ≤ L_max) ∧
    (0 < rS → rS < L_max → ∀ σ : Schedule, σ.length = L_max → refreshCount σ = rS →
      σ ≠ frontLoaded rS (L_max - rS) → K_cap σ < K_cap (frontLoaded rS (L_max - rS))) := by
  have hspec := r_min_spec hfeas
  set rS := r_min k L_max
  refine ⟨hspec.1, ?_, ?_, ?_, ?_⟩
  · rw [K_cap_frontLoaded_eq_slaCap]; exact hspec.2.1
  · intro σ hlen hcap
    by_contra hlt
    have hlt' : refreshCount σ < rS := by omega
    have h1 : K_cap σ ≤ slaCap L_max (refreshCount σ) := K_cap_le_slaCap_of_length_le hlen
    have h2 : slaCap L_max (refreshCount σ) < k := hspec.2.2 (refreshCount σ) hlt'
    omega
  · constructor
    · intro hr0
      have hcap := hspec.2.1
      rw [hr0, slaCap_zero] at hcap
      exact hcap
    · intro hle
      by_contra hne0
      have hpos : 0 < rS := Nat.pos_of_ne_zero hne0
      have hlt := hspec.2.2 0 hpos
      rw [slaCap_zero] at hlt
      omega
  · intro _ _ σ hlen hrc hne
    have hfc : frozenCount σ = L_max - rS := by
      have := refreshCount_add_frozenCount σ
      omega
    have hne' : σ ≠ frontLoaded (refreshCount σ) (frozenCount σ) := by
      rw [hrc, hfc]; exact hne
    have hlt := K_cap_lt_frontLoaded_of_ne hne'
    rw [K_cap_frontLoaded]
    rw [hrc, hfc] at hlt
    exact hlt

/-! ### 4. Main Theorem 2(c), Complete `MainTheorem2Spec`, and `NV2`/`NV3` Witnesses -/

/-- Complete proof of **Main Theorem 2(c)** matching `MainTheorem2Spec` clauses 11–15 verbatim. -/
theorem mainTheorem2c :
    (∀ (lam : ℝ) (k r : ℕ), paretoDelta lam k r = lam - (ceilHalf (k / 2 ^ r) : ℝ)) ∧
    (∀ (lam : ℝ) (k : ℕ), Monotone (paretoDelta lam k)) ∧
    (∀ (lam : ℝ) (k : ℕ), 0 < lam → 1 ≤ k → (IsParetoMin lam k 0 ↔ (ceilHalf k : ℝ) ≤ lam)) ∧
    (∀ (lam : ℝ) (k rStar : ℕ), 0 < lam → 1 ≤ k → 1 ≤ rStar →
        (IsParetoMin lam k rStar ↔
          (ceilHalf (k / 2 ^ rStar) : ℝ) ≤ lam ∧ lam ≤ (ceilHalf (k / 2 ^ (rStar - 1)) : ℝ))) ∧
    (∀ (k L_max : ℕ), 1 ≤ k → k + 1 ≤ 2 ^ L_max →
        let rS := r_min k L_max
        rS ≤ L_max ∧ k ≤ K_cap (frontLoaded rS (L_max - rS)) ∧
        (∀ σ : Schedule, σ.length ≤ L_max → k ≤ K_cap σ → rS ≤ refreshCount σ) ∧
        (rS = 0 ↔ k ≤ L_max) ∧
        (0 < rS → rS < L_max → ∀ σ : Schedule, σ.length = L_max → refreshCount σ = rS →
          σ ≠ frontLoaded rS (L_max - rS) → K_cap σ < K_cap (frontLoaded rS (L_max - rS)))) := by
  refine ⟨paretoDelta_eq, paretoDelta_monotone, ?_, ?_, sla_min_refresh_law⟩
  · intro lam k _ _; exact isParetoMin_zero_iff lam k
  · intro lam k rStar _ _ hr; exact isParetoMin_pos_iff lam k rStar hr

/-- Complete proof of **`MainTheorem2Spec`** combining Modules 1, 2, and 3 verbatim. -/
theorem mainTheorem2 : MainTheorem2Spec := by
  unfold MainTheorem2Spec
  rcases mainTheorem2a with ⟨ha1, ha2, ha3, ha4, ha5⟩
  rcases mainTheorem2b with ⟨hb1, hb2, hb3, hb4, hb5⟩
  rcases mainTheorem2c with ⟨hc1, hc2, hc3, hc4, hc5⟩
  exact ⟨ha1, ha2, ha3, ha4, ha5, hb1, hb2, hb3, hb4, hb5, hc1, hc2, hc3, hc4, hc5⟩

/-- Concrete kernel witness for **`NV2`**: Top-Layer Frozen Looping strictly beats Per-Layer CoT
at `(L = 2, C = 1)` with identical `(1, 3)` attention FLOPs. -/
theorem nv2_witness :
    K_cap (frontLoaded 1 3) = 7 ∧ K_CoT 2 1 = 6 ∧ K_CoT 2 1 < K_cap (frontLoaded 1 3) := by
  have h1 : K_cap (frontLoaded 1 3) = 7 := by rw [K_cap_frontLoaded]; norm_num
  have h2 : K_CoT 2 1 = 6 := by unfold K_CoT; norm_num
  omega

/-- Concrete kernel witness for **`NV3`**: discrete-convex Pareto optimum at `(k = 10, λ = 2)`
and SLA minimum refresh `r_min 15 6 = 2`. -/
theorem nv3_witness :
    IsParetoMin 2 10 2 ∧ paretoObj 2 10 2 = 6 ∧ paretoObj 2 10 1 = 7 ∧
    paretoObj 2 10 3 = 7 ∧ r_min 15 6 = 2 := by
  have hmin : IsParetoMin 2 10 2 := by
    rw [isParetoMin_pos_iff 2 10 2 (by decide)]
    unfold ceilHalf
    norm_num
  have h2 : paretoObj 2 10 2 = 6 := by unfold paretoObj; norm_num
  have h1 : paretoObj 2 10 1 = 7 := by unfold paretoObj; norm_num
  have h3 : paretoObj 2 10 3 = 7 := by unfold paretoObj; norm_num
  have hr : r_min 15 6 = 2 := by decide
  exact ⟨hmin, h2, h1, h3, hr⟩

end

end RefreshCoT
