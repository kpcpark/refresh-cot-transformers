module

import Mathlib.Tactic
public import RefreshCoT.Statement
public import RefreshCoT.IndistDecompCore

/-!
# Refresh-Scheduled and Chain-of-Thought Transformers
## Module 6: Single-Exponential `r = 0` Frozen Indistinguishable Decomposition (`RefreshCoT/FrozenPCBound.lean`)

Proves **Main Theorem 1(c)**:
- Single-exponential bit-length bound `frozenEm f B ≤ 16 * (f * f + f * max 1 (ceilLog2 B))` for
  all `f ≥ 1, B ≥ 1`, completely eliminating the doubly-exponential `r ≥ 1` tower when `r = 0`,
- Padded base `log₂ Δ₁ = 2Bf + E_x + 2` ensuring `4 * x ≤ Δ_ℓ` unconditionally for every level
  `ℓ ∈ {1, ..., f}` including `ℓ = 1`, and exact closed-form recurrence
  `log₂ Δ_ℓ = (2Bf(2^ℓ - 1) + (E_x + 2) 2^(ℓ - 1)) · x^(ℓ - 1)`,
- Self-contained `r = 0` Frozen Indistinguishable Decomposition on equal-domain un-gated `PC_{f,m}`
  (Conv A, zero external NW93 axiom),
- Exact 1:1 zero-loss `Conv B → Conv A` reduction (`u₀ = 0`, `g₁(·) ≡ z₀`) proving `f` frozen
  rounds fail `PC_{f+1,m}` under A3 §2.3 Conv B and establishing the self-contained strict
  `FLT_p(f) ⊊ FLT_p(f + 1)` hierarchy.
-/

namespace RefreshCoT

@[expose] public section

open Finset

/-! ### 1. Single-Exponential `r = 0` Parameter Tower & Pure-`Nat` Inequalities -/

/-- Exact power-of-2 block base `x = 2 ^ frozenEx f B`. -/
def frozenX (f B : ℕ) : ℕ := 2 ^ frozenEx f B

/-- Exact 0-indexed `log₂ Δ_{k+1}` recurrence (`k = 0` corresponds to `ℓ = 1` padded base). -/
def frozenLogDelta (f B : ℕ) : ℕ → ℕ
  | 0 => 2 * B * f + frozenEx f B + 2
  | k + 1 => 2 * frozenX f B * frozenLogDelta f B k + 2 * B * f * frozenX f B ^ (k + 1)

/-- Exact 0-indexed minimum block size `s_min(k + 1) = 2 ^ ((k + 1) * E_x - 2 * k)`. -/
def frozenSMin (f B k : ℕ) : ℕ := 2 ^ ((k + 1) * frozenEx f B - 2 * k)

theorem ceilLog2_le_sub_one {n : ℕ} (hn : 1 ≤ n) : ceilLog2 n ≤ n - 1 := by
  unfold ceilLog2
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    calc m + 1 + 1 ≤ 2 * (m + 1) := by omega
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 (ih (by omega))
      _ = 2 ^ (m + 1) := by rw [pow_succ']

theorem le_two_pow_ceilLog2 (n : ℕ) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  exact Nat.le_pow_clog (by decide : 1 < 2) n

theorem frozenEx_ge_eight (f B : ℕ) : 8 ≤ frozenEx f B := le_max_left _ _

theorem frozenEx_ge_formula (f B : ℕ) :
    ceilLog2 B + ceilLog2 f + 3 * f + 6 ≤ frozenEx f B := le_max_right _ _

/-- **Main Theorem 1(c), Part 1:** Exact single-exponential exponent bound
`E_m ≤ 16 (f² + f · max 1 (⌈log₂ B⌉))` for all `f ≥ 1, B ≥ 1`. -/
theorem frozenEm_single_exp_bound (f B : ℕ) (hf : 1 ≤ f) (_hB : 1 ≤ B) :
    frozenEm f B ≤ 16 * (f * f + f * max 1 (ceilLog2 B)) := by
  let b' := max 1 (ceilLog2 B)
  have hb'1 : 1 ≤ b' := le_max_left _ _
  have hble : ceilLog2 B ≤ b' := le_max_right _ _
  have hcf : ceilLog2 f ≤ f - 1 := ceilLog2_le_sub_one hf
  have hEx_le : frozenEx f B ≤ b' + 4 * f + 5 := by
    unfold frozenEx
    exact max_le (by omega) (by omega)
  have hprod : (f + 1) * frozenEx f B + 4 ≤ 12 * f * f + 12 * f * b' := by
    have h1 : (f + 1) * frozenEx f B ≤ (f + 1) * (b' + 4 * f + 5) :=
      Nat.mul_le_mul_left (f + 1) hEx_le
    obtain ⟨u, rfl⟩ : ∃ u, f = u + 1 := ⟨f - 1, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, b' = v + 1 := ⟨b' - 1, by omega⟩
    rw [hv] at h1 ⊢
    nlinarith
  have hprod' : 1 + (f + 1) * frozenEx f B + 2 + 1 ≤ 3 * (4 * (f * f + f * b')) := by
    have h12 : 12 * f * f + 12 * f * b' = 3 * (4 * (f * f + f * b')) := by ring
    linarith
  have hdiv : (1 + (f + 1) * frozenEx f B + 2) / 3 + 1 ≤ 4 * (f * f + f * b') := by
    omega
  unfold frozenEm
  have h4 : 4 * ((1 + (f + 1) * frozenEx f B + 2) / 3 + 1) ≤ 4 * (4 * (f * f + f * b')) :=
    Nat.mul_le_mul_left 4 hdiv
  calc 4 * ((1 + (f + 1) * frozenEx f B + 2) / 3 + 1)
      ≤ 4 * (4 * (f * f + f * b')) := h4
    _ = 16 * (f * f + f * b') := by ring

theorem frozenLogDelta_closed (f B k : ℕ) :
    frozenLogDelta f B k =
      (2 * B * f * (2 ^ (k + 1) - 1) + (frozenEx f B + 2) * 2 ^ k) * frozenX f B ^ k := by
  induction k with
  | zero => simp [frozenLogDelta]; omega
  | succ k ih =>
    simp only [frozenLogDelta, ih]
    have hpow_ge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have hsub : 2 * (2 ^ (k + 1) - 1) + 1 = 2 ^ (k + 2) - 1 := by
      have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
      omega
    calc 2 * frozenX f B *
            ((2 * B * f * (2 ^ (k + 1) - 1) + (frozenEx f B + 2) * 2 ^ k) * frozenX f B ^ k) +
            2 * B * f * frozenX f B ^ (k + 1)
        = (2 * B * f * (2 * (2 ^ (k + 1) - 1) + 1) +
            (frozenEx f B + 2) * (2 * 2 ^ k)) * (frozenX f B * frozenX f B ^ k) := by
            rw [pow_succ']; ring
      _ = (2 * B * f * (2 ^ (k + 2) - 1) + (frozenEx f B + 2) * 2 ^ (k + 1)) *
            frozenX f B ^ (k + 1) := by
            rw [hsub, ← pow_succ', ← pow_succ']

theorem frozenLogDelta_ge_ex_add_two (f B k : ℕ) :
    frozenEx f B + 2 ≤ frozenLogDelta f B k := by
  induction k with
  | zero =>
    unfold frozenLogDelta
    omega
  | succ k ih =>
    unfold frozenLogDelta
    have hxpos : 1 ≤ frozenX f B := Nat.one_le_pow _ _ (by decide)
    have hle : frozenLogDelta f B k ≤ 2 * frozenX f B * frozenLogDelta f B k := by nlinarith
    omega

/-- Padded base guarantee: `4 * x ≤ Δ_ℓ` holds unconditionally for ALL `k ≥ 0` (`ℓ ≥ 1`). -/
theorem four_mul_frozenX_le_delta (f B k : ℕ) :
    4 * frozenX f B ≤ 2 ^ frozenLogDelta f B k := by
  calc 4 * frozenX f B
      = 2 ^ (frozenEx f B + 2) := by unfold frozenX; rw [pow_add]; ring
    _ ≤ 2 ^ frozenLogDelta f B k :=
        Nat.pow_le_pow_right (by decide) (frozenLogDelta_ge_ex_add_two f B k)

theorem add_two_le_two_pow_sub_two {d : ℕ} (hd : 8 ≤ d) : d + 2 ≤ 2 ^ (d - 2) := by
  obtain ⟨u, rfl⟩ : ∃ u, d = u + 8 := ⟨d - 8, by omega⟩
  induction u with
  | zero => decide
  | succ u ih =>
    have hsub : u + 1 + 8 - 2 = (u + 8 - 2) + 1 := by omega
    rw [hsub, pow_succ']
    omega

/-- Key exponent dominance: `2 * log₂ Δ_{k+1} < s_min(k + 1)` for every level `k < f`. -/
theorem two_mul_frozenLogDelta_lt_sMin (f B k : ℕ) (hf : 1 ≤ f) (hB : 1 ≤ B) (hk : k < f) :
    2 * frozenLogDelta f B k < frozenSMin f B k := by
  let Ex := frozenEx f B
  have hEx_form : ceilLog2 B + ceilLog2 f + 3 * f + 6 ≤ Ex := frozenEx_ge_formula f B
  have h3k : 3 * k + 3 ≤ 3 * f := by omega
  have h2k_le : 2 * k ≤ Ex := by omega
  have hSMin_eq : frozenSMin f B k = 2 ^ (Ex - 2 * k) * frozenX f B ^ k := by
    unfold frozenSMin frozenX
    rw [← pow_mul, ← pow_add]
    congr 1
    have hmul : (k + 1) * frozenEx f B = Ex + frozenEx f B * k := by
      dsimp only [Ex]; ring
    omega
  rw [frozenLogDelta_closed, hSMin_eq]
  have hxk_pos : 0 < frozenX f B ^ k := Nat.pow_pos (Nat.pow_pos (by decide))
  rw [← mul_assoc]
  refine Nat.mul_lt_mul_of_pos_right ?_ hxk_pos
  -- Multiply both sides by `2 ^ (2 * k)` so RHS becomes `2 ^ Ex`
  have h2k_pos : 0 < 2 ^ (2 * k) := Nat.pow_pos (by decide)
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ (2 * k))
  have hrhs : 2 ^ (Ex - 2 * k) * 2 ^ (2 * k) = 2 ^ Ex := by
    rw [← pow_add, Nat.sub_add_cancel h2k_le]
  rw [hrhs]
  -- Split LHS into two terms, each strictly less than `2 ^ (Ex - 1)`
  have hterm1 : 2 * (2 * B * f * (2 ^ (k + 1) - 1)) * 2 ^ (2 * k) < 2 ^ (Ex - 1) := by
    have hBpow : B ≤ 2 ^ ceilLog2 B := le_two_pow_ceilLog2 B
    have hfpow : f ≤ 2 ^ ceilLog2 f := le_two_pow_ceilLog2 f
    have hsublt : 2 ^ (k + 1) - 1 < 2 ^ (k + 1) :=
      Nat.sub_lt (Nat.pow_pos (by decide)) Nat.zero_lt_one
    have hbf_pos : 0 < 4 * B * f := by nlinarith
    have hlt1 : 2 * (2 * B * f * (2 ^ (k + 1) - 1)) < 4 * B * f * 2 ^ (k + 1) := by
      have := Nat.mul_lt_mul_of_pos_left hsublt hbf_pos
      linarith
    have hlt2 : 2 * (2 * B * f * (2 ^ (k + 1) - 1)) * 2 ^ (2 * k) <
        4 * B * f * 2 ^ (k + 1) * 2 ^ (2 * k) :=
      Nat.mul_lt_mul_of_pos_right hlt1 h2k_pos
    have hle3 : 4 * B * f * 2 ^ (k + 1) * 2 ^ (2 * k) ≤ 2 ^ (Ex - 1) := by
      calc 4 * B * f * 2 ^ (k + 1) * 2 ^ (2 * k)
          = B * f * (2 ^ 2 * 2 ^ (k + 1) * 2 ^ (2 * k)) := by ring
        _ = B * f * 2 ^ (3 * k + 3) := by
            rw [← pow_add, ← pow_add]; congr 2; omega
        _ ≤ 2 ^ ceilLog2 B * 2 ^ ceilLog2 f * 2 ^ (3 * k + 3) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hBpow hfpow)
        _ = 2 ^ (ceilLog2 B + ceilLog2 f + (3 * k + 3)) := by
            rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (Ex - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le hlt2 hle3
  have hterm2 : 2 * ((Ex + 2) * 2 ^ k) * 2 ^ (2 * k) < 2 ^ (Ex - 1) := by
    let d := Ex - (3 * k + 1)
    have hd8 : 8 ≤ d := by omega
    have hcf_d : ceilLog2 f ≤ d - 8 := by omega
    have hfpow : f ≤ 2 ^ ceilLog2 f := le_two_pow_ceilLog2 f
    have hEx_bound : Ex + 2 < 2 ^ (d - 1) := by
      have h1 : d + 2 ≤ 2 ^ (d - 2) := add_two_le_two_pow_sub_two hd8
      have h2 : 3 * 2 ^ ceilLog2 f < 2 ^ (d - 2) := by
        calc 3 * 2 ^ ceilLog2 f
            < 4 * 2 ^ ceilLog2 f := by
              have hpos : 0 < 2 ^ ceilLog2 f := Nat.pow_pos (by decide)
              omega
          _ = 2 ^ (ceilLog2 f + 2) := by rw [pow_add]; ring
          _ ≤ 2 ^ (d - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : Ex + 2 ≤ 3 * 2 ^ ceilLog2 f + (d + 2) := by
        have h3k_le : 3 * k + 1 ≤ 3 * f := by omega
        have hEx_eq : Ex = d + (3 * k + 1) := by omega
        linarith
      have hpow_split : 2 ^ (d - 2) + 2 ^ (d - 2) = 2 ^ (d - 1) := by
        have hsub : d - 1 = (d - 2) + 1 := by omega
        rw [hsub, pow_succ']
        ring
      omega
    have hpow_eq : 2 ^ (d - 1) * 2 ^ (3 * k + 1) = 2 ^ (Ex - 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc 2 * ((Ex + 2) * 2 ^ k) * 2 ^ (2 * k)
        = (Ex + 2) * (2 ^ 1 * 2 ^ k * 2 ^ (2 * k)) := by ring
      _ = (Ex + 2) * 2 ^ (3 * k + 1) := by rw [← pow_add, ← pow_add]; congr 2; omega
      _ < 2 ^ (d - 1) * 2 ^ (3 * k + 1) :=
          Nat.mul_lt_mul_of_pos_right hEx_bound (Nat.pow_pos (by decide))
      _ = 2 ^ (Ex - 1) := hpow_eq
  have hEx_split : 2 ^ (Ex - 1) + 2 ^ (Ex - 1) = 2 ^ Ex := by
    have h1 : 1 ≤ Ex := by omega
    have hsub : Ex = (Ex - 1) + 1 := by omega
    conv_rhs => rw [hsub, pow_succ']
    ring
  have hlhs_eq :
      2 * (2 * B * f * (2 ^ (k + 1) - 1) + (Ex + 2) * 2 ^ k) * 2 ^ (2 * k) =
      2 * (2 * B * f * (2 ^ (k + 1) - 1)) * 2 ^ (2 * k) +
      2 * ((Ex + 2) * 2 ^ k) * 2 ^ (2 * k) := by ring
  rw [hlhs_eq]
  omega

/-- Exact domain-vs-root dominance for `card_bad_image_avoid_root`:
`2 * m^(1/4) * (x^(k+2) + x^(k+1)) ≤ m` for every `k < f`. -/
theorem frozen_bad_dom_bound (f B k : ℕ) (hk : k < f) :
    2 * 2 ^ (frozenEm f B / 4) * (frozenX f B ^ (k + 2) + frozenX f B ^ (k + 1)) ≤
      frozenM f B := by
  have hq : frozenEm f B / 4 = (1 + (f + 1) * frozenEx f B + 2) / 3 + 1 := by
    unfold frozenEm
    omega
  have hEm_eq : frozenEm f B = 4 * (frozenEm f B / 4) := by
    unfold frozenEm
    omega
  have hgap : frozenEm f B / 4 + (f + 1) * frozenEx f B + 4 ≤ frozenEm f B := by
    omega
  have hkEx : (k + 2) * frozenEx f B ≤ (f + 1) * frozenEx f B :=
    Nat.mul_le_mul_right _ (by omega)
  have hx_le : frozenX f B ^ (k + 1) ≤ frozenX f B ^ (k + 2) :=
    Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) (by omega)
  calc 2 * 2 ^ (frozenEm f B / 4) * (frozenX f B ^ (k + 2) + frozenX f B ^ (k + 1))
      ≤ 2 * 2 ^ (frozenEm f B / 4) * (2 * frozenX f B ^ (k + 2)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ 2 * 2 ^ (frozenEm f B / 4) * 2 ^ ((k + 2) * frozenEx f B) := by
        unfold frozenX; rw [← pow_mul, mul_comm (frozenEx f B) (k + 2)]; ring
    _ = 2 ^ (frozenEm f B / 4 + (k + 2) * frozenEx f B + 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ frozenEm f B := Nat.pow_le_pow_right (by decide) (by omega)

theorem frozen_root_pow_le (f B s : ℕ) :
    frozenM f B ^ (s / 4) ≤ (2 ^ (frozenEm f B / 4)) ^ s := by
  unfold frozenM
  rw [← pow_mul, ← pow_mul]
  have hEm_eq : frozenEm f B = 4 * (frozenEm f B / 4) := by
    unfold frozenEm; omega
  refine Nat.pow_le_pow_right (by decide) ?_
  have h4s : 4 * (s / 4) ≤ s := Nat.mul_div_le s 4
  calc frozenEm f B * (s / 4)
      = frozenEm f B / 4 * (4 * (s / 4)) := by
          conv_lhs => rw [hEm_eq]
          ring
    _ ≤ frozenEm f B / 4 * s := Nat.mul_le_mul_left _ h4s

theorem frozenX_mul_sMin_div_four (f B k : ℕ) :
    frozenX f B * (frozenSMin f B k / 4) = frozenSMin f B (k + 1) := by
  have hEx8 : 8 ≤ frozenEx f B := frozenEx_ge_eight f B
  have hexp_ge : 2 ≤ (k + 1) * frozenEx f B - 2 * k := by
    have : 2 * k + 2 ≤ (k + 1) * frozenEx f B := by nlinarith
    omega
  have hdiv : frozenSMin f B k / 4 = 2 ^ ((k + 1) * frozenEx f B - 2 * k - 2) := by
    unfold frozenSMin
    have hsplit : (k + 1) * frozenEx f B - 2 * k =
        ((k + 1) * frozenEx f B - 2 * k - 2) + 2 := by omega
    conv_lhs => rw [hsplit, pow_add]
    have h4 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [h4, Nat.mul_div_cancel _ (by decide)]
  rw [hdiv]
  unfold frozenX frozenSMin
  rw [← pow_add]
  congr 1
  have hmul : (k + 1 + 1) * frozenEx f B = frozenEx f B + (k + 1) * frozenEx f B := by ring
  omega

theorem frozenX_le_frozenM (f B : ℕ) : frozenX f B ≤ frozenM f B := by
  unfold frozenX frozenM
  refine Nat.pow_le_pow_right (by decide) ?_
  unfold frozenEm
  have h1 : frozenEx f B ≤ (f + 1) * frozenEx f B :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos f)
  omega

/-! ### 2. `LayeredPC` Prefix/Suffix Gluing & Frozen-Schedule `HybAR` Lemmas -/

/-- Append one more layer function `g` to a `k`-layer prefix `a : LayeredPC k m`. -/
def snocPC {k m : ℕ} (a : LayeredPC k m) (g : Fin m → Fin m) : LayeredPC (k + 1) m where
  u0 := a.u0
  funcs j := if hj : j.val < k then a.funcs ⟨j.val, hj⟩ else g

theorem layeredPC_ext {k m : ℕ} {a b : LayeredPC k m}
    (hf : a.funcs = b.funcs) (hu : a.u0 = b.u0) : a = b := by
  cases a; cases b; simp only at hf hu; subst hf; subst hu; rfl

theorem snocPC_injective {k m : ℕ} :
    Function.Injective (fun p : LayeredPC k m × (Fin m → Fin m) => snocPC p.1 p.2) := by
  intro ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ heq
  dsimp only at heq
  have hu : a₁.u0 = a₂.u0 := congrArg (LayeredPC.u0 (k := k + 1)) heq
  have hf_eq : a₁.funcs = a₂.funcs := by
    funext j
    have hj := congrFun (congrArg (LayeredPC.funcs (k := k + 1)) heq) j.castSucc
    simpa [snocPC, j.isLt] using hj
  have hg : g₁ = g₂ := by
    have hk := congrFun (congrArg (LayeredPC.funcs (k := k + 1)) heq) ⟨k, Nat.lt_succ_self k⟩
    simpa [snocPC] using hk
  exact Prod.ext (layeredPC_ext hf_eq hu) hg

theorem snocPC_hop {k m : ℕ} (a : LayeredPC k m) (g : Fin m → Fin m) :
    ∀ (t : ℕ) (ht : t ≤ k), (snocPC a g).hop t (Nat.le_succ_of_le ht) = a.hop t ht
  | 0, _ => rfl
  | t + 1, ht => by
    have hlt : t < k := ht
    have hf : (snocPC a g).funcs ⟨t, Nat.le_succ_of_le ht⟩ = a.funcs ⟨t, hlt⟩ := by
      simp [snocPC, hlt]
    rw [LayeredPC.hop, LayeredPC.hop, hf, snocPC_hop a g t (Nat.le_of_succ_le ht)]

theorem snocPC_answer {k m : ℕ} (a : LayeredPC k m) (g : Fin m → Fin m) :
    (snocPC a g).answer = g a.answer := by
  unfold LayeredPC.answer
  simp only [LayeredPC.hop]
  have hf : (snocPC a g).funcs ⟨k, Nat.lt_succ_self k⟩ = g := by
    simp [snocPC]
  rw [hf, snocPC_hop a g k (le_refl k)]

/-- Glue a `k`-layer prefix `a` and an `r`-layer suffix `y` (`k + r = f`) into `LayeredPC f m`. -/
def gluePC {k r f m : ℕ} (hkr : k + r = f)
    (a : LayeredPC k m) (y : Fin r → (Fin m → Fin m)) : LayeredPC f m where
  u0 := a.u0
  funcs j :=
    if hj : j.val < k then a.funcs ⟨j.val, hj⟩
    else y ⟨j.val - k, by omega⟩

theorem gluePC_snocPC {k r f m : ℕ} (hkr : k + (r + 1) = f) (hkr' : (k + 1) + r = f)
    (a : LayeredPC k m) (g : Fin m → Fin m) (z : Fin r → (Fin m → Fin m)) :
    gluePC hkr' (snocPC a g) z = gluePC hkr a (Fin.cons g z) := by
  apply layeredPC_ext
  · funext j
    simp only [gluePC]
    by_cases hlt : j.val < k
    · have hlt1 : j.val < k + 1 := by omega
      simp [hlt, hlt1, snocPC]
    · by_cases heq : j.val = k
      · have hlt1 : j.val < k + 1 := by omega
        have hidx : (⟨j.val - k, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext (by simp [heq])
        simp [hlt, hlt1, snocPC, hidx]
      · have hnot1 : ¬ (j.val < k + 1) := by omega
        have hidx : (⟨j.val - k, by omega⟩ : Fin (r + 1)) =
            Fin.succ ⟨j.val - (k + 1), by omega⟩ := Fin.ext (by simp; omega)
        simp only [hlt, hnot1, ↓reduceDIte]
        rw [hidx, Fin.cons_succ]
  · rfl

theorem gluePC_hop_prefix {k r f m : ℕ} (hkr : k + r = f)
    (a : LayeredPC k m) (y : Fin r → (Fin m → Fin m)) :
    ∀ (t : ℕ) (ht : t ≤ k), (gluePC hkr a y).hop t (by omega) = a.hop t ht
  | 0, _ => rfl
  | t + 1, ht => by
    have hlt : t < k := ht
    have hf : (gluePC hkr a y).funcs ⟨t, by omega⟩ = a.funcs ⟨t, hlt⟩ := by
      simp [gluePC, hlt]
    rw [LayeredPC.hop, LayeredPC.hop, hf, gluePC_hop_prefix hkr a y t (Nat.le_of_succ_le ht)]

theorem gluePC_last_answer {f m : ℕ} (hf : 1 ≤ f) (hkr : (f - 1) + 1 = f)
    (a : LayeredPC (f - 1) m) (y : Fin 1 → (Fin m → Fin m)) :
    (gluePC hkr a y).answer = (y 0) a.answer := by
  unfold LayeredPC.answer
  have hsplit : ∀ (t : ℕ) (ht : t = f), (gluePC hkr a y).hop t (by omega) = (y 0) a.answer := by
    intro t ht
    obtain ⟨p, rfl⟩ : ∃ p, t = p + 1 := ⟨t - 1, by omega⟩
    have hp : p = f - 1 := by omega
    rw [LayeredPC.hop]
    have hnot : ¬ (p < f - 1) := by omega
    have hidx : (⟨p - (f - 1), by omega⟩ : Fin 1) = 0 := Fin.ext (by simp; omega)
    have hfun : (gluePC hkr a y).funcs ⟨p, by omega⟩ = y 0 := by
      simp [gluePC, hnot, hidx]
    rw [hfun]
    have hhop : (gluePC hkr a y).hop p (by omega) = a.hop (f - 1) (le_refl _) := by
      subst hp
      exact gluePC_hop_prefix hkr a y (f - 1) (le_refl _)
    rw [hhop]
    rfl
  exact hsplit f rfl

/-- Context states never change along a pure frozen schedule `List.replicate f StepKind.F`. -/
theorem hybar_frozen_ctx_const {P f B : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ}
    (H : HybARProtocol P CtxIn QIn Out tokCount (List.replicate f StepKind.F) B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) :
    ∀ (n : ℕ) (hn : n ≤ (List.replicate f StepKind.F).length),
      (H.runPrefix x w n hn).1 = fun i => H.initCtx i (x i)
  | 0, _ => rfl
  | n + 1, hn => by
    have his : ((List.replicate f StepKind.F).get ⟨n, hn⟩).isRefresh = false := by
      simp [StepKind.F]
    simp only [HybARProtocol.runPrefix, his, Bool.false_eq_true, ↓reduceIte]
    exact hybar_frozen_ctx_const H x w n (Nat.le_of_succ_le hn)

/-- Exact single-step query evolution under `r = 0` (`List.replicate f StepKind.F`). -/
theorem hybar_frozen_step_Q {P f B : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ}
    (H : HybARProtocol P CtxIn QIn Out tokCount (List.replicate f StepKind.F) B)
    (x : (i : Fin P) → CtxIn i) (w : QIn)
    (n : ℕ) (hn : n + 1 ≤ (List.replicate f StepKind.F).length) :
    (H.runPrefix x w (n + 1) hn).2 =
      H.updateQ ⟨n, hn⟩ (H.runPrefix x w n (Nat.le_of_succ_le hn)).2
        (fun j => H.msgToQ ⟨n, hn⟩ j (H.initCtx j (x j))
          (H.runPrefix x w n (Nat.le_of_succ_le hn)).2) := by
  have his : ((List.replicate f StepKind.F).get ⟨n, hn⟩).isRefresh = false := by
    simp [StepKind.F]
  have hctx := hybar_frozen_ctx_const H x w n (Nat.le_of_succ_le hn)
  simp only [HybARProtocol.runPrefix, his, Bool.false_eq_true, ↓reduceIte, hctx]

/-- Equivalence splitting `Fin (r + 1) → G` into head `G` and tail `Fin r → G`. -/
def finSuccSplitEquiv (r : ℕ) (G : Type*) : (Fin (r + 1) → G) ≃ G × (Fin r → G) where
  toFun y := (y 0, fun j => y j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv y := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    rcases p with ⟨g, z⟩
    ext <;> simp

/-! ### 3. Self-Contained `r = 0` Frozen Indistinguishable Decomposition (Conv A) -/

/-- Level-`k` (`0 ≤ k < f`, `k + r = f`) Single-Exponential Frozen Indistinguishable Decomposition. -/
theorem frozen_id_level (f B : ℕ) (hf : 1 ≤ f) (hB : 1 ≤ B)
    (H : HybARProtocol (f + 1) (PCConvACtxIn f (frozenM f B)) Unit (Fin (frozenM f B))
      (pcConvATokCount f (frozenM f B)) (List.replicate f StepKind.F) B) :
    ∀ (k r : ℕ) (hkr : k + r = f) (hr : 1 ≤ r),
      ∃ (A : Finset (LayeredPC k (frozenM f B)))
        (Y : Finset (Fin r → (Fin (frozenM f B) → Fin (frozenM f B))))
        (qStar : LayeredPC k (frozenM f B) → H.QState),
        frozenSMin f B k ≤ A.card ∧
        A.card ≤ frozenX f B ^ (k + 1) ∧
        Set.InjOn (fun a => a.answer) (A : Set (LayeredPC k (frozenM f B))) ∧
        Fintype.card (Fin r → (Fin (frozenM f B) → Fin (frozenM f B))) ≤
          2 ^ frozenLogDelta f B k * Y.card ∧
        (∀ a ∈ A, ∀ y ∈ Y,
          (H.runPrefix (gluePC hkr a y).toConvACtx () (k + 1) (by simp; omega)).2 = qStar a) := by
  classical
  let m := frozenM f B
  let x := frozenX f B
  let G := Fin m → Fin m
  have hm1 : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
  have hx1 : 1 ≤ x := Nat.one_le_pow _ _ (by decide)
  have hG1 : 1 ≤ Fintype.card G := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.one_le_pow _ _ hm1
  intro k
  induction k with
  | zero =>
    intro r hkr hr
    have hrf : r = f := by omega
    subst r
    -- Build `A₀` of size `x` with distinct `u₀ ∈ Fin m`
    have hxm : x ≤ m := frozenX_le_frozenM f B
    let uFin : Finset (Fin m) := (Finset.univ : Finset (Fin x)).image (fun i => ⟨i.val, lt_of_lt_of_le i.isLt hxm⟩)
    let mkPC0 : Fin m → LayeredPC 0 m := fun u => ⟨Fin.elim0, u⟩
    let A0 : Finset (LayeredPC 0 m) := uFin.image mkPC0
    have hA0_card : A0.card = x := by
      have hinj1 : Function.Injective (fun i : Fin x => (⟨i.val, lt_of_lt_of_le i.isLt hxm⟩ : Fin m)) := by
        intro i₁ i₂ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      have hinj2 : Function.Injective mkPC0 := by
        intro u₁ u₂ h; exact congrArg LayeredPC.u0 h
      simp [A0, uFin, Finset.card_image_of_injective _ hinj2,
        Finset.card_image_of_injective _ hinj1]
    have hA0_inj : Set.InjOn (fun a : LayeredPC 0 m => a.answer) (A0 : Set (LayeredPC 0 m)) := by
      intro a₁ ha₁ a₂ ha₂ heq
      rcases Finset.mem_image.mp ha₁ with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp ha₂ with ⟨u₂, _, rfl⟩
      have hu : u₁ = u₂ := heq
      rw [hu]
    -- One round-0 pigeonhole step over the `r = f` suffix players (`2*B*f` bits)
    have hlen0 : 0 + 1 ≤ (List.replicate f StepKind.F).length := by simp; omega
    let φ0 : (Fin f → G) → Fin f → (Fin (2 * B) → Bool) :=
      fun y j =>
        H.msgToQ ⟨0, hlen0⟩ ⟨j.val + 1, by omega⟩
          (H.initCtx ⟨j.val + 1, by omega⟩ (y j)) (H.initQ ())
    rcases pigeonhole_indexed_bit_fiber (Finset.univ : Finset (Fin f → G)) (2 * B) φ0 with
      ⟨τ0, hτ0⟩
    let Y0 : Finset (Fin f → G) := Finset.univ.filter (fun y => φ0 y = τ0)
    have hY0_card : Fintype.card (Fin f → G) ≤ 2 ^ frozenLogDelta f B 0 * Y0.card := by
      have hexp : Fintype.card (Fin f) * (2 * B) ≤ frozenLogDelta f B 0 := by
        simp only [Fintype.card_fin, frozenLogDelta]
        rw [mul_comm f (2 * B)]
        omega
      calc Fintype.card (Fin f → G)
          = (Finset.univ : Finset (Fin f → G)).card := (Finset.card_univ).symm
        _ ≤ 2 ^ (Fintype.card (Fin f) * (2 * B)) * Y0.card := hτ0
        _ ≤ 2 ^ frozenLogDelta f B 0 * Y0.card :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp)
    have hY0_ne : Y0.Nonempty := by
      have hpos : 0 < Fintype.card (Fin f → G) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        exact Nat.pow_pos hG1
      have hcard_pos : 0 < Y0.card := by
        by_contra h0
        have h0' : Y0.card = 0 := by omega
        rw [h0', Nat.mul_zero] at hY0_card
        omega
      exact Finset.card_pos.mp hcard_pos
    let y0 : Fin f → G := Classical.choose hY0_ne
    have hy0 : y0 ∈ Y0 := Classical.choose_spec hY0_ne
    let qStar0 : LayeredPC 0 m → H.QState :=
      fun a => (H.runPrefix (gluePC hkr a y0).toConvACtx () 1 hlen0).2
    refine ⟨A0, Y0, qStar0, ?_, ?_, hA0_inj, hY0_card, ?_⟩
    · simp [frozenSMin, hA0_card, x, frozenX]
    · simp [hA0_card, x]
    · intro a _ y hy
      dsimp only [qStar0]
      rw [hybar_frozen_step_Q H _ () 0 hlen0, hybar_frozen_step_Q H _ () 0 hlen0]
      have hq0_eq : (H.runPrefix (gluePC hkr a y).toConvACtx () 0 (Nat.le_of_succ_le hlen0)).2 = H.initQ () := rfl
      have hq0_eq0 : (H.runPrefix (gluePC hkr a y0).toConvACtx () 0 (Nat.le_of_succ_le hlen0)).2 = H.initQ () := rfl
      rw [hq0_eq, hq0_eq0]
      congr 1
      funext j
      cases j with
      | mk jv hjv =>
        cases jv with
        | zero => rfl
        | succ u =>
          have hφy : φ0 y = τ0 := (Finset.mem_filter.mp hy).2
          have hφ0 : φ0 y0 = τ0 := (Finset.mem_filter.mp hy0).2
          have hmsg := congrFun (hφy.trans hφ0.symm) ⟨u, by omega⟩
          simpa [φ0, LayeredPC.toConvACtx, gluePC] using hmsg
  | succ k ih =>
    intro r hkr hr
    have hkr_prev : k + (r + 1) = f := by omega
    rcases ih (r + 1) hkr_prev (by omega) with
      ⟨A_prev, Y_prev, qStar_prev, hA_lo, hA_hi, hA_inj, hY_card, hQ_prev⟩
    have hkf : k < f := by omega
    let Z := Fin r → G
    let e := finSuccSplitEquiv r G
    let Y_pair : Finset (G × Z) := Y_prev.image e
    have hYpair_card : Y_pair.card = Y_prev.card := Finset.card_image_of_injective _ e.injective
    have hcard_prod : Fintype.card G * Fintype.card Z = Fintype.card (Fin (r + 1) → G) := by
      rw [← Fintype.card_prod]
      exact (Fintype.card_congr e).symm
    have hYpair_dens : Fintype.card G * Fintype.card Z ≤ 2 ^ frozenLogDelta f B k * Y_pair.card := by
      rw [hcard_prod, hYpair_card]
      exact hY_card
    -- Set up Bad-function oracle and apply Mod 5 `card_bad_image_avoid_root`
    let S : Finset (Fin m) := A_prev.image (fun a => a.answer)
    have hS_card : S.card = A_prev.card := Finset.card_image_of_injOn hA_inj
    let Bad : List G → Finset G :=
      fun gs => Finset.univ.filter (fun g : G => (S.image g \ imageUnion S gs).card < S.card / 4)
    have hBad : ∀ gs : List G, gs.length < x →
        (2 ^ frozenLogDelta f B k) ^ 2 * (Bad gs).card ≤ Fintype.card G := by
      intro gs hgs_lt
      have hk_le : S.card / 4 ≤ m := by
        have hSm : S.card ≤ m := by simpa using Finset.card_le_univ S
        exact le_trans (Nat.div_le_self _ _) hSm
      have hroot : m ^ (S.card / 4) ≤ (2 ^ (frozenEm f B / 4)) ^ S.card :=
        frozen_root_pow_le f B S.card
      have hdom : 2 * 2 ^ (frozenEm f B / 4) * ((imageUnion S gs).card + S.card / 4) ≤ m := by
        have hTle : (imageUnion S gs).card ≤ x ^ (k + 2) := by
          calc (imageUnion S gs).card
              ≤ gs.length * S.card := card_imageUnion_le S gs
            _ ≤ x * x ^ (k + 1) := Nat.mul_le_mul (Nat.le_of_lt hgs_lt) (by rw [hS_card]; exact hA_hi)
            _ = x ^ (k + 2) := by rw [← pow_succ']
        have hkle : S.card / 4 ≤ x ^ (k + 1) :=
          le_trans (Nat.div_le_self _ _) (by rw [hS_card]; exact hA_hi)
        calc 2 * 2 ^ (frozenEm f B / 4) * ((imageUnion S gs).card + S.card / 4)
            ≤ 2 * 2 ^ (frozenEm f B / 4) * (x ^ (k + 2) + x ^ (k + 1)) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add hTle hkle)
          _ ≤ m := frozen_bad_dom_bound f B k hkf
      have hΔ2 : (2 ^ frozenLogDelta f B k) ^ 2 ≤ 2 ^ S.card := by
        rw [← pow_mul, mul_comm (frozenLogDelta f B k) 2]
        have hlt := two_mul_frozenLogDelta_lt_sMin f B k hf hB hkf
        refine Nat.pow_le_pow_right (by decide) ?_
        rw [hS_card]
        omega
      exact card_bad_image_avoid_root hm1 hk_le S (imageUnion S gs) hroot hdom hΔ2
    -- Apply Mod 5 `rectangle_sequence_extraction`
    have h4x : 4 * x ≤ 2 ^ frozenLogDelta f B k := four_mul_frozenX_le_delta f B k
    rcases rectangle_sequence_extraction hx1 h4x hG1 Y_pair hYpair_dens Bad hBad with
      ⟨gs, Z_end, hgs_len, hZend_card, hrect, hgood⟩
    -- Apply Mod 5 `extract_disjoint_lifts` to build `A_next`
    have hfresh : ∀ (i : ℕ) (hi : i < gs.length),
        S.card / 4 ≤ (S.image gs[i] \ imageUnion S (gs.take i)).card := by
      intro i hi
      have hnot := hgood i hi
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    rcases extract_disjoint_lifts A_prev (fun a => a.answer) (S.card / 4) gs hfresh with
      ⟨A_pairs, hAp_mem, hAp_inj, _, hAp_lo, hAp_hi⟩
    let A_next : Finset (LayeredPC (k + 1) m) := A_pairs.image (fun p => snocPC p.1 p.2)
    have hAnext_card : A_next.card = A_pairs.card :=
      Finset.card_image_of_injective _ snocPC_injective
    have hAnext_lo : frozenSMin f B (k + 1) ≤ A_next.card := by
      rw [hAnext_card, ← frozenX_mul_sMin_div_four f B k]
      have hdiv_le : frozenSMin f B k / 4 ≤ S.card / 4 := by
        rw [hS_card]
        exact Nat.div_le_div_right hA_lo
      calc x * (frozenSMin f B k / 4)
          ≤ x * (S.card / 4) := Nat.mul_le_mul_left x hdiv_le
        _ = gs.length * (S.card / 4) := by rw [hgs_len]
        _ ≤ A_pairs.card := hAp_lo
    have hAnext_hi : A_next.card ≤ x ^ (k + 2) := by
      rw [hAnext_card]
      calc A_pairs.card
          ≤ gs.length * S.card := hAp_hi
        _ = x * A_prev.card := by rw [hgs_len, hS_card]
        _ ≤ x * x ^ (k + 1) := Nat.mul_le_mul_left x hA_hi
        _ = x ^ (k + 2) := by rw [← pow_succ']
    have hAnext_inj : Set.InjOn (fun a : LayeredPC (k + 1) m => a.answer) (A_next : Set (LayeredPC (k + 1) m)) := by
      intro a₁ ha₁ a₂ ha₂ heq
      rcases Finset.mem_image.mp ha₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp ha₂ with ⟨p₂, hp₂, rfl⟩
      have heq' : p₁.2 p₁.1.answer = p₂.2 p₂.1.answer := by
        simpa [snocPC_answer] using heq
      have hp : p₁ = p₂ := hAp_inj hp₁ hp₂ heq'
      rw [hp]
    -- One round-`(k + 1)` pigeonhole step on `Z_end` (`≤ 2 * B * f * x^(k+1)` bits)
    have hlen_k1 : k + 1 + 1 ≤ (List.replicate f StepKind.F).length := by simp; omega
    let φ : Z → (A_prev × Fin r) → (Fin (2 * B) → Bool) :=
      fun z q =>
        H.msgToQ ⟨k + 1, hlen_k1⟩ ⟨(k + 1 + q.2.val) + 1, by omega⟩
          (H.initCtx ⟨(k + 1 + q.2.val) + 1, by omega⟩ (z q.2)) (qStar_prev q.1.1)
    rcases pigeonhole_indexed_bit_fiber Z_end (2 * B) φ with ⟨τ, hτ⟩
    let Y_next : Finset Z := Z_end.filter (fun z => φ z = τ)
    have hYnext_card : Fintype.card Z ≤ 2 ^ frozenLogDelta f B (k + 1) * Y_next.card := by
      have hexp_le : Fintype.card (A_prev × Fin r) * (2 * B) ≤ 2 * B * f * x ^ (k + 1) := by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
        have hr_le : r ≤ f := by omega
        calc A_prev.card * r * (2 * B)
            = 2 * B * r * A_prev.card := by ring
          _ ≤ 2 * B * f * x ^ (k + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hr_le) hA_hi
      have hstep : Z_end.card ≤ 2 ^ (2 * B * f * x ^ (k + 1)) * Y_next.card :=
        le_trans hτ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le))
      calc Fintype.card Z
          ≤ (2 ^ frozenLogDelta f B k) ^ (2 * x) * Z_end.card := hZend_card
        _ ≤ (2 ^ frozenLogDelta f B k) ^ (2 * x) * (2 ^ (2 * B * f * x ^ (k + 1)) * Y_next.card) :=
            Nat.mul_le_mul_left _ hstep
        _ = 2 ^ (2 * x * frozenLogDelta f B k + 2 * B * f * x ^ (k + 1)) * Y_next.card := by
            rw [← mul_assoc, ← pow_mul, mul_comm (frozenLogDelta f B k) (2 * x), ← pow_add]
        _ = 2 ^ frozenLogDelta f B (k + 1) * Y_next.card := rfl
    -- Pick one witness `z0 ∈ Y_next` to define `qStar_next`
    have hYnext_ne : Y_next.Nonempty := by
      have hZpos : 0 < Fintype.card Z := by
        rw [Fintype.card_fun, Fintype.card_fin]
        exact Nat.pow_pos hG1
      have hpos : 0 < Y_next.card := by
        by_contra h0
        have h0' : Y_next.card = 0 := by omega
        rw [h0', Nat.mul_zero] at hYnext_card
        omega
      exact Finset.card_pos.mp hpos
    let z0 : Z := Classical.choose hYnext_ne
    have hz0 : z0 ∈ Y_next := Classical.choose_spec hYnext_ne
    let qStar_next : LayeredPC (k + 1) m → H.QState :=
      fun a' => (H.runPrefix (gluePC hkr a' z0).toConvACtx () (k + 2) hlen_k1).2
    refine ⟨A_next, Y_next, qStar_next, hAnext_lo, hAnext_hi, hAnext_inj, hYnext_card, ?_⟩
    intro a' ha' z hz
    rcases Finset.mem_image.mp ha' with ⟨⟨a, g⟩, hag, rfl⟩
    rcases hAp_mem (a, g) hag with ⟨ha_prev, hg_gs⟩
    have hz_end : z ∈ Z_end := (Finset.mem_filter.mp hz).1
    have hz0_end : z0 ∈ Z_end := (Finset.mem_filter.mp hz0).1
    have hpair_z : (g, z) ∈ Y_pair := hrect g hg_gs z hz_end
    have hpair_z0 : (g, z0) ∈ Y_pair := hrect g hg_gs z0 hz0_end
    have hcons_mem : ∀ w : Z, (g, w) ∈ Y_pair → Fin.cons g w ∈ Y_prev := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, hye⟩
      have hinv : y = Fin.cons g w := by
        calc y = e.symm (e y) := (e.symm_apply_apply y).symm
          _ = e.symm (g, w) := by rw [hye]
          _ = Fin.cons g w := rfl
      exact hinv ▸ hy
    have hQ_z : (H.runPrefix (gluePC hkr (snocPC a g) z).toConvACtx () (k + 1)
        (Nat.le_of_succ_le hlen_k1)).2 = qStar_prev a := by
      rw [gluePC_snocPC hkr_prev hkr a g z]
      exact hQ_prev a ha_prev (Fin.cons g z) (hcons_mem z hpair_z)
    have hQ_z0 : (H.runPrefix (gluePC hkr (snocPC a g) z0).toConvACtx () (k + 1)
        (Nat.le_of_succ_le hlen_k1)).2 = qStar_prev a := by
      rw [gluePC_snocPC hkr_prev hkr a g z0]
      exact hQ_prev a ha_prev (Fin.cons g z0) (hcons_mem z0 hpair_z0)
    dsimp only [qStar_next]
    rw [hybar_frozen_step_Q H _ () (k + 1) hlen_k1, hybar_frozen_step_Q H _ () (k + 1) hlen_k1,
      hQ_z, hQ_z0]
    congr 1
    funext j
    cases j with
    | mk jv hjv =>
      cases jv with
      | zero => rfl
      | succ idx =>
        by_cases hlt : idx < k + 1
        · have hctx_eq :
              (gluePC hkr (snocPC a g) z).toConvACtx ⟨idx + 1, hjv⟩ =
              (gluePC hkr (snocPC a g) z0).toConvACtx ⟨idx + 1, hjv⟩ := by
            dsimp only [LayeredPC.toConvACtx, gluePC]
            split_ifs
            rfl
          rw [hctx_eq]
        · have hu_lt : idx - (k + 1) < r := by omega
          let u : Fin r := ⟨idx - (k + 1), hu_lt⟩
          have hφz : φ z = τ := (Finset.mem_filter.mp hz).2
          have hφ0 : φ z0 = τ := (Finset.mem_filter.mp hz0).2
          have hmsg := congrFun (hφz.trans hφ0.symm) (⟨a, ha_prev⟩, u)
          have hidx_eq : k + 1 + u.val = idx := by dsimp only [u]; omega
          have hctx_z : (gluePC hkr (snocPC a g) z).toConvACtx ⟨idx + 1, hjv⟩ = z u := by
            dsimp only [LayeredPC.toConvACtx, gluePC]
            split_ifs
            rfl
          have hctx_z0 : (gluePC hkr (snocPC a g) z0).toConvACtx ⟨idx + 1, hjv⟩ = z0 u := by
            dsimp only [LayeredPC.toConvACtx, gluePC]
            split_ifs
            rfl
          rw [hctx_z, hctx_z0]
          dsimp only [φ] at hmsg
          have hconv :
              ∀ (p : ℕ) (hp : p + 1 < f + 1), p = k + 1 + u.val →
                H.msgToQ ⟨k + 1, hlen_k1⟩ ⟨p + 1, hp⟩ (H.initCtx ⟨p + 1, hp⟩ (z u)) (qStar_prev a) =
                H.msgToQ ⟨k + 1, hlen_k1⟩ ⟨p + 1, hp⟩ (H.initCtx ⟨p + 1, hp⟩ (z0 u)) (qStar_prev a) := by
            intro p hp heqp
            subst heqp
            exact hmsg
          exact hconv idx hjv hidx_eq.symm

/-- **Main Theorem 1(c), Part 2 (Conv A):** No `f`-round `r = 0` protocol `HybAR(F^f, B)` can
solve equal-domain un-gated `PC_{f, frozenM f B}` (zero external NW93 axiom). -/
theorem frozen_convA_lower_bound (f B : ℕ) (hf : 1 ≤ f) (hB : 1 ≤ B)
    (H : HybARProtocol (f + 1) (PCConvACtxIn f (frozenM f B)) Unit (Fin (frozenM f B))
      (pcConvATokCount f (frozenM f B)) (List.replicate f StepKind.F) B) :
    ∃ inst : LayeredPC f (frozenM f B), H.eval inst.toConvACtx () ≠ inst.answer := by
  classical
  let m := frozenM f B
  let G := Fin m → Fin m
  have hm2 : 2 ≤ m := by
    unfold m frozenM frozenEm
    have h1 : 1 ≤ 4 * ((1 + (f + 1) * frozenEx f B + 2) / 3 + 1) := by omega
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (4 * ((1 + (f + 1) * frozenEx f B + 2) / 3 + 1)) :=
          Nat.pow_le_pow_right (by decide) h1
  have hkr : (f - 1) + 1 = f := by omega
  rcases frozen_id_level f B hf hB H (f - 1) 1 hkr (le_refl 1) with
    ⟨A, Y, qStar, hA_lo, _, hA_inj, hY_card, hQ⟩
  by_contra hsolves
  push Not at hsolves
  let S : Finset (Fin m) := A.image (fun a => a.answer)
  have hS_card : S.card = A.card := Finset.card_image_of_injOn hA_inj
  -- Define target output `c v := H.readout (qStar a)` for the unique `a ∈ A` with `a.answer = v`
  let c : Fin m → Fin m := fun v =>
    if hv : v ∈ S then
      H.readout (qStar (Classical.choose (Finset.mem_image.mp hv)))
    else ⟨0, by omega⟩
  have hc_eq : ∀ a ∈ A, c a.answer = H.readout (qStar a) := by
    intro a ha
    have hv : a.answer ∈ S := Finset.mem_image_of_mem _ ha
    simp only [c, hv, ↓reduceDIte]
    have hspec := Classical.choose_spec (Finset.mem_image.mp hv)
    have ha_eq : Classical.choose (Finset.mem_image.mp hv) = a := hA_inj hspec.1 ha hspec.2
    rw [ha_eq]
  -- Every `y ∈ Y` must satisfy `∀ v ∈ S, (y 0) v = c v`
  let agree : Finset G := Finset.univ.filter (fun g : G => ∀ v ∈ S, g v = c v)
  have hY_le_agree : Y.card ≤ agree.card := by
    have hinj : Function.Injective (fun y : Fin 1 → G => y 0) := by
      intro y₁ y₂ h
      funext i
      have hi : i = 0 := Fin.eq_zero i
      rw [hi]; exact h
    rw [← Finset.card_image_of_injective Y hinj]
    refine Finset.card_le_card (fun g hg => ?_)
    rcases Finset.mem_image.mp hg with ⟨y, hy, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun v hv => ?_⟩
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    have heval : H.eval (gluePC hkr a y).toConvACtx () = H.readout (qStar a) := by
      unfold HybARProtocol.eval
      have hlen_eq : (List.replicate f StepKind.F).length = (f - 1) + 1 := by simp; omega
      have hq := hQ a ha y hy
      have hrun_eq :
          (H.runPrefix (gluePC hkr a y).toConvACtx () (List.replicate f StepKind.F).length (le_refl _)).2 =
          (H.runPrefix (gluePC hkr a y).toConvACtx () ((f - 1) + 1) (by simp; omega)).2 := by
        congr 2
      rw [hrun_eq, hq]
    have hcorr := hsolves (gluePC hkr a y)
    rw [heval, gluePC_last_answer hf hkr a y] at hcorr
    rw [hc_eq a ha]
    exact hcorr.symm
  -- Compare `m ^ S.card * Y.card ≤ |G|` against `|G| ≤ 2 ^ logD * Y.card`
  have hcard1G : Fintype.card (Fin 1 → G) = Fintype.card G := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_one]
  have hGpos : 0 < Fintype.card G := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos (by omega)
  have hYpos : 0 < Y.card := by
    by_contra h0
    have h0' : Y.card = 0 := by omega
    rw [h0', Nat.mul_zero, hcard1G] at hY_card
    omega
  have hmS_le : m ^ S.card * Y.card ≤ 2 ^ frozenLogDelta f B (f - 1) * Y.card := by
    calc m ^ S.card * Y.card
        ≤ m ^ S.card * agree.card := Nat.mul_le_mul_left _ hY_le_agree
      _ = Fintype.card G := card_agree_on_set_mul S c
      _ = Fintype.card (Fin 1 → G) := hcard1G.symm
      _ ≤ 2 ^ frozenLogDelta f B (f - 1) * Y.card := hY_card
  have hmS_le_D : m ^ S.card ≤ 2 ^ frozenLogDelta f B (f - 1) :=
    Nat.le_of_mul_le_mul_right hmS_le hYpos
  have hlt_exp : frozenLogDelta f B (f - 1) < S.card := by
    have hlt := two_mul_frozenLogDelta_lt_sMin f B (f - 1) hf hB (by omega)
    rw [hS_card]
    omega
  have hD_lt_mS : 2 ^ frozenLogDelta f B (f - 1) < m ^ S.card := by
    calc 2 ^ frozenLogDelta f B (f - 1)
        < 2 ^ S.card := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt_exp
      _ ≤ m ^ S.card := Nat.pow_le_pow_left hm2 S.card
  omega

/-! ### 4. Exact 1:1 `Conv B → Conv A` Reduction & Main Theorem 1(c) Assembly -/

/-- Lift a Conv A instance `PC_{f,m}` to a Conv B instance `PC_{f+1,m}` by fixing `u₀ = 0` and
prepending the constant function `g₁(·) ≡ inst.u0`. -/
def liftConvAtoConvB {f m : ℕ} (hm : 0 < m) (inst : LayeredPC f m) : LayeredPC (f + 1) m where
  u0 := ⟨0, hm⟩
  funcs j := match j with
    | ⟨0, _⟩ => fun _ => inst.u0
    | ⟨ℓ + 1, hℓ⟩ => inst.funcs ⟨ℓ, Nat.lt_of_succ_lt_succ hℓ⟩

theorem liftConvAtoConvB_hop {f m : ℕ} (hm : 0 < m) (inst : LayeredPC f m) :
    ∀ (t : ℕ) (ht : t ≤ f),
      (liftConvAtoConvB hm inst).hop (t + 1) (Nat.succ_le_succ ht) = inst.hop t ht
  | 0, _ => rfl
  | t + 1, ht => by
    change (liftConvAtoConvB hm inst).funcs ⟨t + 1, Nat.succ_le_succ ht⟩
        ((liftConvAtoConvB hm inst).hop (t + 1) (Nat.le_of_succ_le (Nat.succ_le_succ ht))) =
      inst.funcs ⟨t, ht⟩ (inst.hop t (Nat.le_of_succ_le ht))
    rw [liftConvAtoConvB_hop hm inst t (Nat.le_of_succ_le ht)]
    rfl

theorem liftConvAtoConvB_answer {f m : ℕ} (hm : 0 < m) (inst : LayeredPC f m) :
    (liftConvAtoConvB hm inst).answer = inst.answer :=
  liftConvAtoConvB_hop hm inst f (le_refl f)

/-- Reduce any Conv B `r = 0` protocol on `PC_{f+1, m}` to a Conv A `r = 0` protocol on `PC_{f, m}`. -/
def reduceConvBtoConvA {f m B : ℕ} (hm : 0 < m)
    (H : HybARProtocol (f + 1) (PCConvBCtxIn (f + 1) m) (Fin m) (Fin m)
      (pcConvBTokCount (f + 1) m) (List.replicate f StepKind.F) B) :
    HybARProtocol (f + 1) (PCConvACtxIn f m) Unit (Fin m)
      (pcConvATokCount f m) (List.replicate f StepKind.F) B where
  CtxState := H.CtxState
  QState := H.QState
  initCtx i := match i with
    | ⟨0, h0⟩ => fun z0 => H.initCtx ⟨0, h0⟩ (fun _ => z0)
    | ⟨ℓ + 1, hℓ⟩ => fun g => H.initCtx ⟨ℓ + 1, hℓ⟩ g
  initQ _ := H.initQ ⟨0, hm⟩
  msgCtx _ _ _ _ _ _ _ := false
  updateCtx _ _ st _ := st
  msgToQ := H.msgToQ
  updateQ := H.updateQ
  readout := H.readout

theorem reduceConvBtoConvA_runPrefix {f m B : ℕ} (hm : 0 < m)
    (H : HybARProtocol (f + 1) (PCConvBCtxIn (f + 1) m) (Fin m) (Fin m)
      (pcConvBTokCount (f + 1) m) (List.replicate f StepKind.F) B)
    (inst : LayeredPC f m) :
    ∀ (n : ℕ) (hn : n ≤ (List.replicate f StepKind.F).length),
      ((reduceConvBtoConvA hm H).runPrefix inst.toConvACtx () n hn).2 =
        (H.runPrefix (liftConvAtoConvB hm inst).funcs (liftConvAtoConvB hm inst).u0 n hn).2
  | 0, _ => rfl
  | n + 1, hn => by
    have h1 := hybar_frozen_step_Q (reduceConvBtoConvA hm H) inst.toConvACtx () n hn
    have h2 := hybar_frozen_step_Q H (liftConvAtoConvB hm inst).funcs (liftConvAtoConvB hm inst).u0 n hn
    rw [h1, h2, reduceConvBtoConvA_runPrefix hm H inst n (Nat.le_of_succ_le hn)]
    congr 1
    funext j
    cases j with
    | mk jv hjv =>
      cases jv with
      | zero => rfl
      | succ ℓ => rfl

/-- **Main Theorem 1(c), Part 3 (Conv B — A3 §2.3):** Exact 1:1 zero-loss reduction from Conv B on
`PC_{f+1, frozenM f B}` to Conv A on `PC_{f, frozenM f B}`, proving `f` frozen rounds unconditionally
fail `PC_{f+1, m}` and establishing the self-contained strict `FLT_p(f) ⊊ FLT_p(f + 1)` hierarchy. -/
theorem frozen_convB_lower_bound (f B : ℕ) (hf : 1 ≤ f) (hB : 1 ≤ B)
    (H : HybARProtocol (f + 1) (PCConvBCtxIn (f + 1) (frozenM f B)) (Fin (frozenM f B))
      (Fin (frozenM f B)) (pcConvBTokCount (f + 1) (frozenM f B))
      (List.replicate f StepKind.F) B) :
    ∃ inst : LayeredPC (f + 1) (frozenM f B), H.eval inst.funcs inst.u0 ≠ inst.answer := by
  have hm : 0 < frozenM f B := Nat.pow_pos (by decide)
  rcases frozen_convA_lower_bound f B hf hB (reduceConvBtoConvA hm H) with ⟨instA, hne⟩
  refine ⟨liftConvAtoConvB hm instA, ?_⟩
  rw [liftConvAtoConvB_answer hm instA]
  have heval : (reduceConvBtoConvA hm H).eval instA.toConvACtx () =
      H.eval (liftConvAtoConvB hm instA).funcs (liftConvAtoConvB hm instA).u0 := by
    unfold HybARProtocol.eval
    exact congrArg H.readout (reduceConvBtoConvA_runPrefix hm H instA _ (le_refl _))
  rw [← heval]
  exact hne

/-- Complete **Main Theorem 1(c)** assembly matching `MainTheorem1Spec` verbatim. -/
theorem mainTheorem1c :
    ∀ (f B : ℕ), 1 ≤ f → 1 ≤ B →
      frozenEm f B ≤ 16 * (f * f + f * max 1 (ceilLog2 B)) ∧
      (∀ (H : HybARProtocol (f + 1) (PCConvACtxIn f (frozenM f B)) Unit (Fin (frozenM f B))
          (pcConvATokCount f (frozenM f B)) (List.replicate f StepKind.F) B),
        ∃ inst : LayeredPC f (frozenM f B), H.eval inst.toConvACtx () ≠ inst.answer) ∧
      (∀ (H : HybARProtocol (f + 1) (PCConvBCtxIn (f + 1) (frozenM f B)) (Fin (frozenM f B))
          (Fin (frozenM f B)) (pcConvBTokCount (f + 1) (frozenM f B))
          (List.replicate f StepKind.F) B),
        ∃ inst : LayeredPC (f + 1) (frozenM f B), H.eval inst.funcs inst.u0 ≠ inst.answer) := by
  intro f B hf hB
  exact ⟨frozenEm_single_exp_bound f B hf hB,
    frozen_convA_lower_bound f B hf hB,
    frozen_convB_lower_bound f B hf hB⟩

end

end RefreshCoT
