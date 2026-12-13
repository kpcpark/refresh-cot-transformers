module

import Mathlib.Tactic
public import RefreshCoT.Statement

/-!
# Refresh-Scheduled and Chain-of-Thought Transformers
## Module 1: Exact Refresh-Schedule Capacity Calculus (`RefreshCoT/ScheduleCalculus.lean`)

Proves **Main Theorem 2(a)** and the exact CoT-dominance and SLA schedule-capacity identities:
- Exact equivalence between dynamical state evolution `scheduleRunState σ` and closed-form
  `K_cap σ = (2^r - 1) + ∑_{σ_t = F} 2^{r_{<t}(σ)}`,
- Composition law `K_cap (σ₁ ++ σ₂) = K_cap σ₁ + 2 ^ refreshCount σ₁ * K_cap σ₂`,
- Adjacent `FR → RF` swap gain `+ 2 ^ refreshCount pre`,
- Exact inversion deficit identity `K_cap (R^r F^f) = K_cap σ + inversionDeficit σ`,
- Strict extremal sandwich `F^f R^r ≤ σ ≤ R^r F^f` with uniqueness for all `r ≥ 1, f ≥ 1`,
- Exact apples-to-apples CoT dominance identities (`R^{L-1} F^{C·L+1}` vs `K_CoT L C`),
- Prefix-horizon and length-bounded SLA helper lemmas for Modules 2 and 3.
-/

namespace RefreshCoT

@[expose] public section

open Finset

/-! ### 1. Basic `StepKind` & Schedule Counting Lemmas -/

theorem stepKind_R_ne_F : StepKind.R ≠ StepKind.F := by
  intro h
  have h1 : StepKind.R.isRefresh = StepKind.F.isRefresh := congrArg StepKind.isRefresh h
  simp [StepKind.R, StepKind.F] at h1

theorem stepKind_eq_R_or_F (s : StepKind) : s = StepKind.R ∨ s = StepKind.F := by
  cases s with
  | mk b =>
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem stepKind_eq_R_iff (s : StepKind) : s = StepKind.R ↔ s.isRefresh = true := by
  cases s with
  | mk b => cases b <;> decide

theorem stepKind_eq_F_iff (s : StepKind) : s = StepKind.F ↔ s.isRefresh = false := by
  cases s with
  | mk b => cases b <;> decide

@[simp] theorem refreshCount_nil : refreshCount [] = 0 := rfl
@[simp] theorem frozenCount_nil : frozenCount [] = 0 := rfl

@[simp] theorem refreshCount_cons_R (σ : Schedule) :
    refreshCount (StepKind.R :: σ) = refreshCount σ + 1 := by
  simp [refreshCount]

@[simp] theorem refreshCount_cons_F (σ : Schedule) :
    refreshCount (StepKind.F :: σ) = refreshCount σ := by
  simp [refreshCount, stepKind_R_ne_F.symm]

@[simp] theorem frozenCount_cons_R (σ : Schedule) :
    frozenCount (StepKind.R :: σ) = frozenCount σ := by
  simp [frozenCount, stepKind_R_ne_F]

@[simp] theorem frozenCount_cons_F (σ : Schedule) :
    frozenCount (StepKind.F :: σ) = frozenCount σ + 1 := by
  simp [frozenCount]

theorem refreshCount_append (σ₁ σ₂ : Schedule) :
    refreshCount (σ₁ ++ σ₂) = refreshCount σ₁ + refreshCount σ₂ := by
  simp [refreshCount, List.count_append]

theorem frozenCount_append (σ₁ σ₂ : Schedule) :
    frozenCount (σ₁ ++ σ₂) = frozenCount σ₁ + frozenCount σ₂ := by
  simp [frozenCount, List.count_append]

@[simp] theorem refreshCount_replicate_R (r : ℕ) :
    refreshCount (List.replicate r StepKind.R) = r := by
  simp [refreshCount]

@[simp] theorem refreshCount_replicate_F (f : ℕ) :
    refreshCount (List.replicate f StepKind.F) = 0 := by
  rw [refreshCount, List.count_replicate]
  simp [stepKind_R_ne_F.symm]

@[simp] theorem frozenCount_replicate_R (r : ℕ) :
    frozenCount (List.replicate r StepKind.R) = 0 := by
  rw [frozenCount, List.count_replicate]
  simp [stepKind_R_ne_F]

@[simp] theorem frozenCount_replicate_F (f : ℕ) :
    frozenCount (List.replicate f StepKind.F) = f := by
  simp [frozenCount]

@[simp] theorem refreshCount_frontLoaded (r f : ℕ) : refreshCount (frontLoaded r f) = r := by
  simp [frontLoaded, refreshCount_append]

@[simp] theorem frozenCount_frontLoaded (r f : ℕ) : frozenCount (frontLoaded r f) = f := by
  simp [frontLoaded, frozenCount_append]

@[simp] theorem length_frontLoaded (r f : ℕ) : (frontLoaded r f).length = r + f := by
  simp [frontLoaded]

@[simp] theorem refreshCount_backLoaded (r f : ℕ) : refreshCount (backLoaded r f) = r := by
  simp [backLoaded, refreshCount_append]

@[simp] theorem frozenCount_backLoaded (r f : ℕ) : frozenCount (backLoaded r f) = f := by
  simp [backLoaded, frozenCount_append]

@[simp] theorem length_backLoaded (r f : ℕ) : (backLoaded r f).length = f + r := by
  simp [backLoaded]

theorem refreshCount_add_frozenCount (σ : Schedule) :
    refreshCount σ + frozenCount σ = σ.length := by
  induction σ with
  | nil => simp
  | cons s tl ih =>
    rcases stepKind_eq_R_or_F s with rfl | rfl <;> simp <;> omega

theorem refreshCount_le_length (σ : Schedule) : refreshCount σ ≤ σ.length := by
  have := refreshCount_add_frozenCount σ
  omega

theorem frozenCount_eq_card_fin (σ : Schedule) :
    frozenCount σ = (Finset.univ.filter (fun i : Fin σ.length => σ.get i = StepKind.F)).card := by
  induction σ with
  | nil => simp
  | cons s tl ih =>
    have hsplit :
        (Finset.univ.filter (fun i : Fin (s :: tl).length => (s :: tl).get i = StepKind.F)).card =
          (if s = StepKind.F then 1 else 0) +
          (Finset.univ.filter (fun i : Fin tl.length => tl.get i = StepKind.F)).card := by
      simp only [Finset.card_filter]
      change (∑ i : Fin (tl.length + 1), if (s :: tl).get i = StepKind.F then 1 else 0) = _
      rw [Fin.sum_univ_succ]
      simp
      rfl
    rw [hsplit, ← ih]
    rcases stepKind_eq_R_or_F s with rfl | rfl
    · simp [stepKind_R_ne_F]
    · simp [add_comm]

theorem refreshBefore_le_refreshCount (σ : Schedule) (t : ℕ) :
    refreshBefore σ t ≤ refreshCount σ := by
  unfold refreshBefore refreshCount
  have h : σ.take t ++ σ.drop t = σ := List.take_append_drop t σ
  have hc : (σ.take t ++ σ.drop t).count StepKind.R = σ.count StepKind.R := congrArg _ h
  rw [List.count_append] at hc
  omega

theorem refreshBefore_cons_R (σ : Schedule) (t : ℕ) :
    refreshBefore (StepKind.R :: σ) (t + 1) = refreshBefore σ t + 1 := by
  simp [refreshBefore]

theorem refreshBefore_cons_F (σ : Schedule) (t : ℕ) :
    refreshBefore (StepKind.F :: σ) (t + 1) = refreshBefore σ t := by
  simp [refreshBefore, stepKind_R_ne_F.symm]

@[simp] theorem refreshBefore_zero (σ : Schedule) : refreshBefore σ 0 = 0 := by
  simp [refreshBefore]

theorem refreshBefore_eq_refreshCount_of_ge {σ : Schedule} {t : ℕ} (ht : σ.length ≤ t) :
    refreshBefore σ t = refreshCount σ := by
  simp [refreshBefore, refreshCount, List.take_of_length_le ht]

/-! ### 2. Recursive Structure & Dynamical Equivalence of `K_cap` -/

@[simp] theorem frozenContribution_nil : frozenContribution [] = 0 := by
  simp [frozenContribution]

theorem frozenContribution_cons_R (σ : Schedule) :
    frozenContribution (StepKind.R :: σ) = 2 * frozenContribution σ := by
  unfold frozenContribution
  change (∑ i : Fin (σ.length + 1),
      if (StepKind.R :: σ).get i = StepKind.F then 2 ^ refreshBefore (StepKind.R :: σ) i.val else 0) = _
  rw [Fin.sum_univ_succ]
  simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
    List.getElem_cons_succ, stepKind_R_ne_F, ↓reduceIte, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  split_ifs
  · rw [refreshBefore_cons_R, pow_succ, mul_comm]
  · simp

theorem frozenContribution_cons_F (σ : Schedule) :
    frozenContribution (StepKind.F :: σ) = 1 + frozenContribution σ := by
  unfold frozenContribution
  change (∑ i : Fin (σ.length + 1),
      if (StepKind.F :: σ).get i = StepKind.F then 2 ^ refreshBefore (StepKind.F :: σ) i.val else 0) = _
  rw [Fin.sum_univ_succ]
  simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
    List.getElem_cons_succ, ↓reduceIte, refreshBefore_zero, pow_zero]
  congr 1

@[simp] theorem K_cap_nil : K_cap [] = 0 := by
  simp [K_cap]

theorem K_cap_cons_R (σ : Schedule) :
    K_cap (StepKind.R :: σ) = 1 + 2 * K_cap σ := by
  unfold K_cap
  rw [refreshCount_cons_R, frozenContribution_cons_R]
  have hpos : 1 ≤ 2 ^ refreshCount σ := Nat.one_le_pow _ _ (by decide)
  rw [pow_succ]
  omega

theorem K_cap_cons_F (σ : Schedule) :
    K_cap (StepKind.F :: σ) = 1 + K_cap σ := by
  unfold K_cap
  rw [refreshCount_cons_F, frozenContribution_cons_F]
  omega

theorem foldl_scheduleStepState_fst (σ : Schedule) (c q : ℕ) :
    (σ.foldl scheduleStepState (c, q)).1 = c * 2 ^ refreshCount σ := by
  have hR : StepKind.R.isRefresh = true := rfl
  have hF : StepKind.F.isRefresh = false := rfl
  induction σ generalizing c q with
  | nil => simp
  | cons s tl ih =>
    rcases stepKind_eq_R_or_F s with rfl | rfl
    · simp only [List.foldl_cons, scheduleStepState, hR, ↓reduceIte, ih, refreshCount_cons_R, pow_succ]
      ring
    · simp only [List.foldl_cons, scheduleStepState, hF, Bool.false_eq_true, ↓reduceIte, ih,
        refreshCount_cons_F]

theorem foldl_scheduleStepState_snd (σ : Schedule) (c q : ℕ) :
    (σ.foldl scheduleStepState (c, q)).2 = q + c * K_cap σ := by
  have hR : StepKind.R.isRefresh = true := rfl
  have hF : StepKind.F.isRefresh = false := rfl
  induction σ generalizing c q with
  | nil => simp
  | cons s tl ih =>
    rcases stepKind_eq_R_or_F s with rfl | rfl
    · simp only [List.foldl_cons, scheduleStepState, hR, ↓reduceIte, ih, K_cap_cons_R]
      ring
    · simp only [List.foldl_cons, scheduleStepState, hF, Bool.false_eq_true, ↓reduceIte, ih,
        K_cap_cons_F]
      ring

theorem scheduleRunState_fst (σ : Schedule) :
    (scheduleRunState σ).1 = 2 ^ refreshCount σ := by
  simpa [scheduleRunState] using foldl_scheduleStepState_fst σ 1 0

theorem scheduleHorizon_eq_K_cap (σ : Schedule) :
    scheduleHorizon σ = K_cap σ := by
  simpa [scheduleHorizon, scheduleRunState] using foldl_scheduleStepState_snd σ 1 0

theorem K_cap_append (σ₁ σ₂ : Schedule) :
    K_cap (σ₁ ++ σ₂) = K_cap σ₁ + 2 ^ refreshCount σ₁ * K_cap σ₂ := by
  have h := scheduleHorizon_eq_K_cap (σ₁ ++ σ₂)
  rw [← h]
  unfold scheduleHorizon scheduleRunState
  rw [List.foldl_append]
  have h1 := foldl_scheduleStepState_fst σ₁ 1 0
  have h2 := foldl_scheduleStepState_snd σ₁ 1 0
  have hpair : σ₁.foldl scheduleStepState (1, 0) = (2 ^ refreshCount σ₁, K_cap σ₁) := by
    ext
    · simpa using h1
    · simpa using h2
  rw [hpair, foldl_scheduleStepState_snd]

theorem scheduleRunState_take_succ (σ : Schedule) (n : ℕ) (hn : n < σ.length) :
    scheduleRunState (σ.take (n + 1)) =
      scheduleStepState (scheduleRunState (σ.take n)) (σ.get ⟨n, hn⟩) := by
  unfold scheduleRunState
  rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some, List.foldl_append]
  simp

/-! ### 3. Swap Gain, Inversion Deficit, and Strict Extremal Sandwich -/

theorem K_cap_swap_FR_RF (pre suf : Schedule) :
    K_cap (pre ++ [StepKind.R, StepKind.F] ++ suf) =
      K_cap (pre ++ [StepKind.F, StepKind.R] ++ suf) + 2 ^ refreshCount pre := by
  simp only [List.append_assoc, K_cap_append, K_cap_cons_R, K_cap_cons_F, K_cap_nil,
    refreshCount_cons_R, refreshCount_cons_F, refreshCount_nil]
  ring

@[simp] theorem K_cap_replicate_R (r : ℕ) :
    K_cap (List.replicate r StepKind.R) = 2 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, K_cap_cons_R, ih]
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ]
    omega

@[simp] theorem K_cap_replicate_F (f : ℕ) :
    K_cap (List.replicate f StepKind.F) = f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [List.replicate_succ, K_cap_cons_F, ih]
    omega

theorem K_cap_frontLoaded (r f : ℕ) :
    K_cap (frontLoaded r f) = (f + 1) * 2 ^ r - 1 := by
  unfold frontLoaded
  rw [K_cap_append, K_cap_replicate_R, refreshCount_replicate_R, K_cap_replicate_F]
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
  have hmul : (f + 1) * 2 ^ r = 2 ^ r + 2 ^ r * f := by ring
  omega

theorem K_cap_backLoaded (r f : ℕ) :
    K_cap (backLoaded r f) = f + 2 ^ r - 1 := by
  unfold backLoaded
  rw [K_cap_append, K_cap_replicate_F, refreshCount_replicate_F, K_cap_replicate_R]
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
  simp only [pow_zero, one_mul]
  omega

theorem frozenContribution_add_inversionDeficit (σ : Schedule) :
    frozenContribution σ + inversionDeficit σ = frozenCount σ * 2 ^ refreshCount σ := by
  unfold frozenContribution inversionDeficit
  rw [← Finset.sum_add_distrib]
  have hsum :
      ∑ i : Fin σ.length,
        ((if σ.get i = StepKind.F then 2 ^ refreshBefore σ i.val else 0) +
         (if σ.get i = StepKind.F then 2 ^ refreshCount σ - 2 ^ refreshBefore σ i.val else 0)) =
      ∑ i : Fin σ.length,
        (if σ.get i = StepKind.F then 2 ^ refreshCount σ else 0) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    split_ifs
    · have hle : 2 ^ refreshBefore σ i.val ≤ 2 ^ refreshCount σ :=
        Nat.pow_le_pow_right (by decide) (refreshBefore_le_refreshCount σ i.val)
      omega
    · rfl
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← frozenCount_eq_card_fin]

theorem K_cap_add_inversionDeficit (σ : Schedule) :
    K_cap (frontLoaded (refreshCount σ) (frozenCount σ)) = K_cap σ + inversionDeficit σ := by
  rw [K_cap_frontLoaded]
  unfold K_cap
  rw [add_assoc, frozenContribution_add_inversionDeficit]
  have hpos : 1 ≤ 2 ^ refreshCount σ := Nat.one_le_pow _ _ (by decide)
  have hmul : (frozenCount σ + 1) * 2 ^ refreshCount σ =
      2 ^ refreshCount σ + frozenCount σ * 2 ^ refreshCount σ := by ring
  omega

theorem K_cap_le_frontLoaded (σ : Schedule) :
    K_cap σ ≤ (frozenCount σ + 1) * 2 ^ refreshCount σ - 1 := by
  rw [← K_cap_frontLoaded, K_cap_add_inversionDeficit]
  exact Nat.le_add_right _ _

theorem K_cap_ge_backLoaded (σ : Schedule) :
    frozenCount σ + 2 ^ refreshCount σ - 1 ≤ K_cap σ := by
  have hfc : frozenCount σ ≤ frozenContribution σ := by
    rw [frozenCount_eq_card_fin]
    unfold frozenContribution
    rw [← Finset.sum_filter]
    calc
      (Finset.univ.filter (fun i : Fin σ.length => σ.get i = StepKind.F)).card
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin σ.length => σ.get i = StepKind.F), 1 := by simp
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin σ.length => σ.get i = StepKind.F),
            2 ^ refreshBefore σ i.val := by
          refine Finset.sum_le_sum ?_
          intro i _
          exact Nat.one_le_pow _ _ (by decide)
  unfold K_cap
  have hpos : 1 ≤ 2 ^ refreshCount σ := Nat.one_le_pow _ _ (by decide)
  omega

theorem eq_replicate_F_of_refreshCount_zero {σ : Schedule} (h : refreshCount σ = 0) :
    σ = List.replicate σ.length StepKind.F := by
  induction σ with
  | nil => simp
  | cons s tl ih =>
    rcases stepKind_eq_R_or_F s with rfl | rfl
    · simp at h
    · simp only [refreshCount_cons_F] at h
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (StepKind.F :: ·) (ih h)

theorem eq_replicate_R_of_frozenCount_zero {σ : Schedule} (h : frozenCount σ = 0) :
    σ = List.replicate σ.length StepKind.R := by
  induction σ with
  | nil => simp
  | cons s tl ih =>
    rcases stepKind_eq_R_or_F s with rfl | rfl
    · simp only [frozenCount_cons_R] at h
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (StepKind.R :: ·) (ih h)
    · simp at h

theorem eq_frontLoaded_of_no_R_after_F (σ : Schedule)
    (h : ∀ i : Fin σ.length, σ.get i = StepKind.F → refreshBefore σ i.val = refreshCount σ) :
    σ = frontLoaded (refreshCount σ) (frozenCount σ) := by
  induction σ with
  | nil => simp [frontLoaded]
  | cons s tl ih =>
    rcases stepKind_eq_R_or_F s with rfl | rfl
    · have htl : ∀ i : Fin tl.length, tl.get i = StepKind.F →
          refreshBefore tl i.val = refreshCount tl := by
        intro i hi
        have h' := h i.succ (by simpa using hi)
        simp only [Fin.val_succ, refreshBefore_cons_R, refreshCount_cons_R] at h'
        omega
      have heq := ih htl
      simp only [refreshCount_cons_R, frozenCount_cons_R, frontLoaded, List.replicate_succ,
        List.cons_append]
      exact congrArg (StepKind.R :: ·) heq
    · have hr0 : refreshCount (StepKind.F :: tl) = 0 := by
        have h0 := h ⟨0, Nat.zero_lt_succ _⟩ (by simp)
        simpa using h0.symm
      have hrep := eq_replicate_F_of_refreshCount_zero hr0
      have hlen : (StepKind.F :: tl).length = frozenCount (StepKind.F :: tl) := by
        have := refreshCount_add_frozenCount (StepKind.F :: tl)
        omega
      simpa [frontLoaded, hr0, hlen] using hrep

theorem eq_backLoaded_of_no_R_before_F (σ : Schedule)
    (h : ∀ i : Fin σ.length, σ.get i = StepKind.F → refreshBefore σ i.val = 0) :
    σ = backLoaded (refreshCount σ) (frozenCount σ) := by
  induction σ with
  | nil => simp [backLoaded]
  | cons s tl ih =>
    rcases stepKind_eq_R_or_F s with rfl | rfl
    · have hf0 : frozenCount (StepKind.R :: tl) = 0 := by
        rw [frozenCount_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hi
        cases i using Fin.cases with
        | zero =>
          exact stepKind_R_ne_F hi
        | succ j =>
          have h0 := h j.succ hi
          simp only [Fin.val_succ, refreshBefore_cons_R] at h0
          omega
      have hrep := eq_replicate_R_of_frozenCount_zero hf0
      have hlen : (StepKind.R :: tl).length = refreshCount (StepKind.R :: tl) := by
        have := refreshCount_add_frozenCount (StepKind.R :: tl)
        omega
      simpa [backLoaded, hf0, hlen] using hrep
    · have htl : ∀ i : Fin tl.length, tl.get i = StepKind.F → refreshBefore tl i.val = 0 := by
        intro i hi
        have h' := h i.succ (by simpa using hi)
        simpa [refreshBefore_cons_F] using h'
      have heq := ih htl
      simp only [refreshCount_cons_F, frozenCount_cons_F, backLoaded, List.replicate_succ,
        List.cons_append]
      exact congrArg (StepKind.F :: ·) heq

theorem K_cap_lt_frontLoaded_of_ne {σ : Schedule}
    (hne : σ ≠ frontLoaded (refreshCount σ) (frozenCount σ)) :
    K_cap σ < (frozenCount σ + 1) * 2 ^ refreshCount σ - 1 := by
  rw [← K_cap_frontLoaded, K_cap_add_inversionDeficit]
  suffices hpos : 0 < inversionDeficit σ by omega
  by_contra h0
  have hzero : inversionDeficit σ = 0 := Nat.eq_zero_of_not_pos h0
  unfold inversionDeficit at hzero
  rw [Finset.sum_eq_zero_iff] at hzero
  apply hne
  apply eq_frontLoaded_of_no_R_after_F
  intro i hi
  have hterm := hzero i (Finset.mem_univ i)
  simp only [hi, ↓reduceIte] at hterm
  have hle : refreshBefore σ i.val ≤ refreshCount σ := refreshBefore_le_refreshCount σ i.val
  have hpow : 2 ^ refreshCount σ ≤ 2 ^ refreshBefore σ i.val := Nat.le_of_sub_eq_zero hterm
  have hge : refreshCount σ ≤ refreshBefore σ i.val :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

theorem K_cap_gt_backLoaded_of_ne {σ : Schedule}
    (hne : σ ≠ backLoaded (refreshCount σ) (frozenCount σ)) :
    frozenCount σ + 2 ^ refreshCount σ - 1 < K_cap σ := by
  have hstrict : frozenCount σ < frozenContribution σ := by
    by_contra hle
    have hge : frozenCount σ ≤ frozenContribution σ := by
      have h1 := K_cap_ge_backLoaded σ
      unfold K_cap at h1
      have hpos : 1 ≤ 2 ^ refreshCount σ := Nat.one_le_pow _ _ (by decide)
      omega
    have heq : frozenContribution σ = frozenCount σ := by omega
    rw [frozenCount_eq_card_fin] at heq
    unfold frozenContribution at heq
    rw [← Finset.sum_filter] at heq
    have hdiff :
        ∑ i ∈ Finset.univ.filter (fun i : Fin σ.length => σ.get i = StepKind.F),
          (2 ^ refreshBefore σ i.val - 1) = 0 := by
      have hadd :
          ∑ i ∈ Finset.univ.filter (fun i : Fin σ.length => σ.get i = StepKind.F),
            ((2 ^ refreshBefore σ i.val - 1) + 1) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin σ.length => σ.get i = StepKind.F),
            2 ^ refreshBefore σ i.val := by
        refine Finset.sum_congr rfl ?_
        intro i _
        have hpos : 1 ≤ 2 ^ refreshBefore σ i.val := Nat.one_le_pow _ _ (by decide)
        omega
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hadd
      omega
    rw [Finset.sum_eq_zero_iff] at hdiff
    apply hne
    apply eq_backLoaded_of_no_R_before_F
    intro i hi
    have hterm := hdiff i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hpow : 2 ^ refreshBefore σ i.val ≤ 1 := Nat.le_of_sub_eq_zero hterm
    by_contra hne0
    have hge1 : 1 ≤ refreshBefore σ i.val := Nat.pos_of_ne_zero hne0
    have h2 : 2 ≤ 2 ^ refreshBefore σ i.val := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ refreshBefore σ i.val := Nat.pow_le_pow_right (by decide) hge1
    omega
  unfold K_cap
  have hpos : 1 ≤ 2 ^ refreshCount σ := Nat.one_le_pow _ _ (by decide)
  omega

/-! ### 4. Exact CoT Dominance & SLA Helper Identities -/

theorem K_cap_frontLoaded_eq_K_CoT_zero (L : ℕ) (hL : 1 ≤ L) :
    K_cap (frontLoaded (L - 1) 1) = K_CoT L 0 := by
  rw [K_cap_frontLoaded]
  unfold K_CoT
  have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
    cases L with
    | zero => omega
    | succ n => simp [pow_succ, mul_comm]
  rw [hpow]
  ring_nf

theorem K_cap_topLayerLoop_dominates_CoT (L C : ℕ) (hL : 2 ≤ L) (hC : 1 ≤ C) :
    K_cap (frontLoaded (L - 1) (C * L + 1)) = K_CoT L C + C * ((L - 2) * 2 ^ (L - 1) + 1) ∧
    C ≤ C * ((L - 2) * 2 ^ (L - 1) + 1) ∧
    K_CoT L C < K_cap (frontLoaded (L - 1) (C * L + 1)) := by
  rw [K_cap_frontLoaded]
  unfold K_CoT
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  set a : ℕ := 2 ^ (m + 1)
  have ha : 1 ≤ a := Nat.one_le_pow _ _ (by decide)
  have h2a : 2 ^ (m + 2) = 2 * a := by
    show 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1)
    rw [pow_succ, mul_comm]
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 : m + 2 - 2 = m := by omega
  rw [hsub1, hsub2, h2a]
  have hEq : (C * (m + 2) + 1 + 1) * a - 1 =
      (C + 1) * (2 * a - 1) + C * (m * a + 1) := by
    have hmul : (C + 1) * (2 * a - 1) + (C + 1) = (C + 1) * (2 * a) := by
      have : (2 * a - 1) + 1 = 2 * a := by omega
      calc (C + 1) * (2 * a - 1) + (C + 1) = (C + 1) * ((2 * a - 1) + 1) := by ring
        _ = (C + 1) * (2 * a) := by rw [this]
    have hge1 : 1 ≤ (C * (m + 2) + 1 + 1) * a := by
      have := Nat.mul_le_mul (show 1 ≤ C * (m + 2) + 1 + 1 by omega) ha
      simpa using this
    have halg : (C * (m + 2) + 1 + 1) * a + C = (C + 1) * (2 * a) + C * (m * a + 1) := by ring
    omega
  have hCge : C ≤ C * (m * a + 1) := Nat.le_mul_of_pos_right C (Nat.succ_pos _)
  refine ⟨hEq, hCge, ?_⟩
  rw [hEq]
  omega

theorem cot_slope_gt_half_L (L : ℕ) (hL : 2 ≤ L) :
    L * (2 ^ L - 1) < 2 * (L * 2 ^ (L - 1)) := by
  have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
    cases L with
    | zero => omega
    | succ n => simp [pow_succ, mul_comm]
  have hpL : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
  calc L * (2 ^ L - 1) < L * 2 ^ L := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    _ = L * (2 * 2 ^ (L - 1)) := by rw [hpow]
    _ = 2 * (L * 2 ^ (L - 1)) := by ring

theorem K_cap_frontLoaded_eq_slaCap (L_max r : ℕ) :
    K_cap (frontLoaded r (L_max - r)) = slaCap L_max r := by
  rw [K_cap_frontLoaded, slaCap]

theorem K_cap_le_slaCap_of_length_le {σ : Schedule} {L_max : ℕ} (hlen : σ.length ≤ L_max) :
    K_cap σ ≤ slaCap L_max (refreshCount σ) := by
  have hsum : refreshCount σ + frozenCount σ = σ.length := refreshCount_add_frozenCount σ
  have hf : frozenCount σ ≤ L_max - refreshCount σ := by omega
  have h1 := K_cap_le_frontLoaded σ
  unfold slaCap
  have hmul : (frozenCount σ + 1) * 2 ^ refreshCount σ ≤
      (L_max - refreshCount σ + 1) * 2 ^ refreshCount σ :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### 5. Main Theorem 2(a) Bundled Verification -/

/-- Complete proof of **Main Theorem 2(a)** matching `MainTheorem2Spec` clauses 1–5 verbatim. -/
theorem mainTheorem2a :
    (∀ σ : Schedule, scheduleHorizon σ = K_cap σ ∧ (scheduleRunState σ).1 = 2 ^ refreshCount σ) ∧
    (∀ pre suf : Schedule,
        K_cap (pre ++ [StepKind.R, StepKind.F] ++ suf) =
          K_cap (pre ++ [StepKind.F, StepKind.R] ++ suf) + 2 ^ refreshCount pre) ∧
    (∀ σ : Schedule,
        K_cap (frontLoaded (refreshCount σ) (frozenCount σ)) = K_cap σ + inversionDeficit σ) ∧
    (∀ r f : ℕ,
        K_cap (frontLoaded r f) = (f + 1) * 2 ^ r - 1 ∧ K_cap (backLoaded r f) = f + 2 ^ r - 1) ∧
    (∀ σ : Schedule,
        let r := refreshCount σ
        let f := frozenCount σ
        f + 2 ^ r - 1 ≤ K_cap σ ∧ K_cap σ ≤ (f + 1) * 2 ^ r - 1 ∧
        (1 ≤ r → 1 ≤ f → σ ≠ frontLoaded r f → K_cap σ < (f + 1) * 2 ^ r - 1) ∧
        (1 ≤ r → 1 ≤ f → σ ≠ backLoaded r f → f + 2 ^ r - 1 < K_cap σ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ; exact ⟨scheduleHorizon_eq_K_cap σ, scheduleRunState_fst σ⟩
  · intro pre suf; exact K_cap_swap_FR_RF pre suf
  · intro σ; exact K_cap_add_inversionDeficit σ
  · intro r f; exact ⟨K_cap_frontLoaded r f, K_cap_backLoaded r f⟩
  · intro σ
    exact ⟨K_cap_ge_backLoaded σ, K_cap_le_frontLoaded σ,
      fun _ _ hne => K_cap_lt_frontLoaded_of_ne hne,
      fun _ _ hne => K_cap_gt_backLoaded_of_ne hne⟩

end

end RefreshCoT
