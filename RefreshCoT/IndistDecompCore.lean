module

import Mathlib.Tactic
public import RefreshCoT.Statement

/-!
# Refresh-Scheduled and Chain-of-Thought Transformers
## Module 5: Pure-`Nat` Indistinguishable Decomposition Core (`RefreshCoT/IndistDecompCore.lean`)

Reusable combinatorial rectangle-extraction and counting engine in exact `Nat` arithmetic
(zero rationals, zero reals, zero rounding loss), shared by Module 6 (`RefreshCoT/FrozenPCBound.lean`,
Main Theorem 1c) and Module 8 (`RefreshCoT/CausalCoTBound.lean`, Main Theorem 1b):
- Pure-`Nat` transcript-fixing pigeonhole and Cauchy-Schwarz averaging lemmas,
- Greedy disjoint block cover lemma (`greedy_disjoint_cover`),
- Exact linear-decrement `(2x - t)/(2x)` rectangle sequence extraction (`rectangle_sequence_extraction`)
  under the sharp threshold `4 * x ≤ Δ`,
- Exact finite function-counting and `M_root`-parameterized bad-function bounds (`|Bad| ≤ |G|/Δ²`),
- Disjoint next-layer pointer-lift extraction (`extract_disjoint_lifts`).
-/

namespace RefreshCoT

@[expose] public section

open Finset

/-! ### 1. Pure-`Nat` Pigeonhole, Averaging & Cauchy-Schwarz Helpers -/

/-- Pure-`Nat` finset sum averaging: if `s` is nonempty and `∑ f ≤ ∑ g`, some `i ∈ s` satisfies `f i ≤ g i`. -/
theorem exists_le_of_sum_le_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f g : ι → ℕ) (h : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i) :
    ∃ i ∈ s, f i ≤ g i := by
  by_contra hcontra
  push Not at hcontra
  have hlt : ∑ i ∈ s, g i < ∑ i ∈ s, f i :=
    Finset.sum_lt_sum_of_nonempty hs (fun i hi => hcontra i hi)
  omega

/-- Pure-`Nat` Cauchy-Schwarz inequality on finite sums: `(∑ f)^2 ≤ |s| · ∑ f^2`. -/
theorem nat_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        2 * ((s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * ∑ j ∈ s, (f j : ℤ) +
          ∑ j ∈ s, (f j : ℤ) ^ 2 := by
      intro i _
      have hterm : ∀ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
          (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ) + (f j : ℤ) ^ 2 := by
        intro j _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hz : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 := by linarith
  exact_mod_cast hz

/-- Pure-`Nat` fiber-pigeonhole: any map `φ : α → β` on a finite set `S` has a fiber of size
at least `|S| / |β|` (stated division-free as `|S| ≤ |β| · |fiber|`). -/
theorem pigeonhole_fiber_card {α β : Type*} [DecidableEq β] [Fintype β]
    (hβ : 0 < Fintype.card β) (S : Finset α) (φ : α → β) :
    ∃ b : β, S.card ≤ Fintype.card β * (S.filter (fun a => φ a = b)).card := by
  have huniv : (Finset.univ : Finset β).Nonempty :=
    Finset.card_pos.mp (by simpa using hβ)
  have hpart : ∑ b : β, (S.filter (fun a => φ a = b)).card = S.card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := S) (t := (Finset.univ : Finset β))
      (f := φ) (fun _ _ => Finset.mem_univ _)
    exact h1.symm
  have hsum : ∑ _b : β, S.card ≤ ∑ b : β, Fintype.card β * (S.filter (fun a => φ a = b)).card := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum, hpart]
  rcases exists_le_of_sum_le_sum huniv (fun _ => S.card)
      (fun b => Fintype.card β * (S.filter (fun a => φ a = b)).card) hsum with ⟨b, _, hb⟩
  exact ⟨b, hb⟩

/-- Bit-vector transcript pigeonhole: fixing a `k`-bit message map loses at most a `2^k` factor. -/
theorem pigeonhole_bit_fiber {α : Type*} (S : Finset α) (k : ℕ) (φ : α → (Fin k → Bool)) :
    ∃ τ : Fin k → Bool, S.card ≤ 2 ^ k * (S.filter (fun a => φ a = τ)).card := by
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by
    simp [Fintype.card_fin, Fintype.card_bool]
  have hpos : 0 < Fintype.card (Fin k → Bool) := by
    rw [hcard]
    exact Nat.pow_pos (by decide)
  rcases pigeonhole_fiber_card hpos S φ with ⟨τ, hτ⟩
  rw [hcard] at hτ
  exact ⟨τ, hτ⟩

/-- Indexed bit-vector transcript pigeonhole: fixing `|ι|` transcripts of `b` bits loses at most `2^(|ι|·b)`. -/
theorem pigeonhole_indexed_bit_fiber {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (b : ℕ) (φ : α → ι → (Fin b → Bool)) :
    ∃ τ : ι → (Fin b → Bool),
      S.card ≤ 2 ^ (Fintype.card ι * b) * (S.filter (fun a => φ a = τ)).card := by
  have hcard : Fintype.card (ι → (Fin b → Bool)) = 2 ^ (Fintype.card ι * b) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul, mul_comm]
  have hpos : 0 < Fintype.card (ι → (Fin b → Bool)) := by
    rw [hcard]
    exact Nat.pow_pos (by decide)
  rcases pigeonhole_fiber_card hpos S φ with ⟨τ, hτ⟩
  rw [hcard] at hτ
  exact ⟨τ, hτ⟩

/-! ### 2. Greedy Disjoint Block Cover Lemma -/

/-- Union of a list of finsets. -/
def listUnion {α : Type*} [DecidableEq α] : List (Finset α) → Finset α
  | [] => ∅
  | b :: bs => b ∪ listUnion bs

/-- Greedy disjoint cover: if every remaining subset `R ⊆ U` with `thresh ≤ R.card` contains a
nonempty block `blk ⊆ R` satisfying `P`, then `U` admits a list of pairwise disjoint blocks
satisfying `P` whose uncovered remainder has cardinality strictly less than `thresh`. -/
theorem greedy_disjoint_cover {α : Type*} [DecidableEq α]
    (U : Finset α) (thresh : ℕ) (P : Finset α → Prop)
    (step : ∀ R : Finset α, R ⊆ U → thresh ≤ R.card →
      ∃ blk : Finset α, blk ⊆ R ∧ blk.Nonempty ∧ P blk) :
    ∃ blks : List (Finset α),
      (∀ blk ∈ blks, blk ⊆ U ∧ blk.Nonempty ∧ P blk) ∧
      blks.Pairwise Disjoint ∧
      (U \ listUnion blks).card < thresh := by
  suffices h : ∀ (n : ℕ) (R : Finset α), R ⊆ U → R.card ≤ n →
      ∃ blks : List (Finset α),
        (∀ blk ∈ blks, blk ⊆ R ∧ blk.Nonempty ∧ P blk) ∧
        blks.Pairwise Disjoint ∧
        (R \ listUnion blks).card < thresh by
    exact h U.card U (Finset.Subset.refl U) (le_refl _)
  intro n
  induction n with
  | zero =>
    intro R _ hcard
    have hR0 : R.card = 0 := Nat.eq_zero_of_le_zero hcard
    by_cases ht : thresh = 0
    · exfalso
      rcases step R ‹R ⊆ U› (by omega) with ⟨blk, hsub, hne, _⟩
      have hpos : 0 < blk.card := hne.card_pos
      have hle : blk.card ≤ R.card := Finset.card_le_card hsub
      omega
    · refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simp [listUnion, hR0]
      omega
  | succ n ih =>
    intro R hRU hcard
    by_cases hlt : R.card < thresh
    · refine ⟨[], by simp, List.Pairwise.nil, ?_⟩
      simpa [listUnion] using hlt
    · have hge : thresh ≤ R.card := Nat.le_of_not_lt hlt
      rcases step R hRU hge with ⟨blk, hblkR, hblkNe, hblkP⟩
      have hR'card : (R \ blk).card ≤ n := by
        have hsdiff := Finset.card_sdiff_add_card_eq_card hblkR
        have hpos : 0 < blk.card := hblkNe.card_pos
        omega
      rcases ih (R \ blk) (Finset.Subset.trans Finset.sdiff_subset hRU) hR'card with
        ⟨blks, hblks, hpair, hrem⟩
      refine ⟨blk :: blks, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ⟨hblkR, hblkNe, hblkP⟩
        · rcases hblks b hb' with ⟨hbsub, hbne, hbp⟩
          exact ⟨Finset.Subset.trans hbsub Finset.sdiff_subset, hbne, hbp⟩
      · refine List.pairwise_cons.mpr ⟨?_, hpair⟩
        intro b hb
        have hbsub : b ⊆ R \ blk := (hblks b hb).1
        exact Finset.disjoint_left.mpr (fun a ha hba => (Finset.mem_sdiff.mp (hbsub hba)).2 ha)
      · have heq : R \ listUnion (blk :: blks) = (R \ blk) \ listUnion blks := by
          ext a
          simp [listUnion, Finset.mem_sdiff, Finset.mem_union]
          tauto
        rw [heq]
        exact hrem

/-! ### 3. Pure-`Nat` Linear-Decrement `(2x - t)/(2x)` Rectangle Sequence Lemma -/

/-- Fiber of `g` inside a bipartite relation `Y ⊆ G × Z`. -/
def relFiber {G Z : Type*} [DecidableEq G] [DecidableEq Z]
    (Y : Finset (G × Z)) (g : G) : Finset Z :=
  (Y.filter (fun p => p.1 = g)).image Prod.snd

/-- Left-degree of `z` inside a bipartite relation `Y ⊆ G × Z`. -/
def relDeg {G Z : Type*} [DecidableEq G] [DecidableEq Z]
    (Y : Finset (G × Z)) (z : Z) : ℕ :=
  (Y.filter (fun p => p.2 = z)).card

theorem mem_relFiber {G Z : Type*} [DecidableEq G] [DecidableEq Z]
    {Y : Finset (G × Z)} {g : G} {z : Z} :
    z ∈ relFiber Y g ↔ (g, z) ∈ Y := by
  unfold relFiber
  simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro h
    exact ⟨g, z, ⟨h, rfl⟩, rfl⟩

theorem sum_relFiber_card {G Z : Type*} [DecidableEq G] [DecidableEq Z]
    (Y : Finset (G × Z)) (S : Finset G) :
    ∑ g ∈ S, (relFiber Y g).card = (Y.filter (fun p => p.1 ∈ S)).card := by
  have h1 : ∑ g ∈ S, (relFiber Y g).card =
      ∑ g ∈ S, (Y.filter (fun p => p.1 = g)).card := by
    refine Finset.sum_congr rfl (fun g _ => ?_)
    unfold relFiber
    rw [Finset.card_image_of_injOn]
    intro p₁ hp₁ p₂ hp₂ hsnd
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (h1.trans h2.symm) hsnd
  rw [h1]
  have h2 := Finset.card_eq_sum_card_fiberwise
    (s := Y.filter (fun p => p.1 ∈ S)) (t := S) (f := Prod.fst)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [h2]
  refine Finset.sum_congr rfl (fun g hg => ?_)
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hpY, rfl⟩; exact ⟨⟨hpY, hg⟩, rfl⟩
  · rintro ⟨⟨hpY, _⟩, rfl⟩; exact ⟨hpY, rfl⟩

theorem sum_relDeg_eq_card {G Z : Type*} [DecidableEq G] [DecidableEq Z]
    {Y : Finset (G × Z)} {Z_sub : Finset Z} (hY : ∀ p ∈ Y, p.2 ∈ Z_sub) :
    ∑ z ∈ Z_sub, relDeg Y z = Y.card := by
  unfold relDeg
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Y) (t := Z_sub) (f := Prod.snd) hY
  exact h.symm

/-- One linear-decrement extraction step `(2x - t)/(2x) → (2x - t - 1)/(2x)` via exact `Nat`
Cauchy-Schwarz and double counting under `4 * x ≤ Δ`. -/
theorem rectangle_extract_step {G Z : Type*} [Fintype G] [Fintype Z] [DecidableEq G] [DecidableEq Z]
    {x Δ t : ℕ} (hx : 1 ≤ x) (hΔ : 4 * x ≤ Δ) (ht : t < x)
    (hG : 1 ≤ Fintype.card G) {Z_t : Finset Z} {Y_t : Finset (G × Z)}
    (hYZ : ∀ p ∈ Y_t, p.2 ∈ Z_t)
    (hdens : (2 * x - t) * Fintype.card G * Z_t.card ≤ 2 * x * Δ * Y_t.card)
    (Bad : Finset G) (hBad : Δ ^ 2 * Bad.card ≤ Fintype.card G) :
    ∃ g : G, g ∉ Bad ∧
      Z_t.card ≤ Δ ^ 2 * (relFiber Y_t g).card ∧
      (2 * x - (t + 1)) * Fintype.card G * (relFiber Y_t g).card ≤
        2 * x * Δ * (Y_t.filter (fun p => p.2 ∈ relFiber Y_t g)).card := by
  have hΔpos : 0 < Δ := by omega
  -- Define surviving good, sufficiently heavy rows `G_ok`
  let G_ok : Finset G :=
    Finset.univ.filter (fun g => g ∉ Bad ∧ Z_t.card ≤ Δ ^ 2 * (relFiber Y_t g).card)
  let Y_ok : Finset (G × Z) := Y_t.filter (fun p => p.1 ∈ G_ok)
  -- Step 1: Bound the dropped pairs `Y_drop = Y_t \ Y_ok`
  let G_bad : Finset G := Bad
  let G_small : Finset G := Finset.univ.filter (fun g => Δ ^ 2 * (relFiber Y_t g).card < Z_t.card)
  have hdrop_sub : Y_t \ Y_ok ⊆
      Y_t.filter (fun p => p.1 ∈ G_bad) ∪ Y_t.filter (fun p => p.1 ∈ G_small) := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpY, hpNotOk⟩
    simp only [Y_ok, G_ok, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hpNotOk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hgb : p.1 ∈ Bad
    · exact Or.inl ⟨hpY, hgb⟩
    · right
      refine ⟨hpY, ?_⟩
      have hlt := hpNotOk hpY hgb
      simp only [G_small, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hbad_pairs : Δ ^ 2 * (Y_t.filter (fun p => p.1 ∈ G_bad)).card ≤ Fintype.card G * Z_t.card := by
    rw [← sum_relFiber_card]
    have hle : ∑ g ∈ G_bad, (relFiber Y_t g).card ≤ G_bad.card * Z_t.card := by
      calc ∑ g ∈ G_bad, (relFiber Y_t g).card
          ≤ ∑ _g ∈ G_bad, Z_t.card := by
            refine Finset.sum_le_sum (fun g _ => Finset.card_le_card (fun z hz => ?_))
            exact hYZ (g, z) (mem_relFiber.mp hz)
        _ = G_bad.card * Z_t.card := by simp
    calc Δ ^ 2 * ∑ g ∈ G_bad, (relFiber Y_t g).card
        ≤ Δ ^ 2 * (G_bad.card * Z_t.card) := Nat.mul_le_mul_left _ hle
      _ = (Δ ^ 2 * Bad.card) * Z_t.card := by ring
      _ ≤ Fintype.card G * Z_t.card := Nat.mul_le_mul_right _ hBad
  have hsmall_pairs : Δ ^ 2 * (Y_t.filter (fun p => p.1 ∈ G_small)).card ≤ Fintype.card G * Z_t.card := by
    rw [← sum_relFiber_card, Finset.mul_sum]
    calc ∑ g ∈ G_small, Δ ^ 2 * (relFiber Y_t g).card
        ≤ ∑ _g ∈ G_small, Z_t.card := by
          refine Finset.sum_le_sum (fun g hg => ?_)
          have hlt := (Finset.mem_filter.mp hg).2
          omega
      _ = G_small.card * Z_t.card := by simp
      _ ≤ Fintype.card G * Z_t.card :=
          Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ G_small)
  have hdrop_bound : 2 * x * Δ * (Y_t \ Y_ok).card ≤ Fintype.card G * Z_t.card := by
    have h1 : Δ ^ 2 * (Y_t \ Y_ok).card ≤ 2 * (Fintype.card G * Z_t.card) := by
      have hcu : (Y_t \ Y_ok).card ≤
          (Y_t.filter (fun p => p.1 ∈ G_bad)).card + (Y_t.filter (fun p => p.1 ∈ G_small)).card :=
        le_trans (Finset.card_le_card hdrop_sub) (Finset.card_union_le _ _)
      calc Δ ^ 2 * (Y_t \ Y_ok).card
          ≤ Δ ^ 2 * ((Y_t.filter (fun p => p.1 ∈ G_bad)).card +
              (Y_t.filter (fun p => p.1 ∈ G_small)).card) := Nat.mul_le_mul_left _ hcu
        _ = Δ ^ 2 * (Y_t.filter (fun p => p.1 ∈ G_bad)).card +
              Δ ^ 2 * (Y_t.filter (fun p => p.1 ∈ G_small)).card := Nat.mul_add _ _ _
        _ ≤ Fintype.card G * Z_t.card + Fintype.card G * Z_t.card := Nat.add_le_add hbad_pairs hsmall_pairs
        _ = 2 * (Fintype.card G * Z_t.card) := by ring
    have h2 : Δ * (2 * x * Δ * (Y_t \ Y_ok).card) ≤ Δ * (Fintype.card G * Z_t.card) := by
      calc Δ * (2 * x * Δ * (Y_t \ Y_ok).card)
          = 2 * x * (Δ ^ 2 * (Y_t \ Y_ok).card) := by ring
        _ ≤ 2 * x * (2 * (Fintype.card G * Z_t.card)) := Nat.mul_le_mul_left _ h1
        _ = (4 * x) * (Fintype.card G * Z_t.card) := by ring
        _ ≤ Δ * (Fintype.card G * Z_t.card) := Nat.mul_le_mul_right _ hΔ
    exact Nat.le_of_mul_le_mul_left h2 hΔpos
  -- Step 2: Density of surviving `Y_ok`
  have hok_dens : (2 * x - (t + 1)) * Fintype.card G * Z_t.card ≤ 2 * x * Δ * Y_ok.card := by
    have hpart : (Y_t \ Y_ok).card + Y_ok.card = Y_t.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Y_t)
    have hsub : (2 * x - (t + 1)) + 1 = 2 * x - t := by omega
    have hmul : 2 * x * Δ * Y_t.card = 2 * x * Δ * (Y_t \ Y_ok).card + 2 * x * Δ * Y_ok.card := by
      rw [← hpart, Nat.mul_add]
    have hdens' : (2 * x - (t + 1)) * Fintype.card G * Z_t.card + Fintype.card G * Z_t.card ≤
        2 * x * Δ * (Y_t \ Y_ok).card + 2 * x * Δ * Y_ok.card := by
      have hrewrite : (2 * x - t) * Fintype.card G * Z_t.card =
          (2 * x - (t + 1)) * Fintype.card G * Z_t.card + Fintype.card G * Z_t.card := by
        rw [← hsub]
        ring
      rw [← hrewrite, ← hmul]
      exact hdens
    omega
  -- Handle `Z_t = ∅` cleanly (if `Z_t` is empty, pick any `g ∉ Bad`)
  by_cases hZ0 : Z_t.card = 0
  · have hBad_lt : Bad.card < Fintype.card G := by
      have hΔ2 : 2 ≤ Δ ^ 2 := by nlinarith
      nlinarith
    have hne : (Finset.univ \ Bad : Finset G).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset G) ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      simp at this
      omega
    rcases hne with ⟨g, hg⟩
    have hgNotBad : g ∉ Bad := (Finset.mem_sdiff.mp hg).2
    have hfib0 : (relFiber Y_t g).card = 0 := by
      have hle : (relFiber Y_t g).card ≤ Z_t.card :=
        Finset.card_le_card (fun z hz => hYZ (g, z) (mem_relFiber.mp hz))
      omega
    exact ⟨g, hgNotBad, by omega, by simp [hfib0]⟩
  have hZpos : 0 < Z_t.card := Nat.pos_of_ne_zero hZ0
  have hYok_pos : 0 < Y_ok.card := by
    have hpos : 0 < (2 * x - (t + 1)) * Fintype.card G * Z_t.card :=
      Nat.mul_pos (Nat.mul_pos (by omega) hG) hZpos
    by_contra h0
    have h0' : Y_ok.card = 0 := by omega
    rw [h0', Nat.mul_zero] at hok_dens
    omega
  have hGok_ne : G_ok.Nonempty := by
    rcases Finset.card_pos.mp hYok_pos with ⟨p, hp⟩
    exact ⟨p.1, (Finset.mem_filter.mp hp).2⟩
  -- Step 3: Double counting + Cauchy-Schwarz on `Y_ok`
  have hdouble :
      ∑ g ∈ G_ok, (Y_t.filter (fun p => p.2 ∈ relFiber Y_t g)).card =
      ∑ z ∈ Z_t, relDeg Y_ok z * relDeg Y_t z := by
    have hL : ∀ g ∈ G_ok,
        (Y_t.filter (fun p => p.2 ∈ relFiber Y_t g)).card =
          ∑ z ∈ relFiber Y_t g, relDeg Y_t z := by
      intro g _
      have hsub : ∀ p ∈ Y_t.filter (fun p => p.2 ∈ relFiber Y_t g), p.2 ∈ relFiber Y_t g :=
        fun p hp => (Finset.mem_filter.mp hp).2
      rw [← sum_relDeg_eq_card hsub]
      refine Finset.sum_congr rfl (fun z hz => ?_)
      unfold relDeg
      congr 1
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hpY, _⟩, rfl⟩; exact ⟨hpY, rfl⟩
      · rintro ⟨hpY, rfl⟩; exact ⟨⟨hpY, hz⟩, rfl⟩
    rw [Finset.sum_congr rfl hL]
    have hswap :
        ∑ g ∈ G_ok, ∑ z ∈ relFiber Y_t g, relDeg Y_t z =
        ∑ z ∈ Z_t, ∑ g ∈ G_ok, if (g, z) ∈ Y_t then relDeg Y_t z else 0 := by
      have h1 : ∀ g ∈ G_ok,
          ∑ z ∈ relFiber Y_t g, relDeg Y_t z =
            ∑ z ∈ Z_t, if (g, z) ∈ Y_t then relDeg Y_t z else 0 := by
        intro g _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z
        simp only [mem_relFiber, Finset.mem_filter]
        exact ⟨fun h => ⟨hYZ (g, z) h, h⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    unfold relDeg
    have hcard :
        (G_ok.filter (fun g => (g, z) ∈ Y_t)).card =
        ((G_ok.filter (fun g => (g, z) ∈ Y_t)).image (fun g => (g, z))).card :=
      (Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)).symm
    rw [hcard]
    congr 1
    ext p
    simp only [Y_ok, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨g, ⟨hgOk, hgz⟩, rfl⟩
      exact ⟨⟨hgz, hgOk⟩, rfl⟩
    · rintro ⟨⟨hpY, hpOk⟩, hpz⟩
      exact ⟨p.1, ⟨hpOk, by rw [← hpz]; exact hpY⟩, Prod.ext rfl hpz.symm⟩
  have hcs : Y_ok.card ^ 2 ≤ Z_t.card * ∑ z ∈ Z_t, relDeg Y_ok z * relDeg Y_t z := by
    have hok_sub : ∀ p ∈ Y_ok, p.2 ∈ Z_t := fun p hp => hYZ p (Finset.mem_filter.mp hp).1
    have hsum_ok : ∑ z ∈ Z_t, relDeg Y_ok z = Y_ok.card := sum_relDeg_eq_card hok_sub
    have hle_deg : ∀ z ∈ Z_t, relDeg Y_ok z ^ 2 ≤ relDeg Y_ok z * relDeg Y_t z := by
      intro z _
      rw [sq]
      refine Nat.mul_le_mul_left _ (Finset.card_le_card ?_)
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpOk, hpz⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpOk).1, hpz⟩
    calc Y_ok.card ^ 2
        = (∑ z ∈ Z_t, relDeg Y_ok z) ^ 2 := by rw [hsum_ok]
      _ ≤ Z_t.card * ∑ z ∈ Z_t, relDeg Y_ok z ^ 2 := nat_sq_sum_le_card_mul_sum_sq Z_t _
      _ ≤ Z_t.card * ∑ z ∈ Z_t, relDeg Y_ok z * relDeg Y_t z :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum hle_deg)
  have hsum_ineq :
      ∑ g ∈ G_ok, (2 * x - (t + 1)) * Fintype.card G * (relFiber Y_t g).card ≤
      ∑ g ∈ G_ok, 2 * x * Δ * (Y_t.filter (fun p => p.2 ∈ relFiber Y_t g)).card := by
    have hZmul :
        Z_t.card * ∑ g ∈ G_ok, (2 * x - (t + 1)) * Fintype.card G * (relFiber Y_t g).card ≤
        Z_t.card * ∑ g ∈ G_ok, 2 * x * Δ * (Y_t.filter (fun p => p.2 ∈ relFiber Y_t g)).card := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, sum_relFiber_card, hdouble]
      calc Z_t.card * ((2 * x - (t + 1)) * Fintype.card G * Y_ok.card)
          = ((2 * x - (t + 1)) * Fintype.card G * Z_t.card) * Y_ok.card := by ring
        _ ≤ (2 * x * Δ * Y_ok.card) * Y_ok.card := Nat.mul_le_mul_right _ hok_dens
        _ = 2 * x * Δ * Y_ok.card ^ 2 := by ring
        _ ≤ 2 * x * Δ * (Z_t.card * ∑ z ∈ Z_t, relDeg Y_ok z * relDeg Y_t z) :=
            Nat.mul_le_mul_left _ hcs
        _ = Z_t.card * (2 * x * Δ * ∑ z ∈ Z_t, relDeg Y_ok z * relDeg Y_t z) := by ring
    exact Nat.le_of_mul_le_mul_left hZmul hZpos
  rcases exists_le_of_sum_le_sum hGok_ne _ _ hsum_ineq with ⟨g, hgOk, hgIneq⟩
  have hgProps := (Finset.mem_filter.mp hgOk).2
  exact ⟨g, hgProps.1, hgProps.2, hgIneq⟩

/-- **Linear-Decrement `(2x - t)/(2x)` Rectangle Sequence Lemma (`lem:sequence`):**
From any bipartite relation `Y ⊆ G × Z` of density `≥ 1/Δ` with `4 * x ≤ Δ` and sequential
badness oracle `|Bad gs| ≤ |G|/Δ²`, extracts `x` rows `gs` and a column set `Z_end` of size
`≥ |Z| / Δ^(2x)` such that `gs × Z_end ⊆ Y` and every `gs[i] ∉ Bad (gs.take i)`. -/
theorem rectangle_sequence_extraction {G Z : Type*} [Fintype G] [Fintype Z]
    [DecidableEq G] [DecidableEq Z]
    {x Δ : ℕ} (hx : 1 ≤ x) (hΔ : 4 * x ≤ Δ) (hG : 1 ≤ Fintype.card G)
    (Y : Finset (G × Z)) (hY : Fintype.card G * Fintype.card Z ≤ Δ * Y.card)
    (Bad : List G → Finset G)
    (hBad : ∀ gs : List G, gs.length < x → Δ ^ 2 * (Bad gs).card ≤ Fintype.card G) :
    ∃ (gs : List G) (Z_end : Finset Z),
      gs.length = x ∧
      Fintype.card Z ≤ Δ ^ (2 * x) * Z_end.card ∧
      (∀ g ∈ gs, ∀ z ∈ Z_end, (g, z) ∈ Y) ∧
      (∀ (i : ℕ) (hi : i < gs.length), gs[i] ∉ Bad (gs.take i)) := by
  suffices h : ∀ n : ℕ, n ≤ x →
      ∃ (gs : List G) (Z_n : Finset Z) (Y_n : Finset (G × Z)),
        gs.length = n ∧
        Y_n ⊆ Y ∧
        (∀ p ∈ Y_n, p.2 ∈ Z_n) ∧
        Fintype.card Z ≤ Δ ^ (2 * n) * Z_n.card ∧
        (2 * x - n) * Fintype.card G * Z_n.card ≤ 2 * x * Δ * Y_n.card ∧
        (∀ g ∈ gs, ∀ z ∈ Z_n, (g, z) ∈ Y) ∧
        (∀ (i : ℕ) (hi : i < gs.length), gs[i] ∉ Bad (gs.take i)) by
    rcases h x (le_refl x) with ⟨gs, Z_x, _, hlen, _, _, hZcard, _, hrect, hgood⟩
    exact ⟨gs, Z_x, hlen, hZcard, hrect, hgood⟩
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨[], Finset.univ, Y, rfl, Finset.Subset.refl Y, fun _ _ => Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · simp
    · calc (2 * x - 0) * Fintype.card G * (Finset.univ : Finset Z).card
          = 2 * x * (Fintype.card G * Fintype.card Z) := by simp; ring
        _ ≤ 2 * x * (Δ * Y.card) := Nat.mul_le_mul_left _ hY
        _ = 2 * x * Δ * Y.card := by ring
    · simp
    · intro i hi; simp at hi
  | succ n ih =>
    intro hn
    rcases ih (Nat.le_of_succ_le hn) with
      ⟨gs, Z_n, Y_n, hlen, hYsub, hYZ, hZcard, hdens, hrect, hgood⟩
    have hnt : n < x := by omega
    rcases rectangle_extract_step hx hΔ hnt hG hYZ hdens (Bad gs) (hBad gs (by omega)) with
      ⟨g, hgNotBad, hZstep, hdens_next⟩
    refine ⟨gs ++ [g], relFiber Y_n g, Y_n.filter (fun p => p.2 ∈ relFiber Y_n g), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen]
    · exact Finset.Subset.trans (Finset.filter_subset _ _) hYsub
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · calc Fintype.card Z
          ≤ Δ ^ (2 * n) * Z_n.card := hZcard
        _ ≤ Δ ^ (2 * n) * (Δ ^ 2 * (relFiber Y_n g).card) := Nat.mul_le_mul_left _ hZstep
        _ = Δ ^ (2 * (n + 1)) * (relFiber Y_n g).card := by
            rw [← mul_assoc, ← pow_add]
            rfl
    · exact hdens_next
    · intro g' hg' z hz
      have hgzY : (g, z) ∈ Y_n := mem_relFiber.mp hz
      have hzZn : z ∈ Z_n := hYZ (g, z) hgzY
      rcases List.mem_append.mp hg' with hg'old | hg'new
      · exact hrect g' hg'old z hzZn
      · have heq : g' = g := by simpa using hg'new
        exact hYsub (heq ▸ hgzY)
    · intro i hi
      have hlen' : (gs ++ [g]).length = n + 1 := by simp [hlen]
      by_cases hilt : i < n
      · have hi_gs : i < gs.length := by omega
        have hget : (gs ++ [g])[i] = gs[i] := List.getElem_append_left hi_gs
        have htake : (gs ++ [g]).take i = gs.take i := List.take_append_of_le_length (by omega)
        rw [hget, htake]
        exact hgood i hi_gs
      · have hieq : i = n := by omega
        subst hieq
        have hget : (gs ++ [g])[gs.length]'(by simp) = g := by simp
        have htake : (gs ++ [g]).take gs.length = gs := by simp
        simpa [hlen, hget, htake] using hgNotBad

/-! ### 4. Pure-`Nat` Function-Counting & Bad-Function Bounds -/

theorem nat_choose_le_pow (D k : ℕ) : Nat.choose D k ≤ D ^ k := by
  induction D generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ D ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ]
      have h1 := ih k
      have h2 := ih (k + 1)
      have hpow : D ^ k ≤ (D + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ D) k
      calc D.choose k + D.choose (k + 1)
          ≤ D ^ k + D ^ (k + 1) := Nat.add_le_add h1 h2
        _ = (D + 1) * D ^ k := by ring
        _ ≤ (D + 1) * (D + 1) ^ k := Nat.mul_le_mul_left _ hpow
        _ = (D + 1) ^ (k + 1) := by ring

/-- Exact cardinality of functions `g : Fin D → Fin D` mapping every `v ∈ S` into `U`. -/
theorem card_maps_into_subset_eq {D : ℕ} (S U : Finset (Fin D)) :
    (Finset.univ.filter (fun g : Fin D → Fin D => ∀ v ∈ S, g v ∈ U)).card =
      U.card ^ S.card * D ^ (D - S.card) := by
  let F : Fin D → Finset (Fin D) := fun v => if v ∈ S then U else Finset.univ
  have hfilter :
      Finset.univ.filter (fun g : Fin D → Fin D => ∀ v ∈ S, g v ∈ U) = Fintype.piFinset F := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, F]
    constructor
    · intro h v
      by_cases hv : v ∈ S
      · simp [hv, h v hv]
      · simp [hv]
    · intro h v hv
      simpa [hv] using h v
  rw [hfilter, Fintype.card_piFinset]
  have hsplit :
      ∏ v : Fin D, (F v).card =
        (∏ v ∈ (Finset.univ : Finset (Fin D)).filter (fun v => v ∈ S), (F v).card) *
        (∏ v ∈ (Finset.univ : Finset (Fin D)).filter (fun v => v ∉ S), (F v).card) :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => v ∈ S) (fun v => (F v).card)).symm
  rw [hsplit]
  have h1 : (Finset.univ : Finset (Fin D)).filter (fun v => v ∈ S) = S := by
    ext v; simp
  have h2 : (Finset.univ : Finset (Fin D)).filter (fun v => v ∉ S) = Finset.univ \ S := by
    ext v; simp
  rw [h1, h2]
  have hp1 : ∏ v ∈ S, (F v).card = U.card ^ S.card := by
    calc ∏ v ∈ S, (F v).card
        = ∏ _v ∈ S, U.card := Finset.prod_congr rfl (fun v hv => by simp [F, hv])
      _ = U.card ^ S.card := Finset.prod_const U.card
  have hp2 : ∏ v ∈ (Finset.univ \ S : Finset (Fin D)), (F v).card = D ^ (D - S.card) := by
    have hsc : (Finset.univ \ S : Finset (Fin D)).card = D - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    calc ∏ v ∈ (Finset.univ \ S : Finset (Fin D)), (F v).card
        = ∏ _v ∈ (Finset.univ \ S : Finset (Fin D)), D := by
          refine Finset.prod_congr rfl (fun v hv => ?_)
          have hvnot : v ∉ S := (Finset.mem_sdiff.mp hv).2
          simp [F, hvnot]
      _ = D ^ (Finset.univ \ S : Finset (Fin D)).card := Finset.prod_const D
      _ = D ^ (D - S.card) := by rw [hsc]
  rw [hp1, hp2]

/-- Exact cardinality of functions `g : Fin D → Fin D` agreeing with `c` on all `v ∈ S`. -/
theorem card_agree_on_set_eq {D : ℕ} (S : Finset (Fin D)) (c : Fin D → Fin D) :
    (Finset.univ.filter (fun g : Fin D → Fin D => ∀ v ∈ S, g v = c v)).card = D ^ (D - S.card) := by
  let F : Fin D → Finset (Fin D) := fun v => if v ∈ S then {c v} else Finset.univ
  have hfilter :
      Finset.univ.filter (fun g : Fin D → Fin D => ∀ v ∈ S, g v = c v) = Fintype.piFinset F := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, F]
    constructor
    · intro h v
      by_cases hv : v ∈ S
      · simp [hv, h v hv]
      · simp [hv]
    · intro h v hv
      simpa [hv] using h v
  rw [hfilter, Fintype.card_piFinset]
  have hsplit :=
    (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin D)) (fun v => v ∈ S)
      (fun v => (F v).card)).symm
  rw [hsplit]
  have h1 : (Finset.univ : Finset (Fin D)).filter (fun v => v ∈ S) = S := by ext v; simp
  have h2 : (Finset.univ : Finset (Fin D)).filter (fun v => v ∉ S) = Finset.univ \ S := by ext v; simp
  rw [h1, h2]
  have hp1 : ∏ v ∈ S, (F v).card = 1 := by
    calc ∏ v ∈ S, (F v).card
        = ∏ _v ∈ S, 1 := Finset.prod_congr rfl (fun v hv => by simp [F, hv])
      _ = 1 := by simp
  have hp2 : ∏ v ∈ (Finset.univ \ S : Finset (Fin D)), (F v).card = D ^ (D - S.card) := by
    have hsc : (Finset.univ \ S : Finset (Fin D)).card = D - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    calc ∏ v ∈ (Finset.univ \ S : Finset (Fin D)), (F v).card
        = ∏ _v ∈ (Finset.univ \ S : Finset (Fin D)), D := by
          refine Finset.prod_congr rfl (fun v hv => ?_)
          have hvnot : v ∉ S := (Finset.mem_sdiff.mp hv).2
          simp [F, hvnot]
      _ = D ^ (Finset.univ \ S : Finset (Fin D)).card := Finset.prod_const D
      _ = D ^ (D - S.card) := by rw [hsc]
  rw [hp1, one_mul, hp2]

/-- Division-free form of `card_agree_on_set_eq`: `D^|S| · |{g | g|_S = c|_S}| = |Fin D → Fin D|`. -/
theorem card_agree_on_set_mul {D : ℕ} (S : Finset (Fin D)) (c : Fin D → Fin D) :
    D ^ S.card * (Finset.univ.filter (fun g : Fin D → Fin D => ∀ v ∈ S, g v = c v)).card =
      Fintype.card (Fin D → Fin D) := by
  rw [card_agree_on_set_eq, ← pow_add, Fintype.card_fun, Fintype.card_fin]
  have hle : S.card ≤ D := by simpa using Finset.card_le_univ S
  rw [Nat.add_sub_of_le hle]

/-- Pure-`Nat` bad-function counting bound: functions with `|(S.image g) \ T| < k` satisfy
`D^|S| · |Bad| ≤ D^k · (|T| + k)^|S| · D^D`. -/
theorem card_bad_image_avoid_mul {D : ℕ} (S T : Finset (Fin D)) {k : ℕ} (hk : k ≤ D) :
    D ^ S.card * (Finset.univ.filter (fun g : Fin D → Fin D => (S.image g \ T).card < k)).card ≤
      D ^ k * (T.card + k) ^ S.card * D ^ D := by
  let Bad := Finset.univ.filter (fun g : Fin D → Fin D => (S.image g \ T).card < k)
  let cover := ((Finset.univ : Finset (Fin D)).powersetCard k).biUnion
    (fun U => Finset.univ.filter (fun g : Fin D → Fin D => ∀ v ∈ S, g v ∈ T ∪ U))
  have hsub : Bad ⊆ cover := by
    intro g hg
    have hlt : (S.image g \ T).card < k := (Finset.mem_filter.mp hg).2
    have hleU : (S.image g \ T).card ≤ k := Nat.le_of_lt hlt
    have hk_card : k ≤ Fintype.card (Fin D) := by simpa using hk
    rcases Finset.exists_superset_card_eq hleU hk_card with ⟨U, hsubU, hcardU⟩
    rw [Finset.mem_biUnion]
    refine ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hcardU⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ g, fun v hv => ?_⟩
    by_cases hgv : g v ∈ T
    · exact Finset.mem_union_left U hgv
    · exact Finset.mem_union_right T (hsubU (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem g hv, hgv⟩))
  have hcard_le : Bad.card ≤ Nat.choose D k * ((T.card + k) ^ S.card * D ^ (D - S.card)) := by
    calc Bad.card
        ≤ cover.card := Finset.card_le_card hsub
      _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin D)).powersetCard k,
            (Finset.univ.filter (fun g : Fin D → Fin D => ∀ v ∈ S, g v ∈ T ∪ U)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _U ∈ (Finset.univ : Finset (Fin D)).powersetCard k,
            ((T.card + k) ^ S.card * D ^ (D - S.card)) := by
          refine Finset.sum_le_sum (fun U hU => ?_)
          rw [card_maps_into_subset_eq]
          have hUc : U.card = k := (Finset.mem_powersetCard.mp hU).2
          have hTU : (T ∪ U).card ≤ T.card + k := by
            rw [← hUc]; exact Finset.card_union_le T U
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hTU S.card)
      _ = ((Finset.univ : Finset (Fin D)).powersetCard k).card *
            ((T.card + k) ^ S.card * D ^ (D - S.card)) := by simp
      _ = Nat.choose D k * ((T.card + k) ^ S.card * D ^ (D - S.card)) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hSle : S.card ≤ D := by simpa using Finset.card_le_univ S
  calc D ^ S.card * Bad.card
      ≤ D ^ S.card * (Nat.choose D k * ((T.card + k) ^ S.card * D ^ (D - S.card))) :=
        Nat.mul_le_mul_left _ hcard_le
    _ = Nat.choose D k * (T.card + k) ^ S.card * (D ^ S.card * D ^ (D - S.card)) := by ring
    _ = Nat.choose D k * (T.card + k) ^ S.card * D ^ D := by
        rw [← pow_add, Nat.add_sub_of_le hSle]
    _ ≤ D ^ k * (T.card + k) ^ S.card * D ^ D :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (nat_choose_le_pow D k))

/-- Unified `M_root`-parameterized bad-function density bound `Δ² · |Bad| ≤ |Fin D → Fin D|`,
instantiating directly for both `α = 1/4` (Mod 6) and `α = 1/8^T` (Mod 8). -/
theorem card_bad_image_avoid_root {D k M_root Δ : ℕ} (hD : 1 ≤ D) (hk : k ≤ D)
    (S T : Finset (Fin D))
    (hroot : D ^ k ≤ M_root ^ S.card)
    (hdom : 2 * M_root * (T.card + k) ≤ D)
    (hΔ : Δ ^ 2 ≤ 2 ^ S.card) :
    Δ ^ 2 * (Finset.univ.filter (fun g : Fin D → Fin D => (S.image g \ T).card < k)).card ≤
      Fintype.card (Fin D → Fin D) := by
  let Bad := Finset.univ.filter (fun g : Fin D → Fin D => (S.image g \ T).card < k)
  have hDpos : 0 < D ^ S.card := Nat.pow_pos (by omega)
  have h1 : D ^ S.card * (2 ^ S.card * Bad.card) ≤ D ^ S.card * D ^ D := by
    calc D ^ S.card * (2 ^ S.card * Bad.card)
        = 2 ^ S.card * (D ^ S.card * Bad.card) := by ring
      _ ≤ 2 ^ S.card * (D ^ k * (T.card + k) ^ S.card * D ^ D) :=
          Nat.mul_le_mul_left _ (card_bad_image_avoid_mul S T hk)
      _ ≤ 2 ^ S.card * (M_root ^ S.card * (T.card + k) ^ S.card * D ^ D) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hroot))
      _ = (2 * M_root * (T.card + k)) ^ S.card * D ^ D := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ D ^ S.card * D ^ D := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hdom S.card)
  have h2 : 2 ^ S.card * Bad.card ≤ D ^ D := Nat.le_of_mul_le_mul_left h1 hDpos
  rw [Fintype.card_fun, Fintype.card_fin]
  exact le_trans (Nat.mul_le_mul_right _ hΔ) h2

/-! ### 5. Disjoint Image-Lift Extraction for Next-Layer Blocks -/

/-- Union of `S.image g` over all functions `g` in a list `gs`. -/
def imageUnion {D : ℕ} (S : Finset (Fin D)) : List (Fin D → Fin D) → Finset (Fin D)
  | [] => ∅
  | g :: gs => S.image g ∪ imageUnion S gs

theorem imageUnion_append {D : ℕ} (S : Finset (Fin D)) (gs₁ gs₂ : List (Fin D → Fin D)) :
    imageUnion S (gs₁ ++ gs₂) = imageUnion S gs₁ ∪ imageUnion S gs₂ := by
  induction gs₁ with
  | nil => simp [imageUnion]
  | cons g gs₁ ih => simp [imageUnion, ih, Finset.union_assoc]

theorem card_imageUnion_le {D : ℕ} (S : Finset (Fin D)) (gs : List (Fin D → Fin D)) :
    (imageUnion S gs).card ≤ gs.length * S.card := by
  induction gs with
  | nil => simp [imageUnion]
  | cons g gs ih =>
    simp only [imageUnion, List.length_cons]
    have hu := Finset.card_union_le (S.image g) (imageUnion S gs)
    have him : (S.image g).card ≤ S.card := Finset.card_image_le
    nlinarith

/-- Given a block `A` with pointer map `val : α → Fin D` (`S = A.image val`) and a list `gs`
where each `gs[i]` hits at least `k` fresh targets outside `imageUnion S (gs.take i)`, extracts
a lifted block `A_next ⊆ A × gs` with pairwise distinct new pointers `(a, g) ↦ g (val a)` and
cardinality `gs.length * k ≤ A_next.card ≤ gs.length * S.card`. -/
theorem extract_disjoint_lifts {α : Type*} [DecidableEq α] {D : ℕ}
    (A : Finset α) (val : α → Fin D) (k : ℕ) (gs : List (Fin D → Fin D))
    (hfresh : ∀ (i : ℕ) (hi : i < gs.length),
      k ≤ ((A.image val).image gs[i] \ imageUnion (A.image val) (gs.take i)).card) :
    ∃ A_next : Finset (α × (Fin D → Fin D)),
      (∀ p ∈ A_next, p.1 ∈ A ∧ p.2 ∈ gs) ∧
      Set.InjOn (fun p : α × (Fin D → Fin D) => p.2 (val p.1)) (A_next : Set (α × (Fin D → Fin D))) ∧
      A_next.image (fun p : α × (Fin D → Fin D) => p.2 (val p.1)) ⊆ imageUnion (A.image val) gs ∧
      gs.length * k ≤ A_next.card ∧
      A_next.card ≤ gs.length * (A.image val).card := by
  classical
  let S := A.image val
  induction gs using List.reverseRecOn with
  | nil =>
    exact ⟨∅, by simp, by simp, by simp [imageUnion], by simp, by simp⟩
  | append_singleton gs g ih =>
    have hfresh_prev : ∀ (i : ℕ) (hi : i < gs.length),
        k ≤ (S.image gs[i] \ imageUnion S (gs.take i)).card := by
      intro i hi
      have hi' : i < (gs ++ [g]).length := by simp; omega
      have hget : (gs ++ [g])[i] = gs[i] := List.getElem_append_left hi
      have htake : (gs ++ [g]).take i = gs.take i := List.take_append_of_le_length (Nat.le_of_lt hi)
      simpa [S, hget, htake] using hfresh i hi'
    rcases ih hfresh_prev with ⟨A_prev, hprev_mem, hprev_inj, hprev_img, hprev_lo, hprev_hi⟩
    let U : Finset (Fin D) := S.image g \ imageUnion S gs
    have hU_lo : k ≤ U.card := by
      have hi' : gs.length < (gs ++ [g]).length := by simp
      have hget : (gs ++ [g])[gs.length] = g := by simp
      have htake : (gs ++ [g]).take gs.length = gs := by simp
      simpa [S, U, hget, htake] using hfresh gs.length hi'
    have hU_hi : U.card ≤ S.card :=
      le_trans (Finset.card_le_card Finset.sdiff_subset) Finset.card_image_le
    -- For each `w ∈ U ⊆ (A.image val).image g`, choose one witness `a ∈ A` with `g (val a) = w`
    have hpre : ∀ w : U, ∃ a ∈ A, g (val a) = w.1 := by
      intro w
      have hw : w.1 ∈ (A.image val).image g := (Finset.mem_sdiff.mp w.2).1
      rcases Finset.mem_image.mp hw with ⟨v, hv, hgv⟩
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      exact ⟨a, ha, hgv⟩
    let pick : U → α := fun w => Classical.choose (hpre w)
    have hpick_mem : ∀ w : U, pick w ∈ A := fun w => (Classical.choose_spec (hpre w)).1
    have hpick_val : ∀ w : U, g (val (pick w)) = w.1 := fun w => (Classical.choose_spec (hpre w)).2
    let piece : Finset (α × (Fin D → Fin D)) := U.attach.image (fun w => (pick w, g))
    have hpiece_img : piece.image (fun p => p.2 (val p.1)) = U := by
      ext w
      simp only [piece, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        simpa [hpick_val ⟨u, hu⟩] using hu
      · intro hw
        exact ⟨(pick ⟨w, hw⟩, g), ⟨w, hw, rfl⟩, hpick_val ⟨w, hw⟩⟩
    have hpiece_card : piece.card = U.card := by
      have hinj : Function.Injective (fun w : U => (pick w, g)) := by
        intro w₁ w₂ heq
        have hp1 : pick w₁ = pick w₂ := congrArg Prod.fst heq
        apply Subtype.ext
        rw [← hpick_val w₁, ← hpick_val w₂, hp1]
      unfold piece
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    have hpiece_inj :
        Set.InjOn (fun p : α × (Fin D → Fin D) => p.2 (val p.1)) (piece : Set (α × (Fin D → Fin D))) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_image.mp hp₁ with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨w₂, _, rfl⟩
      have hw : w₁ = w₂ := Subtype.ext (by rw [← hpick_val w₁, ← hpick_val w₂]; exact heq)
      rw [hw]
    have hdisj : Disjoint A_prev piece := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 : p.2 (val p.1) ∈ imageUnion S gs :=
        hprev_img (Finset.mem_image_of_mem _ hp1)
      have h2 : p.2 (val p.1) ∈ U := by
        rw [← hpiece_img]; exact Finset.mem_image_of_mem _ hp2
      exact (Finset.mem_sdiff.mp h2).2 h1
    refine ⟨A_prev ∪ piece, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · rcases hprev_mem p hp1 with ⟨ha, hg⟩
        exact ⟨ha, List.mem_append_left [g] hg⟩
      · rcases Finset.mem_image.mp hp2 with ⟨w, _, rfl⟩
        exact ⟨hpick_mem w, List.mem_append_right gs (by simp)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_union.mp hp₁ with h1 | h1 <;> rcases Finset.mem_union.mp hp₂ with h2 | h2
      · exact hprev_inj h1 h2 heq
      · exfalso
        dsimp only at heq
        have hin1 : p₁.2 (val p₁.1) ∈ imageUnion S gs := hprev_img (Finset.mem_image_of_mem _ h1)
        have hin2 : p₂.2 (val p₂.1) ∈ U := by rw [← hpiece_img]; exact Finset.mem_image_of_mem _ h2
        rw [← heq] at hin2
        exact (Finset.mem_sdiff.mp hin2).2 hin1
      · exfalso
        dsimp only at heq
        have hin1 : p₁.2 (val p₁.1) ∈ U := by rw [← hpiece_img]; exact Finset.mem_image_of_mem _ h1
        have hin2 : p₂.2 (val p₂.1) ∈ imageUnion S gs := hprev_img (Finset.mem_image_of_mem _ h2)
        rw [heq] at hin1
        exact (Finset.mem_sdiff.mp hin1).2 hin2
      · exact hpiece_inj h1 h2 heq
    · intro w hw
      rw [Finset.image_union, hpiece_img, Finset.mem_union] at hw
      rw [imageUnion_append]
      rcases hw with hw1 | hw2
      · exact Finset.mem_union_left _ (hprev_img hw1)
      · exact Finset.mem_union_right _ (by
          rw [imageUnion]
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hw2).1)
    · rw [Finset.card_union_of_disjoint hdisj, hpiece_card, List.length_append]
      simp only [List.length_singleton]
      nlinarith
    · rw [Finset.card_union_of_disjoint hdisj, hpiece_card, List.length_append]
      simp only [List.length_singleton]
      nlinarith

end

end RefreshCoT
