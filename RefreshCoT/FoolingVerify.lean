module

import Mathlib.Tactic
public import RefreshCoT.Statement

/-!
# Refresh-Scheduled and Chain-of-Thought Transformers
## Module 4: Exact Fooling-Set Lower Bounds & Sparse-Bridge Verification Collapse (`RefreshCoT/FoolingVerify.lean`)

Proves **Main Theorem 3(a)** and the lower-bound / reduction half of **Main Theorem 3(b)**:
- Self-contained constant-`1` fooling-set method on deterministic two-party `CommTree` protocols
  (`m ≤ d` for `DISJ_m` via the `2^m`-element complementary fooling set `{(x, !x)}`),
- Exact bit-budget accounting, prefix preservation, and rectangle property for `SparseBridgeProto`
  over arbitrary hybrid schedules `σ ∈ {R, F}^L` with `c` total cross-cut bridge tokens,
- Exact sparse-bridge hybrid lower bound `m ≤ ((2c + 1)r + f) · B_msg` on `DISJ_m` and `FLT_p`
  specialization `m ≤ f · B_msg`,
- Exact 1:1 `DISJ_m → GateVerify_m` reduction (`val ≡ 1`) yielding identical sparse-bridge and
  `r = 0` lower bounds for `GateVerify_m`, plus the `NV4` fooling-set cardinality witness.
-/

namespace RefreshCoT

@[expose] public section

open Finset

/-! ### 1. Generic Fooling-Set Abstraction & `CommTree` Rectangle Property -/

/-- A `b`-fooling set `S ⊆ X × Y` for `f : X → Y → Bool`. -/
def IsFoolingSet {X Y : Type} (f : X → Y → Bool) (b : Bool) (S : Finset (X × Y)) : Prop :=
  (∀ p ∈ S, f p.1 p.2 = b) ∧
  (∀ p ∈ S, ∀ q ∈ S, p ≠ q → f p.1 q.2 ≠ b ∨ f q.1 p.2 ≠ b)

/-- Rectangle property of deterministic `CommTree` protocols: two inputs sharing the same
transcript and output `b` force both cross-pairs `(x₁, y₂)` and `(x₂, y₁)` to output `b`. -/
theorem commTree_rect_eval {X Y : Type} :
    ∀ {d : ℕ} (P : CommTree X Y d) {x₁ x₂ : X} {y₁ y₂ : Y} {b : Bool},
      CommTree.transcript P x₁ y₁ = CommTree.transcript P x₂ y₂ →
      CommTree.eval P x₁ y₁ = b →
      CommTree.eval P x₂ y₂ = b →
      CommTree.eval P x₁ y₂ = b ∧ CommTree.eval P x₂ y₁ = b
  | 0, .inl out, _, _, _, _, _, _, h1, h2 => by
    simp only [CommTree.eval] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  | 0, .inr out, _, _, _, _, _, _, h1, h2 => by
    simp only [CommTree.eval] at h1 h2 ⊢
    exact ⟨h2, h1⟩
  | d + 1, (.inl bit, lo, hi), x₁, x₂, y₁, y₂, b, htr, h1, h2 => by
    have hhead : bit x₁ = bit x₂ := by
      have h0 := congrFun htr 0
      simpa [CommTree.transcript] using h0
    have htail :
        (if bit x₁ then CommTree.transcript hi x₁ y₁ else CommTree.transcript lo x₁ y₁) =
        (if bit x₂ then CommTree.transcript hi x₂ y₂ else CommTree.transcript lo x₂ y₂) := by
      funext i
      have hi' := congrFun htr i.succ
      simpa [CommTree.transcript] using hi'
    cases hbx : bit x₁ with
    | true =>
      have hbx2 : bit x₂ = true := hhead.symm.trans hbx
      simp only [CommTree.eval, hbx, hbx2] at h1 h2 ⊢
      simp only [hbx, hbx2] at htail
      exact commTree_rect_eval hi htail h1 h2
    | false =>
      have hbx2 : bit x₂ = false := hhead.symm.trans hbx
      simp only [CommTree.eval, hbx, hbx2] at h1 h2 ⊢
      simp only [hbx, hbx2] at htail
      exact commTree_rect_eval lo htail h1 h2
  | d + 1, (.inr bit, lo, hi), x₁, x₂, y₁, y₂, b, htr, h1, h2 => by
    have hhead : bit y₁ = bit y₂ := by
      have h0 := congrFun htr 0
      simpa [CommTree.transcript] using h0
    have htail :
        (if bit y₁ then CommTree.transcript hi x₁ y₁ else CommTree.transcript lo x₁ y₁) =
        (if bit y₂ then CommTree.transcript hi x₂ y₂ else CommTree.transcript lo x₂ y₂) := by
      funext i
      have hi' := congrFun htr i.succ
      simpa [CommTree.transcript] using hi'
    cases hby : bit y₁ with
    | true =>
      have hby2 : bit y₂ = true := hhead.symm.trans hby
      simp only [CommTree.eval, hby, hby2] at h1 h2 ⊢
      simp only [hby, hby2] at htail
      exact commTree_rect_eval hi htail h1 h2
    | false =>
      have hby2 : bit y₂ = false := hhead.symm.trans hby
      simp only [CommTree.eval, hby, hby2] at h1 h2 ⊢
      simp only [hby, hby2] at htail
      exact commTree_rect_eval lo htail h1 h2

/-- Any `CommTree` computing `f` maps every fooling set `S` injectively into `Fin d → Bool`. -/
theorem commTree_card_le_two_pow {X Y : Type} {f : X → Y → Bool} {b : Bool}
    {S : Finset (X × Y)} (hS : IsFoolingSet f b S)
    {d : ℕ} (P : CommTree X Y d) (hP : ∀ x y, CommTree.eval P x y = f x y) :
    S.card ≤ 2 ^ d := by
  have hinj : Set.InjOn (fun p : X × Y => CommTree.transcript P p.1 p.2) (S : Set (X × Y)) := by
    intro p hp q hq htr
    by_contra hne
    have hp_val : CommTree.eval P p.1 p.2 = b := (hP p.1 p.2).trans (hS.1 p hp)
    have hq_val : CommTree.eval P q.1 q.2 = b := (hP q.1 q.2).trans (hS.1 q hq)
    have hrect := commTree_rect_eval P htr hp_val hq_val
    rcases hS.2 p hp q hq hne with hfail | hfail
    · exact hfail ((hP p.1 q.2).symm.trans hrect.1)
    · exact hfail ((hP q.1 p.2).symm.trans hrect.2)
  have hle : S.card ≤ (Finset.univ : Finset (Fin d → Bool)).card :=
    Finset.card_le_card_of_injOn (fun p => CommTree.transcript P p.1 p.2)
      (fun _ _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hle

/-! ### 2. Complementary `2^m` Fooling Set for `DISJ_m` & `CommTree` Bound -/

/-- Bitwise complement `¬x` on `Bits m = Fin m → Bool`. -/
def bitCompl {m : ℕ} (x : Bits m) : Bits m := fun u => !x u

/-- The canonical `2^m`-element fooling set `{(x, ¬x) : x ∈ {0,1}^m}` for `DISJ_m`. -/
def disjFoolingSet (m : ℕ) : Finset (Bits m × Bits m) :=
  (Finset.univ : Finset (Bits m)).image (fun x => (x, bitCompl x))

theorem card_bits (m : ℕ) : (Finset.univ : Finset (Bits m)).card = 2 ^ m := by
  simp [Bits, Fintype.card_fin, Fintype.card_bool]

theorem card_disjFoolingSet (m : ℕ) : (disjFoolingSet m).card = 2 ^ m := by
  unfold disjFoolingSet
  rw [Finset.card_image_of_injective]
  · exact card_bits m
  · intro x₁ x₂ h
    exact congrArg Prod.fst h

theorem disjTask_self_compl {m : ℕ} (x : Bits m) : disjTask x (bitCompl x) = true := by
  unfold disjTask bitCompl
  rw [decide_eq_true_eq]
  intro u
  cases x u <;> rfl

theorem disjFoolingSet_isFooling (m : ℕ) : IsFoolingSet (@disjTask m) true (disjFoolingSet m) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    exact disjTask_self_compl x
  · intro p hp q hq hne
    rcases Finset.mem_image.mp hp with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨x₂, _, rfl⟩
    have hxne : x₁ ≠ x₂ := by
      intro h
      exact hne (by subst h; rfl)
    have hex : ∃ u : Fin m, x₁ u ≠ x₂ u := by
      by_contra hall
      push Not at hall
      exact hxne (funext hall)
    rcases hex with ⟨u, hu⟩
    cases hx1 : x₁ u with
    | true =>
      have hx2 : x₂ u = false := by
        cases hx2' : x₂ u
        · rfl
        · exfalso; exact hu (hx1.trans hx2'.symm)
      left
      unfold disjTask bitCompl
      rw [ne_eq, decide_eq_true_eq]
      intro hall
      have hbad := hall u
      simp [hx1, hx2] at hbad
    | false =>
      have hx2 : x₂ u = true := by
        cases hx2' : x₂ u
        · exfalso; exact hu (hx1.trans hx2'.symm)
        · rfl
      right
      unfold disjTask bitCompl
      rw [ne_eq, decide_eq_true_eq]
      intro hall
      have hbad := hall u
      simp [hx1, hx2] at hbad

/-- **Main Theorem 3(a), Part 1:** Every deterministic `CommTree` computing `DISJ_m` has
depth `d ≥ m` (exact constant `1`, zero external axioms). -/
theorem commTree_disj_lower_bound (m d : ℕ) (_hm : 1 ≤ m)
    (hP : ∃ P : CommTree (Bits m) (Bits m) d, ∀ x y, CommTree.eval P x y = disjTask x y) :
    m ≤ d := by
  rcases hP with ⟨P, hP⟩
  have hpow : 2 ^ m ≤ 2 ^ d := by
    rw [← card_disjFoolingSet m]
    exact commTree_card_le_two_pow (disjFoolingSet_isFooling m) P hP
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

/-! ### 3. `SparseBridgeProto` Transcript Length & Bit Accounting -/

/-- Exact total transcript bit length produced by `SparseBridgeProto` starting from `prevBits`. -/
def sparseBridgeTotalBits (c B_msg : ℕ) : ℕ → Schedule → ℕ
  | prevBits, [] => prevBits
  | prevBits, ⟨false⟩ :: σ => sparseBridgeTotalBits c B_msg (prevBits + B_msg) σ
  | prevBits, ⟨true⟩ :: σ => sparseBridgeTotalBits c B_msg (bridgeOutBits (prevBits + B_msg) B_msg c) σ

theorem bridgeOutBits_eq (prevBits B_msg c : ℕ) :
    bridgeOutBits prevBits B_msg c = prevBits + 2 * c * B_msg := by
  induction c generalizing prevBits with
  | zero => simp [bridgeOutBits]
  | succ c ih =>
    simp only [bridgeOutBits, ih]
    ring

theorem bridgeOutBits_ge (prevBits B_msg c : ℕ) :
    prevBits ≤ bridgeOutBits prevBits B_msg c := by
  rw [bridgeOutBits_eq]
  exact Nat.le_add_right _ _

theorem sparseBridgeTotalBits_eq (c B_msg prevBits : ℕ) (σ : Schedule) :
    sparseBridgeTotalBits c B_msg prevBits σ =
      prevBits + ((2 * c + 1) * refreshCount σ + frozenCount σ) * B_msg := by
  induction σ generalizing prevBits with
  | nil => simp [sparseBridgeTotalBits, refreshCount, frozenCount]
  | cons s σ ih =>
    cases s with
    | mk b =>
      cases b with
      | false =>
        have hFR : StepKind.F ≠ StepKind.R := by decide
        change sparseBridgeTotalBits c B_msg (prevBits + B_msg) σ =
          prevBits + ((2 * c + 1) * refreshCount (StepKind.F :: σ) +
            frozenCount (StepKind.F :: σ)) * B_msg
        simp only [ih, refreshCount, frozenCount, List.count_cons, beq_iff_eq, hFR, ↓reduceIte]
        ring
      | true =>
        have hRF : StepKind.R ≠ StepKind.F := by decide
        change sparseBridgeTotalBits c B_msg (bridgeOutBits (prevBits + B_msg) B_msg c) σ =
          prevBits + ((2 * c + 1) * refreshCount (StepKind.R :: σ) +
            frozenCount (StepKind.R :: σ)) * B_msg
        simp only [ih, bridgeOutBits_eq, refreshCount, frozenCount, List.count_cons,
          beq_iff_eq, hRF, ↓reduceIte]
        ring

theorem sparseBridgeTotalBits_ge (c B_msg prevBits : ℕ) (σ : Schedule) :
    prevBits ≤ sparseBridgeTotalBits c B_msg prevBits σ := by
  rw [sparseBridgeTotalBits_eq]
  exact Nat.le_add_right _ _

/-! ### 4. `SparseBridgeProto` Transcript, Prefix Preservation & Rectangle Property -/

theorem msgRound_run_prefix {X Y : Type} {prevBits B_msg : ℕ}
    (r : MsgRound X Y prevBits B_msg) (x : X) (y : Y) (τ : Fin prevBits → Bool)
    (i : Fin prevBits) :
    r.run x y τ (Fin.castLE (Nat.le_add_right prevBits B_msg) i) = τ i := by
  unfold MsgRound.run
  exact Fin.append_left τ _ i

theorem msgRound_run_eq_prefix {X Y : Type} {prevBits B_msg : ℕ}
    (r : MsgRound X Y prevBits B_msg) {x₁ x₂ : X} {y₁ y₂ : Y}
    {τ₁ τ₂ : Fin prevBits → Bool} (h : r.run x₁ y₁ τ₁ = r.run x₂ y₂ τ₂) :
    τ₁ = τ₂ := by
  funext i
  rw [← msgRound_run_prefix r x₁ y₁ τ₁ i, ← msgRound_run_prefix r x₂ y₂ τ₂ i, h]

theorem msgRound_run_rect {X Y : Type} {prevBits B_msg : ℕ}
    (r : MsgRound X Y prevBits B_msg) {x₁ x₂ : X} {y₁ y₂ : Y}
    {τ : Fin prevBits → Bool} (h : r.run x₁ y₁ τ = r.run x₂ y₂ τ) :
    r.run x₁ y₂ τ = r.run x₁ y₁ τ ∧ r.run x₂ y₁ τ = r.run x₁ y₁ τ := by
  cases hs : r.sender.isAlice with
  | true =>
    simp only [MsgRound.run, hs, ↓reduceIte] at h ⊢
    exact ⟨trivial, h.symm⟩
  | false =>
    simp only [MsgRound.run, hs, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact ⟨h.symm, trivial⟩

theorem bridgeChain_run_prefix {X Y : Type} {B_msg : ℕ} :
    ∀ (c prevBits : ℕ) (bc : BridgeChain X Y B_msg prevBits c)
      (x : X) (y : Y) (τ : Fin prevBits → Bool) (i : Fin prevBits),
      BridgeChain.run c prevBits bc x y τ (Fin.castLE (bridgeOutBits_ge prevBits B_msg c) i) = τ i
  | 0, _, (), _, _, _, _ => rfl
  | c + 1, prevBits, (ex, rest), x, y, τ, i => by
    dsimp only [BridgeChain.run]
    let i1 : Fin (prevBits + B_msg) := Fin.castLE (Nat.le_add_right prevBits B_msg) i
    let i2 : Fin (prevBits + B_msg + B_msg) :=
      Fin.castLE (Nat.le_add_right (prevBits + B_msg) B_msg) i1
    have hcast :
        Fin.castLE (bridgeOutBits_ge prevBits B_msg (c + 1)) i =
          Fin.castLE (bridgeOutBits_ge (prevBits + B_msg + B_msg) B_msg c) i2 :=
      Fin.ext rfl
    rw [hcast, bridgeChain_run_prefix c (prevBits + B_msg + B_msg) rest]
    rw [msgRound_run_prefix, msgRound_run_prefix]

theorem bridgeChain_run_eq_prefix {X Y : Type} {B_msg : ℕ}
    (c prevBits : ℕ) (bc : BridgeChain X Y B_msg prevBits c)
    {x₁ x₂ : X} {y₁ y₂ : Y} {τ₁ τ₂ : Fin prevBits → Bool}
    (h : BridgeChain.run c prevBits bc x₁ y₁ τ₁ = BridgeChain.run c prevBits bc x₂ y₂ τ₂) :
    τ₁ = τ₂ := by
  funext i
  rw [← bridgeChain_run_prefix c prevBits bc x₁ y₁ τ₁ i,
      ← bridgeChain_run_prefix c prevBits bc x₂ y₂ τ₂ i, h]

theorem bridgeChain_run_rect {X Y : Type} {B_msg : ℕ} :
    ∀ (c prevBits : ℕ) (bc : BridgeChain X Y B_msg prevBits c)
      {x₁ x₂ : X} {y₁ y₂ : Y} {τ : Fin prevBits → Bool},
      BridgeChain.run c prevBits bc x₁ y₁ τ = BridgeChain.run c prevBits bc x₂ y₂ τ →
      BridgeChain.run c prevBits bc x₁ y₂ τ = BridgeChain.run c prevBits bc x₁ y₁ τ ∧
      BridgeChain.run c prevBits bc x₂ y₁ τ = BridgeChain.run c prevBits bc x₁ y₁ τ
  | 0, _, (), _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | c + 1, prevBits, (ex, rest), x₁, x₂, y₁, y₂, τ, h => by
    dsimp only [BridgeChain.run] at h ⊢
    let fwd : MsgRound X Y prevBits B_msg := ⟨ex.owner, ex.fwdA, ex.fwdB⟩
    let bwd : MsgRound X Y (prevBits + B_msg) B_msg := ⟨ex.owner.other, ex.bwdA, ex.bwdB⟩
    have h2 : bwd.run x₁ y₁ (fwd.run x₁ y₁ τ) = bwd.run x₂ y₂ (fwd.run x₂ y₂ τ) :=
      bridgeChain_run_eq_prefix c (prevBits + B_msg + B_msg) rest h
    have h1 : fwd.run x₁ y₁ τ = fwd.run x₂ y₂ τ := msgRound_run_eq_prefix bwd h2
    have h1_rect := msgRound_run_rect fwd h1
    have h2_same : bwd.run x₁ y₁ (fwd.run x₁ y₁ τ) = bwd.run x₂ y₂ (fwd.run x₁ y₁ τ) := by
      simpa [h1] using h2
    have h2_rect := msgRound_run_rect bwd h2_same
    have h2_12 : bwd.run x₁ y₂ (fwd.run x₁ y₂ τ) = bwd.run x₁ y₁ (fwd.run x₁ y₁ τ) := by
      rw [h1_rect.1, h2_rect.1]
    have h2_21 : bwd.run x₂ y₁ (fwd.run x₂ y₁ τ) = bwd.run x₁ y₁ (fwd.run x₁ y₁ τ) := by
      rw [h1_rect.2, h2_rect.2]
    have hrest :
        BridgeChain.run c (prevBits + B_msg + B_msg) rest x₁ y₁ (bwd.run x₁ y₁ (fwd.run x₁ y₁ τ)) =
        BridgeChain.run c (prevBits + B_msg + B_msg) rest x₂ y₂ (bwd.run x₁ y₁ (fwd.run x₁ y₁ τ)) := by
      change BridgeChain.run c (prevBits + B_msg + B_msg) rest x₁ y₁ (bwd.run x₁ y₁ (fwd.run x₁ y₁ τ)) =
        BridgeChain.run c (prevBits + B_msg + B_msg) rest x₂ y₂ (bwd.run x₂ y₂ (fwd.run x₂ y₂ τ)) at h
      rw [← h2] at h
      exact h
    have ih := bridgeChain_run_rect c (prevBits + B_msg + B_msg) rest hrest
    refine ⟨?_, ?_⟩
    · change BridgeChain.run c (prevBits + B_msg + B_msg) rest x₁ y₂ (bwd.run x₁ y₂ (fwd.run x₁ y₂ τ)) =
        BridgeChain.run c (prevBits + B_msg + B_msg) rest x₁ y₁ (bwd.run x₁ y₁ (fwd.run x₁ y₁ τ))
      rw [h2_12]
      exact ih.1
    · change BridgeChain.run c (prevBits + B_msg + B_msg) rest x₂ y₁ (bwd.run x₂ y₁ (fwd.run x₂ y₁ τ)) =
        BridgeChain.run c (prevBits + B_msg + B_msg) rest x₁ y₁ (bwd.run x₁ y₁ (fwd.run x₁ y₁ τ))
      rw [h2_21]
      exact ih.2

/-- Full bit-string transcript generated by `SparseBridgeProto` starting from prefix `τ`. -/
def SparseBridgeProto.transcriptFrom {X Y : Type} {c B_msg : ℕ} :
    (σ : Schedule) → (prevBits : ℕ) → SparseBridgeProto X Y c B_msg prevBits σ →
    X → Y → (Fin prevBits → Bool) → (Fin (sparseBridgeTotalBits c B_msg prevBits σ) → Bool)
  | [], _, _, _, _, τ => τ
  | ⟨false⟩ :: σ, _, (qMsg, next), x, y, τ =>
    SparseBridgeProto.transcriptFrom σ _ next x y (qMsg.run x y τ)
  | ⟨true⟩ :: σ, _, (qMsg, bridges, next), x, y, τ =>
    SparseBridgeProto.transcriptFrom σ _ next x y (BridgeChain.run c _ bridges x y (qMsg.run x y τ))

theorem sparseBridge_transcriptFrom_prefix {X Y : Type} {c B_msg : ℕ} :
    ∀ (σ : Schedule) (prevBits : ℕ) (P : SparseBridgeProto X Y c B_msg prevBits σ)
      (x : X) (y : Y) (τ : Fin prevBits → Bool) (i : Fin prevBits),
      SparseBridgeProto.transcriptFrom σ prevBits P x y τ
        (Fin.castLE (sparseBridgeTotalBits_ge c B_msg prevBits σ) i) = τ i
  | [], _, _, _, _, _, _ => rfl
  | ⟨false⟩ :: σ, prevBits, (qMsg, next), x, y, τ, i => by
    dsimp only [SparseBridgeProto.transcriptFrom]
    let i1 : Fin (prevBits + B_msg) := Fin.castLE (Nat.le_add_right prevBits B_msg) i
    have hcast :
        Fin.castLE (sparseBridgeTotalBits_ge c B_msg prevBits (⟨false⟩ :: σ)) i =
          Fin.castLE (sparseBridgeTotalBits_ge c B_msg (prevBits + B_msg) σ) i1 :=
      Fin.ext rfl
    rw [hcast, sparseBridge_transcriptFrom_prefix σ (prevBits + B_msg) next]
    exact msgRound_run_prefix qMsg x y τ i
  | ⟨true⟩ :: σ, prevBits, (qMsg, bridges, next), x, y, τ, i => by
    dsimp only [SparseBridgeProto.transcriptFrom]
    let i1 : Fin (prevBits + B_msg) := Fin.castLE (Nat.le_add_right prevBits B_msg) i
    let i2 : Fin (bridgeOutBits (prevBits + B_msg) B_msg c) :=
      Fin.castLE (bridgeOutBits_ge (prevBits + B_msg) B_msg c) i1
    have hcast :
        Fin.castLE (sparseBridgeTotalBits_ge c B_msg prevBits (⟨true⟩ :: σ)) i =
          Fin.castLE (sparseBridgeTotalBits_ge c B_msg (bridgeOutBits (prevBits + B_msg) B_msg c) σ) i2 :=
      Fin.ext rfl
    rw [hcast, sparseBridge_transcriptFrom_prefix σ _ next]
    rw [bridgeChain_run_prefix c (prevBits + B_msg) bridges]
    exact msgRound_run_prefix qMsg x y τ i

theorem sparseBridge_transcriptFrom_eq_prefix {X Y : Type} {c B_msg : ℕ}
    (σ : Schedule) (prevBits : ℕ) (P : SparseBridgeProto X Y c B_msg prevBits σ)
    {x₁ x₂ : X} {y₁ y₂ : Y} {τ₁ τ₂ : Fin prevBits → Bool}
    (h : SparseBridgeProto.transcriptFrom σ prevBits P x₁ y₁ τ₁ =
         SparseBridgeProto.transcriptFrom σ prevBits P x₂ y₂ τ₂) :
    τ₁ = τ₂ := by
  funext i
  rw [← sparseBridge_transcriptFrom_prefix σ prevBits P x₁ y₁ τ₁ i,
      ← sparseBridge_transcriptFrom_prefix σ prevBits P x₂ y₂ τ₂ i, h]

/-- Rectangle property of deterministic `SparseBridgeProto` protocols over arbitrary schedules `σ`. -/
theorem sparseBridge_rect_eval {X Y : Type} {c B_msg : ℕ} :
    ∀ (σ : Schedule) (prevBits : ℕ) (P : SparseBridgeProto X Y c B_msg prevBits σ)
      {x₁ x₂ : X} {y₁ y₂ : Y} {τ : Fin prevBits → Bool} {b : Bool},
      SparseBridgeProto.transcriptFrom σ prevBits P x₁ y₁ τ =
        SparseBridgeProto.transcriptFrom σ prevBits P x₂ y₂ τ →
      SparseBridgeProto.evalFrom σ prevBits P x₁ y₁ τ = b →
      SparseBridgeProto.evalFrom σ prevBits P x₂ y₂ τ = b →
      SparseBridgeProto.evalFrom σ prevBits P x₁ y₂ τ = b ∧
      SparseBridgeProto.evalFrom σ prevBits P x₂ y₁ τ = b
  | [], _, (outParty, outA, outB), _, _, _, _, _, _, _, h1, h2 => by
    cases hp : outParty.isAlice with
    | true =>
      simp only [SparseBridgeProto.evalFrom, hp, ↓reduceIte] at h1 h2 ⊢
      exact ⟨h1, h2⟩
    | false =>
      simp only [SparseBridgeProto.evalFrom, hp, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      exact ⟨h2, h1⟩
  | ⟨false⟩ :: σ, prevBits, (qMsg, next), x₁, x₂, y₁, y₂, τ, b, htr, h1, h2 => by
    dsimp only [SparseBridgeProto.transcriptFrom, SparseBridgeProto.evalFrom] at htr h1 h2 ⊢
    have hq : qMsg.run x₁ y₁ τ = qMsg.run x₂ y₂ τ :=
      sparseBridge_transcriptFrom_eq_prefix σ (prevBits + B_msg) next htr
    have hq_rect := msgRound_run_rect qMsg hq
    have htr' :
        SparseBridgeProto.transcriptFrom σ (prevBits + B_msg) next x₁ y₁ (qMsg.run x₁ y₁ τ) =
        SparseBridgeProto.transcriptFrom σ (prevBits + B_msg) next x₂ y₂ (qMsg.run x₁ y₁ τ) := by
      change SparseBridgeProto.transcriptFrom σ (prevBits + B_msg) next x₁ y₁ (qMsg.run x₁ y₁ τ) =
        SparseBridgeProto.transcriptFrom σ (prevBits + B_msg) next x₂ y₂ (qMsg.run x₂ y₂ τ) at htr
      rw [← hq] at htr
      exact htr
    have h2' : SparseBridgeProto.evalFrom σ (prevBits + B_msg) next x₂ y₂ (qMsg.run x₁ y₁ τ) = b := by
      simpa [hq] using h2
    have ih := sparseBridge_rect_eval σ (prevBits + B_msg) next htr' h1 h2'
    exact ⟨by rw [hq_rect.1]; exact ih.1, by rw [hq_rect.2]; exact ih.2⟩
  | ⟨true⟩ :: σ, prevBits, (qMsg, bridges, next), x₁, x₂, y₁, y₂, τ, b, htr, h1, h2 => by
    dsimp only [SparseBridgeProto.transcriptFrom, SparseBridgeProto.evalFrom] at htr h1 h2 ⊢
    have hb :
        BridgeChain.run c (prevBits + B_msg) bridges x₁ y₁ (qMsg.run x₁ y₁ τ) =
        BridgeChain.run c (prevBits + B_msg) bridges x₂ y₂ (qMsg.run x₂ y₂ τ) :=
      sparseBridge_transcriptFrom_eq_prefix σ (bridgeOutBits (prevBits + B_msg) B_msg c) next htr
    have hq : qMsg.run x₁ y₁ τ = qMsg.run x₂ y₂ τ :=
      bridgeChain_run_eq_prefix c (prevBits + B_msg) bridges hb
    have hq_rect := msgRound_run_rect qMsg hq
    have hb_same :
        BridgeChain.run c (prevBits + B_msg) bridges x₁ y₁ (qMsg.run x₁ y₁ τ) =
        BridgeChain.run c (prevBits + B_msg) bridges x₂ y₂ (qMsg.run x₁ y₁ τ) := by
      simpa [hq] using hb
    have hb_rect := bridgeChain_run_rect c (prevBits + B_msg) bridges hb_same
    have hb_12 :
        BridgeChain.run c (prevBits + B_msg) bridges x₁ y₂ (qMsg.run x₁ y₂ τ) =
        BridgeChain.run c (prevBits + B_msg) bridges x₁ y₁ (qMsg.run x₁ y₁ τ) := by
      rw [hq_rect.1, hb_rect.1]
    have hb_21 :
        BridgeChain.run c (prevBits + B_msg) bridges x₂ y₁ (qMsg.run x₂ y₁ τ) =
        BridgeChain.run c (prevBits + B_msg) bridges x₁ y₁ (qMsg.run x₁ y₁ τ) := by
      rw [hq_rect.2, hb_rect.2]
    have htr' :
        SparseBridgeProto.transcriptFrom σ _ next x₁ y₁
          (BridgeChain.run c (prevBits + B_msg) bridges x₁ y₁ (qMsg.run x₁ y₁ τ)) =
        SparseBridgeProto.transcriptFrom σ _ next x₂ y₂
          (BridgeChain.run c (prevBits + B_msg) bridges x₁ y₁ (qMsg.run x₁ y₁ τ)) := by
      change SparseBridgeProto.transcriptFrom σ (bridgeOutBits (prevBits + B_msg) B_msg c) next x₁ y₁
          (BridgeChain.run c (prevBits + B_msg) bridges x₁ y₁ (qMsg.run x₁ y₁ τ)) =
        SparseBridgeProto.transcriptFrom σ (bridgeOutBits (prevBits + B_msg) B_msg c) next x₂ y₂
          (BridgeChain.run c (prevBits + B_msg) bridges x₂ y₂ (qMsg.run x₂ y₂ τ)) at htr
      rw [← hb] at htr
      exact htr
    have h2' :
        SparseBridgeProto.evalFrom σ _ next x₂ y₂
          (BridgeChain.run c (prevBits + B_msg) bridges x₁ y₁ (qMsg.run x₁ y₁ τ)) = b := by
      simpa [hb] using h2
    have ih := sparseBridge_rect_eval σ _ next htr' h1 h2'
    exact ⟨by rw [hb_12]; exact ih.1, by rw [hb_21]; exact ih.2⟩

/-- Any `SparseBridgeProto` computing `f` embeds every fooling set `S` into its transcript space. -/
theorem sparseBridge_card_le_two_pow {X Y : Type} {f : X → Y → Bool} {b : Bool}
    {S : Finset (X × Y)} (hS : IsFoolingSet f b S)
    {c B_msg : ℕ} {σ : Schedule} (P : SparseBridgeProto X Y c B_msg 0 σ)
    (hP : ∀ x y, SparseBridgeProto.eval P x y = f x y) :
    S.card ≤ 2 ^ (((2 * c + 1) * refreshCount σ + frozenCount σ) * B_msg) := by
  let tr : X × Y → (Fin (sparseBridgeTotalBits c B_msg 0 σ) → Bool) :=
    fun p => SparseBridgeProto.transcriptFrom σ 0 P p.1 p.2 Fin.elim0
  have hinj : Set.InjOn tr (S : Set (X × Y)) := by
    intro p hp q hq htr
    by_contra hne
    have hp_val : SparseBridgeProto.evalFrom σ 0 P p.1 p.2 Fin.elim0 = b :=
      (hP p.1 p.2).trans (hS.1 p hp)
    have hq_val : SparseBridgeProto.evalFrom σ 0 P q.1 q.2 Fin.elim0 = b :=
      (hP q.1 q.2).trans (hS.1 q hq)
    have hrect := sparseBridge_rect_eval σ 0 P htr hp_val hq_val
    rcases hS.2 p hp q hq hne with hfail | hfail
    · exact hfail ((hP p.1 q.2).symm.trans hrect.1)
    · exact hfail ((hP q.1 p.2).symm.trans hrect.2)
  have hle : S.card ≤ (Finset.univ : Finset (Fin (sparseBridgeTotalBits c B_msg 0 σ) → Bool)).card :=
    Finset.card_le_card_of_injOn tr (fun _ _ => Finset.mem_univ _) hinj
  have hcard :
      (Finset.univ : Finset (Fin (sparseBridgeTotalBits c B_msg 0 σ) → Bool)).card =
        2 ^ (((2 * c + 1) * refreshCount σ + frozenCount σ) * B_msg) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      sparseBridgeTotalBits_eq, Nat.zero_add]
  exact hcard ▸ hle

/-! ### 5. Main Theorem 3(a)–(b) Lower Bounds & `DISJ_m → GateVerify_m` 1:1 Reduction -/

/-- **Main Theorem 3(a), Part 2:** Sparse-bridge hybrid communication lower bound on `DISJ_m`:
`((2c + 1)r + f) · B_msg ≥ m`. -/
theorem sparseBridge_disj_lower_bound (m c B_msg : ℕ) (σ : Schedule) (_hm : 1 ≤ m)
    (hP : ∃ P : SparseBridgeProto (Bits m) (Bits m) c B_msg 0 σ,
      ∀ x y, SparseBridgeProto.eval P x y = disjTask x y) :
    m ≤ ((2 * c + 1) * refreshCount σ + frozenCount σ) * B_msg := by
  rcases hP with ⟨P, hP⟩
  have hpow : 2 ^ m ≤ 2 ^ (((2 * c + 1) * refreshCount σ + frozenCount σ) * B_msg) := by
    rw [← card_disjFoolingSet m]
    exact sparseBridge_card_le_two_pow (disjFoolingSet_isFooling m) P hP
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

theorem refreshCount_replicate_F (f : ℕ) : refreshCount (List.replicate f StepKind.F) = 0 := by
  unfold refreshCount
  rw [List.count_replicate]
  have hne : StepKind.F ≠ StepKind.R := by decide
  simp [hne]

theorem frozenCount_replicate_F (f : ℕ) : frozenCount (List.replicate f StepKind.F) = f := by
  unfold frozenCount
  simp

/-- **Main Theorem 3(a), Part 3:** Exact non-asymptotic `r = 0` (`FLT_p`) lower bound
`f · B_msg ≥ m` on `DISJ_m` (sharpening A3 `Thm. 6` with constant `1`). -/
theorem sparseBridge_flt_disj_lower_bound (m f B_msg : ℕ) (hm : 1 ≤ m)
    (hP : ∃ P : SparseBridgeProto (Bits m) (Bits m) 0 B_msg 0 (List.replicate f StepKind.F),
      ∀ x y, SparseBridgeProto.eval P x y = disjTask x y) :
    m ≤ f * B_msg := by
  have h := sparseBridge_disj_lower_bound m 0 B_msg (List.replicate f StepKind.F) hm hP
  simpa [refreshCount_replicate_F, frozenCount_replicate_F] using h

/-- Pullback of `MsgRound` along a left-party input map `g : X' → X`. -/
def MsgRound.mapLeft {X X' Y : Type} {prevBits B_msg : ℕ} (g : X' → X)
    (r : MsgRound X Y prevBits B_msg) : MsgRound X' Y prevBits B_msg where
  sender := r.sender
  sendA x' τ := r.sendA (g x') τ
  sendB := r.sendB

theorem msgRound_mapLeft_run {X X' Y : Type} {prevBits B_msg : ℕ} (g : X' → X)
    (r : MsgRound X Y prevBits B_msg) (x' : X') (y : Y) (τ : Fin prevBits → Bool) :
    (r.mapLeft g).run x' y τ = r.run (g x') y τ := by
  cases r.sender.isAlice <;> rfl

/-- Pullback of `BridgeChain` along `g : X' → X`. -/
def BridgeChain.mapLeft {X X' Y : Type} {B_msg : ℕ} (g : X' → X) :
    (c prevBits : ℕ) → BridgeChain X Y B_msg prevBits c → BridgeChain X' Y B_msg prevBits c
  | 0, _, () => ()
  | c + 1, prevBits, (ex, rest) =>
    ({ owner := ex.owner
       fwdA := fun x' τ => ex.fwdA (g x') τ
       fwdB := ex.fwdB
       bwdA := fun x' τ => ex.bwdA (g x') τ
       bwdB := ex.bwdB },
     BridgeChain.mapLeft g c (prevBits + B_msg + B_msg) rest)

theorem bridgeChain_mapLeft_run {X X' Y : Type} {B_msg : ℕ} (g : X' → X) :
    ∀ (c prevBits : ℕ) (bc : BridgeChain X Y B_msg prevBits c)
      (x' : X') (y : Y) (τ : Fin prevBits → Bool),
      BridgeChain.run c prevBits (BridgeChain.mapLeft g c prevBits bc) x' y τ =
        BridgeChain.run c prevBits bc (g x') y τ
  | 0, _, (), _, _, _ => rfl
  | c + 1, prevBits, (ex, rest), x', y, τ => by
    dsimp only [BridgeChain.mapLeft, BridgeChain.run]
    have h1 :
        (⟨ex.owner, fun x' τ => ex.fwdA (g x') τ, ex.fwdB⟩ : MsgRound X' Y prevBits B_msg).run x' y τ =
        (⟨ex.owner, ex.fwdA, ex.fwdB⟩ : MsgRound X Y prevBits B_msg).run (g x') y τ := by
      cases ex.owner.isAlice <;> rfl
    have h2 :
        (⟨ex.owner.other, fun x' τ => ex.bwdA (g x') τ, ex.bwdB⟩ :
          MsgRound X' Y (prevBits + B_msg) B_msg).run x' y
            ((⟨ex.owner, fun x' τ => ex.fwdA (g x') τ, ex.fwdB⟩ : MsgRound X' Y prevBits B_msg).run x' y τ) =
        (⟨ex.owner.other, ex.bwdA, ex.bwdB⟩ : MsgRound X Y (prevBits + B_msg) B_msg).run (g x') y
            ((⟨ex.owner, ex.fwdA, ex.fwdB⟩ : MsgRound X Y prevBits B_msg).run (g x') y τ) := by
      rw [h1]
      cases ex.owner.other.isAlice <;> rfl
    rw [h2]
    exact bridgeChain_mapLeft_run g c (prevBits + B_msg + B_msg) rest x' y _

/-- Pullback of `SparseBridgeProto` along a left-party input reduction `g : X' → X`. -/
def SparseBridgeProto.mapLeft {X X' Y : Type} {c B_msg : ℕ} (g : X' → X) :
    (σ : Schedule) → (prevBits : ℕ) → SparseBridgeProto X Y c B_msg prevBits σ →
    SparseBridgeProto X' Y c B_msg prevBits σ
  | [], _, (outParty, outA, outB) => (outParty, fun x' τ => outA (g x') τ, outB)
  | ⟨false⟩ :: σ, prevBits, (qMsg, next) =>
    (qMsg.mapLeft g, SparseBridgeProto.mapLeft g σ (prevBits + B_msg) next)
  | ⟨true⟩ :: σ, prevBits, (qMsg, bridges, next) =>
    (qMsg.mapLeft g, BridgeChain.mapLeft g c (prevBits + B_msg) bridges,
      SparseBridgeProto.mapLeft g σ (bridgeOutBits (prevBits + B_msg) B_msg c) next)

theorem sparseBridge_mapLeft_evalFrom {X X' Y : Type} {c B_msg : ℕ} (g : X' → X) :
    ∀ (σ : Schedule) (prevBits : ℕ) (P : SparseBridgeProto X Y c B_msg prevBits σ)
      (x' : X') (y : Y) (τ : Fin prevBits → Bool),
      SparseBridgeProto.evalFrom σ prevBits (SparseBridgeProto.mapLeft g σ prevBits P) x' y τ =
        SparseBridgeProto.evalFrom σ prevBits P (g x') y τ
  | [], _, (outParty, outA, outB), _, _, _ => by
    cases outParty.isAlice <;> rfl
  | ⟨false⟩ :: σ, prevBits, (qMsg, next), x', y, τ => by
    dsimp only [SparseBridgeProto.mapLeft, SparseBridgeProto.evalFrom]
    rw [msgRound_mapLeft_run]
    exact sparseBridge_mapLeft_evalFrom g σ (prevBits + B_msg) next x' y _
  | ⟨true⟩ :: σ, prevBits, (qMsg, bridges, next), x', y, τ => by
    dsimp only [SparseBridgeProto.mapLeft, SparseBridgeProto.evalFrom]
    rw [msgRound_mapLeft_run, bridgeChain_mapLeft_run]
    exact sparseBridge_mapLeft_evalFrom g σ (bridgeOutBits (prevBits + B_msg) B_msg c) next x' y _

/-- Exact 1:1 embedding of `DISJ_m` into `GateVerify_m` via constant claimed outputs `val ≡ 1`. -/
theorem gateVerify_allOnes_eq_disj {m : ℕ} (x y : Bits m) :
    gateVerifyTask x y (fun _ => true) = disjTask x y := by
  simp [gateVerifyTask, disjTask]

/-- **Main Theorem 3(b), Lower Bound:** Exact sparse-bridge hybrid bound on `GateVerify_m`:
`((2c + 1)r + f) · B_msg ≥ m` (specializing to `f · B_msg ≥ m` at `r = 0`). -/
theorem sparseBridge_gateVerify_lower_bound (m c B_msg : ℕ) (σ : Schedule) (hm : 1 ≤ m)
    (hP : ∃ P : SparseBridgeProto (Bits m × Bits m) (Bits m) c B_msg 0 σ,
      ∀ x val y, SparseBridgeProto.eval P (x, val) y = gateVerifyTask x y val) :
    m ≤ ((2 * c + 1) * refreshCount σ + frozenCount σ) * B_msg := by
  rcases hP with ⟨P, hP⟩
  refine sparseBridge_disj_lower_bound m c B_msg σ hm ⟨P.mapLeft (fun x => (x, fun _ => true)) σ 0, ?_⟩
  intro x y
  unfold SparseBridgeProto.eval
  rw [sparseBridge_mapLeft_evalFrom]
  exact (hP x (fun _ => true) y).trans (gateVerify_allOnes_eq_disj x y)

theorem sparseBridge_flt_gateVerify_lower_bound (m f B_msg : ℕ) (hm : 1 ≤ m)
    (hP : ∃ P : SparseBridgeProto (Bits m × Bits m) (Bits m) 0 B_msg 0 (List.replicate f StepKind.F),
      ∀ x val y, SparseBridgeProto.eval P (x, val) y = gateVerifyTask x y val) :
    m ≤ f * B_msg := by
  have h := sparseBridge_gateVerify_lower_bound m 0 B_msg (List.replicate f StepKind.F) hm hP
  simpa [refreshCount_replicate_F, frozenCount_replicate_F] using h

/-- Concrete `NV4` fooling-set cardinality witness: `|{0, 1}^4| = 16`. -/
theorem nv4_fooling_card : (Finset.univ : Finset (Bits 4)).card = 16 := by
  rw [card_bits]
  norm_num

end

end RefreshCoT
