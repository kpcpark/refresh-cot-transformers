module

import Mathlib.Tactic
public import RefreshCoT.Statement

/-!
# Refresh-Scheduled and Chain-of-Thought Transformers
## Module 7: Zero-Loss `HybAR` Reductions & Power-of-2 Parameter Tower (`RefreshCoT/HybARReductions.lean`)

Proves **Main Theorem 1(a)** and the complete pure-`Nat` power-of-2 parameter tower for
**Main Theorem 1(b)**:
- Exact zero-loss simulation of `FinPrecCausalDecoderCoT(L, C, B)` (`1 ≤ L`) by
  `HybAR(R^{L-1} F^{C·L+1}, B)` of length `(C + 1) * L`,
- Exact zero-loss simulation of `FinPrecCausalHybrid(σ, B)` by `HybAR(σ, B)`,
- Exact zero-loss simulation of `FinPrecBidirectionalFLT(f, B)` by `HybAR(F^f, B)`,
- Exact schedule normalization from arbitrary `σ` (`σ.length ≤ T`) to `List.replicate T StepKind.R`,
- Complete pure-`Nat` power-of-2 tower inequalities for `hybarM`, `hybarNs`, `hybarDelta`, `hybarTheta`.
-/

namespace RefreshCoT

@[expose] public section

open Finset

/-! ### 1. Exact Bit-Vector Packing Helpers -/

/-- Pack `m` bit-vectors of length `w` into a single bit-vector of length `w * m`. -/
def packBits {w m : ℕ} (f : Fin m → Fin w → Bool) : Fin (w * m) → Bool :=
  fun k =>
    if hw : 0 < w then
      f ⟨k.val / w, (Nat.div_lt_iff_lt_mul hw).mpr (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm w m))⟩
        ⟨k.val % w, Nat.mod_lt k.val hw⟩
    else false

/-- Unpack a single bit-vector of length `w * m` back into `m` bit-vectors of length `w`. -/
def unpackBits {w m : ℕ} (g : Fin (w * m) → Bool) : Fin m → Fin w → Bool :=
  fun u a =>
    g ⟨u.val * w + a.val, by
      have h1 : u.val * w + a.val < (u.val + 1) * w := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left a.isLt (u.val * w)
      have h2 : (u.val + 1) * w ≤ m * w := Nat.mul_le_mul_right w u.isLt
      exact Nat.lt_of_lt_of_eq (lt_of_lt_of_le h1 h2) (Nat.mul_comm m w)⟩

theorem unpackBits_packBits {w m : ℕ} (f : Fin m → Fin w → Bool) :
    unpackBits (packBits f) = f := by
  funext u a
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  unfold unpackBits packBits
  simp only [hw, ↓reduceDIte]
  have hdiv : (u.val * w + a.val) / w = u.val := by
    rw [mul_comm u.val w, Nat.mul_add_div hw, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : (u.val * w + a.val) % w = a.val := by
    rw [mul_comm u.val w, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

theorem hybar_runPrefix_congr {P B : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {σ : Schedule}
    (H : HybARProtocol P CtxIn QIn Out tokCount σ B)
    (x : (i : Fin P) → CtxIn i) (w : QIn)
    {n₁ n₂ : ℕ} (heq : n₁ = n₂) (h1 : n₁ ≤ σ.length) (h2 : n₂ ≤ σ.length) :
    H.runPrefix x w n₁ h1 = H.runPrefix x w n₂ h2 := by
  subst heq
  rfl

/-! ### 2. Main Theorem 1(a): Exact Zero-Loss Reductions to `HybARProtocol` -/

/-- Simulate `FinPrecCausalHybrid` identically by `HybARProtocol` over the same schedule `σ`. -/
def causalHybridToHybAR {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {σ : Schedule} {B : ℕ}
    (M : FinPrecCausalHybrid P CtxIn QIn Out tokCount σ B) :
    HybARProtocol P CtxIn QIn Out tokCount σ B where
  CtxState i := Fin (tokCount i) → M.Emb
  QState := M.Emb
  initCtx := M.initTok
  initQ := M.initQ
  msgCtx t _ j _ stj sti := packBits (fun u => M.blockSummary t j stj (sti u))
  updateCtx t i sti msgs := fun u => M.updateTok t i u sti (fun j hij => unpackBits (msgs j hij) u)
  msgToQ := M.blockSummary
  updateQ := M.updateQ
  readout := M.readout

theorem causalHybridToHybAR_runPrefix {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {σ : Schedule} {B : ℕ}
    (M : FinPrecCausalHybrid P CtxIn QIn Out tokCount σ B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) :
    ∀ (n : ℕ) (hn : n ≤ σ.length),
      (causalHybridToHybAR M).runPrefix x w n hn = M.runPrefix x w n hn
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := causalHybridToHybAR_runPrefix M x w n (Nat.le_of_succ_le hn)
    simp only [HybARProtocol.runPrefix, FinPrecCausalHybrid.runPrefix, ih]
    split_ifs with hr
    · refine Prod.ext ?_ rfl
      funext i u
      dsimp only [causalHybridToHybAR]
      congr 1
      funext j hij
      exact congrFun (unpackBits_packBits (fun u' => M.blockSummary ⟨n, hn⟩ j
        ((M.runPrefix x w n (Nat.le_of_succ_le hn)).1 j)
        ((M.runPrefix x w n (Nat.le_of_succ_le hn)).1 i u'))) u
    · rfl

/-- **Main Theorem 1(a), Part 2:** Every `FinPrecCausalHybrid(σ, B)` is simulated identically by `HybAR(σ, B)`. -/
theorem causalHybrid_to_hybar (P : ℕ) (CtxIn : Fin P → Type) (QIn Out : Type)
    (tokCount : Fin P → ℕ) (σ : Schedule) (B : ℕ)
    (M : FinPrecCausalHybrid P CtxIn QIn Out tokCount σ B) :
    ∃ H : HybARProtocol P CtxIn QIn Out tokCount σ B, ∀ x w, H.eval x w = M.eval x w := by
  refine ⟨causalHybridToHybAR M, fun x w => ?_⟩
  unfold HybARProtocol.eval FinPrecCausalHybrid.eval
  rw [causalHybridToHybAR_runPrefix]
  rfl

/-- Simulate `FinPrecBidirectionalFLT(f, B)` identically by `HybAR(F^f, B)`. -/
def bidirFLTToHybAR {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {f B : ℕ}
    (M : FinPrecBidirectionalFLT P CtxIn QIn Out tokCount f B) :
    HybARProtocol P CtxIn QIn Out tokCount (List.replicate f StepKind.F) B where
  CtxState i := Fin (tokCount i) → M.Emb
  QState := M.Emb
  initCtx := M.initTok
  initQ := M.initQ
  msgCtx _ _ _ _ _ _ _ := false
  updateCtx _ _ sti _ := sti
  msgToQ t j stj q := M.blockSummary (t.cast (List.length_replicate)) j stj q
  updateQ t q msgs := M.updateQ (t.cast (List.length_replicate)) q msgs
  readout := M.readout

theorem bidirFLTToHybAR_runPrefix {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {f B : ℕ}
    (M : FinPrecBidirectionalFLT P CtxIn QIn Out tokCount f B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) :
    ∀ (n : ℕ) (hn : n ≤ (List.replicate f StepKind.F).length),
      (bidirFLTToHybAR M).runPrefix x w n hn =
        (fun i => M.initTok i (x i), M.runPrefix x w n (by simpa using hn))
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := bidirFLTToHybAR_runPrefix M x w n (Nat.le_of_succ_le hn)
    have hfalse : ((List.replicate f StepKind.F).get ⟨n, hn⟩).isRefresh = false := by
      simp [StepKind.F]
    simp only [HybARProtocol.runPrefix, ih, hfalse, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- **Main Theorem 1(a), Part 3:** Every `FinPrecBidirectionalFLT(f, B)` is simulated identically by `HybAR(F^f, B)`. -/
theorem bidirFLT_to_hybar (P : ℕ) (CtxIn : Fin P → Type) (QIn Out : Type)
    (tokCount : Fin P → ℕ) (f B : ℕ)
    (M : FinPrecBidirectionalFLT P CtxIn QIn Out tokCount f B) :
    ∃ H : HybARProtocol P CtxIn QIn Out tokCount (List.replicate f StepKind.F) B,
      ∀ x w, H.eval x w = M.eval x w := by
  refine ⟨bidirFLTToHybAR M, fun x w => ?_⟩
  unfold HybARProtocol.eval FinPrecBidirectionalFLT.eval
  rw [bidirFLTToHybAR_runPrefix]
  dsimp only [bidirFLTToHybAR]
  congr 1
  have hcongr : ∀ (n : ℕ) (heq : n = f) (hn : n ≤ f),
      M.runPrefix x w n hn = M.runPrefix x w f (le_refl f) := by
    intro n heq hn; subst heq; rfl
  exact hcongr _ List.length_replicate _

/-! ### 3. Main Theorem 1(a), Part 1: `FinPrecCausalDecoderCoT(L, C, B)` → `HybAR(R^{L-1} F^{CL+1}, B)` -/

theorem frontLoaded_decoder_length {L C : ℕ} (hL : 1 ≤ L) :
    (frontLoaded (L - 1) (C * L + 1)).length = (C + 1) * L := by
  unfold frontLoaded
  simp only [List.length_append, List.length_replicate]
  have hmul : (C + 1) * L = C * L + L := by ring
  omega

theorem frontLoaded_get_isRefresh {r f : ℕ} (t : Fin (frontLoaded r f).length) :
    ((frontLoaded r f).get t).isRefresh = decide (t.val < r) := by
  rw [List.get_eq_getElem]
  have hlen : (frontLoaded r f).length = r + f := by simp [frontLoaded]
  by_cases ht : t.val < r
  · have hget : (frontLoaded r f)[t.val]'t.isLt = StepKind.R := by
      simp only [frontLoaded]
      rw [List.getElem_append_left (by simp [ht])]
      simp
    simp [hget, StepKind.R, ht]
  · have hget : (frontLoaded r f)[t.val]'t.isLt = StepKind.F := by
      simp only [frontLoaded]
      rw [List.getElem_append_right (by simp; omega)]
      simp
    simp [hget, StepKind.F, ht]

/-- Query state for simulating `FinPrecCausalDecoderCoT` inside `HybAR(R^{L-1} F^{CL+1}, B)`:
tracks current query embedding and all previously emitted CoT layer activations `hist c ℓ`. -/
structure DecoderSimQState (Emb : Type) (L : ℕ) where
  cur : Emb
  hist : ℕ → Fin L → Emb

/-- Simulate `FinPrecCausalDecoderCoT(L, C, B)` (`1 ≤ L`) identically by
`HybAR(frontLoaded (L - 1) (C * L + 1), B)`. -/
def decoderCoTToHybAR {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {L C B : ℕ} (hL : 1 ≤ L)
    (M : FinPrecCausalDecoderCoT P CtxIn QIn Out tokCount L C B) :
    HybARProtocol P CtxIn QIn Out tokCount (frontLoaded (L - 1) (C * L + 1)) B where
  CtxState i := Fin L → Fin (tokCount i) → M.Emb
  QState := DecoderSimQState M.Emb L
  initCtx i xi := fun _ => M.initTok i xi
  initQ w := ⟨M.initQ w, fun _ _ => M.initQ w⟩
  msgCtx t _ j _ stj sti :=
    if ht : t.val < L then
      let lFin : Fin L := ⟨t.val, ht⟩
      packBits (fun u => M.prefillSummary lFin j (stj lFin) (sti lFin u))
    else fun _ => false
  updateCtx t i sti msgs :=
    if ht : t.val < L - 1 then
      let lFin : Fin L := ⟨t.val, by omega⟩
      let nextLayer : Fin (tokCount i) → M.Emb := fun u =>
        M.prefillTok ⟨t.val, ht⟩ i u (sti lFin) (fun j hij => unpackBits (msgs j hij) u)
      fun l' => if l'.val = t.val + 1 then nextLayer else sti l'
    else sti
  msgToQ t j stj q :=
    if ht : t.val < L then
      let lFin : Fin L := ⟨t.val, ht⟩
      M.prefillSummary lFin j (stj lFin) q.cur
    else
      let cVal := t.val / L - 1
      let lVal := t.val % L
      if hc : cVal < C then
        let cFin : Fin C := ⟨cVal, hc⟩
        let lFin : Fin L := ⟨lVal, Nat.mod_lt t.val (by omega)⟩
        let qEmb := if lVal = 0 then M.embedCoT cFin (M.emitCoT q.cur) else q.cur
        M.decodeSummary cFin lFin j (stj lFin) qEmb
      else fun _ => false
  updateQ t q msgs :=
    if ht : t.val < L then
      let lFin : Fin L := ⟨t.val, ht⟩
      let hist' := fun k' l' => if k' = 0 ∧ l' = lFin then q.cur else q.hist k' l'
      ⟨M.prefillQ lFin q.cur msgs, hist'⟩
    else
      let cVal := t.val / L - 1
      let lVal := t.val % L
      if hc : cVal < C then
        let cFin : Fin C := ⟨cVal, hc⟩
        let lFin : Fin L := ⟨lVal, Nat.mod_lt t.val (by omega)⟩
        let qEmb := if lVal = 0 then M.embedCoT cFin (M.emitCoT q.cur) else q.cur
        let cur' := M.decodeStep cFin lFin qEmb (fun k => q.hist k.val lFin) msgs
        let hist' := fun k' l' => if k' = cVal + 1 ∧ l' = lFin then qEmb else q.hist k' l'
        ⟨cur', hist'⟩
      else q
  readout q := M.readout q.cur

theorem decoderCoTToHybAR_ctx_invariant {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {L C B : ℕ} (hL : 1 ≤ L)
    (M : FinPrecCausalDecoderCoT P CtxIn QIn Out tokCount L C B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) :
    ∀ (n : ℕ) (hn : n ≤ (frontLoaded (L - 1) (C * L + 1)).length)
      (i : Fin P) (ℓ : ℕ) (hℓL : ℓ < L) (_hℓn : ℓ ≤ n),
      ((decoderCoTToHybAR hL M).runPrefix x w n hn).1 i ⟨ℓ, hℓL⟩ = M.prefillKV x ℓ hℓL i := by
  intro n
  induction n with
  | zero =>
    intro _ i ℓ hℓL hℓ0
    have h0 : ℓ = 0 := Nat.eq_zero_of_le_zero hℓ0
    subst h0
    rfl
  | succ n ih =>
    intro hn i ℓ hℓL hℓn
    have hn' : n ≤ (frontLoaded (L - 1) (C * L + 1)).length := Nat.le_of_succ_le hn
    have hstep : ((frontLoaded (L - 1) (C * L + 1)).get ⟨n, hn⟩).isRefresh = decide (n < L - 1) :=
      frontLoaded_get_isRefresh ⟨n, hn⟩
    simp only [HybARProtocol.runPrefix, hstep]
    by_cases hnL : n < L - 1
    · simp only [hnL, decide_true, ↓reduceIte]
      have hltL : n < L := by omega
      have hi_prev := ih hn' i n hltL (le_refl n)
      have hupdCtx :
          (decoderCoTToHybAR hL M).updateCtx ⟨n, hn⟩ i
            (((decoderCoTToHybAR hL M).runPrefix x w n hn').1 i)
            (fun j hij => (decoderCoTToHybAR hL M).msgCtx ⟨n, hn⟩ i j hij
              (((decoderCoTToHybAR hL M).runPrefix x w n hn').1 j)
              (((decoderCoTToHybAR hL M).runPrefix x w n hn').1 i)) ⟨ℓ, hℓL⟩ =
          if ℓ = n + 1 then
            fun u => M.prefillTok ⟨n, hnL⟩ i u
              (((decoderCoTToHybAR hL M).runPrefix x w n hn').1 i ⟨n, hltL⟩)
              (fun j hij => unpackBits ((decoderCoTToHybAR hL M).msgCtx ⟨n, hn⟩ i j hij
                (((decoderCoTToHybAR hL M).runPrefix x w n hn').1 j)
                (((decoderCoTToHybAR hL M).runPrefix x w n hn').1 i)) u)
          else ((decoderCoTToHybAR hL M).runPrefix x w n hn').1 i ⟨ℓ, hℓL⟩ := by
        change (if ht : n < L - 1 then
          (fun l' : Fin L => if l'.val = n + 1 then
            fun u => M.prefillTok ⟨n, ht⟩ i u
              (((decoderCoTToHybAR hL M).runPrefix x w n hn').1 i ⟨n, by omega⟩)
              (fun j hij => unpackBits ((decoderCoTToHybAR hL M).msgCtx ⟨n, hn⟩ i j hij
                (((decoderCoTToHybAR hL M).runPrefix x w n hn').1 j)
                (((decoderCoTToHybAR hL M).runPrefix x w n hn').1 i)) u)
          else ((decoderCoTToHybAR hL M).runPrefix x w n hn').1 i l')
          else ((decoderCoTToHybAR hL M).runPrefix x w n hn').1 i) ⟨ℓ, hℓL⟩ = _
        simp only [hnL, ↓reduceDIte]
      rw [hupdCtx]
      by_cases heq : ℓ = n + 1
      · subst heq
        simp only [↓reduceIte]
        funext u
        dsimp only [FinPrecCausalDecoderCoT.prefillKV]
        rw [hi_prev]
        congr 1
        funext j hij
        have hj_prev := ih hn' j n hltL (le_refl n)
        change unpackBits (if ht : n < L then
          packBits (fun u' => M.prefillSummary ⟨n, ht⟩ j
            (((decoderCoTToHybAR hL M).runPrefix x w n hn').1 j ⟨n, ht⟩)
            (((decoderCoTToHybAR hL M).runPrefix x w n hn').1 i ⟨n, ht⟩ u'))
          else fun _ => false) u = _
        simp only [hltL, ↓reduceDIte]
        rw [congrFun (unpackBits_packBits _) u, hi_prev, hj_prev]
      · simp only [heq, ↓reduceIte]
        exact ih hn' i ℓ hℓL (by omega)
    · simp only [hnL, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hn' i ℓ hℓL (by omega)

theorem decoderCoTToHybAR_prefillQ {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {L C B : ℕ} (hL : 1 ≤ L)
    (M : FinPrecCausalDecoderCoT P CtxIn QIn Out tokCount L C B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) :
    ∀ (n : ℕ) (hnL : n ≤ L) (hn : n ≤ (frontLoaded (L - 1) (C * L + 1)).length),
      ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.cur = (M.runPrefillQ x w n hnL).2 ∧
      (∀ (r : Fin n),
        ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.hist 0 ⟨r.val, lt_of_lt_of_le r.isLt hnL⟩ =
          (M.runPrefillQ x w n hnL).1 r) := by
  intro n
  induction n with
  | zero =>
    intro _ _; exact ⟨rfl, fun r => Fin.elim0 r⟩
  | succ n ih =>
    intro hnL hn
    have hlt : n < L := hnL
    have hnL' : n ≤ L := Nat.le_of_succ_le hnL
    have hn' : n ≤ (frontLoaded (L - 1) (C * L + 1)).length := Nat.le_of_succ_le hn
    rcases ih hnL' hn' with ⟨ihCur, ihHist⟩
    have hstepQ :
        ((decoderCoTToHybAR hL M).runPrefix x w (n + 1) hn).2 =
          (decoderCoTToHybAR hL M).updateQ ⟨n, hn⟩
            ((decoderCoTToHybAR hL M).runPrefix x w n hn').2
            (fun j => (decoderCoTToHybAR hL M).msgToQ ⟨n, hn⟩ j
              (((decoderCoTToHybAR hL M).runPrefix x w n hn').1 j)
              ((decoderCoTToHybAR hL M).runPrefix x w n hn').2) := by
      simp only [HybARProtocol.runPrefix]
      split_ifs <;> rfl
    have hmsgs :
        (fun j => (decoderCoTToHybAR hL M).msgToQ ⟨n, hn⟩ j
          (((decoderCoTToHybAR hL M).runPrefix x w n hn').1 j)
          ((decoderCoTToHybAR hL M).runPrefix x w n hn').2) =
        (fun j => M.prefillSummary ⟨n, hlt⟩ j (M.prefillKV x n hlt j) (M.runPrefillQ x w n hnL').2) := by
      funext j
      change (if ht : n < L then
        M.prefillSummary ⟨n, ht⟩ j
          (((decoderCoTToHybAR hL M).runPrefix x w n hn').1 j ⟨n, ht⟩)
          ((decoderCoTToHybAR hL M).runPrefix x w n hn').2.cur
        else _) = _
      simp only [hlt, ↓reduceDIte, ihCur]
      have hctx := decoderCoTToHybAR_ctx_invariant hL M x w n hn' j n hlt (le_refl n)
      rw [hctx]
    have hupd :
        ((decoderCoTToHybAR hL M).runPrefix x w (n + 1) hn).2 =
        ⟨M.prefillQ ⟨n, hlt⟩ (M.runPrefillQ x w n hnL').2
            (fun j => M.prefillSummary ⟨n, hlt⟩ j (M.prefillKV x n hlt j) (M.runPrefillQ x w n hnL').2),
          fun k' l' =>
            if k' = 0 ∧ l' = ⟨n, hlt⟩ then (M.runPrefillQ x w n hnL').2
            else ((decoderCoTToHybAR hL M).runPrefix x w n hn').2.hist k' l'⟩ := by
      rw [hstepQ, hmsgs]
      change (if ht : n < L then
        (⟨M.prefillQ ⟨n, ht⟩ ((decoderCoTToHybAR hL M).runPrefix x w n hn').2.cur
            (fun j => M.prefillSummary ⟨n, hlt⟩ j (M.prefillKV x n hlt j) (M.runPrefillQ x w n hnL').2),
          fun k' l' => if k' = 0 ∧ l' = ⟨n, ht⟩ then ((decoderCoTToHybAR hL M).runPrefix x w n hn').2.cur
            else ((decoderCoTToHybAR hL M).runPrefix x w n hn').2.hist k' l'⟩ : DecoderSimQState M.Emb L)
        else _) = _
      simp only [hlt, ↓reduceDIte, ihCur]
    refine ⟨?_, ?_⟩
    · rw [hupd]; rfl
    · intro r
      rw [hupd]
      dsimp only
      by_cases hrn : r.val = n
      · have hfin : (⟨r.val, lt_of_lt_of_le r.isLt hnL⟩ : Fin L) = ⟨n, hlt⟩ := Fin.ext hrn
        simp only [true_and, hfin, ↓reduceIte]
        have hr_last : r = Fin.last n := Fin.ext hrn
        rw [hr_last]
        simp [FinPrecCausalDecoderCoT.runPrefillQ]
      · have hne : (⟨r.val, lt_of_lt_of_le r.isLt hnL⟩ : Fin L) ≠ ⟨n, hlt⟩ := by
          intro heq; exact hrn (congrArg Fin.val heq)
        simp only [true_and, hne, ↓reduceIte]
        have hrlt : r.val < n := by omega
        have hsnoc : (M.runPrefillQ x w (n + 1) hnL).1 r =
            (M.runPrefillQ x w n hnL').1 ⟨r.val, hrlt⟩ := by
          dsimp only [FinPrecCausalDecoderCoT.runPrefillQ]
          simp [Fin.snoc, hrlt]
          rfl
        rw [hsnoc]
        exact ihHist ⟨r.val, hrlt⟩

theorem decoderCoTToHybAR_decodeLayers {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {L C B : ℕ} (hL : 1 ≤ L)
    (M : FinPrecCausalDecoderCoT P CtxIn QIn Out tokCount L C B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) (c : Fin C)
    (prevHist : (k : Fin (c.val + 1)) → Fin L → M.Emb) (prevCur : M.Emb)
    (hStartLen : (c.val + 1) * L ≤ (frontLoaded (L - 1) (C * L + 1)).length)
    (hStartCur : ((decoderCoTToHybAR hL M).runPrefix x w ((c.val + 1) * L) hStartLen).2.cur = prevCur)
    (hStartHist : ∀ (k : Fin (c.val + 1)) (ℓ : Fin L),
      ((decoderCoTToHybAR hL M).runPrefix x w ((c.val + 1) * L) hStartLen).2.hist k.val ℓ =
        prevHist k ℓ) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L)
      (hn : (c.val + 1) * L + ℓ ≤ (frontLoaded (L - 1) (C * L + 1)).length),
      (if ℓ = 0 then ((decoderCoTToHybAR hL M).runPrefix x w ((c.val + 1) * L + ℓ) hn).2.cur = prevCur
       else ((decoderCoTToHybAR hL M).runPrefix x w ((c.val + 1) * L + ℓ) hn).2.cur =
         (M.runDecodeLayers x c (M.emitCoT prevCur) prevHist ℓ hℓ).2) ∧
      (∀ (k : Fin (c.val + 1)) (l' : Fin L),
        ((decoderCoTToHybAR hL M).runPrefix x w ((c.val + 1) * L + ℓ) hn).2.hist k.val l' = prevHist k l') ∧
      (∀ (r : Fin ℓ),
        ((decoderCoTToHybAR hL M).runPrefix x w ((c.val + 1) * L + ℓ) hn).2.hist (c.val + 1)
          ⟨r.val, lt_of_lt_of_le r.isLt hℓ⟩ =
          (M.runDecodeLayers x c (M.emitCoT prevCur) prevHist ℓ hℓ).1 r) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro _ hn
    have hcongr :
        (decoderCoTToHybAR hL M).runPrefix x w ((c.val + 1) * L + 0) hn =
        (decoderCoTToHybAR hL M).runPrefix x w ((c.val + 1) * L) hStartLen :=
      hybar_runPrefix_congr _ x w (Nat.add_zero _) hn hStartLen
    refine ⟨?_, ?_, fun r => Fin.elim0 r⟩
    · simp only [↓reduceIte, hcongr, hStartCur]
    · intro k l'; rw [hcongr]; exact hStartHist k l'
  | succ ℓ ih =>
    intro hℓ hn1
    have hℓ_le : ℓ ≤ L := Nat.le_of_succ_le hℓ
    have hℓ_lt : ℓ < L := hℓ
    set n := (c.val + 1) * L + ℓ
    have hn : n ≤ (frontLoaded (L - 1) (C * L + 1)).length := Nat.le_of_succ_le hn1
    rcases ih hℓ_le hn with ⟨ihCur, ihHistOld, ihHistCur⟩
    have hstepQ :
        ((decoderCoTToHybAR hL M).runPrefix x w (n + 1) hn1).2 =
          (decoderCoTToHybAR hL M).updateQ ⟨n, hn1⟩
            ((decoderCoTToHybAR hL M).runPrefix x w n hn).2
            (fun j => (decoderCoTToHybAR hL M).msgToQ ⟨n, hn1⟩ j
              (((decoderCoTToHybAR hL M).runPrefix x w n hn).1 j)
              ((decoderCoTToHybAR hL M).runPrefix x w n hn).2) := by
      simp only [HybARProtocol.runPrefix]
      split_ifs <;> rfl
    have hnotL : ¬ n < L := by
      have h1 : L ≤ (c.val + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos c.val)
      omega
    have hdiv : n / L = c.val + 1 := by
      dsimp only [n]
      rw [mul_comm (c.val + 1) L, Nat.mul_add_div (by omega : 0 < L),
        Nat.div_eq_of_lt hℓ_lt, Nat.add_zero]
    have hmod : n % L = ℓ := by
      dsimp only [n]
      rw [mul_comm (c.val + 1) L, Nat.mul_add_mod, Nat.mod_eq_of_lt hℓ_lt]
    have hcVal : n / L - 1 = c.val := by omega
    have hqEmb :
        (if ℓ = 0 then M.embedCoT c (M.emitCoT ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.cur)
          else ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.cur) =
        (M.runDecodeLayers x c (M.emitCoT prevCur) prevHist ℓ hℓ_le).2 := by
      by_cases h0 : ℓ = 0
      · subst h0
        simp only [↓reduceIte] at ihCur ⊢
        rw [ihCur]
        rfl
      · simp only [h0, ↓reduceIte] at ihCur ⊢
        exact ihCur
    have hmsgs :
        (fun j => (decoderCoTToHybAR hL M).msgToQ ⟨n, hn1⟩ j
          (((decoderCoTToHybAR hL M).runPrefix x w n hn).1 j)
          ((decoderCoTToHybAR hL M).runPrefix x w n hn).2) =
        (fun j => M.decodeSummary c ⟨ℓ, hℓ_lt⟩ j (M.prefillKV x ℓ hℓ_lt j)
          (M.runDecodeLayers x c (M.emitCoT prevCur) prevHist ℓ hℓ_le).2) := by
      funext j
      change (if ht : n < L then _
        else if hc : n / L - 1 < C then
          M.decodeSummary ⟨n / L - 1, hc⟩ ⟨n % L, Nat.mod_lt n (by omega)⟩ j
            (((decoderCoTToHybAR hL M).runPrefix x w n hn).1 j ⟨n % L, Nat.mod_lt n (by omega)⟩)
            (if n % L = 0 then M.embedCoT ⟨n / L - 1, hc⟩ (M.emitCoT ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.cur)
             else ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.cur)
        else fun _ => false) = _
      simp only [hnotL, ↓reduceDIte, hcVal, hmod, c.isLt]
      have hctx := decoderCoTToHybAR_ctx_invariant hL M x w n hn j ℓ hℓ_lt (by omega)
      rw [hctx, hqEmb]
    have hupdate :
        ((decoderCoTToHybAR hL M).runPrefix x w (n + 1) hn1).2 =
        ⟨M.decodeStep c ⟨ℓ, hℓ_lt⟩
            (M.runDecodeLayers x c (M.emitCoT prevCur) prevHist ℓ hℓ_le).2
            (fun k => prevHist k ⟨ℓ, hℓ_lt⟩)
            (fun j => M.decodeSummary c ⟨ℓ, hℓ_lt⟩ j (M.prefillKV x ℓ hℓ_lt j)
              (M.runDecodeLayers x c (M.emitCoT prevCur) prevHist ℓ hℓ_le).2),
          fun k' l' =>
            if k' = c.val + 1 ∧ l' = ⟨ℓ, hℓ_lt⟩ then
              (M.runDecodeLayers x c (M.emitCoT prevCur) prevHist ℓ hℓ_le).2
            else ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.hist k' l'⟩ := by
      rw [hstepQ, hmsgs]
      change (if ht : n < L then
          DecoderSimQState.mk (M.prefillQ ⟨n, ht⟩ ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.cur
            (fun j => M.decodeSummary c ⟨ℓ, hℓ_lt⟩ j (M.prefillKV x ℓ hℓ_lt j)
              (M.runDecodeLayers x c (M.emitCoT prevCur) prevHist ℓ hℓ_le).2))
            (fun k' l' => if k' = 0 ∧ l' = ⟨n, ht⟩ then ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.cur
              else ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.hist k' l')
        else if hc : n / L - 1 < C then
          DecoderSimQState.mk (M.decodeStep ⟨n / L - 1, hc⟩ ⟨n % L, Nat.mod_lt n (by omega)⟩
              (if n % L = 0 then M.embedCoT ⟨n / L - 1, hc⟩ (M.emitCoT ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.cur)
               else ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.cur)
              (fun k => ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.hist k.val ⟨n % L, Nat.mod_lt n (by omega)⟩)
              (fun j => M.decodeSummary c ⟨ℓ, hℓ_lt⟩ j (M.prefillKV x ℓ hℓ_lt j)
                (M.runDecodeLayers x c (M.emitCoT prevCur) prevHist ℓ hℓ_le).2))
            (fun k' l' =>
              if k' = n / L - 1 + 1 ∧ l' = ⟨n % L, Nat.mod_lt n (by omega)⟩ then
                (if n % L = 0 then M.embedCoT ⟨n / L - 1, hc⟩ (M.emitCoT ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.cur)
                 else ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.cur)
              else ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.hist k' l')
        else ((decoderCoTToHybAR hL M).runPrefix x w n hn).2) = _
      have haux : ∀ (c' : Fin C) (hc' : c' = c) (l' : Fin L) (hl' : l' = ⟨ℓ, hℓ_lt⟩),
          M.decodeStep c' l'
            (if ℓ = 0 then M.embedCoT c' (M.emitCoT ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.cur)
             else ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.cur)
            (fun k => ((decoderCoTToHybAR hL M).runPrefix x w n hn).2.hist k.val l')
            (fun j => M.decodeSummary c ⟨ℓ, hℓ_lt⟩ j (M.prefillKV x ℓ hℓ_lt j)
              (M.runDecodeLayers x c (M.emitCoT prevCur) prevHist ℓ hℓ_le).2) =
          M.decodeStep c ⟨ℓ, hℓ_lt⟩
            (M.runDecodeLayers x c (M.emitCoT prevCur) prevHist ℓ hℓ_le).2
            (fun k => prevHist k ⟨ℓ, hℓ_lt⟩)
            (fun j => M.decodeSummary c ⟨ℓ, hℓ_lt⟩ j (M.prefillKV x ℓ hℓ_lt j)
              (M.runDecodeLayers x c (M.emitCoT prevCur) prevHist ℓ hℓ_le).2) := by
        rintro _ rfl _ rfl
        rw [hqEmb]
        congr 1
        funext k
        exact ihHistOld k ⟨ℓ, hℓ_lt⟩
      simp only [hnotL, ↓reduceDIte, hmod]
      have hcLt : n / L - 1 < C := by rw [hcVal]; exact c.isLt
      simp only [hcLt, ↓reduceDIte]
      have hcFin : (⟨n / L - 1, hcLt⟩ : Fin C) = c := Fin.ext hcVal
      congr 1
      · exact haux ⟨n / L - 1, hcLt⟩ hcFin ⟨ℓ, hℓ_lt⟩ rfl
      · funext k' l'
        simp only [hcVal]
        by_cases hcond : k' = c.val + 1 ∧ l' = ⟨ℓ, hℓ_lt⟩
        · rw [if_pos hcond, if_pos hcond]
          have hfin : (⟨c.val, by omega⟩ : Fin C) = c := Fin.eta c _
          simpa [hfin] using hqEmb
        · rw [if_neg hcond, if_neg hcond]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      change ((decoderCoTToHybAR hL M).runPrefix x w (n + 1) hn1).2.cur = _
      rw [hupdate]
      rfl
    · intro k l'
      change ((decoderCoTToHybAR hL M).runPrefix x w (n + 1) hn1).2.hist k.val l' = _
      rw [hupdate]
      dsimp only
      have hne : k.val ≠ c.val + 1 := Nat.ne_of_lt k.isLt
      simp only [hne, false_and, ↓reduceIte]
      exact ihHistOld k l'
    · intro r
      change ((decoderCoTToHybAR hL M).runPrefix x w (n + 1) hn1).2.hist (c.val + 1) _ = _
      rw [hupdate]
      dsimp only
      by_cases hrl : r.val = ℓ
      · have hfin : (⟨r.val, lt_of_lt_of_le r.isLt hℓ⟩ : Fin L) = ⟨ℓ, hℓ_lt⟩ := Fin.ext hrl
        simp only [true_and, hfin, ↓reduceIte]
        have hr_last : r = Fin.last ℓ := Fin.ext hrl
        rw [hr_last]
        simp [FinPrecCausalDecoderCoT.runDecodeLayers]
      · have hne : (⟨r.val, lt_of_lt_of_le r.isLt hℓ⟩ : Fin L) ≠ ⟨ℓ, hℓ_lt⟩ := by
          intro heq; exact hrl (congrArg Fin.val heq)
        simp only [true_and, hne, ↓reduceIte]
        have hrlt : r.val < ℓ := by omega
        have hsnoc : (M.runDecodeLayers x c (M.emitCoT prevCur) prevHist (ℓ + 1) hℓ).1 r =
            (M.runDecodeLayers x c (M.emitCoT prevCur) prevHist ℓ hℓ_le).1 ⟨r.val, hrlt⟩ := by
          dsimp only [FinPrecCausalDecoderCoT.runDecodeLayers]
          simp [Fin.snoc, hrlt]
          rfl
        rw [hsnoc]
        exact ihHistCur ⟨r.val, hrlt⟩

theorem decoderCoTToHybAR_runDecode {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {L C B : ℕ} (hL : 1 ≤ L)
    (M : FinPrecCausalDecoderCoT P CtxIn QIn Out tokCount L C B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) :
    ∀ (c : ℕ) (hc : c ≤ C)
      (hn : (c + 1) * L ≤ (frontLoaded (L - 1) (C * L + 1)).length),
      ((decoderCoTToHybAR hL M).runPrefix x w ((c + 1) * L) hn).2.cur = (M.runDecode x w c hc).2 ∧
      (∀ (k : Fin (c + 1)) (ℓ : Fin L),
        ((decoderCoTToHybAR hL M).runPrefix x w ((c + 1) * L) hn).2.hist k.val ℓ = (M.runDecode x w c hc).1 k ℓ) := by
  intro c
  induction c with
  | zero =>
    intro _ hn
    have hcongr :
        (decoderCoTToHybAR hL M).runPrefix x w ((0 + 1) * L) hn =
        (decoderCoTToHybAR hL M).runPrefix x w L (by simpa using hn) :=
      hybar_runPrefix_congr _ x w (by ring) hn (by simpa using hn)
    have hpre := decoderCoTToHybAR_prefillQ hL M x w L (le_refl L) (by simpa using hn)
    refine ⟨?_, fun k ℓ => ?_⟩
    · rw [hcongr]; exact hpre.1
    · have hk0 : k.val = 0 := by omega
      rw [hcongr, hk0]
      exact hpre.2 ℓ
  | succ c ih =>
    intro hc hn
    have hStartLen : (c + 1) * L ≤ (frontLoaded (L - 1) (C * L + 1)).length := by
      rw [frontLoaded_decoder_length hL]
      exact Nat.mul_le_mul_right L (Nat.le_succ_of_le hc)
    rcases ih (Nat.le_of_succ_le hc) hStartLen with ⟨ihCur, ihHist⟩
    have hidx : (c + 1) * L + L = (c + 1 + 1) * L := by ring
    have hn' : (c + 1) * L + L ≤ (frontLoaded (L - 1) (C * L + 1)).length := by rw [hidx]; exact hn
    have hdec := decoderCoTToHybAR_decodeLayers hL M x w ⟨c, hc⟩
      (M.runDecode x w c (Nat.le_of_succ_le hc)).1
      (M.runDecode x w c (Nat.le_of_succ_le hc)).2 hStartLen ihCur ihHist L (le_refl L) hn'
    have hLne : L ≠ 0 := by omega
    have hrunEq :
        (decoderCoTToHybAR hL M).runPrefix x w ((c + 1 + 1) * L) hn =
        (decoderCoTToHybAR hL M).runPrefix x w ((c + 1) * L + L) hn' :=
      hybar_runPrefix_congr _ x w hidx.symm hn hn'
    rw [hrunEq]
    rcases hdec with ⟨hCur, hHistOld, hHistCur⟩
    simp only [hLne, ↓reduceIte] at hCur
    refine ⟨hCur, fun k ℓ => ?_⟩
    by_cases hkc : k.val = c + 1
    · have hk_last : k = Fin.last (c + 1) := Fin.ext hkc
      rw [hk_last]
      simp only [Fin.val_last, FinPrecCausalDecoderCoT.runDecode, Fin.snoc_last]
      exact hHistCur ℓ
    · have hklt : k.val < c + 1 := by omega
      have hk_cast : k = (⟨k.val, hklt⟩ : Fin (c + 1)).castSucc := Fin.ext rfl
      rw [hk_cast]
      simp only [Fin.val_castSucc, FinPrecCausalDecoderCoT.runDecode, Fin.snoc_castSucc]
      exact hHistOld ⟨k.val, hklt⟩ ℓ

/-- **Main Theorem 1(a), Part 1:** Every `L`-layer causal decoder with `C` explicit CoT tokens
(`1 ≤ L`) is simulated identically by `HybAR(R^{L-1} F^{C·L+1}, B)`. -/
theorem decoderCoT_to_hybar (P : ℕ) (CtxIn : Fin P → Type) (QIn Out : Type)
    (tokCount : Fin P → ℕ) (L C B : ℕ) (hL : 1 ≤ L)
    (M : FinPrecCausalDecoderCoT P CtxIn QIn Out tokCount L C B) :
    ∃ H : HybARProtocol P CtxIn QIn Out tokCount (frontLoaded (L - 1) (C * L + 1)) B,
      ∀ x w, H.eval x w = M.eval x w := by
  refine ⟨decoderCoTToHybAR hL M, fun x w => ?_⟩
  unfold HybARProtocol.eval FinPrecCausalDecoderCoT.eval
  change M.readout ((decoderCoTToHybAR hL M).runPrefix x w
    (frontLoaded (L - 1) (C * L + 1)).length (le_refl _)).2.cur = _
  congr 1
  have hlen : (frontLoaded (L - 1) (C * L + 1)).length = (C + 1) * L :=
    frontLoaded_decoder_length hL
  have hn : (C + 1) * L ≤ (frontLoaded (L - 1) (C * L + 1)).length := by rw [hlen]
  rw [hybar_runPrefix_congr _ x w hlen (le_refl _) hn]
  exact (decoderCoTToHybAR_runDecode hL M x w C (le_refl C) hn).1

/-! ### 4. Exact Schedule Normalization: Any `σ` (`σ.length ≤ T`) → `List.replicate T StepKind.R` -/

/-- Pad and normalize any `HybARProtocol` over `σ` (`σ.length ≤ T`) to an identical-output
`HybARProtocol` over `List.replicate T StepKind.R` (treating `F` and idle padding steps as no-ops). -/
def normalizeHybARToAllR {P T B : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {σ : Schedule} (_hσ : σ.length ≤ T)
    (H : HybARProtocol P CtxIn QIn Out tokCount σ B) :
    HybARProtocol P CtxIn QIn Out tokCount (List.replicate T StepKind.R) B where
  CtxState := H.CtxState
  QState := H.QState
  initCtx := H.initCtx
  initQ := H.initQ
  msgCtx t i j hij stj sti :=
    if ht : t.val < σ.length then
      if (σ.get ⟨t.val, ht⟩).isRefresh then H.msgCtx ⟨t.val, ht⟩ i j hij stj sti else fun _ => false
    else fun _ => false
  updateCtx t i sti msgs :=
    if ht : t.val < σ.length then
      if (σ.get ⟨t.val, ht⟩).isRefresh then H.updateCtx ⟨t.val, ht⟩ i sti msgs else sti
    else sti
  msgToQ t j stj q :=
    if ht : t.val < σ.length then H.msgToQ ⟨t.val, ht⟩ j stj q else fun _ => false
  updateQ t q msgs :=
    if ht : t.val < σ.length then H.updateQ ⟨t.val, ht⟩ q msgs else q
  readout := H.readout

theorem normalizeHybARToAllR_prefix {P T B : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {σ : Schedule} (hσ : σ.length ≤ T)
    (H : HybARProtocol P CtxIn QIn Out tokCount σ B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) :
    ∀ (n : ℕ) (hn : n ≤ σ.length),
      (normalizeHybARToAllR hσ H).runPrefix x w n (by simp; omega) = H.runPrefix x w n hn
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := normalizeHybARToAllR_prefix hσ H x w n (Nat.le_of_succ_le hn)
    have hR : ((List.replicate T StepKind.R).get ⟨n, by simp; omega⟩).isRefresh = true := by
      simp [StepKind.R]
    have hnlt : n < σ.length := hn
    simp only [HybARProtocol.runPrefix, ih, hR, ↓reduceIte]
    dsimp only [normalizeHybARToAllR]
    simp only [hnlt, ↓reduceDIte]
    split_ifs with hr <;> rfl

theorem normalizeHybARToAllR_const_after {P T B : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {σ : Schedule} (hσ : σ.length ≤ T)
    (H : HybARProtocol P CtxIn QIn Out tokCount σ B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) :
    ∀ (n : ℕ) (_hge : σ.length ≤ n) (hn : n ≤ (List.replicate T StepKind.R).length),
      (normalizeHybARToAllR hσ H).runPrefix x w n hn =
        (normalizeHybARToAllR hσ H).runPrefix x w σ.length (by simp [hσ]) := by
  intro n
  induction n with
  | zero =>
    intro hge hn
    have h0 : 0 = σ.length := (Nat.eq_zero_of_le_zero hge).symm
    exact hybar_runPrefix_congr _ x w h0 hn (by simp [hσ])
  | succ n ih =>
    intro hge hn
    by_cases heq : n + 1 = σ.length
    · exact hybar_runPrefix_congr _ x w heq hn (by simp [hσ])
    · have hge' : σ.length ≤ n := by omega
      have hnotlt : ¬ n < σ.length := by omega
      have hR : ((List.replicate T StepKind.R).get ⟨n, hn⟩).isRefresh = true := by
        simp [StepKind.R]
      simp only [HybARProtocol.runPrefix, hR, ↓reduceIte]
      change (fun i => if ht : n < σ.length then _ else ((normalizeHybARToAllR hσ H).runPrefix x w n (Nat.le_of_succ_le hn)).1 i,
        if ht : n < σ.length then _ else ((normalizeHybARToAllR hσ H).runPrefix x w n (Nat.le_of_succ_le hn)).2) = _
      simp only [hnotlt, ↓reduceDIte]
      exact ih hge' (Nat.le_of_succ_le hn)

theorem normalizeHybARToAllR_eval {P T B : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {σ : Schedule} (hσ : σ.length ≤ T)
    (H : HybARProtocol P CtxIn QIn Out tokCount σ B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) :
    (normalizeHybARToAllR hσ H).eval x w = H.eval x w := by
  unfold HybARProtocol.eval
  change H.readout ((normalizeHybARToAllR hσ H).runPrefix x w
    (List.replicate T StepKind.R).length (le_refl _)).2 = _
  rw [normalizeHybARToAllR_const_after hσ H x w _ (by simp [hσ]) (le_refl _),
    normalizeHybARToAllR_prefix hσ H x w σ.length (le_refl _)]

/-! ### 5. Exact Power-of-2 `HybAR` Parameter Tower & Pure-`Nat` Inequalities (`Check 1`) -/

def hybarEx (T B ℓ : ℕ) : ℕ := hybarEK T B * 8 ^ (T - ℓ - 1)
def hybarX (T B ℓ : ℕ) : ℕ := 2 ^ hybarEx T B ℓ
def hybarSumEn (T B : ℕ) : ℕ := ∑ j ∈ Finset.range (T - 1), hybarEn T B j
def hybarEN (T B ℓ : ℕ) : ℕ := hybarEm T B + ∑ j ∈ Finset.range ℓ, hybarEn T B j
def hybarEDeltaExp (T B l : ℕ) : ℕ :=
  hybarEK T B / 2 + (∑ r ∈ Finset.range (l - 1), hybarEx T B r) + hybarSumEn T B
def hybarLogDelta (T B l : ℕ) : ℕ := 4 * 2 ^ hybarEDeltaExp T B l
def hybarDelta (T B l : ℕ) : ℕ := 2 ^ hybarLogDelta T B l
def hybarETheta (T B k : ℕ) : ℕ :=
  (∑ r ∈ Finset.range (k + 1), hybarEx T B r) + (∑ j ∈ Finset.range (k - 1), hybarEn T B j) -
    3 * T * k
def hybarTheta (T B k : ℕ) : ℕ := 2 ^ hybarETheta T B k

theorem hybar_le_two_pow_ceilLog2 (n : ℕ) : n ≤ 2 ^ ceilLog2 n :=
  Nat.le_pow_clog (by decide : 1 < 2) n

theorem hybarEK_eq_four_mul (T B : ℕ) : hybarEK T B = 4 * (hybarEK T B / 4) := by
  unfold hybarEK; omega

theorem hybarEK_half_ge (T B : ℕ) : hybarHalfK T B ≤ hybarEK T B / 2 := by
  unfold hybarEK; omega

theorem hybarEK_ge_sixteen (T B : ℕ) : 16 ≤ hybarEK T B := by
  unfold hybarEK hybarHalfK; omega

theorem funcCompDom_hybar (T B ℓ : ℕ) :
    funcCompDom (hybarM T B) (hybarNs T B) ℓ = 2 ^ hybarEN T B ℓ := by
  induction ℓ with
  | zero => simp [funcCompDom, hybarM, hybarEN]
  | succ ℓ ih =>
    rw [funcCompDom, ih, hybarNs, ← pow_add]
    congr 1
    unfold hybarEN
    rw [Finset.sum_range_succ]
    omega

theorem prod_hybarX_range (T B k : ℕ) :
    ∏ r ∈ Finset.range k, hybarX T B r = 2 ^ (∑ r ∈ Finset.range k, hybarEx T B r) := by
  unfold hybarX
  rw [Finset.prod_pow_eq_pow_sum]

theorem prod_hybarX_Ico (T B i l : ℕ) :
    ∏ r ∈ Finset.Ico i l, hybarX T B r = 2 ^ (∑ r ∈ Finset.Ico i l, hybarEx T B r) := by
  unfold hybarX
  rw [Finset.prod_pow_eq_pow_sum]

theorem prod_hybarNs_range (T B k : ℕ) :
    ∏ j ∈ Finset.range k, hybarNs T B j = 2 ^ (∑ j ∈ Finset.range k, hybarEn T B j) := by
  unfold hybarNs
  rw [Finset.prod_pow_eq_pow_sum]

theorem seven_mul_sum_pow8 (k : ℕ) : 7 * (∑ j ∈ Finset.range k, 8 ^ j) = 8 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    have h1 : 1 ≤ 8 ^ k := Nat.one_le_pow _ _ (by decide)
    have h2 : 8 ^ (k + 1) = 8 * 8 ^ k := by rw [pow_succ']
    omega

theorem seven_mul_sum_pow8_rev (n k : ℕ) (hk : k ≤ n) :
    7 * (∑ j ∈ Finset.range k, 8 ^ (n - j - 1)) = 8 ^ n - 8 ^ (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih (Nat.le_of_succ_le hk)]
    have hstep : n - k = (n - k - 1) + 1 := by omega
    have hpow : 8 ^ (n - k) = 8 * 8 ^ (n - k - 1) := by
      conv_lhs => rw [hstep, pow_succ']
    have hle : 8 ^ (n - k) ≤ 8 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    have hle' : 8 ^ (n - (k + 1)) = 8 ^ (n - k - 1) := rfl
    rw [hle']
    omega

theorem seven_mul_hybarEm (T B : ℕ) :
    7 * hybarEm T B = hybarEK T B * (8 ^ T + 6) := by
  unfold hybarEm
  have h1 : 1 ≤ 8 ^ T := Nat.one_le_pow _ _ (by decide)
  calc 7 * (hybarEK T B * ((∑ j ∈ Finset.range T, 8 ^ j) + 1))
      = hybarEK T B * (7 * (∑ j ∈ Finset.range T, 8 ^ j) + 7) := by ring
    _ = hybarEK T B * ((8 ^ T - 1) + 7) := by rw [seven_mul_sum_pow8]
    _ = hybarEK T B * (8 ^ T + 6) := by congr 1; omega

theorem seven_mul_sum_hybarEx (T B k : ℕ) (hk : k ≤ T) :
    7 * (∑ r ∈ Finset.range k, hybarEx T B r) = hybarEK T B * (8 ^ T - 8 ^ (T - k)) := by
  unfold hybarEx
  rw [← Finset.mul_sum]
  calc 7 * (hybarEK T B * ∑ r ∈ Finset.range k, 8 ^ (T - r - 1))
      = hybarEK T B * (7 * ∑ r ∈ Finset.range k, 8 ^ (T - r - 1)) := by ring
    _ = hybarEK T B * (8 ^ T - 8 ^ (T - k)) := by rw [seven_mul_sum_pow8_rev T k hk]

theorem seven_mul_sum_hybarEx_Ico (T B i l : ℕ) (hil : i ≤ l) (hl : l ≤ T) :
    7 * (∑ r ∈ Finset.Ico i l, hybarEx T B r) = hybarEK T B * (8 ^ (T - i) - 8 ^ (T - l)) := by
  have hsplit : (∑ r ∈ Finset.range i, hybarEx T B r) + (∑ r ∈ Finset.Ico i l, hybarEx T B r) =
      ∑ r ∈ Finset.range l, hybarEx T B r := Finset.sum_range_add_sum_Ico _ hil
  have hi := seven_mul_sum_hybarEx T B i (le_trans hil hl)
  have hl' := seven_mul_sum_hybarEx T B l hl
  have hpow1 : 8 ^ (T - l) ≤ 8 ^ (T - i) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow2 : 8 ^ (T - i) ≤ 8 ^ T := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : 7 * (∑ r ∈ Finset.range i, hybarEx T B r) + 7 * (∑ r ∈ Finset.Ico i l, hybarEx T B r) =
      7 * (∑ r ∈ Finset.range l, hybarEx T B r) := by rw [← Nat.mul_add, hsplit]
  rw [hi, hl'] at hmul
  have hsub : hybarEK T B * (8 ^ T - 8 ^ (T - i)) + hybarEK T B * (8 ^ (T - i) - 8 ^ (T - l)) =
      hybarEK T B * (8 ^ T - 8 ^ (T - l)) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

theorem seven_mul_sum_hybarEn (T B k : ℕ) (hk : k ≤ T - 1) :
    7 * (∑ j ∈ Finset.range k, hybarEn T B j) =
      4 * hybarEK T B * (8 ^ (T - 1) - 8 ^ (T - 1 - k)) := by
  unfold hybarEn
  have hcongr : ∑ j ∈ Finset.range k, 4 * hybarEK T B * 8 ^ (T - j - 2) =
      4 * hybarEK T B * ∑ j ∈ Finset.range k, 8 ^ ((T - 1) - j - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by congr 2; omega)
  rw [hcongr]
  calc 7 * (4 * hybarEK T B * ∑ j ∈ Finset.range k, 8 ^ ((T - 1) - j - 1))
      = 4 * hybarEK T B * (7 * ∑ j ∈ Finset.range k, 8 ^ ((T - 1) - j - 1)) := by ring
    _ = 4 * hybarEK T B * (8 ^ (T - 1) - 8 ^ (T - 1 - k)) := by
        rw [seven_mul_sum_pow8_rev (T - 1) k hk]

theorem seven_mul_hybarSumEn (T B : ℕ) :
    7 * hybarSumEn T B = 4 * hybarEK T B * (8 ^ (T - 1) - 1) := by
  unfold hybarSumEn
  simpa [Nat.sub_self] using seven_mul_sum_hybarEn T B (T - 1) (le_refl _)

/-- Exact `T = 1` base-case inequality: `2 * B < hybarM 1 B`. -/
theorem hybar_T1_two_mul_B_lt_m (B : ℕ) : 2 * B < hybarM 1 B := by
  unfold hybarM hybarEm
  have h1 : ceilLog2 B + 1 < hybarEK 1 B * ((∑ j ∈ Finset.range 1, 8 ^ j) + 1) := by
    have hhalf : hybarHalfK 1 B ≤ hybarEK 1 B / 2 := hybarEK_half_ge 1 B
    unfold hybarHalfK at hhalf
    simp only [Finset.sum_range_one, pow_zero]
    omega
  calc 2 * B ≤ 2 * 2 ^ ceilLog2 B := Nat.mul_le_mul_left 2 (hybar_le_two_pow_ceilLog2 B)
    _ = 2 ^ (ceilLog2 B + 1) := by rw [pow_succ']
    _ < 2 ^ (hybarEK 1 B * ((∑ j ∈ Finset.range 1, 8 ^ j) + 1)) :=
        Nat.pow_lt_pow_right (by decide) h1

/-- **(I1)** Root bound: `4 * E_N(ℓ) ≤ E_K · 8^T` for all `ℓ < T` (`1 ≤ T`). -/
theorem hybar_N_four_le (T B ℓ : ℕ) (hT : 1 ≤ T) (hℓ : ℓ < T) :
    4 * hybarEN T B ℓ ≤ hybarEK T B * 8 ^ T := by
  have hle_sum : ∑ j ∈ Finset.range ℓ, hybarEn T B j ≤ hybarSumEn T B := by
    unfold hybarSumEn
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h7 : 7 * (4 * hybarEN T B ℓ) ≤ 7 * (hybarEK T B * 8 ^ T) := by
    unfold hybarEN
    have hEm := seven_mul_hybarEm T B
    have hEn := seven_mul_hybarSumEn T B
    have hpow : 8 ^ T = 8 * 8 ^ (T - 1) := by
      cases T with | zero => omega | succ n => simp [pow_succ']
    have h1 : 1 ≤ 8 ^ (T - 1) := Nat.one_le_pow _ _ (by decide)
    have hstep : 7 * (4 * (hybarEm T B + ∑ j ∈ Finset.range ℓ, hybarEn T B j)) ≤
        4 * (7 * hybarEm T B) + 4 * (7 * hybarSumEn T B) := by linarith
    rw [hEm, hEn] at hstep
    have hcalc : 4 * (hybarEK T B * (8 ^ T + 6)) + 4 * (4 * hybarEK T B * (8 ^ (T - 1) - 1)) ≤
        7 * (hybarEK T B * 8 ^ T) := by
      have hsub : 4 * (8 ^ T + 6) + 16 * (8 ^ (T - 1) - 1) ≤ 7 * 8 ^ T := by omega
      calc 4 * (hybarEK T B * (8 ^ T + 6)) + 4 * (4 * hybarEK T B * (8 ^ (T - 1) - 1))
          = hybarEK T B * (4 * (8 ^ T + 6) + 16 * (8 ^ (T - 1) - 1)) := by ring
        _ ≤ hybarEK T B * (7 * 8 ^ T) := Nat.mul_le_mul_left _ hsub
        _ = 7 * (hybarEK T B * 8 ^ T) := by ring
    exact le_trans hstep hcalc
  omega

/-- **(I2)** Bad-function domain dominance for all `1 ≤ l < T` (`2 ≤ T`). -/
theorem hybar_dom_bound (T B l : ℕ) (_hT : 2 ≤ T) (hl1 : 1 ≤ l) (hlT : l < T) :
    hybarEK T B / 4 + (∑ r ∈ Finset.range (l + 1), hybarEx T B r) +
      (∑ j ∈ Finset.range (l - 1), hybarEn T B j) + 2 ≤ hybarEN T B (l - 1) := by
  unfold hybarEN
  suffices h : hybarEK T B + ∑ r ∈ Finset.range (l + 1), hybarEx T B r ≤ hybarEm T B by
    have hEK := hybarEK_ge_sixteen T B
    omega
  have hEm := seven_mul_hybarEm T B
  have hEx := seven_mul_sum_hybarEx T B (l + 1) (by omega)
  have h1 : 1 ≤ 8 ^ (T - (l + 1)) := Nat.one_le_pow _ _ (by decide)
  have h2 : 8 ^ (T - (l + 1)) ≤ 8 ^ T := Nat.pow_le_pow_right (by decide) (by omega)
  have h7 : 7 * (hybarEK T B + ∑ r ∈ Finset.range (l + 1), hybarEx T B r) ≤ 7 * hybarEm T B := by
    rw [Nat.mul_add, hEx, hEm]
    have hsub : hybarEK T B * 7 + hybarEK T B * (8 ^ T - 8 ^ (T - (l + 1))) ≤
        hybarEK T B * (8 ^ T + 6) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    linarith
  omega

/-- Master exponent-cancellation identity: `E_N(i-1) + ∑_{r ∈ [i, l)} E_x(r) + E_K ≤ ∑_{r < l-1} E_x(r) + sumEn`
for ALL `2 ≤ T`, `2 ≤ l ≤ T`, and `1 ≤ i < l`. -/
theorem hybar_EN_add_Ex_le (T B l i : ℕ) (hT : 2 ≤ T) (hl2 : 2 ≤ l) (hlT : l ≤ T)
    (hi1 : 1 ≤ i) (hil : i < l) :
    hybarEN T B (i - 1) + (∑ r ∈ Finset.Ico i l, hybarEx T B r) + hybarEK T B ≤
      (∑ r ∈ Finset.range (l - 1), hybarEx T B r) + hybarSumEn T B := by
  unfold hybarEN
  have hEm := seven_mul_hybarEm T B
  have hEn_i := seven_mul_sum_hybarEn T B (i - 1) (by omega)
  have hEx_ico := seven_mul_sum_hybarEx_Ico T B i l (Nat.le_of_lt hil) hlT
  have hEx_pre := seven_mul_sum_hybarEx T B (l - 1) (by omega)
  have hSumEn := seven_mul_hybarSumEn T B
  have heq_sub : T - 1 - (i - 1) = T - i := by omega
  rw [heq_sub] at hEn_i
  have hpow_l : 8 ^ (T - (l - 1)) = 8 * 8 ^ (T - l) := by
    have hsub : T - (l - 1) = (T - l) + 1 := by omega
    rw [hsub, pow_succ']
  have hpow_i : 8 * 8 ^ (T - l) ≤ 8 ^ (T - i) := by
    rw [← hpow_l]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_l_le : 8 ^ (T - l) ≤ 8 ^ (T - i) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_i_le : 8 ^ (T - i) ≤ 8 ^ (T - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_T1 : 8 ^ (T - 1) ≤ 8 ^ T := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_1 : 1 ≤ 8 ^ (T - l) := Nat.one_le_pow _ _ (by decide)
  have hpow_1' : 1 ≤ 8 ^ (T - 1) := Nat.one_le_pow _ _ (by decide)
  have h7 :
      7 * (hybarEm T B + (∑ j ∈ Finset.range (i - 1), hybarEn T B j) +
        (∑ r ∈ Finset.Ico i l, hybarEx T B r) + hybarEK T B) ≤
      7 * ((∑ r ∈ Finset.range (l - 1), hybarEx T B r) + hybarSumEn T B) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, hEm, hEn_i, hEx_ico, hEx_pre, hSumEn, hpow_l]
    set a := 8 ^ T
    set b := 8 ^ (T - 1)
    set c := 8 ^ (T - i)
    set d := 8 ^ (T - l)
    have hK := hybarEK T B
    have hlhs :
        hybarEK T B * (a + 6) + 4 * hybarEK T B * (b - c) + hybarEK T B * (c - d) + 7 * hybarEK T B =
          hybarEK T B * ((a + 6) + 4 * (b - c) + (c - d) + 7) := by ring
    have hrhs :
        hybarEK T B * (a - 8 * d) + 4 * hybarEK T B * (b - 1) =
          hybarEK T B * ((a - 8 * d) + 4 * (b - 1)) := by ring
    rw [hlhs, hrhs]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- **(I3)** Base-case `G₀` pigeonhole slack: `4 * B * 2^sumEn ≤ x₀`. -/
theorem hybar_init_bits_Q1 (T B : ℕ) (hT : 2 ≤ T) :
    4 * B * 2 ^ hybarSumEn T B ≤ hybarX T B 0 := by
  have hexp : ceilLog2 B + 2 + hybarSumEn T B ≤ hybarEx T B 0 := by
    have hSum := seven_mul_hybarSumEn T B
    have hEx0 : hybarEx T B 0 = hybarEK T B * 8 ^ (T - 1) := by
      unfold hybarEx; congr 2
    have hhalf := hybarEK_half_ge T B
    have hEK2 : hybarEK T B = 2 * (hybarEK T B / 2) := by unfold hybarEK; omega
    unfold hybarHalfK at hhalf
    have hpow : 8 ≤ 8 ^ (T - 1) := by
      calc 8 = 8 ^ 1 := by decide
        _ ≤ 8 ^ (T - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h7 : 7 * (ceilLog2 B + 2 + hybarSumEn T B) ≤ 7 * hybarEx T B 0 := by
      have hcb : 7 * (ceilLog2 B + 2) ≤ 7 * hybarEK T B := by omega
      have hmain : 7 * hybarEK T B + 4 * hybarEK T B * (8 ^ (T - 1) - 1) ≤
          7 * (hybarEK T B * 8 ^ (T - 1)) := by
        have hsub : 7 + 4 * (8 ^ (T - 1) - 1) ≤ 7 * 8 ^ (T - 1) := by omega
        calc 7 * hybarEK T B + 4 * hybarEK T B * (8 ^ (T - 1) - 1)
            = hybarEK T B * (7 + 4 * (8 ^ (T - 1) - 1)) := by ring
          _ ≤ hybarEK T B * (7 * 8 ^ (T - 1)) := Nat.mul_le_mul_left _ hsub
          _ = 7 * (hybarEK T B * 8 ^ (T - 1)) := by ring
      rw [hEx0]
      linarith
    omega
  calc 4 * B * 2 ^ hybarSumEn T B
      ≤ 4 * 2 ^ ceilLog2 B * 2 ^ hybarSumEn T B :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (hybar_le_two_pow_ceilLog2 B))
    _ = 2 ^ (ceilLog2 B + 2 + hybarSumEn T B) := by
        rw [pow_add, pow_add]; ring
    _ ≤ 2 ^ hybarEx T B 0 := Nat.pow_le_pow_right (by decide) hexp

/-- Helper bound: `T ^ 2 * 2 * B ≤ 2 ^ (hybarEK T B / 2)`. -/
theorem hybar_T2_B_le_sqrtK (T B : ℕ) :
    T * T * (2 * B) ≤ 2 ^ (hybarEK T B / 2) := by
  have hTpow : T ≤ 2 ^ ceilLog2 T := hybar_le_two_pow_ceilLog2 T
  have hBpow : B ≤ 2 ^ ceilLog2 B := hybar_le_two_pow_ceilLog2 B
  have hhalf := hybarEK_half_ge T B
  unfold hybarHalfK at hhalf
  calc T * T * (2 * B)
      ≤ 2 ^ ceilLog2 T * 2 ^ ceilLog2 T * (2 * 2 ^ ceilLog2 B) :=
        Nat.mul_le_mul (Nat.mul_le_mul hTpow hTpow) (Nat.mul_le_mul_left 2 hBpow)
    _ = 2 ^ (ceilLog2 B + 2 * ceilLog2 T + 1) := by
        rw [pow_add, pow_add, pow_one, mul_comm 2 (ceilLog2 T), pow_mul]; ring
    _ ≤ 2 ^ (hybarEK T B / 2) := Nat.pow_le_pow_right (by decide) (by omega)

/-- **(I4)** Base-case `Y₂` transcript budget: `(T - 1) * 2B * (2^sumEn + x₀ + m·x₁) ≤ log₂ Δ₂`. -/
theorem hybar_init_bits_Y2 (T B : ℕ) (hT : 2 ≤ T) :
    (T - 1) * 2 * B * (2 ^ hybarSumEn T B + hybarX T B 0 + hybarM T B * hybarX T B 1) ≤
      hybarLogDelta T B 2 := by
  have hbase_le : hybarM T B * hybarX T B 1 ≤ hybarX T B 0 * 2 ^ hybarSumEn T B := by
    have hmaster := hybar_EN_add_Ex_le T B 2 1 hT (le_refl 2) hT (le_refl 1) (by decide)
    have hIco : Finset.Ico 1 2 = {1} := by decide
    have hRng : Finset.range (2 - 1) = {0} := by decide
    rw [hIco, hRng, Finset.sum_singleton, Finset.sum_singleton] at hmaster
    have hEm_eq : hybarEN T B (1 - 1) = hybarEm T B := by simp [hybarEN]
    rw [hEm_eq] at hmaster
    unfold hybarM hybarX
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 2 ^ hybarSumEn T B ≤ hybarX T B 0 * 2 ^ hybarSumEn T B :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have h2 : hybarX T B 0 ≤ hybarX T B 0 * 2 ^ hybarSumEn T B :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have h3 : 2 ^ hybarSumEn T B + hybarX T B 0 + hybarM T B * hybarX T B 1 ≤
      3 * (hybarX T B 0 * 2 ^ hybarSumEn T B) := by omega
  have hcoeff : (T - 1) * 2 * B ≤ 2 ^ (hybarEK T B / 2) := by
    have hT2 := hybar_T2_B_le_sqrtK T B
    have hle : (T - 1) * 2 * B ≤ T * T * (2 * B) := by
      have hsq : T ≤ T * T := Nat.le_mul_self T
      have : T - 1 ≤ T * T := by omega
      nlinarith
    exact le_trans hle hT2
  have hED2 : hybarEDeltaExp T B 2 = hybarEK T B / 2 + hybarEx T B 0 + hybarSumEn T B := by
    unfold hybarEDeltaExp
    simp
  calc (T - 1) * 2 * B * (2 ^ hybarSumEn T B + hybarX T B 0 + hybarM T B * hybarX T B 1)
      ≤ 2 ^ (hybarEK T B / 2) * (3 * (hybarX T B 0 * 2 ^ hybarSumEn T B)) :=
        Nat.mul_le_mul hcoeff h3
    _ = 3 * 2 ^ hybarEDeltaExp T B 2 := by
        rw [hED2]; unfold hybarX; rw [pow_add, pow_add]; ring
    _ ≤ 4 * 2 ^ hybarEDeltaExp T B 2 := Nat.mul_le_mul_right _ (by decide)

/-- **(I5)** Unified density & final-contradiction dominance: `4 · log₂ Δ_l < n_{l-2} · Θ_{l-1}`
for ALL `2 ≤ l ≤ T` (`2 ≤ T`). -/
theorem hybar_step_delta_sq_lt (T B l : ℕ) (hT : 2 ≤ T) (hl2 : 2 ≤ l) (hlT : l ≤ T) :
    4 * hybarLogDelta T B l < hybarNs T B (l - 2) * hybarTheta T B (l - 1) := by
  have hEn_split : (∑ j ∈ Finset.range (l - 2), hybarEn T B j) + hybarEn T B (l - 2) =
      ∑ j ∈ Finset.range (l - 1), hybarEn T B j := by
    have hsub : l - 1 = (l - 2) + 1 := by omega
    conv_rhs => rw [hsub, Finset.sum_range_succ]
  have hEx_split : (∑ r ∈ Finset.range (l - 1), hybarEx T B r) + hybarEx T B (l - 1) =
      ∑ r ∈ Finset.range l, hybarEx T B r := by
    have hsub : l = (l - 1) + 1 := by omega
    conv_rhs => rw [hsub, Finset.sum_range_succ]
  have hrem : hybarSumEn T B + hybarEK T B ≤
      (∑ j ∈ Finset.range (l - 1), hybarEn T B j) + hybarEx T B (l - 1) := by
    have hSum := seven_mul_hybarSumEn T B
    have hPre := seven_mul_sum_hybarEn T B (l - 1) (by omega)
    have hsub1 : T - 1 - (l - 1) = T - l := by omega
    rw [hsub1] at hPre
    have hExl : hybarEx T B (l - 1) = hybarEK T B * 8 ^ (T - l) := by
      unfold hybarEx; congr 2; omega
    have h1 : 1 ≤ 8 ^ (T - l) := Nat.one_le_pow _ _ (by decide)
    have hle : 8 ^ (T - l) ≤ 8 ^ (T - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h7 : 7 * (hybarSumEn T B + hybarEK T B) ≤
        7 * ((∑ j ∈ Finset.range (l - 1), hybarEn T B j) + hybarEx T B (l - 1)) := by
      rw [Nat.mul_add, Nat.mul_add, hSum, hPre, hExl]
      have hL : 4 * hybarEK T B * (8 ^ (T - 1) - 1) + 7 * hybarEK T B =
          hybarEK T B * (4 * (8 ^ (T - 1) - 1) + 7) := by ring
      have hR : 4 * hybarEK T B * (8 ^ (T - 1) - 8 ^ (T - l)) + 7 * (hybarEK T B * 8 ^ (T - l)) =
          hybarEK T B * (4 * (8 ^ (T - 1) - 8 ^ (T - l)) + 7 * 8 ^ (T - l)) := by ring
      rw [hL, hR]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hhalf := hybarEK_half_ge T B
  unfold hybarHalfK at hhalf
  have h3T : 3 * T * (l - 1) + 4 < hybarEK T B / 2 := by
    have h3Tl : 3 * T * (l - 1) ≤ 3 * T * T := Nat.mul_le_mul_left (3 * T) (by omega)
    omega
  have hsub_ok : 3 * T * (l - 1) ≤
      (∑ r ∈ Finset.range l, hybarEx T B r) + (∑ j ∈ Finset.range (l - 2), hybarEn T B j) := by
    have hEK_le : hybarEK T B ≤ hybarEx T B (l - 1) := by
      unfold hybarEx
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    omega
  have hexp : 4 + hybarEDeltaExp T B l < hybarEn T B (l - 2) + hybarETheta T B (l - 1) := by
    unfold hybarEDeltaExp hybarETheta
    have h1 : l - 1 + 1 = l := by omega
    have h2 : l - 1 - 1 = l - 2 := by omega
    rw [h1, h2]
    omega
  have hL : 4 * hybarLogDelta T B l = 2 ^ (4 + hybarEDeltaExp T B l) := by
    unfold hybarLogDelta; rw [pow_add]; ring
  have hR : hybarNs T B (l - 2) * hybarTheta T B (l - 1) =
      2 ^ (hybarEn T B (l - 2) + hybarETheta T B (l - 1)) := by
    unfold hybarNs hybarTheta; rw [← pow_add]
  rw [hL, hR]
  exact Nat.pow_lt_pow_right (by decide) hexp

/-- **(I6)** Rectangle extraction width threshold: `4 * x_l ≤ Δ_l^2` for `2 ≤ l < T`. -/
theorem hybar_step_four_x_le_delta_sq (T B l : ℕ) (hT : 2 ≤ T) (hl2 : 2 ≤ l) (hlT : l < T) :
    4 * hybarX T B l ≤ hybarDelta T B l ^ 2 := by
  have hexp : hybarEx T B l + 2 ≤ 2 * hybarLogDelta T B l := by
    have hEx_le : hybarEx T B l ≤ hybarEx T B 0 := by
      unfold hybarEx
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have h0_in : hybarEx T B 0 ≤ ∑ r ∈ Finset.range (l - 1), hybarEx T B r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hED : hybarEx T B l ≤ hybarEDeltaExp T B l := by unfold hybarEDeltaExp; omega
    have hpow : hybarEDeltaExp T B l < 2 ^ hybarEDeltaExp T B l := Nat.lt_two_pow_self
    unfold hybarLogDelta
    omega
  calc 4 * hybarX T B l
      = 2 ^ (hybarEx T B l + 2) := by unfold hybarX; rw [pow_add]; ring
    _ ≤ 2 ^ (2 * hybarLogDelta T B l) := Nat.pow_le_pow_right (by decide) hexp
    _ = hybarDelta T B l ^ 2 := by unfold hybarDelta; rw [← pow_mul, mul_comm]

/-- **(I7)** Query-transcript fixing bound for `2 ≤ l ≤ T` (Step A and final round `l = T`). -/
theorem hybar_step_Q_bits_le (T B l : ℕ) :
    T * (2 * B) * (∏ r ∈ Finset.range (l - 1), hybarX T B r) *
      (∏ j ∈ Finset.range (T - 1), hybarNs T B j) ≤ hybarLogDelta T B l := by
  have hT2 := hybar_T2_B_le_sqrtK T B
  have hcoeff : T * (2 * B) ≤ 2 ^ (hybarEK T B / 2) := by
    have : T ≤ T * T := Nat.le_mul_self T
    nlinarith
  rw [prod_hybarX_range, prod_hybarNs_range]
  have hEq : 2 ^ (hybarEK T B / 2) * 2 ^ (∑ r ∈ Finset.range (l - 1), hybarEx T B r) *
      2 ^ (∑ j ∈ Finset.range (T - 1), hybarEn T B j) = 2 ^ hybarEDeltaExp T B l := by
    unfold hybarEDeltaExp hybarSumEn
    rw [← pow_add, ← pow_add]
  calc T * (2 * B) * 2 ^ (∑ r ∈ Finset.range (l - 1), hybarEx T B r) *
          2 ^ (∑ j ∈ Finset.range (T - 1), hybarEn T B j)
      ≤ 2 ^ (hybarEK T B / 2) * 2 ^ (∑ r ∈ Finset.range (l - 1), hybarEx T B r) *
          2 ^ (∑ j ∈ Finset.range (T - 1), hybarEn T B j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff)
    _ = 2 ^ hybarEDeltaExp T B l := hEq
    _ ≤ 4 * 2 ^ hybarEDeltaExp T B l := Nat.le_mul_of_pos_left _ (by decide)

/-- **(I8)** Full 4-quarter `log₂ Δ_{l+1}` budget for the `l → l + 1` induction step (`2 ≤ l < T`). -/
theorem hybar_step_next_delta_budget (T B l : ℕ) (hT : 2 ≤ T) (hl2 : 2 ≤ l) (hlT : l < T) :
    4 * hybarX T B l * hybarLogDelta T B l +
      l * (T - l) * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (l - 1) * hybarX T B l +
      (∑ i ∈ Finset.Ico 1 l, (T - l) * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (i - 1) *
        (∏ r ∈ Finset.Ico i l, hybarX T B r)) +
      (T - l) * (2 * B) * (∏ r ∈ Finset.range l, hybarX T B r) ≤
    hybarLogDelta T B (l + 1) := by
  have hQ1 : 4 * hybarX T B l * hybarLogDelta T B l ≤ 2 ^ hybarEDeltaExp T B (l + 1) := by
    have hdiff : hybarEDeltaExp T B (l + 1) = hybarEDeltaExp T B l + hybarEx T B (l - 1) := by
      unfold hybarEDeltaExp
      have hsub : l + 1 - 1 = (l - 1) + 1 := by omega
      rw [hsub, Finset.sum_range_succ]
      omega
    have h8x : hybarEx T B (l - 1) = 8 * hybarEx T B l := by
      unfold hybarEx
      have hsub : T - (l - 1) - 1 = (T - l - 1) + 1 := by omega
      rw [hsub, pow_succ']; ring
    have hEK := hybarEK_ge_sixteen T B
    have hx_ge : 16 ≤ hybarEx T B l := by
      unfold hybarEx
      have h1 : 1 ≤ 8 ^ (T - l - 1) := Nat.one_le_pow _ _ (by decide)
      nlinarith
    have hexp : 4 + hybarEx T B l + hybarEDeltaExp T B l ≤ hybarEDeltaExp T B (l + 1) := by
      omega
    calc 4 * hybarX T B l * hybarLogDelta T B l
        = 2 ^ (4 + hybarEx T B l + hybarEDeltaExp T B l) := by
          unfold hybarX hybarLogDelta; rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ hybarEDeltaExp T B (l + 1) := Nat.pow_le_pow_right (by decide) hexp
  have hT2 := hybar_T2_B_le_sqrtK T B
  have hQ2 : l * (T - l) * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (l - 1) * hybarX T B l ≤
      2 ^ hybarEDeltaExp T B (l + 1) := by
    have hmaster := hybar_EN_add_Ex_le T B (l + 1) l hT (by omega) (by omega) (by omega) (Nat.lt_succ_self l)
    have hIco : Finset.Ico l (l + 1) = {l} := by ext r; simp
    rw [hIco, Finset.sum_singleton] at hmaster
    have hsub : l + 1 - 1 = l := by omega
    rw [hsub] at hmaster
    have hcoeff : l * (T - l) * (2 * B) ≤ 2 ^ (hybarEK T B / 2) := by
      have : l * (T - l) ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    rw [funcCompDom_hybar]
    unfold hybarX
    calc l * (T - l) * (2 * B) * 2 ^ hybarEN T B (l - 1) * 2 ^ hybarEx T B l
        ≤ 2 ^ (hybarEK T B / 2) * 2 ^ hybarEN T B (l - 1) * 2 ^ hybarEx T B l :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff)
      _ = 2 ^ (hybarEK T B / 2 + hybarEN T B (l - 1) + hybarEx T B l) := by
          rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ hybarEDeltaExp T B (l + 1) := by
          unfold hybarEDeltaExp; rw [hsub]
          exact Nat.pow_le_pow_right (by decide) (by omega)
  have hQ3 :
      (∑ i ∈ Finset.Ico 1 l, (T - l) * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (i - 1) *
        (∏ r ∈ Finset.Ico i l, hybarX T B r)) ≤ 2 ^ hybarEDeltaExp T B (l + 1) := by
    have hsub : l + 1 - 1 = l := by omega
    have hterm : ∀ i ∈ Finset.Ico 1 l,
        (T - l) * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (i - 1) *
          (∏ r ∈ Finset.Ico i l, hybarX T B r) ≤
        (T - l) * (2 * B) * 2 ^ ((∑ r ∈ Finset.range l, hybarEx T B r) + hybarSumEn T B) := by
      intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hi1, hil⟩
      have hmaster := hybar_EN_add_Ex_le T B (l + 1) i hT (by omega) (by omega) hi1 (by omega)
      rw [hsub] at hmaster
      have hsubIco : ∑ r ∈ Finset.Ico i l, hybarEx T B r ≤
          ∑ r ∈ Finset.Ico i (l + 1), hybarEx T B r :=
        Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (Nat.le_succ l))
      rw [funcCompDom_hybar, prod_hybarX_Ico, mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    calc ∑ i ∈ Finset.Ico 1 l, (T - l) * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (i - 1) *
            (∏ r ∈ Finset.Ico i l, hybarX T B r)
        ≤ ∑ _i ∈ Finset.Ico 1 l, (T - l) * (2 * B) *
            2 ^ ((∑ r ∈ Finset.range l, hybarEx T B r) + hybarSumEn T B) :=
          Finset.sum_le_sum hterm
      _ = (l - 1) * ((T - l) * (2 * B)) *
            2 ^ ((∑ r ∈ Finset.range l, hybarEx T B r) + hybarSumEn T B) := by
          simp [Nat.card_Ico]; ring
      _ ≤ 2 ^ (hybarEK T B / 2) * 2 ^ ((∑ r ∈ Finset.range l, hybarEx T B r) + hybarSumEn T B) := by
          refine Nat.mul_le_mul_right _ ?_
          have hle : (l - 1) * (T - l) ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
          nlinarith
      _ = 2 ^ hybarEDeltaExp T B (l + 1) := by
          unfold hybarEDeltaExp; rw [hsub, ← pow_add, add_assoc]
  have hQ4 : (T - l) * (2 * B) * (∏ r ∈ Finset.range l, hybarX T B r) ≤
      2 ^ hybarEDeltaExp T B (l + 1) := by
    have hcoeff : (T - l) * (2 * B) ≤ 2 ^ (hybarEK T B / 2) := by
      have hsq : T ≤ T * T := Nat.le_mul_self T
      have : T - l ≤ T * T := by omega
      nlinarith
    have hsub : l + 1 - 1 = l := by omega
    rw [prod_hybarX_range]
    calc (T - l) * (2 * B) * 2 ^ (∑ r ∈ Finset.range l, hybarEx T B r)
        ≤ 2 ^ (hybarEK T B / 2) * 2 ^ (∑ r ∈ Finset.range l, hybarEx T B r) :=
          Nat.mul_le_mul_right _ hcoeff
      _ = 2 ^ (hybarEK T B / 2 + ∑ r ∈ Finset.range l, hybarEx T B r) := by rw [← pow_add]
      _ ≤ 2 ^ hybarEDeltaExp T B (l + 1) := by
          unfold hybarEDeltaExp; rw [hsub]
          exact Nat.pow_le_pow_right (by decide) (by omega)
  calc 4 * hybarX T B l * hybarLogDelta T B l +
        l * (T - l) * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (l - 1) * hybarX T B l +
        (∑ i ∈ Finset.Ico 1 l, (T - l) * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (i - 1) *
          (∏ r ∈ Finset.Ico i l, hybarX T B r)) +
        (T - l) * (2 * B) * (∏ r ∈ Finset.range l, hybarX T B r)
      ≤ 2 ^ hybarEDeltaExp T B (l + 1) + 2 ^ hybarEDeltaExp T B (l + 1) +
        2 ^ hybarEDeltaExp T B (l + 1) + 2 ^ hybarEDeltaExp T B (l + 1) := by
        linarith [hQ1, hQ2, hQ3, hQ4]
    _ = hybarLogDelta T B (l + 1) := by unfold hybarLogDelta; ring

/-- **(I9a)** Base-case `Theta_1` divisibility and product identity. -/
theorem hybar_theta_init (T B : ℕ) (hT : 2 ≤ T) :
    hybarX T B 1 * (hybarX T B 0 / 8 ^ T) = hybarTheta T B 1 ∧
    8 ^ T * (hybarX T B 0 / 8 ^ T) = hybarX T B 0 := by
  have h3T : 3 * T ≤ hybarEx T B 0 := by
    have hhalf := hybarEK_half_ge T B
    have hEK2 : hybarEK T B = 2 * (hybarEK T B / 2) := by unfold hybarEK; omega
    unfold hybarHalfK at hhalf
    have h1 : 1 ≤ 8 ^ (T - 0 - 1) := Nat.one_le_pow _ _ (by decide)
    have h3Tle : 3 * T ≤ 3 * T * T := Nat.le_mul_of_pos_right (3 * T) (by omega)
    unfold hybarEx
    nlinarith
  have h8eq : 8 ^ T = 2 ^ (3 * T) := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
  have hdiv : hybarX T B 0 / 8 ^ T = 2 ^ (hybarEx T B 0 - 3 * T) := by
    unfold hybarX
    rw [h8eq]
    have hsplit : hybarEx T B 0 = (hybarEx T B 0 - 3 * T) + 3 * T := by omega
    conv_lhs => rw [hsplit, pow_add]
    exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide))
  refine ⟨?_, ?_⟩
  · rw [hdiv]
    unfold hybarX hybarTheta hybarETheta
    rw [← pow_add]
    congr 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self, zero_add, add_zero, mul_one]
    omega
  · rw [hdiv, h8eq, ← pow_add]
    unfold hybarX
    congr 1
    omega

/-- **(I9b)** Inductive `Theta_l` divisibility and product identity for `2 ≤ l < T`. -/
theorem hybar_theta_step (T B l : ℕ) (hT : 2 ≤ T) (hl2 : 2 ≤ l) (hlT : l < T) :
    hybarX T B l * (hybarNs T B (l - 2) * hybarTheta T B (l - 1) / 8 ^ T) = hybarTheta T B l ∧
    8 ^ T * (hybarNs T B (l - 2) * hybarTheta T B (l - 1) / 8 ^ T) =
      hybarNs T B (l - 2) * hybarTheta T B (l - 1) := by
  have hhalf := hybarEK_half_ge T B
  unfold hybarHalfK at hhalf
  have hEK_le : hybarEK T B ≤ hybarEx T B (l - 1) := by
    unfold hybarEx
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hEx_ge : 3 * T * l ≤ ∑ r ∈ Finset.range l, hybarEx T B r := by
    have hmem : hybarEx T B (l - 1) ≤ ∑ r ∈ Finset.range l, hybarEx T B r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have h3Tl : 3 * T * l ≤ 3 * T * T := Nat.mul_le_mul_left (3 * T) (by omega)
    omega
  have h3T_le : 3 * T ≤ hybarEn T B (l - 2) + hybarETheta T B (l - 1) := by
    unfold hybarETheta
    have h1 : l - 1 + 1 = l := by omega
    rw [h1]
    have hmul : 3 * T * (l - 1) + 3 * T = 3 * T * l := by
      have : (l - 1) + 1 = l := by omega
      calc 3 * T * (l - 1) + 3 * T = 3 * T * ((l - 1) + 1) := by ring
        _ = 3 * T * l := by rw [this]
    omega
  have h8eq : 8 ^ T = 2 ^ (3 * T) := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
  have hprod : hybarNs T B (l - 2) * hybarTheta T B (l - 1) =
      2 ^ (hybarEn T B (l - 2) + hybarETheta T B (l - 1)) := by
    unfold hybarNs hybarTheta; rw [← pow_add]
  have hdiv : hybarNs T B (l - 2) * hybarTheta T B (l - 1) / 8 ^ T =
      2 ^ (hybarEn T B (l - 2) + hybarETheta T B (l - 1) - 3 * T) := by
    rw [hprod, h8eq]
    have hsplit : hybarEn T B (l - 2) + hybarETheta T B (l - 1) =
        (hybarEn T B (l - 2) + hybarETheta T B (l - 1) - 3 * T) + 3 * T := by omega
    conv_lhs => rw [hsplit, pow_add]
    exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide))
  refine ⟨?_, ?_⟩
  · rw [hdiv]
    unfold hybarX hybarTheta hybarETheta
    rw [← pow_add]
    congr 1
    have h1 : l - 1 + 1 = l := by omega
    have h2 : l - 1 - 1 = l - 2 := by omega
    have h3 : ∑ r ∈ Finset.range (l + 1), hybarEx T B r =
        (∑ r ∈ Finset.range l, hybarEx T B r) + hybarEx T B l := Finset.sum_range_succ _ l
    have h4 : ∑ j ∈ Finset.range (l - 1), hybarEn T B j =
        (∑ j ∈ Finset.range (l - 2), hybarEn T B j) + hybarEn T B (l - 2) := by
      have : l - 1 = (l - 2) + 1 := by omega
      conv_lhs => rw [this, Finset.sum_range_succ]
    have hmul : 3 * T * (l - 1) + 3 * T = 3 * T * l := by
      have : (l - 1) + 1 = l := by omega
      calc 3 * T * (l - 1) + 3 * T = 3 * T * ((l - 1) + 1) := by ring
        _ = 3 * T * l := by rw [this]
    rw [h1, h2, h3, h4]
    omega
  · rw [hdiv, h8eq, hprod, ← pow_add]
    congr 1
    omega

/-- Complete **Main Theorem 1(a)** assembly matching `MainTheorem1Spec` clauses 1–3 verbatim. -/
theorem mainTheorem1a :
    (∀ (P : ℕ) (CtxIn : Fin P → Type) (QIn Out : Type) (tokCount : Fin P → ℕ) (L C B : ℕ), 1 ≤ L →
        ∀ (M : FinPrecCausalDecoderCoT P CtxIn QIn Out tokCount L C B),
          ∃ (H : HybARProtocol P CtxIn QIn Out tokCount (frontLoaded (L - 1) (C * L + 1)) B),
            ∀ x w, H.eval x w = M.eval x w) ∧
    (∀ (P : ℕ) (CtxIn : Fin P → Type) (QIn Out : Type) (tokCount : Fin P → ℕ) (σ : Schedule) (B : ℕ)
        (M : FinPrecCausalHybrid P CtxIn QIn Out tokCount σ B),
          ∃ (H : HybARProtocol P CtxIn QIn Out tokCount σ B), ∀ x w, H.eval x w = M.eval x w) ∧
    (∀ (P : ℕ) (CtxIn : Fin P → Type) (QIn Out : Type) (tokCount : Fin P → ℕ) (f B : ℕ)
        (M : FinPrecBidirectionalFLT P CtxIn QIn Out tokCount f B),
          ∃ (H : HybARProtocol P CtxIn QIn Out tokCount (List.replicate f StepKind.F) B),
            ∀ x w, H.eval x w = M.eval x w) :=
  ⟨decoderCoT_to_hybar, causalHybrid_to_hybar, bidirFLT_to_hybar⟩

end

end RefreshCoT
