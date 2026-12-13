module

import Mathlib.Tactic
public import RefreshCoT.Statement
public import RefreshCoT.IndistDecompCore
public import RefreshCoT.HybARReductions

/-!
# Refresh-Scheduled and Chain-of-Thought Transformers
## Module 8: Full `HybAR` Indistinguishable Decomposition & Causal CoT Lower Bound (`RefreshCoT/CausalCoTBound.lean`)

Proves **Main Theorem 1(b)**:
- Exact `T = 1` base case (`2 * B < hybarM 1 B`),
- Causal suffix locality lemma (`hybar_ctx_locality`),
- Self-contained `HybAR(R^T, B)` Indistinguishable Decomposition induction for ALL `T ≥ 2, B ≥ 1`
  reusing `RefreshCoT/IndistDecompCore.lean` (`rectangle_sequence_extraction`, `card_bad_image_avoid_root`,
  `extract_disjoint_lifts`, `card_agree_on_set_mul`) and `RefreshCoT/HybARReductions.lean` (`(I1)`–`(I9)`),
- Unconditional `HybAR(σ, B)` lower bound for ALL `T ≥ 1, B ≥ 1, σ.length ≤ T`,
- Unconditional `FinPrecCausalDecoderCoT(L₁, C₁, B)` lower bound whenever `(C₁ + 1) * L₁ = T`.
-/

namespace RefreshCoT

@[expose] public section

open Finset

/-! ### 1. Exact `T = 1` Base Case -/

/-- Exact `T = 1` base case: no `1`-epoch `HybAR(R^1, B)` protocol solves `1-FuncComp` on `hybarM 1 B`. -/
theorem hybar_T1_lower_bound (B : ℕ)
    (H : HybARProtocol 2 (FuncCompCtxIn 1 (hybarM 1 B) (hybarNs 1 B))
      (FuncCompQIn 1 (hybarNs 1 B)) (Fin (funcCompDom (hybarM 1 B) (hybarNs 1 B) 0))
      (funcCompTokCount 1 (hybarM 1 B) (hybarNs 1 B)) (List.replicate 1 StepKind.R) B) :
    ∃ inst : FuncCompInst 1 (hybarM 1 B) (hybarNs 1 B),
      H.eval inst.toCtx inst.w ≠ inst.answer (le_refl 1) := by
  classical
  let m := hybarM 1 B
  let G := Fin m → Fin m
  let w0 : FuncCompQIn 1 (hybarNs 1 B) := fun j => Fin.elim0 j
  have hm_gt : 2 * B < m := hybar_T1_two_mul_B_lt_m B
  have hm2 : 2 ≤ m := by
    unfold m hybarM hybarEm
    have h1 : 1 ≤ hybarEK 1 B * ((∑ j ∈ Finset.range 1, 8 ^ j) + 1) := by
      have hEK := hybarEK_ge_sixteen 1 B
      simp only [Finset.sum_range_one, pow_zero]
      omega
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (hybarEK 1 B * ((∑ j ∈ Finset.range 1, 8 ^ j) + 1)) :=
          Nat.pow_le_pow_right (by decide) h1
  let φ : G → (Fin (2 * B) → Bool) := fun f0 =>
    H.msgToQ ⟨0, by decide⟩ ⟨1, by decide⟩ (H.initCtx ⟨1, by decide⟩ f0) (H.initQ w0)
  rcases pigeonhole_bit_fiber (Finset.univ : Finset G) (2 * B) φ with ⟨τ, hτ⟩
  by_contra hsolves
  push Not at hsolves
  let F := (Finset.univ : Finset G).filter (fun f0 => φ f0 = τ)
  have hF_le_one : F.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro f₁ hf₁ f₂ hf₂
    have hφ1 : φ f₁ = τ := (Finset.mem_filter.mp hf₁).2
    have hφ2 : φ f₂ = τ := (Finset.mem_filter.mp hf₂).2
    funext z0
    let inst₁ : FuncCompInst 1 m (hybarNs 1 B) :=
      ⟨z0, w0, fun ℓ => (show 0 = ℓ.val by omega) ▸ f₁⟩
    let inst₂ : FuncCompInst 1 m (hybarNs 1 B) :=
      ⟨z0, w0, fun ℓ => (show 0 = ℓ.val by omega) ▸ f₂⟩
    have heval_eq : H.eval inst₁.toCtx inst₁.w = H.eval inst₂.toCtx inst₂.w := by
      unfold HybARProtocol.eval
      have hstep : ∀ (inst : FuncCompInst 1 m (hybarNs 1 B)),
          (H.runPrefix inst.toCtx w0 1 (le_refl 1)).2 =
            H.updateQ ⟨0, by decide⟩ (H.initQ w0)
              (fun j => H.msgToQ ⟨0, by decide⟩ j (H.initCtx j (inst.toCtx j)) (H.initQ w0)) := by
        intro inst
        simp [HybARProtocol.runPrefix, StepKind.R]
      change H.readout (H.runPrefix inst₁.toCtx w0 1 (le_refl 1)).2 =
        H.readout (H.runPrefix inst₂.toCtx w0 1 (le_refl 1)).2
      rw [hstep inst₁, hstep inst₂]
      congr 2
      funext j
      fin_cases j
      · rfl
      · exact hφ1.trans hφ2.symm
    have h1 := hsolves inst₁
    have h2 := hsolves inst₂
    have ha1 : inst₁.answer (le_refl 1) = f₁ z0 := rfl
    have ha2 : inst₂.answer (le_refl 1) = f₂ z0 := rfl
    rw [ha1] at h1
    rw [ha2] at h2
    rw [← h1, heval_eq, h2]
  have hcardG : (Finset.univ : Finset G).card = m ^ m := by
    simp [G, Fintype.card_fin]
  rw [hcardG] at hτ
  have hle : m ^ m ≤ 2 ^ (2 * B) := by
    calc m ^ m ≤ 2 ^ (2 * B) * F.card := hτ
      _ ≤ 2 ^ (2 * B) * 1 := Nat.mul_le_mul_left _ hF_le_one
      _ = 2 ^ (2 * B) := Nat.mul_one _
  have hlt : 2 ^ (2 * B) < m ^ m := by
    calc 2 ^ (2 * B) < 2 ^ m := Nat.pow_lt_pow_right (by decide) hm_gt
      _ ≤ m ^ m := Nat.pow_le_pow_left hm2 m
  omega

/-! ### 2. Causal Suffix Locality & Prefix/Suffix Decomposition of `T-FuncComp` -/

/-- Causal suffix locality: in `HybARProtocol`, player `i₀`'s context state after `n` epochs
depends only on context inputs `x j` with `i₀.val ≤ j.val` (and never on `w`). -/
theorem hybar_ctx_locality {P B : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {σ : Schedule}
    (H : HybARProtocol P CtxIn QIn Out tokCount σ B)
    (x₁ x₂ : (i : Fin P) → CtxIn i) (w₁ w₂ : QIn) :
    ∀ (n : ℕ) (hn : n ≤ σ.length) (i₀ : Fin P),
      (∀ j : Fin P, i₀.val ≤ j.val → x₁ j = x₂ j) →
      (H.runPrefix x₁ w₁ n hn).1 i₀ = (H.runPrefix x₂ w₂ n hn).1 i₀ := by
  intro n
  induction n with
  | zero =>
    intro _ i₀ hagree
    dsimp only [HybARProtocol.runPrefix]
    rw [hagree i₀ (le_refl _)]
  | succ n ih =>
    intro hn i₀ hagree
    have hn' : n ≤ σ.length := Nat.le_of_succ_le hn
    simp only [HybARProtocol.runPrefix]
    split_ifs with hr
    · dsimp only
      have hi₀ := ih hn' i₀ hagree
      rw [hi₀]
      congr 1
      funext j hij
      have hj := ih hn' j (fun k hjk => hagree k (le_trans (Nat.le_of_lt hij) hjk))
      rw [hj]
    · exact ih hn' i₀ hagree

abbrev FcFun (T B j : ℕ) : Type :=
  Fin (funcCompDom (hybarM T B) (hybarNs T B) j) → Fin (funcCompDom (hybarM T B) (hybarNs T B) j)

/-- `k`-function prefix `(z₀, zf₀, ..., zf_{k-1})` of a `T-FuncComp` instance (`1 ≤ k ≤ T - 1`). -/
abbrev FcPre (T B k : ℕ) : Type :=
  Fin (funcCompDom (hybarM T B) (hybarNs T B) 0) × ((j : Fin k) → FcFun T B j.val)

/-- `r`-function suffix `(zf_k, ..., zf_{k+r-1})` of a `T-FuncComp` instance (`k + r = T`). -/
abbrev FcSuf (T B k r : ℕ) : Type := (u : Fin r) → FcFun T B (k + u.val)

/-- First `p` gating coordinates `(w₀, ..., w_{p-1})` matching `FcPre T B (p + 1)`. -/
abbrev FcWPre (T B p : ℕ) : Type := (j : Fin p) → Fin (hybarNs T B j.val)

/-- Transport a function `FcFun T B j₁` across an index equality `j₁ = j₂`. -/
def fcFunCast {T B j₁ j₂ : ℕ} (h : j₁ = j₂) (g : FcFun T B j₁) : FcFun T B j₂ :=
  h ▸ g

theorem fcFunCast_comp {T B j₁ j₂ j₃ : ℕ} (h1 : j₁ = j₂) (h2 : j₂ = j₃) (g : FcFun T B j₁) :
    fcFunCast h2 (fcFunCast h1 g) = fcFunCast (h1.trans h2) g := by
  subst h1; subst h2; rfl

theorem fcFunCast_eq_of_idx {T B : ℕ} {ι : Type*} (f : ι → ℕ) (F : (u : ι) → FcFun T B (f u))
    {u₁ u₂ : ι} (hu : u₁ = u₂) {d : ℕ} (h1 : f u₁ = d) (h2 : f u₂ = d) :
    fcFunCast h1 (F u₁) = fcFunCast h2 (F u₂) := by
  subst hu; rfl

/-- Append one function `g : FcFun T B k` to a `k`-function prefix `a : FcPre T B k`. -/
def snocFcPre {T B k : ℕ} (a : FcPre T B k) (g : FcFun T B k) : FcPre T B (k + 1) :=
  (a.1, fun j => if hj : j.val < k then a.2 ⟨j.val, hj⟩ else fcFunCast (by omega) g)

/-- Drop the last function from a `(k + 1)`-function prefix. -/
def dropLastFcPre {T B k : ℕ} (a : FcPre T B (k + 1)) : FcPre T B k :=
  (a.1, fun j => a.2 j.castSucc)

theorem dropLastFcPre_snocFcPre {T B k : ℕ} (a : FcPre T B k) (g : FcFun T B k) :
    dropLastFcPre (snocFcPre a g) = a := by
  rcases a with ⟨z0, fs⟩
  ext
  · rfl
  · simp [dropLastFcPre, snocFcPre]

/-- Append one gating coordinate `wn : Fin (hybarNs T B p)` to `wp : FcWPre T B p`. -/
def snocFcWPre {T B p : ℕ} (wp : FcWPre T B p)
    (wn : Fin (hybarNs T B p)) : FcWPre T B (p + 1) :=
  fun j =>
    if hj : j.val < p then wp ⟨j.val, hj⟩
    else (show p = j.val by omega) ▸ wn

/-- Evaluate a `(p + 1)`-function prefix `a` and `p` gating coordinates `wp` at layer `p`. -/
def evalFcPre {T B : ℕ} :
    (p : ℕ) → FcPre T B (p + 1) → FcWPre T B p →
    Fin (funcCompDom (hybarM T B) (hybarNs T B) p)
  | 0, a, _ => a.2 ⟨0, by decide⟩ a.1
  | p + 1, a, wp =>
    let prev := evalFcPre p (dropLastFcPre a) (fun j => wp j.castSucc)
    a.2 ⟨p + 1, Nat.lt_succ_self (p + 1)⟩ (mixedRadixIdx p (wp ⟨p, Nat.lt_succ_self p⟩) prev)

theorem evalFcPre_snoc {T B p : ℕ}
    (a : FcPre T B (p + 1)) (wp : FcWPre T B p) (wn : Fin (hybarNs T B p)) (g : FcFun T B (p + 1)) :
    evalFcPre (p + 1) (snocFcPre a g) (snocFcWPre wp wn) =
      g (mixedRadixIdx p wn (evalFcPre p a wp)) := by
  dsimp only [evalFcPre]
  have hdrop : dropLastFcPre (snocFcPre a g) = a := dropLastFcPre_snocFcPre a g
  have hwp : (fun j : Fin p => snocFcWPre wp wn j.castSucc) = wp := by
    funext j
    simp [snocFcWPre, j.isLt]
  have hwn : snocFcWPre wp wn ⟨p, Nat.lt_succ_self p⟩ = wn := by
    simp [snocFcWPre]
  have hg : (snocFcPre a g).2 ⟨p + 1, Nat.lt_succ_self (p + 1)⟩ = g := by
    simp [snocFcPre, fcFunCast]
  rw [hdrop, hwp, hwn, hg]

theorem mixedRadixIdx_injective {m : ℕ} {ns : ℕ → ℕ} (j : ℕ) :
    Function.Injective (fun p : Fin (ns j) × Fin (funcCompDom m ns j) => mixedRadixIdx j p.1 p.2) := by
  intro ⟨w₁, i₁⟩ ⟨w₂, i₂⟩ heq
  have hval : w₁.val * funcCompDom m ns j + i₁.val = w₂.val * funcCompDom m ns j + i₂.val :=
    congrArg Fin.val heq
  have hpos : 0 < funcCompDom m ns j := Nat.lt_of_le_of_lt (Nat.zero_le i₁.val) i₁.isLt
  have hw : w₁.val = w₂.val := by
    have h1 := congrArg (· / funcCompDom m ns j) hval
    rw [mul_comm w₁.val, mul_comm w₂.val, Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt i₁.isLt, Nat.div_eq_of_lt i₂.isLt, Nat.add_zero, Nat.add_zero] at h1
    exact h1
  have hi : i₁.val = i₂.val := by rw [hw] at hval; omega
  exact Prod.ext (Fin.ext hw) (Fin.ext hi)

/-- Glue a `k`-function prefix `a`, an `r`-function suffix `y` (`k + r = T`), and query `w`
into a full `FuncCompInst T (hybarM T B) (hybarNs T B)`. -/
def glueFcInst {T B k r : ℕ} (hkr : k + r = T)
    (a : FcPre T B k) (y : FcSuf T B k r) (w : FuncCompQIn T (hybarNs T B)) :
    FuncCompInst T (hybarM T B) (hybarNs T B) where
  z0 := a.1
  w := w
  zf ℓ :=
    if hℓ : ℓ.val < k then a.2 ⟨ℓ.val, hℓ⟩
    else fcFunCast (by dsimp only; omega) (y ⟨ℓ.val - k, by omega⟩)

/-- Glue `a` and `y` directly into the `HybAR` context input `(i : Fin (T + 1)) → FuncCompCtxIn ... i`. -/
def glueFcCtx {T B k r : ℕ} (hkr : k + r = T)
    (a : FcPre T B k) (y : FcSuf T B k r) :
    (i : Fin (T + 1)) → FuncCompCtxIn T (hybarM T B) (hybarNs T B) i :=
  fun i =>
    match i with
    | ⟨0, _⟩ => a.1
    | ⟨ℓ + 1, hℓ⟩ =>
      if hlt : ℓ < k then a.2 ⟨ℓ, hlt⟩
      else fcFunCast (by dsimp only; omega) (y ⟨ℓ - k, by omega⟩)

theorem glueFcInst_toCtx {T B k r : ℕ} (hkr : k + r = T)
    (a : FcPre T B k) (y : FcSuf T B k r) (w : FuncCompQIn T (hybarNs T B)) :
    (glueFcInst hkr a y w).toCtx = glueFcCtx hkr a y := by
  funext i
  cases i with
  | mk iv hiv =>
    cases iv with
    | zero => rfl
    | succ ℓ => rfl

/-- Split `FcSuf T B k (r + 1)` into head `FcFun T B k` and tail `FcSuf T B (k + 1) r`. -/
def fcSufSplitEquiv (T B k r : ℕ) : FcSuf T B k (r + 1) ≃ FcFun T B k × FcSuf T B (k + 1) r where
  toFun y := (y 0, fun u => fcFunCast (by simp only [Fin.val_succ]; omega) (y u.succ))
  invFun p := fun u =>
    if hu : u.val = 0 then fcFunCast (by omega) p.1
    else fcFunCast (by dsimp only; omega) (p.2 ⟨u.val - 1, by omega⟩)
  left_inv y := by
    funext u
    by_cases hu : u.val = 0
    · simp only [hu, ↓reduceDIte]
      have hu0 : u = 0 := Fin.ext hu
      subst hu0
      rfl
    · simp only [hu, ↓reduceDIte]
      rw [fcFunCast_comp]
      have hsucc : (⟨u.val - 1, by omega⟩ : Fin r).succ = u := Fin.ext (by simp; omega)
      exact fcFunCast_eq_of_idx (fun v : Fin (r + 1) => k + v.val) y hsucc _ rfl
  right_inv p := by
    rcases p with ⟨g, z⟩
    refine Prod.ext (by simp [fcFunCast]) ?_
    funext u
    have hne : u.succ.val ≠ 0 := Nat.succ_ne_zero u.val
    simp only [hne, ↓reduceDIte]
    rw [fcFunCast_comp]
    have hsub : (⟨u.succ.val - 1, by omega⟩ : Fin r) = u := Fin.ext (by simp)
    exact fcFunCast_eq_of_idx (fun v : Fin r => k + 1 + v.val) z hsub _ rfl

theorem glueFcCtx_snoc {T B k r : ℕ} (hkr : k + (r + 1) = T) (hkr' : (k + 1) + r = T)
    (a : FcPre T B k) (g : FcFun T B k) (z : FcSuf T B (k + 1) r) :
    glueFcCtx hkr' (snocFcPre a g) z =
      glueFcCtx hkr a ((fcSufSplitEquiv T B k r).symm (g, z)) := by
  funext i
  cases i with
  | mk iv hiv =>
    cases iv with
    | zero => rfl
    | succ ℓ =>
      dsimp only [glueFcCtx, snocFcPre, fcSufSplitEquiv, Equiv.coe_fn_symm_mk]
      by_cases hlt : ℓ < k
      · have hlt1 : ℓ < k + 1 := by omega
        simp only [hlt, hlt1, ↓reduceDIte]
        rfl
      · by_cases heq : ℓ = k
        · subst heq
          have hlt1 : ℓ < ℓ + 1 := Nat.lt_succ_self ℓ
          simp only [hlt, hlt1, ↓reduceDIte, Nat.sub_self]
          rw [fcFunCast_comp]
        · have hnot1 : ¬ ℓ < k + 1 := by omega
          have hne0 : ℓ - k ≠ 0 := by omega
          simp only [hlt, hnot1, hne0, ↓reduceDIte]
          rw [fcFunCast_comp]
          have hidx : (⟨ℓ - (k + 1), by omega⟩ : Fin r) = ⟨ℓ - k - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          exact fcFunCast_eq_of_idx (fun v : Fin r => k + 1 + v.val) z hidx _ _

theorem glueFcInst_evalLayer_prefix {T B p r : ℕ} (hkr : (p + 1) + r = T)
    (a : FcPre T B (p + 1)) (y : FcSuf T B (p + 1) r) (w : FuncCompQIn T (hybarNs T B)) :
    (glueFcInst hkr a y w).evalLayer p (by omega) =
      evalFcPre p a (fun j => w ⟨j.val, by omega⟩) := by
  induction p generalizing r with
  | zero =>
    dsimp only [FuncCompInst.evalLayer, evalFcPre, glueFcInst]
    simp
  | succ p ih =>
    dsimp only [FuncCompInst.evalLayer, evalFcPre]
    have hzf : (glueFcInst hkr a y w).zf ⟨p + 1, by omega⟩ = a.2 ⟨p + 1, Nat.lt_succ_self _⟩ := by
      simp [glueFcInst]
    rw [hzf]
    have hprev := ih (r := r + 1) (by omega) (dropLastFcPre a)
      ((fcSufSplitEquiv T B (p + 1) r).symm (a.2 ⟨p + 1, Nat.lt_succ_self _⟩, y))
    have hsame_layers :
        ∀ (ℓ : ℕ) (hℓ : ℓ ≤ p),
          (glueFcInst hkr a y w).evalLayer ℓ (by omega) =
          (glueFcInst (k := p + 1) (r := r + 1) (by omega) (dropLastFcPre a)
            ((fcSufSplitEquiv T B (p + 1) r).symm (a.2 ⟨p + 1, Nat.lt_succ_self _⟩, y)) w).evalLayer
            ℓ (by omega) := by
      intro ℓ
      induction ℓ with
      | zero =>
        intro _
        simp only [FuncCompInst.evalLayer, glueFcInst, dropLastFcPre, Nat.zero_lt_succ, ↓reduceDIte]
        rfl
      | succ ℓ' ihℓ =>
        intro hℓ'
        dsimp only [FuncCompInst.evalLayer]
        have h1 : (glueFcInst hkr a y w).zf ⟨ℓ' + 1, by omega⟩ = a.2 ⟨ℓ' + 1, by omega⟩ := by
          dsimp only [glueFcInst]
          have hlt1 : ℓ' + 1 < p + 2 := by omega
          simp only [hlt1, ↓reduceDIte]
        have h2 : (glueFcInst (k := p + 1) (r := r + 1) (by omega) (dropLastFcPre a)
            ((fcSufSplitEquiv T B (p + 1) r).symm (a.2 ⟨p + 1, Nat.lt_succ_self _⟩, y)) w).zf
            ⟨ℓ' + 1, by omega⟩ = a.2 ⟨ℓ' + 1, by omega⟩ := by
          dsimp only [glueFcInst, dropLastFcPre]
          have hlt : ℓ' + 1 < p + 1 := by omega
          simp only [hlt, ↓reduceDIte]
          rfl
        rw [h1, h2, ihℓ (Nat.le_of_succ_le hℓ')]
        rfl
    rw [hsame_layers p (le_refl p), hprev]
    rfl

theorem glueFcInst_last_answer {p B : ℕ} (hkr : (p + 1) + 1 = p + 2)
    (a : FcPre (p + 2) B (p + 1)) (y : FcSuf (p + 2) B (p + 1) 1)
    (w : FuncCompQIn (p + 2) (hybarNs (p + 2) B)) :
    (glueFcInst hkr a y w).answer (by omega) =
      (y 0) (mixedRadixIdx p (w ⟨p, by omega⟩) (evalFcPre p a (fun j => w ⟨j.val, by omega⟩))) := by
  unfold FuncCompInst.answer
  change (glueFcInst hkr a y w).evalLayer (p + 1) (by omega) = _
  dsimp only [FuncCompInst.evalLayer]
  have hzf : (glueFcInst hkr a y w).zf ⟨p + 1, by omega⟩ = y 0 := by
    dsimp only [glueFcInst]
    have hnot : ¬ p + 1 < p + 1 := Nat.lt_irrefl _
    simp only [hnot, ↓reduceDIte]
    have h0 : (⟨p + 1 - (p + 1), by omega⟩ : Fin 1) = 0 := Fin.ext (by simp)
    exact fcFunCast_eq_of_idx (fun u : Fin 1 => p + 1 + u.val) y h0 _ rfl
  rw [hzf, glueFcInst_evalLayer_prefix hkr a y w]
  rfl

/-! ### 3. Box Product, Iterative Transcript Fixing & `k = 1` Base Case -/

/-- Cartesian product box `P₀ × ∏_{j < k} P_f j ⊆ FcPre T B k`. -/
def fcBox {T B k : ℕ} (P₀ : Finset (Fin (funcCompDom (hybarM T B) (hybarNs T B) 0)))
    (P_f : (j : Fin k) → Finset (FcFun T B j.val)) : Finset (FcPre T B k) :=
  P₀ ×ˢ Fintype.piFinset P_f

theorem mem_fcBox {T B k : ℕ} {P₀ : Finset (Fin (funcCompDom (hybarM T B) (hybarNs T B) 0))}
    {P_f : (j : Fin k) → Finset (FcFun T B j.val)} {a : FcPre T B k} :
    a ∈ fcBox P₀ P_f ↔ a.1 ∈ P₀ ∧ ∀ j : Fin k, a.2 j ∈ P_f j := by
  simp [fcBox, Finset.mem_product, Fintype.mem_piFinset]

theorem card_fcBox_le {T B k : ℕ}
    {P₀ : Finset (Fin (funcCompDom (hybarM T B) (hybarNs T B) 0))}
    {P_f : (j : Fin k) → Finset (FcFun T B j.val)}
    (hP₀ : P₀.card ≤ hybarX T B 0)
    (hPf : ∀ j : Fin k, (P_f j).card ≤ hybarX T B (j.val + 1)) :
    (fcBox P₀ P_f).card ≤ ∏ r ∈ Finset.range (k + 1), hybarX T B r := by
  unfold fcBox
  rw [Finset.card_product, Fintype.card_piFinset]
  have hprod : ∏ j : Fin k, (P_f j).card ≤ ∏ j : Fin k, hybarX T B (j.val + 1) :=
    Finset.prod_le_prod (fun j _ => hPf j)
  have hshift : hybarX T B 0 * ∏ j : Fin k, hybarX T B (j.val + 1) =
      ∏ r ∈ Finset.range (k + 1), hybarX T B r := by
    rw [Finset.prod_range_succ']
    rw [Fin.prod_univ_eq_prod_range (fun j => hybarX T B (j + 1)) k, mul_comm]
  calc P₀.card * ∏ j : Fin k, (P_f j).card
      ≤ hybarX T B 0 * ∏ j : Fin k, hybarX T B (j.val + 1) := Nat.mul_le_mul hP₀ hprod
    _ = ∏ r ∈ Finset.range (k + 1), hybarX T B r := hshift

/-- Greedily select `n` good functions `gs : List (Fin D → Fin D)` inside a large ambient set `G' ⊆ univ`
when `|Bad gs| < |G'|` at every step `gs.length < n`. -/
theorem greedy_select_list {G : Type*} [Fintype G] [DecidableEq G]
    (G' : Finset G) (Bad : List G → Finset G) (n : ℕ)
    (hBad : ∀ gs : List G, gs.length < n → (Bad gs).card < G'.card) :
    ∃ gs : List G,
      gs.length = n ∧
      (∀ g ∈ gs, g ∈ G') ∧
      (∀ (i : ℕ) (hi : i < gs.length), gs[i] ∉ Bad (gs.take i)) := by
  induction n with
  | zero => exact ⟨[], rfl, by simp, fun i hi => by simp at hi⟩
  | succ n ih =>
    rcases ih (fun gs hgs => hBad gs (Nat.lt_succ_of_lt hgs)) with ⟨gs, hlen, hmem, hgood⟩
    have hlt : (Bad gs).card < G'.card := hBad gs (by omega)
    have hne : (G' \ Bad gs).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : G' ⊆ Bad gs := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    rcases hne with ⟨g, hg⟩
    rcases Finset.mem_sdiff.mp hg with ⟨hgG', hgNotBad⟩
    refine ⟨gs ++ [g], by simp [hlen], ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hmem x h1
      · have : x = g := by simpa using h2
        rw [this]; exact hgG'
    · intro i hi
      have hlen' : (gs ++ [g]).length = n + 1 := by simp [hlen]
      by_cases hilt : i < n
      · have hi_gs : i < gs.length := by omega
        rw [List.getElem_append_left hi_gs, List.take_append_of_le_length (Nat.le_of_lt hi_gs)]
        exact hgood i hi_gs
      · have hieq : i = gs.length := by omega
        subst hieq
        have hget : (gs ++ [g])[gs.length]'(by simp) = g := by simp
        have htake : (gs ++ [g]).take gs.length = gs := by simp
        simpa [hget, htake] using hgNotBad

/-! ### 4. All-Refresh `HybAR` Step Lemmas, Cardinality Helpers & `p = 0` (`l = 2`) Base Case -/

theorem card_funcCompQIn (T B : ℕ) :
    Fintype.card (FuncCompQIn T (hybarNs T B)) = ∏ j ∈ Finset.range (T - 1), hybarNs T B j := by
  unfold FuncCompQIn
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Fin.prod_univ_eq_prod_range (fun j => hybarNs T B j) (T - 1)

theorem card_funcCompQIn_pow (T B : ℕ) :
    Fintype.card (FuncCompQIn T (hybarNs T B)) = 2 ^ hybarSumEn T B := by
  rw [card_funcCompQIn, prod_hybarNs_range]
  rfl

theorem hybar_allR_step_ctx {P T B : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ}
    (H : HybARProtocol P CtxIn QIn Out tokCount (List.replicate T StepKind.R) B)
    (x : (i : Fin P) → CtxIn i) (w : QIn)
    (n : ℕ) (hn : n + 1 ≤ (List.replicate T StepKind.R).length) (i : Fin P) :
    (H.runPrefix x w (n + 1) hn).1 i =
      H.updateCtx ⟨n, hn⟩ i ((H.runPrefix x w n (Nat.le_of_succ_le hn)).1 i)
        (fun j hij => H.msgCtx ⟨n, hn⟩ i j hij
          ((H.runPrefix x w n (Nat.le_of_succ_le hn)).1 j)
          ((H.runPrefix x w n (Nat.le_of_succ_le hn)).1 i)) := by
  have hR : ((List.replicate T StepKind.R).get ⟨n, hn⟩).isRefresh = true := by simp [StepKind.R]
  simp only [HybARProtocol.runPrefix, hR, ↓reduceIte]

theorem hybar_allR_step_Q {P T B : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ}
    (H : HybARProtocol P CtxIn QIn Out tokCount (List.replicate T StepKind.R) B)
    (x : (i : Fin P) → CtxIn i) (w : QIn)
    (n : ℕ) (hn : n + 1 ≤ (List.replicate T StepKind.R).length) :
    (H.runPrefix x w (n + 1) hn).2 =
      H.updateQ ⟨n, hn⟩ (H.runPrefix x w n (Nat.le_of_succ_le hn)).2
        (fun j => H.msgToQ ⟨n, hn⟩ j ((H.runPrefix x w n (Nat.le_of_succ_le hn)).1 j)
          (H.runPrefix x w n (Nat.le_of_succ_le hn)).2) := by
  have hR : ((List.replicate T StepKind.R).get ⟨n, hn⟩).isRefresh = true := by simp [StepKind.R]
  simp only [HybARProtocol.runPrefix, hR, ↓reduceIte]

/-- Finset-indexed bit-vector pigeonhole: fixing `|S|` messages of `b` bits loses `≤ 2^(|S| · b)`. -/
theorem pigeonhole_finset_bit_fiber {α ι : Type*} [DecidableEq ι]
    (U : Finset α) (S : Finset ι) (b : ℕ) (φ : α → (u : S) → (Fin b → Bool)) :
    ∃ τ : (u : S) → (Fin b → Bool),
      U.card ≤ 2 ^ (S.card * b) * (U.filter (fun a => φ a = τ)).card := by
  rcases pigeonhole_indexed_bit_fiber U b φ with ⟨τ, hτ⟩
  exact ⟨τ, by simpa [Fintype.card_coe] using hτ⟩

/-- Level-`p` (`k = p + 1`, `l = p + 2`, `p + 1 + r = T`, `1 ≤ r`) `HybAR` Indistinguishable
Decomposition invariant. -/
def HybARIDInvariant (T B : ℕ)
    (H : HybARProtocol (T + 1) (FuncCompCtxIn T (hybarM T B) (hybarNs T B))
      (FuncCompQIn T (hybarNs T B)) (Fin (funcCompDom (hybarM T B) (hybarNs T B) (T - 1)))
      (funcCompTokCount T (hybarM T B) (hybarNs T B)) (List.replicate T StepKind.R) B)
    (p r : ℕ) (hpr : (p + 1) + r = T) : Prop :=
  ∃ (P₀ : Finset (Fin (funcCompDom (hybarM T B) (hybarNs T B) 0)))
    (P_f : (j : Fin (p + 1)) → Finset (FcFun T B j.val))
    (B_set : Finset (FcPre T B (p + 1) × FcWPre T B p))
    (Y : Finset (FcSuf T B (p + 1) r)),
    P₀.card ≤ hybarX T B 0 ∧
    (∀ j : Fin (p + 1), (P_f j).card ≤ hybarX T B (j.val + 1)) ∧
    (∀ q ∈ B_set, q.1 ∈ fcBox P₀ P_f) ∧
    hybarTheta T B (p + 1) ≤ B_set.card ∧
    Set.InjOn (fun q : FcPre T B (p + 1) × FcWPre T B p => evalFcPre p q.1 q.2) (B_set : Set _) ∧
    Fintype.card (FcSuf T B (p + 1) r) ≤ hybarDelta T B (p + 2) * Y.card ∧
    (∀ a ∈ fcBox P₀ P_f, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ∀ (i : Fin (T + 1)), i.val ≤ p + 1 →
      ∀ w : FuncCompQIn T (hybarNs T B),
        (H.runPrefix (glueFcCtx hpr a y₁) w (p + 1) (by simp; omega)).1 i =
        (H.runPrefix (glueFcCtx hpr a y₂) w (p + 1) (by simp; omega)).1 i) ∧
    (∀ a₁ ∈ fcBox P₀ P_f, ∀ a₂ ∈ fcBox P₀ P_f, dropLastFcPre a₁ = dropLastFcPre a₂ →
      ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ∀ w : FuncCompQIn T (hybarNs T B),
        (H.runPrefix (glueFcCtx hpr a₁ y₁) w (p + 1) (by simp; omega)).2 =
        (H.runPrefix (glueFcCtx hpr a₂ y₂) w (p + 1) (by simp; omega)).2)

/-- Base case `p = 0` (`l = 2`, `1 + (T - 1) = T`) of the `HybAR` Indistinguishable Decomposition. -/
theorem hybar_id_base (T B : ℕ) (hT : 2 ≤ T) (hB : 1 ≤ B)
    (H : HybARProtocol (T + 1) (FuncCompCtxIn T (hybarM T B) (hybarNs T B))
      (FuncCompQIn T (hybarNs T B)) (Fin (funcCompDom (hybarM T B) (hybarNs T B) (T - 1)))
      (funcCompTokCount T (hybarM T B) (hybarNs T B)) (List.replicate T StepKind.R) B) :
    HybARIDInvariant T B H 0 (T - 1) (by omega) := by
  classical
  have hpr : (0 + 1) + (T - 1) = T := by omega
  let m := hybarM T B
  let G₀ := FcFun T B 0
  let W := FuncCompQIn T (hybarNs T B)
  -- Step 1: Pick `P₀ ⊆ Fin m` of exact cardinality `x₀ = hybarX T B 0`
  have hx0_le_m : hybarX T B 0 ≤ m := by
    unfold hybarX m hybarM
    refine Nat.pow_le_pow_right (by decide) ?_
    have hdom := hybar_dom_bound T B 1 hT (le_refl 1) hT
    have hEm : hybarEN T B 0 = hybarEm T B := by simp [hybarEN]
    have h0 : hybarEx T B 0 ≤ ∑ r ∈ Finset.range (1 + 1), hybarEx T B r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rw [hEm] at hdom
    omega
  have hm_pos : 1 ≤ m := by
    have : 1 ≤ hybarX T B 0 := Nat.one_le_pow _ _ (by decide)
    omega
  let P₀ : Finset (Fin (funcCompDom (hybarM T B) (hybarNs T B) 0)) :=
    (Finset.range (hybarX T B 0)).attach.image
      (fun u => ⟨u.1, lt_of_lt_of_le (Finset.mem_range.mp u.2) hx0_le_m⟩)
  have hP₀_card : P₀.card = hybarX T B 0 := by
    unfold P₀
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      apply Subtype.ext
      exact congrArg Fin.val hab
  -- Step 2: Fix `msgToQ 0 1 (initCtx 1 g) (initQ w)` on `G₀` for all `w : W`
  let φQ1 : G₀ → W → (Fin (2 * B) → Bool) := fun g w =>
    H.msgToQ ⟨0, by simp; omega⟩ ⟨1, by omega⟩ (H.initCtx ⟨1, by omega⟩ g) (H.initQ w)
  rcases pigeonhole_indexed_bit_fiber (Finset.univ : Finset G₀) (2 * B) φQ1 with ⟨τQ1, hτQ1⟩
  let G₀' : Finset G₀ := (Finset.univ : Finset G₀).filter (fun g => φQ1 g = τQ1)
  -- Step 3: Greedily select `x₁` functions in `G₀'` avoiding bad collisions on `P₀`
  let k₁ : ℕ := hybarX T B 0 / 8 ^ T
  have hk₁_prop := hybar_theta_init T B hT
  have hBad_lt : ∀ gs : List G₀, gs.length < hybarX T B 1 →
      ((Finset.univ : Finset G₀).filter
        (fun g => (P₀.image g \ imageUnion P₀ gs).card < k₁)).card < G₀'.card := by
    intro gs hgs
    let Δ₀ : ℕ := 2 ^ (2 * B * 2 ^ hybarSumEn T B)
    have hΔ₀_ge2 : 2 ≤ Δ₀ := by
      have h1 : 1 ≤ 2 * B * 2 ^ hybarSumEn T B := by
        have hp : 1 ≤ 2 ^ hybarSumEn T B := Nat.one_le_pow _ _ (by decide)
        nlinarith
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (2 * B * 2 ^ hybarSumEn T B) := Nat.pow_le_pow_right (by decide) h1
    have hΔ₀_sq : Δ₀ ^ 2 ≤ 2 ^ P₀.card := by
      rw [hP₀_card]
      have hbits := hybar_init_bits_Q1 T B hT
      unfold Δ₀
      rw [← pow_mul]
      refine Nat.pow_le_pow_right (by decide) ?_
      linarith
    have hroot : m ^ k₁ ≤ (2 ^ (hybarEK T B / 4)) ^ P₀.card := by
      rw [hP₀_card]
      unfold m hybarM
      rw [← pow_mul, ← pow_mul]
      refine Nat.pow_le_pow_right (by decide) ?_
      have hN4 := hybar_N_four_le T B 0 (by omega) (by omega)
      have hEm : hybarEN T B 0 = hybarEm T B := by simp [hybarEN]
      rw [hEm] at hN4
      have hEK4 := hybarEK_eq_four_mul T B
      have h4mul : 4 * (hybarEm T B * k₁) ≤ 4 * ((hybarEK T B / 4) * hybarX T B 0) := by
        calc 4 * (hybarEm T B * k₁)
            = (4 * hybarEm T B) * k₁ := by ring
          _ ≤ (hybarEK T B * 8 ^ T) * k₁ := Nat.mul_le_mul_right _ hN4
          _ = hybarEK T B * (8 ^ T * k₁) := by ring
          _ = hybarEK T B * hybarX T B 0 := by rw [hk₁_prop.2]
          _ = 4 * ((hybarEK T B / 4) * hybarX T B 0) := by
              conv_lhs => rw [hEK4]
              ring
      omega
    have hdom : 2 * 2 ^ (hybarEK T B / 4) * ((imageUnion P₀ gs).card + k₁) ≤ m := by
      have hiu : (imageUnion P₀ gs).card ≤ hybarX T B 1 * hybarX T B 0 := by
        calc (imageUnion P₀ gs).card ≤ gs.length * P₀.card := card_imageUnion_le P₀ gs
          _ ≤ hybarX T B 1 * hybarX T B 0 := by rw [hP₀_card]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hgs)
      have hk1_le : k₁ ≤ hybarX T B 1 * hybarX T B 0 := by
        have h1 : k₁ ≤ hybarX T B 0 := Nat.div_le_self _ _
        have h2 : 1 ≤ hybarX T B 1 := Nat.one_le_pow _ _ (by decide)
        nlinarith
      have hdom_exp := hybar_dom_bound T B 1 hT (le_refl 1) hT
      have hEm : hybarEN T B 0 = hybarEm T B := by simp [hybarEN]
      rw [hEm] at hdom_exp
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self, zero_add, add_zero] at hdom_exp
      unfold m hybarM
      calc 2 * 2 ^ (hybarEK T B / 4) * ((imageUnion P₀ gs).card + k₁)
          ≤ 2 * 2 ^ (hybarEK T B / 4) * (2 * (hybarX T B 1 * hybarX T B 0)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (hybarEK T B / 4 + (hybarEx T B 0 + hybarEx T B 1) + 2) := by
            unfold hybarX; rw [pow_add, pow_add, pow_add]; ring
        _ ≤ 2 ^ hybarEm T B := Nat.pow_le_pow_right (by decide) (by omega)
    have hbad_bound := card_bad_image_avoid_root (D := m) (k := k₁) (M_root := 2 ^ (hybarEK T B / 4))
      (Δ := Δ₀) hm_pos (le_trans (Nat.div_le_self _ _) hx0_le_m) P₀ (imageUnion P₀ gs)
      hroot hdom hΔ₀_sq
    have hG₀'_ge : Fintype.card G₀ ≤ Δ₀ * G₀'.card := by
      have hcardW := card_funcCompQIn_pow T B
      have huniv : (Finset.univ : Finset G₀).card = Fintype.card G₀ := Finset.card_univ
      rw [huniv, hcardW, mul_comm (2 ^ hybarSumEn T B) (2 * B)] at hτQ1
      exact hτQ1
    have hbad_pos_or : Δ₀ ^ 2 * ((Finset.univ : Finset G₀).filter
        (fun g => (P₀.image g \ imageUnion P₀ gs).card < k₁)).card ≤ Δ₀ * G₀'.card :=
      le_trans hbad_bound hG₀'_ge
    have hΔ₀_pos : 0 < Δ₀ := by omega
    have hmul_lt : Δ₀ * ((Finset.univ : Finset G₀).filter
        (fun g => (P₀.image g \ imageUnion P₀ gs).card < k₁)).card ≤ G₀'.card := by
      have hsq : Δ₀ * (Δ₀ * ((Finset.univ : Finset G₀).filter
          (fun g => (P₀.image g \ imageUnion P₀ gs).card < k₁)).card) ≤ Δ₀ * G₀'.card := by
        simpa [sq, mul_assoc] using hbad_pos_or
      exact Nat.le_of_mul_le_mul_left hsq hΔ₀_pos
    have hG₀'_pos : 0 < G₀'.card := by
      have hGpos : 0 < Fintype.card G₀ := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hm_pos⟩⟩
      by_contra h0; have : G₀'.card = 0 := by omega
      rw [this, Nat.mul_zero] at hG₀'_ge; omega
    by_cases hB0 : ((Finset.univ : Finset G₀).filter
        (fun g => (P₀.image g \ imageUnion P₀ gs).card < k₁)).card = 0
    · omega
    · nlinarith
  rcases greedy_select_list G₀'
      (fun gs => (Finset.univ : Finset G₀).filter (fun g => (P₀.image g \ imageUnion P₀ gs).card < k₁))
      (hybarX T B 1) hBad_lt with ⟨gs, hgs_len, hgs_G₀', hgs_good⟩
  -- Step 4: Extract lifted block `A_lift ⊆ P₀ × gs` with pairwise distinct `g z₀`
  have hfresh : ∀ (i : ℕ) (hi : i < gs.length),
      k₁ ≤ ((P₀.image id).image gs[i] \ imageUnion (P₀.image id) (gs.take i)).card := by
    intro i hi
    have hnot := hgs_good i hi
    simp only [Finset.image_id, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot ⊢
    exact hnot
  rcases extract_disjoint_lifts P₀ id k₁ gs hfresh with ⟨A_lift, hA_mem, hA_inj, _, hA_lo, _⟩
  let P_f : (j : Fin 1) → Finset (FcFun T B j.val) := fun j =>
    (show 0 = j.val by omega) ▸ gs.toFinset
  let wEmpty : FcWPre T B 0 := fun j => Fin.elim0 j
  let toB : Fin (funcCompDom (hybarM T B) (hybarNs T B) 0) × FcFun T B 0 →
      FcPre T B 1 × FcWPre T B 0 := fun p =>
    ((p.1, fun j => (show 0 = j.val by omega) ▸ p.2), wEmpty)
  have htoB_inj : Function.Injective toB := by
    intro ⟨z₁, g₁⟩ ⟨z₂, g₂⟩ heq
    have h1 : z₁ = z₂ := congrArg (fun q => q.1.1) heq
    have h2 : g₁ = g₂ := congrFun (congrArg (fun q => q.1.2) heq) ⟨0, by decide⟩
    exact Prod.ext h1 h2
  let B_set : Finset (FcPre T B 1 × FcWPre T B 0) := A_lift.image toB
  -- Step 5: Fix ALL epoch-0 messages from `y ∈ Suf_2` to `Q`, player `0`, and player `1`
  let Suf := FcSuf T B 1 (T - 1)
  let φQ : Suf → (Fin (T - 1) × W) → (Fin (2 * B) → Bool) := fun y ⟨u, w⟩ =>
    H.msgToQ ⟨0, by simp; omega⟩ ⟨u.val + 2, by omega⟩
      (H.initCtx ⟨u.val + 2, by omega⟩ (fcFunCast (by omega) (y u))) (H.initQ w)
  rcases pigeonhole_indexed_bit_fiber (Finset.univ : Finset Suf) (2 * B) φQ with ⟨τQ, hτQ⟩
  let Y1 := (Finset.univ : Finset Suf).filter (fun y => φQ y = τQ)
  let φ0 : Suf → (Fin (T - 1) × P₀) →
      (Fin (2 * B * funcCompTokCount T (hybarM T B) (hybarNs T B) ⟨0, by omega⟩) → Bool) :=
    fun y ⟨u, z0⟩ =>
      H.msgCtx ⟨0, by simp; omega⟩ ⟨0, by omega⟩ ⟨u.val + 2, by omega⟩ (by simp)
        (H.initCtx ⟨u.val + 2, by omega⟩ (fcFunCast (by omega) (y u)))
        (H.initCtx ⟨0, by omega⟩ z0.1)
  rcases pigeonhole_indexed_bit_fiber Y1 (2 * B * funcCompTokCount T (hybarM T B) (hybarNs T B) ⟨0, by omega⟩) φ0 with ⟨τ0, hτ0⟩
  let Y2 := Y1.filter (fun y => φ0 y = τ0)
  let φ1 : Suf → (Fin (T - 1) × gs.toFinset) →
      (Fin (2 * B * funcCompTokCount T (hybarM T B) (hybarNs T B) ⟨1, by omega⟩) → Bool) :=
    fun y ⟨u, g⟩ =>
      H.msgCtx ⟨0, by simp; omega⟩ ⟨1, by omega⟩ ⟨u.val + 2, by omega⟩ (by simp)
        (H.initCtx ⟨u.val + 2, by omega⟩ (fcFunCast (by omega) (y u)))
        (H.initCtx ⟨1, by omega⟩ g.1)
  rcases pigeonhole_indexed_bit_fiber Y2 (2 * B * funcCompTokCount T (hybarM T B) (hybarNs T B) ⟨1, by omega⟩) φ1 with ⟨τ1, hτ1⟩
  let Y := Y2.filter (fun y => φ1 y = τ1)
  -- Assemble all 8 conjuncts of `HybARIDInvariant T B H 0 (T - 1) hpr`
  refine ⟨P₀, P_f, B_set, Y, by rw [hP₀_card], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    simp only [Fin.val_zero, zero_add]
    exact le_trans (List.toFinset_card_le gs) (by rw [hgs_len])
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨z0, g⟩, hmem, rfl⟩
    rcases hA_mem (z0, g) hmem with ⟨hz0, hgg⟩
    rw [mem_fcBox]
    refine ⟨hz0, fun j => ?_⟩
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    exact List.mem_toFinset.mpr hgg
  · unfold B_set
    rw [Finset.card_image_of_injective _ htoB_inj]
    calc hybarTheta T B (0 + 1) = hybarX T B 1 * k₁ := hk₁_prop.1.symm
      _ = gs.length * k₁ := by rw [hgs_len]
      _ ≤ A_lift.card := hA_lo
  · intro q₁ hq₁ q₂ hq₂ heval
    rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
    have hp_eq : p₁ = p₂ := hA_inj hp₁ hp₂ heval
    rw [hp_eq]
  · have hY_chain :
        Fintype.card Suf ≤
          2 ^ ((T - 1) * 2 * B * (2 ^ hybarSumEn T B + hybarX T B 0 + m * hybarX T B 1)) * Y.card := by
      have hcard_Q : Fintype.card (Fin (T - 1) × W) * (2 * B) =
          (T - 1) * 2 * B * 2 ^ hybarSumEn T B := by
        rw [Fintype.card_prod, Fintype.card_fin, card_funcCompQIn_pow]; ring
      have hcard_0 :
          Fintype.card (Fin (T - 1) × P₀) *
            (2 * B * funcCompTokCount T (hybarM T B) (hybarNs T B) ⟨0, by omega⟩) =
          (T - 1) * 2 * B * hybarX T B 0 := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hP₀_card]
        simp only [funcCompTokCount]; ring
      have hcard_1 :
          Fintype.card (Fin (T - 1) × gs.toFinset) *
            (2 * B * funcCompTokCount T (hybarM T B) (hybarNs T B) ⟨1, by omega⟩) ≤
          (T - 1) * 2 * B * (m * hybarX T B 1) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
        have htok1 : funcCompTokCount T (hybarM T B) (hybarNs T B) ⟨1, by omega⟩ = m := rfl
        rw [htok1]
        have hgle : gs.toFinset.card ≤ hybarX T B 1 := le_trans (List.toFinset_card_le gs) (by rw [hgs_len])
        calc (T - 1) * gs.toFinset.card * (2 * B * m)
            = (T - 1) * 2 * B * m * gs.toFinset.card := by ring
          _ ≤ (T - 1) * 2 * B * m * hybarX T B 1 := Nat.mul_le_mul_left _ hgle
          _ = (T - 1) * 2 * B * (m * hybarX T B 1) := by ring
      have huniv : (Finset.univ : Finset Suf).card = Fintype.card Suf := Finset.card_univ
      rw [huniv, hcard_Q] at hτQ
      rw [hcard_0] at hτ0
      calc Fintype.card Suf
          ≤ 2 ^ ((T - 1) * 2 * B * 2 ^ hybarSumEn T B) * Y1.card := hτQ
        _ ≤ 2 ^ ((T - 1) * 2 * B * 2 ^ hybarSumEn T B) *
              (2 ^ ((T - 1) * 2 * B * hybarX T B 0) * Y2.card) := Nat.mul_le_mul_left _ hτ0
        _ ≤ 2 ^ ((T - 1) * 2 * B * 2 ^ hybarSumEn T B) *
              (2 ^ ((T - 1) * 2 * B * hybarX T B 0) *
                (2 ^ (Fintype.card (Fin (T - 1) × gs.toFinset) *
                  (2 * B * funcCompTokCount T (hybarM T B) (hybarNs T B) ⟨1, by omega⟩)) * Y.card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hτ1)
        _ ≤ 2 ^ ((T - 1) * 2 * B * 2 ^ hybarSumEn T B) *
              (2 ^ ((T - 1) * 2 * B * hybarX T B 0) *
                (2 ^ ((T - 1) * 2 * B * (m * hybarX T B 1)) * Y.card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcard_1)))
        _ = 2 ^ ((T - 1) * 2 * B * (2 ^ hybarSumEn T B + hybarX T B 0 + m * hybarX T B 1)) * Y.card := by
            rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
            congr 2; ring
    have hbudget := hybar_init_bits_Y2 T B hT
    calc Fintype.card Suf
        ≤ 2 ^ ((T - 1) * 2 * B * (2 ^ hybarSumEn T B + hybarX T B 0 + m * hybarX T B 1)) * Y.card := hY_chain
      _ ≤ hybarDelta T B 2 * Y.card :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hbudget)
  · intro a ha y₁ hy₁ y₂ hy₂ i hi w
    rcases mem_fcBox.mp ha with ⟨ha0, haf⟩
    have hy1_Y2 : y₁ ∈ Y2 := (Finset.mem_filter.mp hy₁).1
    have hy2_Y2 : y₂ ∈ Y2 := (Finset.mem_filter.mp hy₂).1
    have hφ1_eq : φ1 y₁ = φ1 y₂ := (Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm
    have hφ0_eq : φ0 y₁ = φ0 y₂ := (Finset.mem_filter.mp hy1_Y2).2.trans (Finset.mem_filter.mp hy2_Y2).2.symm
    rw [hybar_allR_step_ctx, hybar_allR_step_ctx]
    dsimp only [HybARProtocol.runPrefix]
    cases i with
    | mk iv hiv =>
      dsimp only at hi
      have hiv1 : iv = 0 ∨ iv = 1 := by omega
      rcases hiv1 with rfl | rfl
      · congr 1
        funext j hij
        cases j with
        | mk jv hjv =>
          dsimp only at hij
          cases jv with
          | zero => omega
          | succ ℓ =>
            cases ℓ with
            | zero => rfl
            | succ u =>
              have hu : u < T - 1 := by omega
              have hmsg := congrFun hφ0_eq (⟨u, hu⟩, ⟨a.1, ha0⟩)
              simpa [φ0, glueFcCtx, fcFunCast] using hmsg
      · congr 1
        funext j hij
        cases j with
        | mk jv hjv =>
          dsimp only at hij
          have hge2 : 2 ≤ jv := by omega
          obtain ⟨u, rfl⟩ : ∃ u, jv = u + 2 := ⟨jv - 2, by omega⟩
          have hu : u < T - 1 := by omega
          have hgmem : a.2 0 ∈ gs.toFinset := haf 0
          have hmsg := congrFun hφ1_eq (⟨u, hu⟩, ⟨a.2 0, hgmem⟩)
          simpa [φ1, glueFcCtx, fcFunCast] using hmsg
  · intro a₁ ha₁ a₂ ha₂ hdrop y₁ hy₁ y₂ hy₂ w
    have hz0 : a₁.1 = a₂.1 := congrArg (Prod.fst : FcPre T B 0 → _) hdrop
    rcases mem_fcBox.mp ha₁ with ⟨_, haf₁⟩
    rcases mem_fcBox.mp ha₂ with ⟨_, haf₂⟩
    have hg1 : a₁.2 0 ∈ G₀' := hgs_G₀' _ (List.mem_toFinset.mp (haf₁ 0))
    have hg2 : a₂.2 0 ∈ G₀' := hgs_G₀' _ (List.mem_toFinset.mp (haf₂ 0))
    have hQ1_eq : φQ1 (a₁.2 0) w = φQ1 (a₂.2 0) w :=
      congrFun ((Finset.mem_filter.mp hg1).2.trans (Finset.mem_filter.mp hg2).2.symm) w
    have hy1_Y1 : y₁ ∈ Y1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).1
    have hy2_Y1 : y₂ ∈ Y1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).1
    have hQ_eq : φQ y₁ = φQ y₂ := (Finset.mem_filter.mp hy1_Y1).2.trans (Finset.mem_filter.mp hy2_Y1).2.symm
    rw [hybar_allR_step_Q, hybar_allR_step_Q]
    dsimp only [HybARProtocol.runPrefix]
    congr 1
    funext j
    cases j with
    | mk jv hjv =>
      cases jv with
      | zero =>
        simp only [glueFcCtx, hz0]
      | succ ℓ =>
        cases ℓ with
        | zero =>
          simpa [φQ1, glueFcCtx] using hQ1_eq
        | succ u =>
          have hu : u < T - 1 := by omega
          have hmsg := congrFun hQ_eq (⟨u, hu⟩, w)
          simpa [φQ, glueFcCtx, fcFunCast] using hmsg

/-! ### 5. Inductive Step Helpers (Step C Fixing) & Level `p → p + 1` Induction Step -/

/-- Fix incoming messages from `z ∈ Z_end` (players `> p + 2`) to player `p + 2` (`g ∈ P_new`)
across all epochs `0, 1, ..., t - 1` (`t ≤ p + 2`). -/
theorem hybar_fix_player_l_epochs {T B p r' : ℕ} (hpr' : (p + 2) + r' = T)
    (H : HybARProtocol (T + 1) (FuncCompCtxIn T (hybarM T B) (hybarNs T B))
      (FuncCompQIn T (hybarNs T B)) (Fin (funcCompDom (hybarM T B) (hybarNs T B) (T - 1)))
      (funcCompTokCount T (hybarM T B) (hybarNs T B)) (List.replicate T StepKind.R) B)
    (a₀ : FcPre T B (p + 1)) (w₀ : FuncCompQIn T (hybarNs T B))
    (P_new : Finset (FcFun T B (p + 1))) (Z_end : Finset (FcSuf T B (p + 2) r')) :
    ∀ (t : ℕ) (ht : t ≤ p + 2),
      ∃ Z_t : Finset (FcSuf T B (p + 2) r'),
        Z_t ⊆ Z_end ∧
        Z_end.card ≤
          2 ^ (t * r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (p + 1) * P_new.card) * Z_t.card ∧
        (∀ (t' : ℕ) (ht' : t' ≤ t), ∀ g ∈ P_new, ∀ z₁ ∈ Z_t, ∀ z₂ ∈ Z_t,
          (H.runPrefix (glueFcCtx hpr' (snocFcPre a₀ g) z₁) w₀ t' (by simp; omega)).1 ⟨p + 2, by omega⟩ =
          (H.runPrefix (glueFcCtx hpr' (snocFcPre a₀ g) z₂) w₀ t' (by simp; omega)).1 ⟨p + 2, by omega⟩) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨Z_end, Finset.Subset.refl _, by simp, ?_⟩
    intro t' ht' g _ z₁ _ z₂ _
    have h0 : t' = 0 := Nat.eq_zero_of_le_zero ht'
    subst h0
    dsimp only [HybARProtocol.runPrefix, glueFcCtx, snocFcPre]
    simp
  | succ t ih =>
    intro ht
    rcases ih (Nat.le_of_succ_le ht) with ⟨Z_t, hZt_sub, hZt_card, hZt_ind⟩
    by_cases hZne : Z_t.Nonempty
    · rcases hZne with ⟨z₀, hz₀⟩
      let tokL := funcCompTokCount T (hybarM T B) (hybarNs T B) ⟨p + 2, by omega⟩
      have htokL : tokL = funcCompDom (hybarM T B) (hybarNs T B) (p + 1) := rfl
      let φ : FcSuf T B (p + 2) r' → (Fin r' × P_new) → (Fin (2 * B * tokL) → Bool) :=
        fun z ⟨u, g⟩ =>
          H.msgCtx ⟨t, by simp; omega⟩ ⟨p + 2, by omega⟩ ⟨p + 3 + u.val, by omega⟩ (by simp; omega)
            ((H.runPrefix (glueFcCtx hpr' (snocFcPre a₀ g.1) z) w₀ t (by simp; omega)).1 ⟨p + 3 + u.val, by omega⟩)
            ((H.runPrefix (glueFcCtx hpr' (snocFcPre a₀ g.1) z₀) w₀ t (by simp; omega)).1 ⟨p + 2, by omega⟩)
      rcases pigeonhole_indexed_bit_fiber Z_t (2 * B * tokL) φ with ⟨τ, hτ⟩
      let Z_next := Z_t.filter (fun z => φ z = τ)
      refine ⟨Z_next, Finset.Subset.trans (Finset.filter_subset _ _) hZt_sub, ?_, ?_⟩
      · have hcard : Fintype.card (Fin r' × P_new) * (2 * B * tokL) =
            r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (p + 1) * P_new.card := by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, htokL]; ring
        rw [hcard] at hτ
        calc Z_end.card
            ≤ 2 ^ (t * r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (p + 1) * P_new.card) * Z_t.card := hZt_card
          _ ≤ 2 ^ (t * r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (p + 1) * P_new.card) *
                (2 ^ (r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (p + 1) * P_new.card) * Z_next.card) :=
              Nat.mul_le_mul_left _ hτ
          _ = 2 ^ ((t + 1) * r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (p + 1) * P_new.card) * Z_next.card := by
              rw [← mul_assoc, ← pow_add]; congr 2; ring
      · intro t' ht' g hg z₁ hz₁ z₂ hz₂
        have hz₁t : z₁ ∈ Z_t := (Finset.mem_filter.mp hz₁).1
        have hz₂t : z₂ ∈ Z_t := (Finset.mem_filter.mp hz₂).1
        by_cases hlt : t' ≤ t
        · exact hZt_ind t' hlt g hg z₁ hz₁t z₂ hz₂t
        · have heq : t' = t + 1 := by omega
          subst heq
          rw [hybar_allR_step_ctx, hybar_allR_step_ctx]
          have hself1 := hZt_ind t (le_refl t) g hg z₁ hz₁t z₀ hz₀
          have hself2 := hZt_ind t (le_refl t) g hg z₂ hz₂t z₀ hz₀
          rw [hself1, hself2]
          congr 1
          funext j hij
          cases j with
          | mk jv hjv =>
            dsimp only at hij
            obtain ⟨u, rfl⟩ : ∃ u, jv = p + 3 + u := ⟨jv - (p + 3), by omega⟩
            have hu : u < r' := by omega
            have hφeq : φ z₁ = φ z₂ :=
              (Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm
            exact congrFun hφeq (⟨u, hu⟩, ⟨g, hg⟩)
    · have hZt0 : Z_t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hZne
      refine ⟨∅, Finset.empty_subset _, ?_, fun _ _ _ _ _ hz₁ => absurd hz₁ (Finset.notMem_empty _)⟩
      have hcard0 : Z_t.card = 0 := by simp [hZt0]
      rw [hcard0, Nat.mul_zero] at hZt_card
      simp [Nat.eq_zero_of_le_zero hZt_card]

/-- Patch a prefix `a₀ : FcPre T B k` on coordinates `j ≥ i - 1` (`1 ≤ i ≤ k`) with suffix tuple `s`. -/
def patchFcPre {T B k : ℕ} (a₀ : FcPre T B k) (i : ℕ) (_hi : 1 ≤ i)
    (s : (v : Fin (k + 1 - i)) → FcFun T B (i - 1 + v.val)) : FcPre T B k :=
  (a₀.1, fun j =>
    if hj : i - 1 ≤ j.val then fcFunCast (by dsimp only; omega) (s ⟨j.val - (i - 1), by omega⟩)
    else a₀.2 j)

/-- Fix incoming epoch-`(p + 1)` messages from `z ∈ Z_in` (players `> p + 2`) to all prefix
players `i ∈ {1, ..., m_lim}` (`m_lim ≤ p + 1`) using causal suffix locality (`hybar_ctx_locality`). -/
theorem hybar_fix_prefix_players_epoch {T B p r' : ℕ} (hpr' : (p + 2) + r' = T)
    (H : HybARProtocol (T + 1) (FuncCompCtxIn T (hybarM T B) (hybarNs T B))
      (FuncCompQIn T (hybarNs T B)) (Fin (funcCompDom (hybarM T B) (hybarNs T B) (T - 1)))
      (funcCompTokCount T (hybarM T B) (hybarNs T B)) (List.replicate T StepKind.R) B)
    (P₀ : Finset (Fin (funcCompDom (hybarM T B) (hybarNs T B) 0)))
    (P_f : (j : Fin (p + 1)) → Finset (FcFun T B j.val))
    (hPf : ∀ j : Fin (p + 1), (P_f j).card ≤ hybarX T B (j.val + 1))
    (P_new : Finset (FcFun T B (p + 1)))
    (a₀ : FcPre T B (p + 1))
    (g₀ : FcFun T B (p + 1)) (hg₀ : g₀ ∈ P_new) (w₀ : FuncCompQIn T (hybarNs T B))
    (Z_in : Finset (FcSuf T B (p + 2) r')) (z₀ : FcSuf T B (p + 2) r') (hz₀ : z₀ ∈ Z_in)
    (hIndPrev : ∀ a ∈ fcBox P₀ P_f, ∀ g₁ ∈ P_new, ∀ g₂ ∈ P_new, ∀ z₁ ∈ Z_in, ∀ z₂ ∈ Z_in,
      ∀ (i : Fin (T + 1)), i.val ≤ p + 1 →
        (H.runPrefix (glueFcCtx hpr' (snocFcPre a g₁) z₁) w₀ (p + 1) (by simp; omega)).1 i =
        (H.runPrefix (glueFcCtx hpr' (snocFcPre a g₂) z₂) w₀ (p + 1) (by simp; omega)).1 i) :
    ∀ (m_lim : ℕ) (hm : m_lim ≤ p + 1),
      ∃ Z_out : Finset (FcSuf T B (p + 2) r'),
        Z_out ⊆ Z_in ∧
        Z_in.card ≤
          2 ^ (∑ i ∈ Finset.Ico 1 (m_lim + 1),
            r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (i - 1) *
              (∏ r ∈ Finset.Ico i (p + 2), hybarX T B r)) * Z_out.card ∧
        (∀ (i : ℕ) (hi1 : 1 ≤ i) (hiM : i ≤ m_lim) (u : Fin r')
          (a : FcPre T B (p + 1)), a ∈ fcBox P₀ P_f →
          ∀ (g₁ : FcFun T B (p + 1)), g₁ ∈ P_new →
          ∀ (g₂ : FcFun T B (p + 1)), g₂ ∈ P_new →
          ∀ (z₁ : FcSuf T B (p + 2) r'), z₁ ∈ Z_out →
          ∀ (z₂ : FcSuf T B (p + 2) r'), z₂ ∈ Z_out →
            H.msgCtx ⟨p + 1, by simp; omega⟩ ⟨i, by omega⟩ ⟨p + 3 + u.val, by omega⟩ (by simp; omega)
              ((H.runPrefix (glueFcCtx hpr' (snocFcPre a g₁) z₁) w₀ (p + 1) (by simp; omega)).1 ⟨p + 3 + u.val, by omega⟩)
              ((H.runPrefix (glueFcCtx hpr' (snocFcPre a g₁) z₀) w₀ (p + 1) (by simp; omega)).1 ⟨i, by omega⟩) =
            H.msgCtx ⟨p + 1, by simp; omega⟩ ⟨i, by omega⟩ ⟨p + 3 + u.val, by omega⟩ (by simp; omega)
              ((H.runPrefix (glueFcCtx hpr' (snocFcPre a g₂) z₂) w₀ (p + 1) (by simp; omega)).1 ⟨p + 3 + u.val, by omega⟩)
              ((H.runPrefix (glueFcCtx hpr' (snocFcPre a g₂) z₀) w₀ (p + 1) (by simp; omega)).1 ⟨i, by omega⟩)) := by
  classical
  intro m_lim
  induction m_lim with
  | zero =>
    intro _
    refine ⟨Z_in, Finset.Subset.refl _, by simp, fun i hi1 hiM => by omega⟩
  | succ m ih =>
    intro hm
    rcases ih (Nat.le_of_succ_le hm) with ⟨Z_prev, hZprev_sub, hZprev_card, hZprev_msg⟩
    let i := m + 1
    have hi1 : 1 ≤ i := Nat.succ_pos m
    have hiP : i ≤ p + 1 := hm
    let S_box := Fintype.piFinset (fun v : Fin (p + 2 - i) => P_f ⟨i - 1 + v.val, by omega⟩)
    let tokI := funcCompTokCount T (hybarM T B) (hybarNs T B) ⟨i, by omega⟩
    have htokI : tokI = funcCompDom (hybarM T B) (hybarNs T B) (i - 1) := by
      unfold tokI funcCompTokCount; rfl
    let φ : FcSuf T B (p + 2) r' → (Fin r' × S_box) → (Fin (2 * B * tokI) → Bool) :=
      fun z ⟨u, s⟩ =>
        H.msgCtx ⟨p + 1, by simp; omega⟩ ⟨i, by omega⟩ ⟨p + 3 + u.val, by omega⟩ (by simp; omega)
          ((H.runPrefix (glueFcCtx hpr' (snocFcPre a₀ g₀) z) w₀ (p + 1) (by simp; omega)).1 ⟨p + 3 + u.val, by omega⟩)
          ((H.runPrefix (glueFcCtx hpr' (snocFcPre (patchFcPre a₀ i hi1 s.1) g₀) z₀) w₀ (p + 1) (by simp; omega)).1 ⟨i, by omega⟩)
    rcases pigeonhole_indexed_bit_fiber Z_prev (2 * B * tokI) φ with ⟨τ, hτ⟩
    let Z_next := Z_prev.filter (fun z => φ z = τ)
    refine ⟨Z_next, Finset.Subset.trans (Finset.filter_subset _ _) hZprev_sub, ?_, ?_⟩
    · have hS_card : S_box.card ≤ ∏ r ∈ Finset.Ico i (p + 2), hybarX T B r := by
        unfold S_box
        rw [Fintype.card_piFinset]
        have hle : ∏ v : Fin (p + 2 - i), (P_f ⟨i - 1 + v.val, by omega⟩).card ≤
            ∏ v : Fin (p + 2 - i), hybarX T B (i + v.val) := by
          refine Finset.prod_le_prod (fun v _ => ?_)
          have hv := hPf ⟨i - 1 + v.val, by omega⟩
          have heq : i - 1 + v.val + 1 = i + v.val := by omega
          simpa [heq] using hv
        have hico : ∏ v : Fin (p + 2 - i), hybarX T B (i + v.val) =
            ∏ r ∈ Finset.Ico i (p + 2), hybarX T B r := by
          rw [Fin.prod_univ_eq_prod_range (fun v => hybarX T B (i + v)) (p + 2 - i)]
          refine Finset.prod_nbij (fun v => i + v) ?_ ?_ ?_ ?_
          · intro v hv
            rw [Finset.mem_range] at hv
            rw [Finset.mem_Ico]; omega
          · intro a _ b _ hab; dsimp only at hab; omega
          · intro r hr
            have hr' := Finset.mem_Ico.mp (Finset.mem_coe.mp hr)
            exact ⟨r - i, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
          · intro _ _; rfl
        rw [← hico]; exact hle
      have hterm_le : Fintype.card (Fin r' × S_box) * (2 * B * tokI) ≤
          r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (i - 1) *
            (∏ r ∈ Finset.Ico i (p + 2), hybarX T B r) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, htokI]
        calc r' * S_box.card * (2 * B * funcCompDom (hybarM T B) (hybarNs T B) (i - 1))
            = r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (i - 1) * S_box.card := by ring
          _ ≤ r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (i - 1) *
                (∏ r ∈ Finset.Ico i (p + 2), hybarX T B r) := Nat.mul_le_mul_left _ hS_card
      have hsum_step :
          (∑ j ∈ Finset.Ico 1 (m + 1), r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (j - 1) *
              (∏ r ∈ Finset.Ico j (p + 2), hybarX T B r)) +
          r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (i - 1) *
              (∏ r ∈ Finset.Ico i (p + 2), hybarX T B r) =
          ∑ j ∈ Finset.Ico 1 (m + 1 + 1), r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (j - 1) *
              (∏ r ∈ Finset.Ico j (p + 2), hybarX T B r) :=
        (Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1) _).symm
      calc Z_in.card
          ≤ 2 ^ (∑ j ∈ Finset.Ico 1 (m + 1), r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (j - 1) *
                (∏ r ∈ Finset.Ico j (p + 2), hybarX T B r)) * Z_prev.card := hZprev_card
        _ ≤ 2 ^ (∑ j ∈ Finset.Ico 1 (m + 1), r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (j - 1) *
                (∏ r ∈ Finset.Ico j (p + 2), hybarX T B r)) *
              (2 ^ (Fintype.card (Fin r' × S_box) * (2 * B * tokI)) * Z_next.card) :=
            Nat.mul_le_mul_left _ hτ
        _ ≤ 2 ^ (∑ j ∈ Finset.Ico 1 (m + 1), r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (j - 1) *
                (∏ r ∈ Finset.Ico j (p + 2), hybarX T B r)) *
              (2 ^ (r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (i - 1) *
                (∏ r ∈ Finset.Ico i (p + 2), hybarX T B r)) * Z_next.card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hterm_le))
        _ = 2 ^ (∑ j ∈ Finset.Ico 1 (m + 1 + 1), r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (j - 1) *
                (∏ r ∈ Finset.Ico j (p + 2), hybarX T B r)) * Z_next.card := by
            rw [← mul_assoc, ← pow_add, hsum_step]
    · intro i' hi'1 hi'M u a ha g₁ hg₁ g₂ hg₂ z₁ hz₁ z₂ hz₂
      have hz₁p : z₁ ∈ Z_prev := (Finset.mem_filter.mp hz₁).1
      have hz₂p : z₂ ∈ Z_prev := (Finset.mem_filter.mp hz₂).1
      by_cases hlt : i' ≤ m
      · exact hZprev_msg i' hi'1 hlt u a ha g₁ hg₁ g₂ hg₂ z₁ hz₁p z₂ hz₂p
      · have heq : i' = i := by omega
        subst heq
        let s : (v : Fin (p + 2 - i)) → FcFun T B (i - 1 + v.val) :=
          fun v => a.2 ⟨i - 1 + v.val, by omega⟩
        have hs_mem : s ∈ S_box := by
          rw [Fintype.mem_piFinset]
          intro v
          exact (mem_fcBox.mp ha).2 ⟨i - 1 + v.val, by omega⟩
        have hloc_suf : ∀ (g : FcFun T B (p + 1)) (z : FcSuf T B (p + 2) r'),
            (H.runPrefix (glueFcCtx hpr' (snocFcPre a g) z) w₀ (p + 1) (by simp; omega)).1 ⟨p + 3 + u.val, by omega⟩ =
            (H.runPrefix (glueFcCtx hpr' (snocFcPre a₀ g₀) z) w₀ (p + 1) (by simp; omega)).1 ⟨p + 3 + u.val, by omega⟩ := by
          intro g z
          refine hybar_ctx_locality H _ _ w₀ w₀ (p + 1) (by simp; omega) ⟨p + 3 + u.val, by omega⟩ ?_
          intro j hj
          cases j with
          | mk jv hjv =>
            dsimp only at hj
            cases jv with
            | zero => omega
            | succ ℓ =>
              have hnot : ¬ ℓ < p + 2 := by omega
              simp only [glueFcCtx, hnot, ↓reduceDIte]
              rfl
        have hloc_self : ∀ (g : FcFun T B (p + 1)), g ∈ P_new →
            (H.runPrefix (glueFcCtx hpr' (snocFcPre a g) z₀) w₀ (p + 1) (by simp; omega)).1 ⟨i, by omega⟩ =
            (H.runPrefix (glueFcCtx hpr' (snocFcPre (patchFcPre a₀ i hi1 s) g₀) z₀) w₀ (p + 1) (by simp; omega)).1 ⟨i, by omega⟩ := by
          intro g hg
          have h1 := hIndPrev a ha g hg g₀ hg₀ z₀ hz₀ z₀ hz₀ ⟨i, by omega⟩ (by simp; omega)
          rw [h1]
          refine hybar_ctx_locality H _ _ w₀ w₀ (p + 1) (by simp; omega) ⟨i, by omega⟩ ?_
          intro j hj
          cases j with
          | mk jv hjv =>
            dsimp only at hj
            cases jv with
            | zero => omega
            | succ ℓ =>
              dsimp only [glueFcCtx, snocFcPre, patchFcPre]
              by_cases hlt2 : ℓ < p + 2
              · simp only [hlt2, ↓reduceDIte]
                by_cases hlt1 : ℓ < p + 1
                · have hge_i : i - 1 ≤ ℓ := by omega
                  simp only [hlt1, hge_i, ↓reduceDIte]
                  have hidx : (⟨i - 1 + (ℓ - (i - 1)), by omega⟩ : Fin (p + 1)) = ⟨ℓ, hlt1⟩ :=
                    Fin.ext (by simp; omega)
                  exact (fcFunCast_eq_of_idx (fun j : Fin (p + 1) => j.val) a.2 hidx _ rfl).symm
                · simp only [hlt1, ↓reduceDIte]
                  rfl
              · simp only [hlt2, ↓reduceDIte]
                rfl
        rw [hloc_suf g₁ z₁, hloc_suf g₂ z₂, hloc_self g₁ hg₁, hloc_self g₂ hg₂]
        have hφeq : φ z₁ = φ z₂ :=
          (Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm
        exact congrFun hφeq (u, ⟨s, hs_mem⟩)

theorem snocFcPre_dropLast {T B k : ℕ} (a : FcPre T B (k + 1)) :
    snocFcPre (dropLastFcPre a) (a.2 ⟨k, Nat.lt_succ_self k⟩) = a := by
  rcases a with ⟨z0, fs⟩
  refine Prod.ext rfl ?_
  funext j
  dsimp only [snocFcPre, dropLastFcPre]
  by_cases hj : j.val < k
  · simp only [hj, ↓reduceDIte]; rfl
  · simp only [hj, ↓reduceDIte]
    have hjk : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j := Fin.ext (by simp; omega)
    exact fcFunCast_eq_of_idx (fun r : Fin (k + 1) => r.val) fs hjk _ rfl

/-- Step A helper: fix epoch-`(p + 1)` messages to Query `Q` from all suffix players `j ≥ p + 2`. -/
theorem hybar_fix_Q_epoch {T B p r : ℕ} (hr : 1 ≤ r) (hpr : (p + 1) + r = T)
    (H : HybARProtocol (T + 1) (FuncCompCtxIn T (hybarM T B) (hybarNs T B))
      (FuncCompQIn T (hybarNs T B)) (Fin (funcCompDom (hybarM T B) (hybarNs T B) (T - 1)))
      (funcCompTokCount T (hybarM T B) (hybarNs T B)) (List.replicate T StepKind.R) B)
    (P₀ : Finset (Fin (funcCompDom (hybarM T B) (hybarNs T B) 0)))
    (P_f : (j : Fin (p + 1)) → Finset (FcFun T B j.val))
    (hP₀ : P₀.card ≤ hybarX T B 0)
    (hPf : ∀ j : Fin (p + 1), (P_f j).card ≤ hybarX T B (j.val + 1))
    (Y : Finset (FcSuf T B (p + 1) r))
    (a₀ : FcPre T B (p + 1)) (ha₀ : a₀ ∈ fcBox P₀ P_f)
    (y₀ : FcSuf T B (p + 1) r) (hy₀ : y₀ ∈ Y)
    (hCtx_ind : ∀ a ∈ fcBox P₀ P_f, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ∀ (i : Fin (T + 1)), i.val ≤ p + 1 →
      ∀ w : FuncCompQIn T (hybarNs T B),
        (H.runPrefix (glueFcCtx hpr a y₁) w (p + 1) (by simp; omega)).1 i =
        (H.runPrefix (glueFcCtx hpr a y₂) w (p + 1) (by simp; omega)).1 i)
    (hQ_ind : ∀ a₁ ∈ fcBox P₀ P_f, ∀ a₂ ∈ fcBox P₀ P_f, dropLastFcPre a₁ = dropLastFcPre a₂ →
      ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ∀ w : FuncCompQIn T (hybarNs T B),
        (H.runPrefix (glueFcCtx hpr a₁ y₁) w (p + 1) (by simp; omega)).2 =
        (H.runPrefix (glueFcCtx hpr a₂ y₂) w (p + 1) (by simp; omega)).2) :
    ∃ Y' : Finset (FcSuf T B (p + 1) r),
      Y' ⊆ Y ∧
      Y.card ≤ hybarDelta T B (p + 2) * Y'.card ∧
      (∀ a ∈ fcBox P₀ P_f, ∀ y₁ ∈ Y', ∀ y₂ ∈ Y', ∀ w : FuncCompQIn T (hybarNs T B),
        (H.runPrefix (glueFcCtx hpr a y₁) w (p + 2) (by simp; omega)).2 =
        (H.runPrefix (glueFcCtx hpr a y₂) w (p + 2) (by simp; omega)).2) := by
  classical
  let W := FuncCompQIn T (hybarNs T B)
  let P_f_pre : (j : Fin p) → Finset (FcFun T B j.val) := fun j => P_f j.castSucc
  let Box_pre : Finset (FcPre T B p) := fcBox P₀ P_f_pre
  let liftPre : FcPre T B p → FcPre T B (p + 1) :=
    fun a_pre => snocFcPre a_pre (a₀.2 ⟨p, Nat.lt_succ_self p⟩)
  have hlift_mem : ∀ a_pre ∈ Box_pre, liftPre a_pre ∈ fcBox P₀ P_f := by
    intro a_pre ha_pre
    rcases mem_fcBox.mp ha_pre with ⟨ha0, haf⟩
    rw [mem_fcBox]
    refine ⟨ha0, fun j => ?_⟩
    dsimp only [liftPre, snocFcPre]
    by_cases hj : j.val < p
    · simp only [hj, ↓reduceDIte]
      exact haf ⟨j.val, hj⟩
    · simp only [hj, ↓reduceDIte]
      have hjp : (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)) = j := Fin.ext (by simp; omega)
      have hcast : fcFunCast (by omega) (a₀.2 ⟨p, Nat.lt_succ_self p⟩) = a₀.2 j :=
        fcFunCast_eq_of_idx (fun q : Fin (p + 1) => q.val) a₀.2 hjp _ rfl
      rw [hcast]
      exact (mem_fcBox.mp ha₀).2 j
  let φQ : FcSuf T B (p + 1) r → (Fin r × Box_pre × W) → (Fin (2 * B) → Bool) :=
    fun y ⟨u, a_pre, w⟩ =>
      H.msgToQ ⟨p + 1, by simp; omega⟩ ⟨p + 2 + u.val, by omega⟩
        ((H.runPrefix (glueFcCtx hpr a₀ y) w (p + 1) (by simp; omega)).1 ⟨p + 2 + u.val, by omega⟩)
        ((H.runPrefix (glueFcCtx hpr (liftPre a_pre.1) y₀) w (p + 1) (by simp; omega)).2)
  rcases pigeonhole_indexed_bit_fiber Y (2 * B) φQ with ⟨τ, hτ⟩
  let Y' := Y.filter (fun y => φQ y = τ)
  refine ⟨Y', Finset.filter_subset _ _, ?_, ?_⟩
  · have hBox_card : Box_pre.card ≤ ∏ r ∈ Finset.range (p + 1), hybarX T B r :=
      card_fcBox_le hP₀ (fun j => hPf j.castSucc)
    have hbits : Fintype.card (Fin r × Box_pre × W) * (2 * B) ≤ hybarLogDelta T B (p + 2) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, card_funcCompQIn]
      have hstep : r * (Box_pre.card * ∏ j ∈ Finset.range (T - 1), hybarNs T B j) * (2 * B) ≤
          T * (2 * B) * (∏ r ∈ Finset.range (p + 1), hybarX T B r) *
            (∏ j ∈ Finset.range (T - 1), hybarNs T B j) := by
        have h1 : r ≤ T := by omega
        calc r * (Box_pre.card * ∏ j ∈ Finset.range (T - 1), hybarNs T B j) * (2 * B)
            = r * (2 * B) * Box_pre.card * (∏ j ∈ Finset.range (T - 1), hybarNs T B j) := by ring
          _ ≤ T * (2 * B) * (∏ r ∈ Finset.range (p + 1), hybarX T B r) *
                (∏ j ∈ Finset.range (T - 1), hybarNs T B j) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) hBox_card)
      exact le_trans hstep (by simpa [Nat.add_sub_cancel] using hybar_step_Q_bits_le T B (p + 2))
    exact le_trans hτ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hbits))
  · intro a ha y₁ hy₁ y₂ hy₂ w
    have hy₁Y : y₁ ∈ Y := (Finset.mem_filter.mp hy₁).1
    have hy₂Y : y₂ ∈ Y := (Finset.mem_filter.mp hy₂).1
    have hdrop_mem : dropLastFcPre a ∈ Box_pre := by
      rw [mem_fcBox]
      exact ⟨(mem_fcBox.mp ha).1, fun j => (mem_fcBox.mp ha).2 j.castSucc⟩
    have hlift_drop : dropLastFcPre (liftPre (dropLastFcPre a)) = dropLastFcPre a :=
      dropLastFcPre_snocFcPre _ _
    have hQprev1 :
        (H.runPrefix (glueFcCtx hpr a y₁) w (p + 1) (by simp; omega)).2 =
        (H.runPrefix (glueFcCtx hpr (liftPre (dropLastFcPre a)) y₀) w (p + 1) (by simp; omega)).2 :=
      hQ_ind a ha _ (hlift_mem _ hdrop_mem) hlift_drop.symm y₁ hy₁Y y₀ hy₀ w
    have hQprev2 :
        (H.runPrefix (glueFcCtx hpr a y₂) w (p + 1) (by simp; omega)).2 =
        (H.runPrefix (glueFcCtx hpr (liftPre (dropLastFcPre a)) y₀) w (p + 1) (by simp; omega)).2 :=
      hQ_ind a ha _ (hlift_mem _ hdrop_mem) hlift_drop.symm y₂ hy₂Y y₀ hy₀ w
    rw [hybar_allR_step_Q H _ w (p + 1), hybar_allR_step_Q H _ w (p + 1), hQprev1, hQprev2]
    congr 1
    funext j
    by_cases hj : j.val ≤ p + 1
    · rw [hCtx_ind a ha y₁ hy₁Y y₂ hy₂Y j hj w]
    · obtain ⟨u, hu_eq⟩ : ∃ u : Fin r, j = ⟨p + 2 + u.val, by omega⟩ :=
        ⟨⟨j.val - (p + 2), by omega⟩, Fin.ext (by simp; omega)⟩
      rw [hu_eq]
      have hloc : ∀ y : FcSuf T B (p + 1) r,
          (H.runPrefix (glueFcCtx hpr a y) w (p + 1) (by simp; omega)).1 ⟨p + 2 + u.val, by omega⟩ =
          (H.runPrefix (glueFcCtx hpr a₀ y) w (p + 1) (by simp; omega)).1 ⟨p + 2 + u.val, by omega⟩ := by
        intro y
        refine hybar_ctx_locality H _ _ w w (p + 1) (by simp; omega) ⟨p + 2 + u.val, by omega⟩ ?_
        intro q hq
        cases q with
        | mk qv hqv =>
          dsimp only at hq
          cases qv with
          | zero => omega
          | succ ℓ =>
            have hnot : ¬ ℓ < p + 1 := by omega
            simp only [glueFcCtx, hnot, ↓reduceDIte]
            rfl
      rw [hloc y₁, hloc y₂]
      have hφeq : φQ y₁ = φQ y₂ :=
        (Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm
      exact congrFun hφeq (u, ⟨dropLastFcPre a, hdrop_mem⟩, w)

/-- Full induction step `p → p + 1` of the `HybAR` Indistinguishable Decomposition. -/
theorem hybar_id_step {T B p r' : ℕ} (hT : 2 ≤ T) (hr' : 1 ≤ r')
    (hpr : (p + 1) + (r' + 1) = T) (hpr' : (p + 2) + r' = T)
    (H : HybARProtocol (T + 1) (FuncCompCtxIn T (hybarM T B) (hybarNs T B))
      (FuncCompQIn T (hybarNs T B)) (Fin (funcCompDom (hybarM T B) (hybarNs T B) (T - 1)))
      (funcCompTokCount T (hybarM T B) (hybarNs T B)) (List.replicate T StepKind.R) B)
    (hInv : HybARIDInvariant T B H p (r' + 1) hpr) :
    HybARIDInvariant T B H (p + 1) r' hpr' := by
  classical
  rcases hInv with ⟨P₀, P_f, B_set, Y, hP₀_card, hPf_card, hB_box, hB_lo, hB_inj, hY_card, hCtx_ind, hQ_ind⟩
  have hB_pos : 0 < B_set.card := lt_of_lt_of_le (Nat.pow_pos (by decide)) hB_lo
  rcases Finset.card_pos.mp hB_pos with ⟨q₀, hq₀⟩
  let a₀ := q₀.1
  have ha₀ : a₀ ∈ fcBox P₀ P_f := hB_box q₀ hq₀
  have hSuf_pos : 0 < Fintype.card (FcSuf T B (p + 1) (r' + 1)) :=
    Fintype.card_pos_iff.mpr ⟨fun u _ => ⟨0, by rw [funcCompDom_hybar]; exact Nat.pow_pos (by decide)⟩⟩
  have hY_pos : 0 < Y.card := by
    by_contra h0; have : Y.card = 0 := by omega
    rw [this, Nat.mul_zero] at hY_card; omega
  rcases Finset.card_pos.mp hY_pos with ⟨y₀, hy₀⟩
  let w₀ : FuncCompQIn T (hybarNs T B) := fun _ => ⟨0, Nat.pow_pos (by decide)⟩
  -- Step A: Fix epoch-`(p + 1)` messages to `Q` on `Y`
  rcases hybar_fix_Q_epoch (Nat.succ_pos r') hpr H P₀ P_f hP₀_card hPf_card Y a₀ ha₀ y₀ hy₀ hCtx_ind hQ_ind with
    ⟨Y', hY'_sub, hY'_card, hQ_next⟩
  have hY'_dens : Fintype.card (FcSuf T B (p + 1) (r' + 1)) ≤ hybarDelta T B (p + 2) ^ 2 * Y'.card := by
    calc Fintype.card (FcSuf T B (p + 1) (r' + 1))
        ≤ hybarDelta T B (p + 2) * Y.card := hY_card
      _ ≤ hybarDelta T B (p + 2) * (hybarDelta T B (p + 2) * Y'.card) := Nat.mul_le_mul_left _ hY'_card
      _ = hybarDelta T B (p + 2) ^ 2 * Y'.card := by ring
  -- Step B: Rectangle extraction on `Y'` transported to `FcFun T B (p + 1) × FcSuf T B (p + 2) r'`
  let e := fcSufSplitEquiv T B (p + 1) r'
  let Y_prod : Finset (FcFun T B (p + 1) × FcSuf T B (p + 2) r') := Y'.image e
  let D := funcCompDom (hybarM T B) (hybarNs T B) (p + 1)
  have hD_pow : D = 2 ^ hybarEN T B (p + 1) := funcCompDom_hybar T B (p + 1)
  have hD_pos : 1 ≤ D := by rw [hD_pow]; exact Nat.one_le_pow _ _ (by decide)
  let B_ext := B_set ×ˢ (Finset.univ : Finset (Fin (hybarNs T B p)))
  let val : (FcPre T B (p + 1) × FcWPre T B p) × Fin (hybarNs T B p) → Fin D :=
    fun q => mixedRadixIdx p q.2 (evalFcPre p q.1.1 q.1.2)
  have hval_inj : Set.InjOn val (B_ext : Set _) := by
    intro ⟨q₁, w₁⟩ h1 ⟨q₂, w₂⟩ h2 heq
    have hpair := @mixedRadixIdx_injective (hybarM T B) (hybarNs T B) p
      (w₁, evalFcPre p q₁.1 q₁.2) (w₂, evalFcPre p q₂.1 q₂.2) heq
    have hw : w₁ = w₂ := congrArg Prod.fst hpair
    have hev : evalFcPre p q₁.1 q₁.2 = evalFcPre p q₂.1 q₂.2 := congrArg Prod.snd hpair
    have hq : q₁ = q₂ := hB_inj (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1 hev
    exact Prod.ext hq hw
  let S : Finset (Fin D) := B_ext.image val
  have hS_card : S.card = B_set.card * hybarNs T B p := by
    unfold S
    rw [Finset.card_image_of_injOn hval_inj, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hS_lo : hybarNs T B p * hybarTheta T B (p + 1) ≤ S.card := by
    rw [hS_card, mul_comm (hybarNs T B p)]; exact Nat.mul_le_mul_right _ hB_lo
  have hS_hi : S.card ≤
      (∏ r ∈ Finset.range (p + 2), hybarX T B r) * (∏ j ∈ Finset.range (p + 1), hybarNs T B j) := by
    have hB_sub : B_set ⊆ fcBox P₀ P_f ×ˢ (Finset.univ : Finset (FcWPre T B p)) := by
      intro q hq
      exact Finset.mem_product.mpr ⟨hB_box q hq, Finset.mem_univ _⟩
    have hWpre_card : Fintype.card (FcWPre T B p) = ∏ j ∈ Finset.range p, hybarNs T B j := by
      unfold FcWPre; rw [Fintype.card_pi]; simp only [Fintype.card_fin]
      exact Fin.prod_univ_eq_prod_range (fun j => hybarNs T B j) p
    have hB_hi : B_set.card ≤ (∏ r ∈ Finset.range (p + 2), hybarX T B r) *
        (∏ j ∈ Finset.range p, hybarNs T B j) := by
      calc B_set.card ≤ (fcBox P₀ P_f ×ˢ (Finset.univ : Finset (FcWPre T B p))).card :=
            Finset.card_le_card hB_sub
        _ = (fcBox P₀ P_f).card * Fintype.card (FcWPre T B p) := by
            rw [Finset.card_product, Finset.card_univ]
        _ ≤ (∏ r ∈ Finset.range (p + 2), hybarX T B r) * (∏ j ∈ Finset.range p, hybarNs T B j) := by
            rw [hWpre_card]; exact Nat.mul_le_mul_right _ (card_fcBox_le hP₀_card hPf_card)
    rw [hS_card, Finset.prod_range_succ (fun j => hybarNs T B j) p]
    calc B_set.card * hybarNs T B p
        ≤ ((∏ r ∈ Finset.range (p + 2), hybarX T B r) * (∏ j ∈ Finset.range p, hybarNs T B j)) *
            hybarNs T B p := Nat.mul_le_mul_right _ hB_hi
      _ = (∏ r ∈ Finset.range (p + 2), hybarX T B r) *
            ((∏ j ∈ Finset.range p, hybarNs T B j) * hybarNs T B p) := by ring
  let k_fresh : ℕ := hybarNs T B p * hybarTheta T B (p + 1) / 8 ^ T
  have hk_prop := hybar_theta_step T B (p + 2) hT (by omega) (by omega)
  have hk_prop' : hybarX T B (p + 2) * k_fresh = hybarTheta T B (p + 2) ∧
      8 ^ T * k_fresh = hybarNs T B p * hybarTheta T B (p + 1) := by
    simpa [Nat.add_sub_cancel] using hk_prop
  have hYprod_dens :
      Fintype.card (FcFun T B (p + 1)) * Fintype.card (FcSuf T B (p + 2) r') ≤
        hybarDelta T B (p + 2) ^ 2 * Y_prod.card := by
    have hcard_e : Fintype.card (FcFun T B (p + 1)) * Fintype.card (FcSuf T B (p + 2) r') =
        Fintype.card (FcSuf T B (p + 1) (r' + 1)) := by
      rw [← Fintype.card_prod, ← Fintype.card_congr e]
    rw [hcard_e, Finset.card_image_of_injective _ e.injective]
    exact hY'_dens
  have hBad_bound : ∀ gs : List (FcFun T B (p + 1)), gs.length < hybarX T B (p + 2) →
      (hybarDelta T B (p + 2) ^ 2) ^ 2 *
        ((Finset.univ : Finset (FcFun T B (p + 1))).filter
          (fun g => (S.image g \ imageUnion S gs).card < k_fresh)).card ≤
      Fintype.card (FcFun T B (p + 1)) := by
    intro gs hgs
    have hroot : D ^ k_fresh ≤ (2 ^ (hybarEK T B / 4)) ^ S.card := by
      have hL : D ^ k_fresh = 2 ^ (hybarEN T B (p + 1) * k_fresh) := by
        rw [hD_pow, ← pow_mul]
      rw [hL, ← pow_mul]
      refine Nat.pow_le_pow_right (by decide) ?_
      have hN4 := hybar_N_four_le T B (p + 1) (by omega) (by omega)
      have hEK4 := hybarEK_eq_four_mul T B
      have h4 : 4 * (hybarEN T B (p + 1) * k_fresh) ≤ 4 * ((hybarEK T B / 4) * S.card) := by
        calc 4 * (hybarEN T B (p + 1) * k_fresh)
            = (4 * hybarEN T B (p + 1)) * k_fresh := by ring
          _ ≤ (hybarEK T B * 8 ^ T) * k_fresh := Nat.mul_le_mul_right _ hN4
          _ = hybarEK T B * (8 ^ T * k_fresh) := by ring
          _ = hybarEK T B * (hybarNs T B p * hybarTheta T B (p + 1)) := by rw [hk_prop'.2]
          _ ≤ hybarEK T B * S.card := Nat.mul_le_mul_left _ hS_lo
          _ = 4 * ((hybarEK T B / 4) * S.card) := by
              conv_lhs => rw [hEK4]
              ring
      omega
    have hdom : 2 * 2 ^ (hybarEK T B / 4) * ((imageUnion S gs).card + k_fresh) ≤ D := by
      have hiu : (imageUnion S gs).card ≤ hybarX T B (p + 2) * S.card :=
        le_trans (card_imageUnion_le S gs) (Nat.mul_le_mul_right _ (Nat.le_of_lt hgs))
      have hkf : k_fresh ≤ hybarX T B (p + 2) * S.card := by
        have h1 : k_fresh ≤ S.card := le_trans (Nat.div_le_self _ _) hS_lo
        have h2 : 1 ≤ hybarX T B (p + 2) := Nat.one_le_pow _ _ (by decide)
        nlinarith
      have hdom_exp := hybar_dom_bound T B (p + 2) hT (by omega) (by omega)
      have hsum_x : (∑ r ∈ Finset.range (p + 2), hybarEx T B r) + hybarEx T B (p + 2) =
          ∑ r ∈ Finset.range (p + 3), hybarEx T B r := (Finset.sum_range_succ _ _).symm
      calc 2 * 2 ^ (hybarEK T B / 4) * ((imageUnion S gs).card + k_fresh)
          ≤ 2 * 2 ^ (hybarEK T B / 4) * (2 * (hybarX T B (p + 2) * S.card)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 * 2 ^ (hybarEK T B / 4) * (2 * (hybarX T B (p + 2) *
              ((∏ r ∈ Finset.range (p + 2), hybarX T B r) *
                (∏ j ∈ Finset.range (p + 1), hybarNs T B j)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS_hi))
        _ = 2 ^ (hybarEK T B / 4 + (∑ r ∈ Finset.range (p + 3), hybarEx T B r) +
              (∑ j ∈ Finset.range (p + 1), hybarEn T B j) + 2) := by
            rw [prod_hybarX_range, prod_hybarNs_range]; unfold hybarX
            rw [← hsum_x]; rw [pow_add, pow_add, pow_add, pow_add]; ring
        _ ≤ 2 ^ hybarEN T B (p + 1) := by
            refine Nat.pow_le_pow_right (by decide) ?_
            have hsub1 : p + 2 - 1 = p + 1 := by omega
            have hsub2 : p + 2 + 1 = p + 3 := by omega
            rw [hsub1, hsub2] at hdom_exp
            exact hdom_exp
        _ = D := hD_pow.symm
    have hΔsq : (hybarDelta T B (p + 2) ^ 2) ^ 2 ≤ 2 ^ S.card := by
      unfold hybarDelta
      rw [← pow_mul, ← pow_mul]
      refine Nat.pow_le_pow_right (by decide) ?_
      have hlt := hybar_step_delta_sq_lt T B (p + 2) hT (by omega) (by omega)
      have hsub1 : p + 2 - 2 = p := by omega
      have hsub2 : p + 2 - 1 = p + 1 := by omega
      rw [hsub1, hsub2] at hlt
      linarith
    have hk_le_D : k_fresh ≤ D := le_trans (Nat.div_le_self _ _) (le_trans hS_lo (by simpa using Finset.card_le_univ S))
    exact card_bad_image_avoid_root hD_pos hk_le_D S (imageUnion S gs) hroot hdom hΔsq
  have hG_pos : 1 ≤ Fintype.card (FcFun T B (p + 1)) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hD_pos⟩⟩
  rcases rectangle_sequence_extraction (x := hybarX T B (p + 2)) (Δ := hybarDelta T B (p + 2) ^ 2)
      (Nat.one_le_pow _ _ (by decide)) (hybar_step_four_x_le_delta_sq T B (p + 2) hT (by omega) (by omega))
      hG_pos Y_prod hYprod_dens
      (fun gs => (Finset.univ : Finset (FcFun T B (p + 1))).filter
        (fun g => (S.image g \ imageUnion S gs).card < k_fresh))
      hBad_bound with ⟨gs, Z_end, hgs_len, hZend_card, hrect, hgs_good⟩
  have hfresh : ∀ (i : ℕ) (hi : i < gs.length),
      k_fresh ≤ (S.image gs[i] \ imageUnion S (gs.take i)).card := by
    intro i hi
    have hnot := hgs_good i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hnot
  rcases extract_disjoint_lifts B_ext val k_fresh gs hfresh with ⟨A_next, hAnext_mem, hAnext_inj, _, hAnext_lo, _⟩
  let P_new : Finset (FcFun T B (p + 1)) := gs.toFinset
  have hPnew_card : P_new.card ≤ hybarX T B (p + 2) := le_trans (List.toFinset_card_le gs) (by rw [hgs_len])
  let P_f_next : (j : Fin (p + 2)) → Finset (FcFun T B j.val) := fun j =>
    if hj : j.val < p + 1 then P_f ⟨j.val, hj⟩ else (show p + 1 = j.val by omega) ▸ P_new
  let toB_next : ((FcPre T B (p + 1) × FcWPre T B p) × Fin (hybarNs T B p)) × FcFun T B (p + 1) →
      FcPre T B (p + 2) × FcWPre T B (p + 1) :=
    fun q => (snocFcPre q.1.1.1 q.2, snocFcWPre q.1.1.2 q.1.2)
  have htoB_inj : Function.Injective toB_next := by
    intro ⟨⟨⟨a₁, wp₁⟩, wn₁⟩, g₁⟩ ⟨⟨⟨a₂, wp₂⟩, wn₂⟩, g₂⟩ heq
    have ha : a₁ = a₂ := by
      have := congrArg (fun q => dropLastFcPre q.1) heq
      simpa [toB_next, dropLastFcPre_snocFcPre] using this
    have hg : g₁ = g₂ := by
      have := congrArg (fun q => q.1.2 ⟨p + 1, Nat.lt_succ_self (p + 1)⟩) heq
      simpa [toB_next, snocFcPre, fcFunCast] using this
    have hwp : wp₁ = wp₂ := by
      funext j
      have := congrArg (fun q => q.2 j.castSucc) heq
      simpa [toB_next, snocFcWPre, j.isLt] using this
    have hwn : wn₁ = wn₂ := by
      have := congrArg (fun q => q.2 ⟨p, Nat.lt_succ_self p⟩) heq
      simpa [toB_next, snocFcWPre] using this
    subst ha; subst hg; subst hwp; subst hwn; rfl
  let B_next : Finset (FcPre T B (p + 2) × FcWPre T B (p + 1)) := A_next.image toB_next
  -- Step C: Fix player `p + 2` (epochs `0..p + 1`), players `1..p + 1` (epoch `p + 1`), and player `0` (epoch `p + 1`)
  rcases hybar_fix_player_l_epochs hpr' H a₀ w₀ P_new Z_end (p + 2) (le_refl _) with
    ⟨Z₁, hZ₁_sub, hZ₁_card, hZ₁_ind⟩
  have hPnew_ne : P_new.Nonempty := by
    have hgs_ne : gs ≠ [] := by intro h; rw [h] at hgs_len; have : 1 ≤ hybarX T B (p + 2) := Nat.one_le_pow _ _ (by decide); simp at hgs_len; omega
    rcases List.exists_mem_of_ne_nil gs hgs_ne with ⟨g, hg⟩
    exact ⟨g, List.mem_toFinset.mpr hg⟩
  rcases hPnew_ne with ⟨g₀, hg₀⟩
  have hSuf2_pos : 0 < Fintype.card (FcSuf T B (p + 2) r') :=
    Fintype.card_pos_iff.mpr ⟨fun u _ => ⟨0, by rw [funcCompDom_hybar]; exact Nat.pow_pos (by decide)⟩⟩
  have hZ₁_pos : 0 < Z₁.card := by
    by_contra h0; have : Z₁.card = 0 := by omega
    rw [this, Nat.mul_zero] at hZ₁_card
    have : Z_end.card = 0 := Nat.eq_zero_of_le_zero hZ₁_card
    rw [this, Nat.mul_zero] at hZend_card; omega
  rcases Finset.card_pos.mp hZ₁_pos with ⟨z₀, hz₀⟩
  have hrect_mem : ∀ g ∈ P_new, ∀ z ∈ Z_end, e.symm (g, z) ∈ Y' := by
    intro g hg z hz
    have hgz : (g, z) ∈ Y_prod := hrect g (List.mem_toFinset.mp hg) z hz
    rcases Finset.mem_image.mp hgz with ⟨y, hy, hyEq⟩
    have : e.symm (g, z) = y := by rw [← hyEq, e.symm_apply_apply]
    rw [this]; exact hy
  have hIndPrev : ∀ a ∈ fcBox P₀ P_f, ∀ g₁ ∈ P_new, ∀ g₂ ∈ P_new, ∀ z₁ ∈ Z₁, ∀ z₂ ∈ Z₁,
      ∀ (i : Fin (T + 1)), i.val ≤ p + 1 →
        (H.runPrefix (glueFcCtx hpr' (snocFcPre a g₁) z₁) w₀ (p + 1) (by simp; omega)).1 i =
        (H.runPrefix (glueFcCtx hpr' (snocFcPre a g₂) z₂) w₀ (p + 1) (by simp; omega)).1 i := by
    intro a ha g₁ hg₁ g₂ hg₂ z₁ hz₁ z₂ hz₂ i hi
    rw [glueFcCtx_snoc hpr hpr', glueFcCtx_snoc hpr hpr']
    exact hCtx_ind a ha _ (hY'_sub (hrect_mem g₁ hg₁ z₁ (hZ₁_sub hz₁)))
      _ (hY'_sub (hrect_mem g₂ hg₂ z₂ (hZ₁_sub hz₂))) i hi w₀
  rcases hybar_fix_prefix_players_epoch hpr' H P₀ P_f hPf_card P_new a₀ g₀ hg₀ w₀ Z₁ z₀ hz₀ hIndPrev
      (p + 1) (le_refl _) with ⟨Z₂, hZ₂_sub, hZ₂_card, hZ₂_msg⟩
  let tok0 := funcCompTokCount T (hybarM T B) (hybarNs T B) ⟨0, by omega⟩
  have htok0 : tok0 = 1 := rfl
  let φ0 : FcSuf T B (p + 2) r' → (Fin r' × fcBox P₀ P_f) → (Fin (2 * B * tok0) → Bool) :=
    fun z ⟨u, a⟩ =>
      H.msgCtx ⟨p + 1, by simp; omega⟩ ⟨0, by omega⟩ ⟨p + 3 + u.val, by omega⟩ (by simp)
        ((H.runPrefix (glueFcCtx hpr' (snocFcPre a₀ g₀) z) w₀ (p + 1) (by simp; omega)).1 ⟨p + 3 + u.val, by omega⟩)
        ((H.runPrefix (glueFcCtx hpr' (snocFcPre a.1 g₀) z₀) w₀ (p + 1) (by simp; omega)).1 ⟨0, by omega⟩)
  rcases pigeonhole_indexed_bit_fiber Z₂ (2 * B * tok0) φ0 with ⟨τ0, hτ0⟩
  let Y_next := Z₂.filter (fun z => φ0 z = τ0)
  -- Assemble all 8 conjuncts of `HybARIDInvariant T B H (p + 1) r' hpr'`
  refine ⟨P₀, P_f_next, B_next, Y_next, hP₀_card, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [P_f_next]
    by_cases hj : j.val < p + 1
    · simp only [hj, ↓reduceDIte]; exact hPf_card ⟨j.val, hj⟩
    · have hj_eq : j = ⟨p + 1, Nat.lt_succ_self (p + 1)⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
      subst hj_eq
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      exact hPnew_card
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨⟨⟨a, wp⟩, wn⟩, g⟩, hmem, rfl⟩
    rcases hAnext_mem _ hmem with ⟨hBext, hg_gs⟩
    have ha_box : a ∈ fcBox P₀ P_f := hB_box (a, wp) (Finset.mem_product.mp hBext).1
    rw [mem_fcBox]
    refine ⟨(mem_fcBox.mp ha_box).1, fun j => ?_⟩
    dsimp only [toB_next, snocFcPre, P_f_next]
    by_cases hj : j.val < p + 1
    · simp only [hj, ↓reduceDIte]; exact (mem_fcBox.mp ha_box).2 ⟨j.val, hj⟩
    · have hj_eq : j = ⟨p + 1, Nat.lt_succ_self (p + 1)⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
      subst hj_eq
      simp only [Nat.lt_irrefl, ↓reduceDIte]
      exact List.mem_toFinset.mpr hg_gs
  · unfold B_next
    rw [Finset.card_image_of_injective _ htoB_inj]
    calc hybarTheta T B (p + 2) = hybarX T B (p + 2) * k_fresh := hk_prop'.1.symm
      _ = gs.length * k_fresh := by rw [hgs_len]
      _ ≤ A_next.card := hAnext_lo
  · intro q₁ hq₁ q₂ hq₂ heval
    rcases Finset.mem_image.mp hq₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨r₂, hr₂, rfl⟩
    have hv1 : evalFcPre (p + 1) (toB_next r₁).1 (toB_next r₁).2 = r₁.2 (val r₁.1) :=
      evalFcPre_snoc r₁.1.1.1 r₁.1.1.2 r₁.1.2 r₁.2
    have hv2 : evalFcPre (p + 1) (toB_next r₂).1 (toB_next r₂).2 = r₂.2 (val r₂.1) :=
      evalFcPre_snoc r₂.1.1.1 r₂.1.1.2 r₂.1.2 r₂.2
    have heval' : r₁.2 (val r₁.1) = r₂.2 (val r₂.1) := by
      rw [← hv1, ← hv2]; exact heval
    rw [hAnext_inj hr₁ hr₂ heval']
  · have hE1 : (hybarDelta T B (p + 2) ^ 2) ^ (2 * hybarX T B (p + 2)) =
        2 ^ (4 * hybarX T B (p + 2) * hybarLogDelta T B (p + 2)) := by
      unfold hybarDelta; rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hE2 : (p + 2) * r' * (2 * B) * D * P_new.card ≤
        (p + 2) * (T - (p + 2)) * (2 * B) * D * hybarX T B (p + 2) := by
      have hr_eq : r' = T - (p + 2) := by omega
      rw [hr_eq]; exact Nat.mul_le_mul_left _ hPnew_card
    have hE3 : (∑ i ∈ Finset.Ico 1 (p + 2), r' * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (i - 1) *
          (∏ r ∈ Finset.Ico i (p + 2), hybarX T B r)) =
        ∑ i ∈ Finset.Ico 1 (p + 2), (T - (p + 2)) * (2 * B) * funcCompDom (hybarM T B) (hybarNs T B) (i - 1) *
          (∏ r ∈ Finset.Ico i (p + 2), hybarX T B r) := by
      have hr_eq : r' = T - (p + 2) := by omega
      rw [hr_eq]
    have hE4 : Fintype.card (Fin r' × fcBox P₀ P_f) * (2 * B * tok0) ≤
        (T - (p + 2)) * (2 * B) * (∏ r ∈ Finset.range (p + 2), hybarX T B r) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, htok0, mul_one]
      have hr_eq : r' = T - (p + 2) := by omega
      rw [hr_eq]
      calc (T - (p + 2)) * (fcBox P₀ P_f).card * (2 * B)
          = (T - (p + 2)) * (2 * B) * (fcBox P₀ P_f).card := by ring
        _ ≤ (T - (p + 2)) * (2 * B) * (∏ r ∈ Finset.range (p + 2), hybarX T B r) :=
            Nat.mul_le_mul_left _ (card_fcBox_le hP₀_card hPf_card)
    have hbudget := hybar_step_next_delta_budget T B (p + 2) hT (by omega) (by omega)
    calc Fintype.card (FcSuf T B (p + 2) r')
        ≤ (hybarDelta T B (p + 2) ^ 2) ^ (2 * hybarX T B (p + 2)) * Z_end.card := hZend_card
      _ = 2 ^ (4 * hybarX T B (p + 2) * hybarLogDelta T B (p + 2)) * Z_end.card := by rw [hE1]
      _ ≤ 2 ^ (4 * hybarX T B (p + 2) * hybarLogDelta T B (p + 2)) *
            (2 ^ ((p + 2) * r' * (2 * B) * D * P_new.card) * Z₁.card) :=
          Nat.mul_le_mul_left _ hZ₁_card
      _ ≤ 2 ^ (4 * hybarX T B (p + 2) * hybarLogDelta T B (p + 2)) *
            (2 ^ ((p + 2) * (T - (p + 2)) * (2 * B) * D * hybarX T B (p + 2)) *
              (2 ^ (∑ i ∈ Finset.Ico 1 (p + 2), (T - (p + 2)) * (2 * B) *
                funcCompDom (hybarM T B) (hybarNs T B) (i - 1) *
                (∏ r ∈ Finset.Ico i (p + 2), hybarX T B r)) *
              (2 ^ ((T - (p + 2)) * (2 * B) * (∏ r ∈ Finset.range (p + 2), hybarX T B r)) * Y_next.card))) := by
          refine Nat.mul_le_mul_left _ ?_
          refine Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hE2) ?_
          rw [← hE3]
          refine le_trans hZ₂_card (Nat.mul_le_mul_left _ ?_)
          exact le_trans hτ0 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hE4))
      _ = 2 ^ (4 * hybarX T B (p + 2) * hybarLogDelta T B (p + 2) +
            (p + 2) * (T - (p + 2)) * (2 * B) * D * hybarX T B (p + 2) +
            (∑ i ∈ Finset.Ico 1 (p + 2), (T - (p + 2)) * (2 * B) *
              funcCompDom (hybarM T B) (hybarNs T B) (i - 1) *
              (∏ r ∈ Finset.Ico i (p + 2), hybarX T B r)) +
            (T - (p + 2)) * (2 * B) * (∏ r ∈ Finset.range (p + 2), hybarX T B r)) * Y_next.card := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ hybarDelta T B (p + 3) * Y_next.card :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by simpa [D] using hbudget))
  · intro a' ha' z₁ hz₁ z₂ hz₂ i hi w
    let a := dropLastFcPre a'
    let g := a'.2 ⟨p + 1, Nat.lt_succ_self (p + 1)⟩
    have ha'_eq : snocFcPre a g = a' := snocFcPre_dropLast a'
    have ha_box : a ∈ fcBox P₀ P_f := by
      rw [mem_fcBox]
      refine ⟨(mem_fcBox.mp ha').1, fun j => ?_⟩
      have hmem := (mem_fcBox.mp ha').2 j.castSucc
      dsimp only [P_f_next] at hmem
      simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte] at hmem
      exact hmem
    have hg_mem : g ∈ P_new := by
      have hmem := (mem_fcBox.mp ha').2 ⟨p + 1, Nat.lt_succ_self (p + 1)⟩
      dsimp only [P_f_next] at hmem
      simp only [Nat.lt_irrefl, ↓reduceDIte] at hmem
      exact hmem
    have hz₁_Z2 : z₁ ∈ Z₂ := (Finset.mem_filter.mp hz₁).1
    have hz₂_Z2 : z₂ ∈ Z₂ := (Finset.mem_filter.mp hz₂).1
    have hz₁_Z1 : z₁ ∈ Z₁ := hZ₂_sub hz₁_Z2
    have hz₂_Z1 : z₂ ∈ Z₁ := hZ₂_sub hz₂_Z2
    rw [← ha'_eq]
    have hloc_w : ∀ z : FcSuf T B (p + 2) r',
        (H.runPrefix (glueFcCtx hpr' (snocFcPre a g) z) w (p + 2) (by simp; omega)).1 i =
        (H.runPrefix (glueFcCtx hpr' (snocFcPre a g) z) w₀ (p + 2) (by simp; omega)).1 i :=
      fun z => hybar_ctx_locality H _ _ w w₀ (p + 2) (by simp; omega) i (fun _ _ => rfl)
    rw [hloc_w z₁, hloc_w z₂]
    by_cases hi_last : i.val = p + 2
    · have hi_eq : i = ⟨p + 2, by omega⟩ := Fin.ext hi_last
      rw [hi_eq]
      have hloc_g : ∀ z : FcSuf T B (p + 2) r',
          (H.runPrefix (glueFcCtx hpr' (snocFcPre a g) z) w₀ (p + 2) (by simp; omega)).1 ⟨p + 2, by omega⟩ =
          (H.runPrefix (glueFcCtx hpr' (snocFcPre a₀ g) z) w₀ (p + 2) (by simp; omega)).1 ⟨p + 2, by omega⟩ := by
        intro z
        refine hybar_ctx_locality H _ _ w₀ w₀ (p + 2) (by simp; omega) ⟨p + 2, by omega⟩ ?_
        intro q hq
        cases q with
        | mk qv hqv =>
          dsimp only at hq
          cases qv with
          | zero => omega
          | succ ℓ =>
            dsimp only [glueFcCtx, snocFcPre]
            by_cases hlt : ℓ < p + 2
            · have hnot : ¬ ℓ < p + 1 := by omega
              simp only [hlt, hnot, ↓reduceDIte]; rfl
            · simp only [hlt, ↓reduceDIte]; rfl
      rw [hloc_g z₁, hloc_g z₂]
      exact hZ₁_ind (p + 2) (le_refl _) g hg_mem z₁ hz₁_Z1 z₂ hz₂_Z1
    · have hi_le : i.val ≤ p + 1 := by omega
      rw [hybar_allR_step_ctx H _ w₀ (p + 1), hybar_allR_step_ctx H _ w₀ (p + 1)]
      have hself1 := hIndPrev a ha_box g hg_mem g hg_mem z₁ hz₁_Z1 z₀ hz₀ i hi_le
      have hself2 := hIndPrev a ha_box g hg_mem g hg_mem z₂ hz₂_Z1 z₀ hz₀ i hi_le
      rw [hself1, hself2]
      congr 1
      funext j hij
      by_cases hj1 : j.val ≤ p + 1
      · rw [hIndPrev a ha_box g hg_mem g hg_mem z₁ hz₁_Z1 z₂ hz₂_Z1 j hj1]
      · by_cases hj2 : j.val = p + 2
        · have hj_eq : j = ⟨p + 2, by omega⟩ := Fin.ext hj2
          revert hij; rw [hj_eq]; intro hij
          have hloc_g : ∀ z : FcSuf T B (p + 2) r',
              (H.runPrefix (glueFcCtx hpr' (snocFcPre a g) z) w₀ (p + 1) (by simp; omega)).1 ⟨p + 2, by omega⟩ =
              (H.runPrefix (glueFcCtx hpr' (snocFcPre a₀ g) z) w₀ (p + 1) (by simp; omega)).1 ⟨p + 2, by omega⟩ := by
            intro z
            refine hybar_ctx_locality H _ _ w₀ w₀ (p + 1) (by simp; omega) ⟨p + 2, by omega⟩ ?_
            intro q hq
            cases q with
            | mk qv hqv =>
              dsimp only at hq
              cases qv with
              | zero => omega
              | succ ℓ =>
                dsimp only [glueFcCtx, snocFcPre]
                by_cases hlt : ℓ < p + 2
                · have hnot : ¬ ℓ < p + 1 := by omega
                  simp only [hlt, hnot, ↓reduceDIte]; rfl
                · simp only [hlt, ↓reduceDIte]; rfl
          rw [hloc_g z₁, hloc_g z₂, hZ₁_ind (p + 1) (by omega) g hg_mem z₁ hz₁_Z1 z₂ hz₂_Z1]
        · obtain ⟨u, hu_eq⟩ : ∃ u : Fin r', j = ⟨p + 3 + u.val, by omega⟩ :=
            ⟨⟨j.val - (p + 3), by omega⟩, Fin.ext (by simp; omega)⟩
          revert hij; rw [hu_eq]; intro hij
          by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
            revert hij; rw [hi_eq]; intro hij
            have hself_g :
                (H.runPrefix (glueFcCtx hpr' (snocFcPre a g) z₀) w₀ (p + 1) (by simp; omega)).1 ⟨0, by omega⟩ =
                (H.runPrefix (glueFcCtx hpr' (snocFcPre a g₀) z₀) w₀ (p + 1) (by simp; omega)).1 ⟨0, by omega⟩ :=
              hIndPrev a ha_box g hg_mem g₀ hg₀ z₀ hz₀ z₀ hz₀ ⟨0, by omega⟩ (by simp)
            have hloc_u : ∀ z : FcSuf T B (p + 2) r',
                (H.runPrefix (glueFcCtx hpr' (snocFcPre a g) z) w₀ (p + 1) (by simp; omega)).1 ⟨p + 3 + u.val, by omega⟩ =
                (H.runPrefix (glueFcCtx hpr' (snocFcPre a₀ g₀) z) w₀ (p + 1) (by simp; omega)).1 ⟨p + 3 + u.val, by omega⟩ := by
              intro z
              refine hybar_ctx_locality H _ _ w₀ w₀ (p + 1) (by simp; omega) ⟨p + 3 + u.val, by omega⟩ ?_
              intro q hq
              cases q with
              | mk qv hqv =>
                dsimp only at hq
                cases qv with
                | zero => omega
                | succ ℓ =>
                  have hnot : ¬ ℓ < p + 2 := by omega
                  simp only [glueFcCtx, hnot, ↓reduceDIte]; rfl
            rw [hself_g, hloc_u z₁, hloc_u z₂]
            have hφeq : φ0 z₁ = φ0 z₂ :=
              (Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm
            exact congrFun hφeq (u, ⟨a, ha_box⟩)
          · have hi1 : 1 ≤ i.val := by omega
            have hi_eq : i = ⟨i.val, i.isLt⟩ := rfl
            exact hZ₂_msg i.val hi1 hi_le u a ha_box g hg_mem g hg_mem z₁ hz₁_Z2 z₂ hz₂_Z2
  · intro a₁' ha₁' a₂' ha₂' hdrop z₁ hz₁ z₂ hz₂ w
    let a := dropLastFcPre a₁'
    let g₁ := a₁'.2 ⟨p + 1, Nat.lt_succ_self (p + 1)⟩
    let g₂ := a₂'.2 ⟨p + 1, Nat.lt_succ_self (p + 1)⟩
    have ha₁_eq : snocFcPre a g₁ = a₁' := snocFcPre_dropLast a₁'
    have ha₂_eq : snocFcPre a g₂ = a₂' := by dsimp only [a]; rw [hdrop]; exact snocFcPre_dropLast a₂'
    have ha_box : a ∈ fcBox P₀ P_f := by
      rw [mem_fcBox]
      refine ⟨(mem_fcBox.mp ha₁').1, fun j => ?_⟩
      have hmem := (mem_fcBox.mp ha₁').2 j.castSucc
      dsimp only [P_f_next] at hmem
      simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte] at hmem
      exact hmem
    have hg₁ : g₁ ∈ P_new := by
      have hmem := (mem_fcBox.mp ha₁').2 ⟨p + 1, Nat.lt_succ_self (p + 1)⟩
      dsimp only [P_f_next] at hmem; simp only [Nat.lt_irrefl, ↓reduceDIte] at hmem; exact hmem
    have hg₂ : g₂ ∈ P_new := by
      have hmem := (mem_fcBox.mp ha₂').2 ⟨p + 1, Nat.lt_succ_self (p + 1)⟩
      dsimp only [P_f_next] at hmem; simp only [Nat.lt_irrefl, ↓reduceDIte] at hmem; exact hmem
    have hz₁_end : z₁ ∈ Z_end := hZ₁_sub (hZ₂_sub (Finset.mem_filter.mp hz₁).1)
    have hz₂_end : z₂ ∈ Z_end := hZ₁_sub (hZ₂_sub (Finset.mem_filter.mp hz₂).1)
    rw [← ha₁_eq, ← ha₂_eq, glueFcCtx_snoc hpr hpr', glueFcCtx_snoc hpr hpr']
    exact hQ_next a ha_box _ (hrect_mem g₁ hg₁ z₁ hz₁_end) _ (hrect_mem g₂ hg₂ z₂ hz₂_end) w

/-! ### 6. Full Induction, Final Contradiction (`T ≥ 2`) & Main Theorem 1(b) Lower Bounds -/

/-- Full level-`p` induction for ALL `T ≥ 2, B ≥ 1, p + 1 + r = T, 1 ≤ r`. -/
theorem hybar_id_induction (T B : ℕ) (hT : 2 ≤ T) (hB : 1 ≤ B)
    (H : HybARProtocol (T + 1) (FuncCompCtxIn T (hybarM T B) (hybarNs T B))
      (FuncCompQIn T (hybarNs T B)) (Fin (funcCompDom (hybarM T B) (hybarNs T B) (T - 1)))
      (funcCompTokCount T (hybarM T B) (hybarNs T B)) (List.replicate T StepKind.R) B) :
    ∀ (p r : ℕ) (hpr : (p + 1) + r = T) (_hr : 1 ≤ r), HybARIDInvariant T B H p r hpr := by
  intro p
  induction p with
  | zero =>
    intro r hpr _
    have hr_eq : r = T - 1 := by omega
    subst hr_eq
    exact hybar_id_base T B hT hB H
  | succ p ih =>
    intro r hpr hr
    exact hybar_id_step hT hr (by omega) hpr H (ih (r + 1) (by omega) (Nat.succ_pos r))

/-- Final contradiction (`lemma:id-suffices`) for ALL `T = p + 2 ≥ 2` and `B ≥ 1`. -/
theorem hybar_allR_Tge2_lower_bound (p B : ℕ) (hB : 1 ≤ B)
    (H : HybARProtocol (p + 2 + 1) (FuncCompCtxIn (p + 2) (hybarM (p + 2) B) (hybarNs (p + 2) B))
      (FuncCompQIn (p + 2) (hybarNs (p + 2) B))
      (Fin (funcCompDom (hybarM (p + 2) B) (hybarNs (p + 2) B) (p + 2 - 1)))
      (funcCompTokCount (p + 2) (hybarM (p + 2) B) (hybarNs (p + 2) B))
      (List.replicate (p + 2) StepKind.R) B) :
    ∃ inst : FuncCompInst (p + 2) (hybarM (p + 2) B) (hybarNs (p + 2) B),
      H.eval inst.toCtx inst.w ≠ inst.answer (by omega) := by
  classical
  have hT : 2 ≤ p + 2 := by omega
  have hpr : (p + 1) + 1 = p + 2 := rfl
  rcases hybar_id_induction (p + 2) B hT hB H p 1 hpr (le_refl 1) with
    ⟨P₀, P_f, B_set, Y, hP₀_card, hPf_card, hB_box, hB_lo, hB_inj, hY_card, hCtx_ind, hQ_ind⟩
  have hB_pos : 0 < B_set.card := lt_of_lt_of_le (Nat.pow_pos (by decide)) hB_lo
  rcases Finset.card_pos.mp hB_pos with ⟨q₀, hq₀⟩
  let a₀ := q₀.1
  have ha₀ : a₀ ∈ fcBox P₀ P_f := hB_box q₀ hq₀
  let D := funcCompDom (hybarM (p + 2) B) (hybarNs (p + 2) B) (p + 1)
  have hD_pow : D = 2 ^ hybarEN (p + 2) B (p + 1) := funcCompDom_hybar (p + 2) B (p + 1)
  have hD_ge2 : 2 ≤ D := by
    rw [hD_pow]
    have h1 : 1 ≤ hybarEN (p + 2) B (p + 1) := by
      unfold hybarEN hybarEm
      have hEK := hybarEK_ge_sixteen (p + 2) B
      have hpos : 1 ≤ (∑ j ∈ Finset.range (p + 2), 8 ^ j) + 1 := Nat.succ_pos _
      have hmul : 16 * 1 ≤ hybarEK (p + 2) B * ((∑ j ∈ Finset.range (p + 2), 8 ^ j) + 1) :=
        Nat.mul_le_mul hEK hpos
      omega
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ hybarEN (p + 2) B (p + 1) := Nat.pow_le_pow_right (by decide) h1
  have hSuf_pos : 0 < Fintype.card (FcSuf (p + 2) B (p + 1) 1) :=
    Fintype.card_pos_iff.mpr ⟨fun _ _ => ⟨0, by rw [funcCompDom_hybar]; exact Nat.pow_pos (by decide)⟩⟩
  have hY_pos : 0 < Y.card := by
    by_contra h0; have : Y.card = 0 := by omega
    rw [this, Nat.mul_zero] at hY_card; omega
  rcases Finset.card_pos.mp hY_pos with ⟨y₀, hy₀⟩
  -- Fix the final epoch `p + 1` messages to `Q` from the last player `p + 2` (`y 0`)
  rcases hybar_fix_Q_epoch (le_refl 1) hpr H P₀ P_f hP₀_card hPf_card Y a₀ ha₀ y₀ hy₀ hCtx_ind hQ_ind with
    ⟨Y_fin, _, hYfin_card, hQ_fin⟩
  have hYfin_dens :
      Fintype.card (FcSuf (p + 2) B (p + 1) 1) ≤ hybarDelta (p + 2) B (p + 2) ^ 2 * Y_fin.card := by
    calc Fintype.card (FcSuf (p + 2) B (p + 1) 1)
        ≤ hybarDelta (p + 2) B (p + 2) * Y.card := hY_card
      _ ≤ hybarDelta (p + 2) B (p + 2) * (hybarDelta (p + 2) B (p + 2) * Y_fin.card) :=
          Nat.mul_le_mul_left _ hYfin_card
      _ = hybarDelta (p + 2) B (p + 2) ^ 2 * Y_fin.card := by ring
  have hYfin_pos : 0 < Y_fin.card := by
    by_contra h0; have : Y_fin.card = 0 := by omega
    rw [this, Nat.mul_zero] at hYfin_dens; omega
  rcases Finset.card_pos.mp hYfin_pos with ⟨y_ref, hy_ref⟩
  by_contra hsolves
  push Not at hsolves
  -- Build the set `S_T ⊆ Fin D` of distinct final inputs driven by `B_set × Fin (ns p)`
  let B_ext := B_set ×ˢ (Finset.univ : Finset (Fin (hybarNs (p + 2) B p)))
  let val : (FcPre (p + 2) B (p + 1) × FcWPre (p + 2) B p) × Fin (hybarNs (p + 2) B p) → Fin D :=
    fun q => mixedRadixIdx p q.2 (evalFcPre p q.1.1 q.1.2)
  have hval_inj : Set.InjOn val (B_ext : Set _) := by
    intro ⟨q₁, w₁⟩ h1 ⟨q₂, w₂⟩ h2 heq
    have hpair := @mixedRadixIdx_injective (hybarM (p + 2) B) (hybarNs (p + 2) B) p
      (w₁, evalFcPre p q₁.1 q₁.2) (w₂, evalFcPre p q₂.1 q₂.2) heq
    have hw : w₁ = w₂ := congrArg Prod.fst hpair
    have hq : q₁ = q₂ := hB_inj (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
      (congrArg Prod.snd hpair)
    exact Prod.ext hq hw
  let S_T : Finset (Fin D) := B_ext.image val
  have hS_lo : hybarNs (p + 2) B p * hybarTheta (p + 2) B (p + 1) ≤ S_T.card := by
    unfold S_T
    rw [Finset.card_image_of_injOn hval_inj, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_right _ hB_lo
  -- Every `y ∈ Y_fin` must agree with `y_ref 0` on every `v ∈ S_T`
  let agree : Finset (Fin D → Fin D) := Finset.univ.filter (fun g => ∀ v ∈ S_T, g v = (y_ref 0) v)
  have hYfin_le_agree : Y_fin.card ≤ agree.card := by
    have hinj0 : Function.Injective (fun y : FcSuf (p + 2) B (p + 1) 1 => (y 0 : Fin D → Fin D)) := by
      intro y₁ y₂ h
      funext u
      have hu0 : u = 0 := Fin.eq_zero u
      subst hu0; exact h
    rw [← Finset.card_image_of_injective Y_fin hinj0]
    refine Finset.card_le_card (fun g hg => ?_)
    rcases Finset.mem_image.mp hg with ⟨y, hy, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun v hv => ?_⟩
    rcases Finset.mem_image.mp hv with ⟨⟨⟨a, wp⟩, wn⟩, hmem, rfl⟩
    have ha_box : a ∈ fcBox P₀ P_f := hB_box (a, wp) (Finset.mem_product.mp hmem).1
    let w : FuncCompQIn (p + 2) (hybarNs (p + 2) B) := snocFcWPre wp wn
    have hEval_eq :
        H.eval (glueFcInst hpr a y w).toCtx (glueFcInst hpr a y w).w =
        H.eval (glueFcInst hpr a y_ref w).toCtx (glueFcInst hpr a y_ref w).w := by
      unfold HybARProtocol.eval
      rw [glueFcInst_toCtx, glueFcInst_toCtx]
      have hw_eq : (glueFcInst hpr a y w).w = w := rfl
      have hw_eq2 : (glueFcInst hpr a y_ref w).w = w := rfl
      rw [hw_eq, hw_eq2,
        hybar_runPrefix_congr H _ w List.length_replicate (le_refl _) (by simp),
        hybar_runPrefix_congr H _ w List.length_replicate (le_refl _) (by simp)]
      exact congrArg H.readout (hQ_fin a ha_box y hy y_ref hy_ref w)
    have h1 := hsolves (glueFcInst hpr a y w)
    have h2 := hsolves (glueFcInst hpr a y_ref w)
    rw [glueFcInst_last_answer hpr a y w] at h1
    rw [glueFcInst_last_answer hpr a y_ref w] at h2
    have hw_pre : (fun j : Fin p => w ⟨j.val, by omega⟩) = wp := by
      funext j; simp [w, snocFcWPre, j.isLt]
    have hw_last : w ⟨p, by omega⟩ = wn := by simp [w, snocFcWPre]
    rw [hw_pre, hw_last] at h1 h2
    exact h1.symm.trans (hEval_eq.trans h2)
  -- Compare `D ^ S_T.card ≤ hybarDelta (p + 2) B (p + 2) ^ 2` against `hybar_step_delta_sq_lt`
  have hcard_suf_eq : Fintype.card (FcSuf (p + 2) B (p + 1) 1) = Fintype.card (Fin D → Fin D) := by
    have e1 : FcSuf (p + 2) B (p + 1) 1 ≃ (Fin D → Fin D) :=
      { toFun := fun y => y 0
        invFun := fun g u => (show p + 1 = p + 1 + u.val by have := Fin.eq_zero u; subst this; rfl) ▸ g
        left_inv := fun y => by funext u; have := Fin.eq_zero u; subst this; rfl
        right_inv := fun _ => rfl }
    exact Fintype.card_congr e1
  have hD_le : D ^ S_T.card * Y_fin.card ≤ hybarDelta (p + 2) B (p + 2) ^ 2 * Y_fin.card := by
    calc D ^ S_T.card * Y_fin.card
        ≤ D ^ S_T.card * agree.card := Nat.mul_le_mul_left _ hYfin_le_agree
      _ = Fintype.card (Fin D → Fin D) := card_agree_on_set_mul S_T (y_ref 0)
      _ = Fintype.card (FcSuf (p + 2) B (p + 1) 1) := hcard_suf_eq.symm
      _ ≤ hybarDelta (p + 2) B (p + 2) ^ 2 * Y_fin.card := hYfin_dens
  have hD_pow_le : D ^ S_T.card ≤ hybarDelta (p + 2) B (p + 2) ^ 2 :=
    Nat.le_of_mul_le_mul_right hD_le hYfin_pos
  have hlt_exp : 2 * hybarLogDelta (p + 2) B (p + 2) < S_T.card := by
    have h4 := hybar_step_delta_sq_lt (p + 2) B (p + 2) hT (by omega) (le_refl _)
    have hsub1 : p + 2 - 2 = p := by omega
    have hsub2 : p + 2 - 1 = p + 1 := by omega
    rw [hsub1, hsub2] at h4
    omega
  have hlt_pow : hybarDelta (p + 2) B (p + 2) ^ 2 < D ^ S_T.card := by
    unfold hybarDelta
    rw [← pow_mul, mul_comm (hybarLogDelta (p + 2) B (p + 2)) 2]
    calc 2 ^ (2 * hybarLogDelta (p + 2) B (p + 2))
        < 2 ^ S_T.card := Nat.pow_lt_pow_right (by decide) hlt_exp
      _ ≤ D ^ S_T.card := Nat.pow_le_pow_left hD_ge2 S_T.card
  omega

/-- **Main Theorem 1(b), Part 1 (`MainTheorem1Spec` clause 4):** For ALL `T ≥ 1, B ≥ 1` and ANY
schedule `σ` with `σ.length ≤ T`, no `HybAR(σ, B)` protocol solves `T-FuncComp`. -/
theorem hybar_funcComp_lower_bound (T B : ℕ) (hT : 1 ≤ T) (hB : 1 ≤ B)
    (σ : Schedule) (hσ : σ.length ≤ T)
    (H : HybARProtocol (T + 1) (FuncCompCtxIn T (hybarM T B) (hybarNs T B))
      (FuncCompQIn T (hybarNs T B)) (Fin (funcCompDom (hybarM T B) (hybarNs T B) (T - 1)))
      (funcCompTokCount T (hybarM T B) (hybarNs T B)) σ B) :
    ∃ inst : FuncCompInst T (hybarM T B) (hybarNs T B),
      H.eval inst.toCtx inst.w ≠ inst.answer hT := by
  let H' := normalizeHybARToAllR hσ H
  suffices h : ∃ inst : FuncCompInst T (hybarM T B) (hybarNs T B),
      H'.eval inst.toCtx inst.w ≠ inst.answer hT by
    rcases h with ⟨inst, hne⟩
    refine ⟨inst, ?_⟩
    rw [← normalizeHybARToAllR_eval hσ H]
    exact hne
  by_cases h1 : T = 1
  · subst h1
    exact hybar_T1_lower_bound B H'
  · obtain ⟨p, rfl⟩ : ∃ p, T = p + 2 := ⟨T - 2, by omega⟩
    exact hybar_allR_Tge2_lower_bound p B hB H'

/-- **Main Theorem 1(b), Part 2 (Lower Bound Half of `MainTheorem1Spec` clause 5):** No
`L₁`-layer causal decoder with `C₁` CoT tokens solves `((C₁ + 1) * L₁)-FuncComp`. -/
theorem decoderCoT_funcComp_lower_bound (L₁ C₁ B : ℕ) (hL₁ : 1 ≤ L₁) (hB : 1 ≤ B)
    (hT : 1 ≤ (C₁ + 1) * L₁)
    (M : FinPrecCausalDecoderCoT ((C₁ + 1) * L₁ + 1)
      (FuncCompCtxIn ((C₁ + 1) * L₁) (hybarM ((C₁ + 1) * L₁) B) (hybarNs ((C₁ + 1) * L₁) B))
      (FuncCompQIn ((C₁ + 1) * L₁) (hybarNs ((C₁ + 1) * L₁) B))
      (Fin (funcCompDom (hybarM ((C₁ + 1) * L₁) B) (hybarNs ((C₁ + 1) * L₁) B) ((C₁ + 1) * L₁ - 1)))
      (funcCompTokCount ((C₁ + 1) * L₁) (hybarM ((C₁ + 1) * L₁) B) (hybarNs ((C₁ + 1) * L₁) B))
      L₁ C₁ B) :
    ∃ inst : FuncCompInst ((C₁ + 1) * L₁) (hybarM ((C₁ + 1) * L₁) B) (hybarNs ((C₁ + 1) * L₁) B),
      M.eval inst.toCtx inst.w ≠ inst.answer hT := by
  rcases decoderCoT_to_hybar _ _ _ _ _ L₁ C₁ B hL₁ M with ⟨H, hH⟩
  have hlen : (frontLoaded (L₁ - 1) (C₁ * L₁ + 1)).length ≤ (C₁ + 1) * L₁ := by
    rw [frontLoaded_decoder_length hL₁]
  rcases hybar_funcComp_lower_bound ((C₁ + 1) * L₁) B hT hB _ hlen H with ⟨inst, hne⟩
  refine ⟨inst, ?_⟩
  rw [← hH]
  exact hne

end

end RefreshCoT
