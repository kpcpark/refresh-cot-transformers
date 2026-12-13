module

import Mathlib.Tactic
public import RefreshCoT.Statement
public import RefreshCoT.ScheduleCalculus

/-!
# Refresh-Scheduled and Chain-of-Thought Transformers
## Module 2: Known-Vertex Pointer-Closure Exact `IFF` & CoT Dominance (`RefreshCoT/PointerClosure.lean`)

Proves **Main Theorem 2(b)**:
- Exact `IFF` characterization under Content-Addressed Known-Vertex Pointer-Closure:
  for every `σ : Schedule`, `k ≥ 1`, `m ≥ 2`, `(∃ alg : KVAlgorithm k m σ, alg.SolvesPC) ↔ k ≤ K_cap σ`,
- Exact `IFF` characterization for standard `L`-layer Per-Layer-Cached Decoder with `C` CoT tokens:
  for every `L ≥ 1, C ≥ 0, k ≥ 1, m ≥ 2`, `(∃ alg : PerLayerCoTAlgorithm k m L C, alg.SolvesPC) ↔ k ≤ K_CoT L C`,
- Combined with Module 1's CoT dominance identities (`R^{L-1} F^{C·L+1}` vs `K_CoT L C`), proves the
  strict apples-to-apples superiority of Top-Layer Frozen Looping at identical `(L - 1, C·L + 1)`
  attention FLOPs and `L×` lower KV-cache memory for all `L ≥ 2, C ≥ 1`.
-/

namespace RefreshCoT

@[expose] public section

open Finset

/-! ### 1. Deterministic Chain Walk & Adversarial Last-Edge Flip Witness -/

/-- Advance one step along `inst : LayeredPC k m` from vertex `v`, staying fixed at layer `k`. -/
def LayeredPC.stepVertex {k m : ℕ} (inst : LayeredPC k m) (v : PCVertex k m) : PCVertex k m :=
  if h : v.1.val < k then (⟨v.1.val + 1, Nat.succ_lt_succ h⟩, inst.funcs ⟨v.1.val, h⟩ v.2) else v

/-- Advance `d` steps along `inst : LayeredPC k m` starting from vertex `v`. -/
def LayeredPC.walkVertex {k m : ℕ} (inst : LayeredPC k m) (v : PCVertex k m) : ℕ → PCVertex k m
  | 0 => v
  | d + 1 => inst.stepVertex (inst.walkVertex v d)

theorem LayeredPC.walkVertex_add {k m : ℕ} (inst : LayeredPC k m) (v : PCVertex k m) (d₁ d₂ : ℕ) :
    inst.walkVertex (inst.walkVertex v d₁) d₂ = inst.walkVertex v (d₁ + d₂) := by
  induction d₂ with
  | zero => rfl
  | succ d₂ ih =>
    change inst.stepVertex (inst.walkVertex (inst.walkVertex v d₁) d₂) =
      inst.stepVertex (inst.walkVertex v (d₁ + d₂))
    rw [ih]

theorem LayeredPC.stepVertex_at_top {k m : ℕ} (inst : LayeredPC k m) (v : PCVertex k m)
    (h : ¬ v.1.val < k) : inst.stepVertex v = v := by
  simp [LayeredPC.stepVertex, h]

theorem LayeredPC.walkVertex_at_top {k m : ℕ} (inst : LayeredPC k m) (v : PCVertex k m)
    (h : ¬ v.1.val < k) (d : ℕ) : inst.walkVertex v d = v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [LayeredPC.walkVertex, ih, LayeredPC.stepVertex_at_top inst v h]

theorem LayeredPC.walkVertex_from_zero {k m : ℕ} (inst : LayeredPC k m) :
    ∀ (t : ℕ) (ht : t ≤ k),
      inst.walkVertex (0, inst.u0) t = (⟨t, Nat.lt_succ_of_le ht⟩, inst.hop t ht)
  | 0, _ => rfl
  | t + 1, ht => by
    have ht' : t ≤ k := Nat.le_of_succ_le ht
    have hlt : t < k := ht
    simp only [LayeredPC.walkVertex, LayeredPC.walkVertex_from_zero inst t ht',
      LayeredPC.stepVertex, hlt, ↓reduceDIte, LayeredPC.hop]

theorem LayeredPC.walkVertex_from_zero_ge {k m : ℕ} (inst : LayeredPC k m) {d : ℕ} (hd : k ≤ d) :
    inst.walkVertex (0, inst.u0) d = (⟨k, Nat.lt_succ_self k⟩, inst.answer) := by
  obtain ⟨r, rfl⟩ : ∃ r, d = k + r := ⟨d - k, by omega⟩
  rw [← LayeredPC.walkVertex_add, LayeredPC.walkVertex_from_zero inst k (Nat.le_refl k)]
  exact LayeredPC.walkVertex_at_top inst _ (by simp) r

/-- Adversarial instance pair differing solely on the last layer `k - 1` (`1 ≤ k, 2 ≤ m`). -/
def flipInstZero (k m : ℕ) (hm : 2 ≤ m) : LayeredPC k m where
  funcs := fun _ _ => ⟨0, by omega⟩
  u0 := ⟨0, by omega⟩

def flipInstOne (k m : ℕ) (hm : 2 ≤ m) : LayeredPC k m where
  funcs := fun ℓ _ => if ℓ.val < k - 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  u0 := ⟨0, by omega⟩

theorem flipInst_agree_lt (k m : ℕ) (hm : 2 ≤ m) (ℓ : Fin k) (hℓ : ℓ.val < k - 1) :
    (flipInstZero k m hm).funcs ℓ = (flipInstOne k m hm).funcs ℓ := by
  funext u
  simp [flipInstZero, flipInstOne, hℓ]

theorem flipInstZero_answer (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m) :
    (flipInstZero k m hm).answer = ⟨0, by omega⟩ := by
  unfold LayeredPC.answer
  cases k with
  | zero => omega
  | succ k' => simp [LayeredPC.hop, flipInstZero]

theorem flipInstOne_answer (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m) :
    (flipInstOne k m hm).answer = ⟨1, by omega⟩ := by
  unfold LayeredPC.answer
  cases k with
  | zero => omega
  | succ k' => simp [LayeredPC.hop, flipInstOne]

theorem flipInst_answer_ne (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m) :
    (flipInstZero k m hm).answer ≠ (flipInstOne k m hm).answer := by
  rw [flipInstZero_answer k m hk hm, flipInstOne_answer k m hk hm]
  intro h
  have : (0 : ℕ) = 1 := congrArg Fin.val h
  omega

/-! ### 2. Upper Bound for `KVAlgorithm` (`k ≤ K_cap σ`) -/

/-- Canonical single-head content-addressed pointer-doubling algorithm on schedule `σ`. -/
def canonicalKVAlg (k m : ℕ) (σ : Schedule) : KVAlgorithm k m σ where
  State := PCVertex k m
  initEdge ℓ _ v := (ℓ.succ, v)
  initQuery u0 := (0, u0)
  attendEdge _ _ _ st := if h : st.1.val < k then {(⟨st.1.val, h⟩, st.2)} else ∅
  attendQuery _ st := if h : st.1.val < k then {(⟨st.1.val, h⟩, st.2)} else ∅
  updateEdge _ _ _ st obs :=
    if h : st.1.val < k then
      match obs (⟨st.1.val, h⟩, st.2) with
      | some nxt => nxt
      | none => st
    else st
  updateQuery _ st obs :=
    if h : st.1.val < k then
      match obs (⟨st.1.val, h⟩, st.2) with
      | some nxt => nxt
      | none => st
    else st
  readout st := st.2

private theorem canonicalKV_step_one {k m : ℕ} (inst : LayeredPC k m)
    (snapKnown : PCEdgeId k m → Finset (PCVertex k m))
    (snapSt : PCEdgeId k m → PCVertex k m) (c : ℕ)
    (hSnap : ∀ e : PCEdgeId k m,
      snapSt e = inst.walkVertex (pcEdgeKey e) c ∧ snapSt e ∈ snapKnown e)
    (curKnown : Finset (PCVertex k m)) (curSt : PCVertex k m)
    (hCur : curSt ∈ curKnown) :
    let rawAtt : Finset (PCEdgeId k m) :=
      if h : curSt.1.val < k then {(⟨curSt.1.val, h⟩, curSt.2)} else ∅
    let att : Finset (PCEdgeId k m) := rawAtt.filter (fun e => pcEdgeKey e ∈ curKnown)
    let known' : Finset (PCVertex k m) := curKnown ∪ att.biUnion snapKnown
    let st' : PCVertex k m := if h : curSt.1.val < k then
        match (if ((⟨curSt.1.val, h⟩, curSt.2) : PCEdgeId k m) ∈ att
               then some (snapSt (⟨curSt.1.val, h⟩, curSt.2)) else none) with
        | some nxt => nxt
        | none => curSt
      else curSt
    st' = inst.walkVertex curSt c ∧ st' ∈ known' := by
  dsimp only
  by_cases hlt : curSt.1.val < k
  · simp only [hlt, ↓reduceDIte]
    set e : PCEdgeId k m := (⟨curSt.1.val, hlt⟩, curSt.2)
    have hkey : pcEdgeKey e = curSt := by
      ext
      · rfl
      · rfl
    have hmemAtt : e ∈ ({e} : Finset (PCEdgeId k m)).filter (fun e' => pcEdgeKey e' ∈ curKnown) := by
      simp [hkey, hCur]
    simp only [hmemAtt, ↓reduceIte]
    exact ⟨by rw [← hkey]; exact (hSnap e).1,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, hmemAtt, (hSnap e).2⟩)⟩
  · simp only [hlt, ↓reduceDIte]
    exact ⟨(LayeredPC.walkVertex_at_top inst curSt hlt c).symm, Finset.mem_union_left _ hCur⟩

theorem canonicalKVAlg_invariant {k m : ℕ} (σ : Schedule) (inst : LayeredPC k m) :
    ∀ (n : ℕ) (hn : n ≤ σ.length),
      let cfg := (canonicalKVAlg k m σ).runPrefix inst n hn
      let st := scheduleRunState (σ.take n)
      (∀ e : PCEdgeId k m,
        cfg.edgeSt e = inst.walkVertex (pcEdgeKey e) st.1 ∧ cfg.edgeSt e ∈ cfg.edgeKnown e ∧
        cfg.snapSt e = inst.walkVertex (pcEdgeKey e) st.1 ∧ cfg.snapSt e ∈ cfg.snapKnown e) ∧
      (cfg.querySt = inst.walkVertex (0, inst.u0) st.2 ∧ cfg.querySt ∈ cfg.queryKnown)
  | 0, _ => by
    constructor
    · intro e
      have h1 : (e.1.succ, inst.funcs e.1 e.2) = inst.walkVertex (pcEdgeKey e) 1 := by
        simp only [LayeredPC.walkVertex, LayeredPC.stepVertex, pcEdgeKey, Fin.val_castSucc, e.1.isLt,
          ↓reduceDIte]
        ext <;> simp [Fin.val_succ]
      refine ⟨h1, ?_, h1, ?_⟩ <;> simp [KVAlgorithm.runPrefix, KVAlgorithm.initConfig, canonicalKVAlg]
    · simp [KVAlgorithm.runPrefix, KVAlgorithm.initConfig, canonicalKVAlg,
        LayeredPC.walkVertex, scheduleRunState]
  | n + 1, hn => by
    have hn' : n ≤ σ.length := Nat.le_of_succ_le hn
    have ih := canonicalKVAlg_invariant σ inst n hn'
    set cfg := (canonicalKVAlg k m σ).runPrefix inst n hn'
    set st := scheduleRunState (σ.take n)
    have hSnap : ∀ e : PCEdgeId k m,
        cfg.snapSt e = inst.walkVertex (pcEdgeKey e) st.1 ∧ cfg.snapSt e ∈ cfg.snapKnown e :=
      fun e => ⟨(ih.1 e).2.2.1, (ih.1 e).2.2.2⟩
    have hNext := scheduleRunState_take_succ σ n hn
    have hQ := canonicalKV_step_one inst cfg.snapKnown cfg.snapSt st.1 hSnap
      cfg.queryKnown cfg.querySt ih.2.2
    have hQwalk : inst.walkVertex cfg.querySt st.1 = inst.walkVertex (0, inst.u0) (st.2 + st.1) := by
      rw [ih.2.1, LayeredPC.walkVertex_add]
    simp only [KVAlgorithm.runPrefix, KVAlgorithm.stepConfig, hNext, scheduleStepState]
    by_cases hR : (σ.get ⟨n, hn⟩).isRefresh = true
    · simp only [hR, ↓reduceIte]
      constructor
      · intro p
        have hE := canonicalKV_step_one inst cfg.snapKnown cfg.snapSt st.1 hSnap
          (cfg.edgeKnown p) (cfg.edgeSt p) (ih.1 p).2.1
        have hEwalk : inst.walkVertex (cfg.edgeSt p) st.1 =
            inst.walkVertex (pcEdgeKey p) (2 * st.1) := by
          rw [(ih.1 p).1, LayeredPC.walkVertex_add, two_mul]
        exact ⟨hE.1.trans hEwalk, hE.2, hE.1.trans hEwalk, hE.2⟩
      · exact ⟨hQ.1.trans hQwalk, hQ.2⟩
    · simp only [hR]
      exact ⟨ih.1, ⟨hQ.1.trans hQwalk, hQ.2⟩⟩

theorem exists_KVAlgorithm_of_le_K_cap {σ : Schedule} {k m : ℕ} (hk : k ≤ K_cap σ) :
    ∃ alg : KVAlgorithm k m σ, alg.SolvesPC := by
  refine ⟨canonicalKVAlg k m σ, ?_⟩
  intro inst
  have hinv := canonicalKVAlg_invariant σ inst σ.length (Nat.le_refl σ.length)
  have htake : σ.take σ.length = σ := List.take_length
  have hq : (scheduleRunState (σ.take σ.length)).2 = K_cap σ := by
    rw [htake]
    exact scheduleHorizon_eq_K_cap σ
  unfold KVAlgorithm.eval
  rw [hinv.2.1, hq, LayeredPC.walkVertex_from_zero_ge inst hk]
  rfl

/-! ### 3. Lower Bound for `KVAlgorithm` (`K_cap σ < k → ¬ ∃ alg, alg.SolvesPC`) -/

theorem kvAlg_horizon_bound {k m : ℕ} {σ : Schedule} (alg : KVAlgorithm k m σ)
    (inst : LayeredPC k m) :
    ∀ (n : ℕ) (hn : n ≤ σ.length),
      let cfg := alg.runPrefix inst n hn
      let st := scheduleRunState (σ.take n)
      (∀ e : PCEdgeId k m, ∀ v ∈ cfg.edgeKnown e, v.1.val ≤ e.1.val + st.1) ∧
      (∀ e : PCEdgeId k m, ∀ v ∈ cfg.snapKnown e, v.1.val ≤ e.1.val + st.1) ∧
      (∀ v ∈ cfg.queryKnown, v.1.val ≤ st.2)
  | 0, _ => by
    simp only [KVAlgorithm.runPrefix, KVAlgorithm.initConfig, List.take_zero, scheduleRunState,
      List.foldl_nil]
    refine ⟨?_, ?_, ?_⟩
    · intro e v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp
    · intro e v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp
    · intro v hv
      simp only [Finset.mem_singleton] at hv
      subst hv; simp
  | n + 1, hn => by
    have hn' : n ≤ σ.length := Nat.le_of_succ_le hn
    have ih := kvAlg_horizon_bound alg inst n hn'
    set cfg := alg.runPrefix inst n hn'
    set st := scheduleRunState (σ.take n)
    have hNext := scheduleRunState_take_succ σ n hn
    have hQ : ∀ v ∈ cfg.queryKnown ∪
        ((alg.attendQuery ⟨n, hn⟩ cfg.querySt).filter (fun e => pcEdgeKey e ∈ cfg.queryKnown)).biUnion
          (fun e => cfg.snapKnown e), v.1.val ≤ st.2 + st.1 := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv0 | hv1
      · have := ih.2.2 v hv0; omega
      · rcases Finset.mem_biUnion.mp hv1 with ⟨e, heAtt, hve⟩
        have hkey : pcEdgeKey e ∈ cfg.queryKnown := (Finset.mem_filter.mp heAtt).2
        have heq : e.1.val ≤ st.2 := ih.2.2 (pcEdgeKey e) hkey
        have hvs : v.1.val ≤ e.1.val + st.1 := ih.2.1 e v hve
        omega
    simp only [KVAlgorithm.runPrefix, KVAlgorithm.stepConfig, hNext, scheduleStepState]
    by_cases hR : (σ.get ⟨n, hn⟩).isRefresh = true
    · simp only [hR, ↓reduceIte]
      have hE : ∀ p : PCEdgeId k m, ∀ v ∈ cfg.edgeKnown p ∪
          ((alg.attendEdge ⟨n, hn⟩ p.1 p.2 (cfg.edgeSt p)).filter (fun e => pcEdgeKey e ∈ cfg.edgeKnown p)).biUnion
            (fun e => cfg.snapKnown e), v.1.val ≤ p.1.val + 2 * st.1 := by
        intro p v hv
        rcases Finset.mem_union.mp hv with hv0 | hv1
        · have := ih.1 p v hv0; omega
        · rcases Finset.mem_biUnion.mp hv1 with ⟨e, heAtt, hve⟩
          have hkey : pcEdgeKey e ∈ cfg.edgeKnown p := (Finset.mem_filter.mp heAtt).2
          have hep : e.1.val ≤ p.1.val + st.1 := ih.1 p (pcEdgeKey e) hkey
          have hvs : v.1.val ≤ e.1.val + st.1 := ih.2.1 e v hve
          omega
      exact ⟨hE, hE, hQ⟩
    · simp only [hR]
      exact ⟨ih.1, ih.2.1, hQ⟩

theorem kvAlg_indistinguishable_last_layer {k m : ℕ} {σ : Schedule} (alg : KVAlgorithm k m σ)
    (inst₁ inst₂ : LayeredPC k m) (hk : 1 ≤ k)
    (hu0 : inst₁.u0 = inst₂.u0)
    (hfg : ∀ ℓ : Fin k, ℓ.val < k - 1 → inst₁.funcs ℓ = inst₂.funcs ℓ) :
    ∀ (n : ℕ) (hn : n ≤ σ.length),
      let cfg₁ := alg.runPrefix inst₁ n hn
      let cfg₂ := alg.runPrefix inst₂ n hn
      let st := scheduleRunState (σ.take n)
      (∀ p : PCEdgeId k m, p.1.val + st.1 ≤ k - 1 →
        cfg₁.edgeKnown p = cfg₂.edgeKnown p ∧ cfg₁.edgeSt p = cfg₂.edgeSt p ∧
        cfg₁.snapKnown p = cfg₂.snapKnown p ∧ cfg₁.snapSt p = cfg₂.snapSt p) ∧
      (st.2 ≤ k - 1 → cfg₁.queryKnown = cfg₂.queryKnown ∧ cfg₁.querySt = cfg₂.querySt)
  | 0, _ => by
    simp only [KVAlgorithm.runPrefix, KVAlgorithm.initConfig, List.take_zero, scheduleRunState,
      List.foldl_nil]
    constructor
    · intro p hp
      have hlt : p.1.val < k - 1 := by omega
      have hf : inst₁.funcs p.1 p.2 = inst₂.funcs p.1 p.2 := congrFun (hfg p.1 hlt) p.2
      simp [hf]
    · intro _
      simp [hu0]
  | n + 1, hn => by
    have hn' : n ≤ σ.length := Nat.le_of_succ_le hn
    have ih := kvAlg_indistinguishable_last_layer alg inst₁ inst₂ hk hu0 hfg n hn'
    have hHor := kvAlg_horizon_bound alg inst₁ n hn'
    set cfg₁ := alg.runPrefix inst₁ n hn'
    set cfg₂ := alg.runPrefix inst₂ n hn'
    set st := scheduleRunState (σ.take n)
    have hNext := scheduleRunState_take_succ σ n hn
    have hQstep : st.2 + st.1 ≤ k - 1 →
        cfg₁.queryKnown ∪ ((alg.attendQuery ⟨n, hn⟩ cfg₁.querySt).filter
          (fun e => pcEdgeKey e ∈ cfg₁.queryKnown)).biUnion (fun e => cfg₁.snapKnown e) =
        cfg₂.queryKnown ∪ ((alg.attendQuery ⟨n, hn⟩ cfg₂.querySt).filter
          (fun e => pcEdgeKey e ∈ cfg₂.queryKnown)).biUnion (fun e => cfg₂.snapKnown e) ∧
        alg.updateQuery ⟨n, hn⟩ cfg₁.querySt
          (fun e => if e ∈ (alg.attendQuery ⟨n, hn⟩ cfg₁.querySt).filter
            (fun e => pcEdgeKey e ∈ cfg₁.queryKnown) then some (cfg₁.snapSt e) else none) =
        alg.updateQuery ⟨n, hn⟩ cfg₂.querySt
          (fun e => if e ∈ (alg.attendQuery ⟨n, hn⟩ cfg₂.querySt).filter
            (fun e => pcEdgeKey e ∈ cfg₂.queryKnown) then some (cfg₂.snapSt e) else none) := by
      intro hqle
      have hQprev := ih.2 (by omega)
      have hAttEq :
          (alg.attendQuery ⟨n, hn⟩ cfg₁.querySt).filter (fun e => pcEdgeKey e ∈ cfg₁.queryKnown) =
          (alg.attendQuery ⟨n, hn⟩ cfg₂.querySt).filter (fun e => pcEdgeKey e ∈ cfg₂.queryKnown) := by
        rw [hQprev.1, hQprev.2]
      constructor
      · rw [hAttEq, hQprev.1]
        congr 1
        refine Finset.biUnion_congr rfl ?_
        intro e he
        rw [← hAttEq] at he
        have heq : e.1.val ≤ st.2 := hHor.2.2 (pcEdgeKey e) (Finset.mem_filter.mp he).2
        exact (ih.1 e (by omega)).2.2.1
      · rw [hAttEq, hQprev.2]
        congr 1
        funext e
        split_ifs with he
        · rw [← hAttEq] at he
          have heq : e.1.val ≤ st.2 := hHor.2.2 (pcEdgeKey e) (Finset.mem_filter.mp he).2
          rw [(ih.1 e (by omega)).2.2.2]
        · rfl
    simp only [KVAlgorithm.runPrefix, KVAlgorithm.stepConfig, hNext, scheduleStepState]
    by_cases hR : (σ.get ⟨n, hn⟩).isRefresh = true
    · simp only [hR, ↓reduceIte]
      refine ⟨?_, hQstep⟩
      intro p hp
      change p.1.val + 2 * st.1 ≤ k - 1 at hp
      have hPprev := ih.1 p (by omega)
      have hAttEq :
          (alg.attendEdge ⟨n, hn⟩ p.1 p.2 (cfg₁.edgeSt p)).filter (fun e => pcEdgeKey e ∈ cfg₁.edgeKnown p) =
          (alg.attendEdge ⟨n, hn⟩ p.1 p.2 (cfg₂.edgeSt p)).filter (fun e => pcEdgeKey e ∈ cfg₂.edgeKnown p) := by
        rw [hPprev.1, hPprev.2.1]
      have hKeq :
          cfg₁.edgeKnown p ∪ ((alg.attendEdge ⟨n, hn⟩ p.1 p.2 (cfg₁.edgeSt p)).filter
            (fun e => pcEdgeKey e ∈ cfg₁.edgeKnown p)).biUnion (fun e => cfg₁.snapKnown e) =
          cfg₂.edgeKnown p ∪ ((alg.attendEdge ⟨n, hn⟩ p.1 p.2 (cfg₂.edgeSt p)).filter
            (fun e => pcEdgeKey e ∈ cfg₂.edgeKnown p)).biUnion (fun e => cfg₂.snapKnown e) := by
        rw [hAttEq, hPprev.1]
        congr 1
        refine Finset.biUnion_congr rfl ?_
        intro e he
        rw [← hAttEq] at he
        have hep : e.1.val ≤ p.1.val + st.1 := hHor.1 p (pcEdgeKey e) (Finset.mem_filter.mp he).2
        exact (ih.1 e (by omega)).2.2.1
      have hSeq :
          alg.updateEdge ⟨n, hn⟩ p.1 p.2 (cfg₁.edgeSt p)
            (fun e => if e ∈ (alg.attendEdge ⟨n, hn⟩ p.1 p.2 (cfg₁.edgeSt p)).filter
              (fun e => pcEdgeKey e ∈ cfg₁.edgeKnown p) then some (cfg₁.snapSt e) else none) =
          alg.updateEdge ⟨n, hn⟩ p.1 p.2 (cfg₂.edgeSt p)
            (fun e => if e ∈ (alg.attendEdge ⟨n, hn⟩ p.1 p.2 (cfg₂.edgeSt p)).filter
              (fun e => pcEdgeKey e ∈ cfg₂.edgeKnown p) then some (cfg₂.snapSt e) else none) := by
        rw [hAttEq, hPprev.2.1]
        congr 1
        funext e
        split_ifs with he
        · rw [← hAttEq] at he
          have hep : e.1.val ≤ p.1.val + st.1 := hHor.1 p (pcEdgeKey e) (Finset.mem_filter.mp he).2
          rw [(ih.1 e (by omega)).2.2.2]
        · rfl
      exact ⟨hKeq, hSeq, hKeq, hSeq⟩
    · simp only [hR]
      exact ⟨ih.1, hQstep⟩

theorem le_K_cap_of_exists_KVAlgorithm {σ : Schedule} {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    (h : ∃ alg : KVAlgorithm k m σ, alg.SolvesPC) : k ≤ K_cap σ := by
  rcases h with ⟨alg, hsol⟩
  by_contra hlt
  have hle : K_cap σ ≤ k - 1 := by omega
  have hind := kvAlg_indistinguishable_last_layer alg (flipInstZero k m hm) (flipInstOne k m hm)
    hk rfl (flipInst_agree_lt k m hm) σ.length (Nat.le_refl σ.length)
  have htake : σ.take σ.length = σ := List.take_length
  have hq : (scheduleRunState (σ.take σ.length)).2 ≤ k - 1 := by
    rw [htake]
    change scheduleHorizon σ ≤ k - 1
    rw [scheduleHorizon_eq_K_cap]
    exact hle
  have hstEq : (alg.runPrefix (flipInstZero k m hm) σ.length (Nat.le_refl σ.length)).querySt =
      (alg.runPrefix (flipInstOne k m hm) σ.length (Nat.le_refl σ.length)).querySt :=
    (hind.2 hq).2
  have heval : alg.eval (flipInstZero k m hm) = alg.eval (flipInstOne k m hm) := by
    unfold KVAlgorithm.eval
    rw [hstEq]
  rw [hsol (flipInstZero k m hm), hsol (flipInstOne k m hm)] at heval
  exact flipInst_answer_ne k m hk hm heval

theorem kvAlgorithm_solvesPC_iff (σ : Schedule) (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m) :
    (∃ alg : KVAlgorithm k m σ, alg.SolvesPC) ↔ k ≤ K_cap σ :=
  ⟨le_K_cap_of_exists_KVAlgorithm hk hm, exists_KVAlgorithm_of_le_K_cap⟩

/-! ### 4. Exact `IFF` for `PerLayerCoTAlgorithm` (`k ≤ K_CoT L C`) -/

/-- Canonical single-head pointer-doubling Per-Layer CoT algorithm. -/
def canonicalPerLayerCoTAlg (k m L C : ℕ) : PerLayerCoTAlgorithm k m L C where
  State := PCVertex k m
  initEdge ℓ _ v := (ℓ.succ, v)
  initQuery u0 := (0, u0)
  attendEdge _ _ _ st := if h : st.1.val < k then {(⟨st.1.val, h⟩, st.2)} else ∅
  updateEdge _ _ _ st obs :=
    if h : st.1.val < k then
      match obs (⟨st.1.val, h⟩, st.2) with
      | some nxt => nxt
      | none => st
    else st
  attendQuery _ _ st := if h : st.1.val < k then {(⟨st.1.val, h⟩, st.2)} else ∅
  updateQuery _ _ st obs :=
    if h : st.1.val < k then
      match obs (⟨st.1.val, h⟩, st.2) with
      | some nxt => nxt
      | none => st
    else st
  readout st := st.2

theorem canonicalPerLayerCoT_layerSnap_inv {k m L C : ℕ} (inst : LayeredPC k m) :
    ∀ (j : ℕ) (hj : j < L) (e : PCEdgeId k m),
      ((canonicalPerLayerCoTAlg k m L C).layerSnap inst j hj).2 e =
        inst.walkVertex (pcEdgeKey e) (2 ^ j) ∧
      ((canonicalPerLayerCoTAlg k m L C).layerSnap inst j hj).2 e ∈
        ((canonicalPerLayerCoTAlg k m L C).layerSnap inst j hj).1 e
  | 0, _, e => by
    have h1 : (e.1.succ, inst.funcs e.1 e.2) = inst.walkVertex (pcEdgeKey e) 1 := by
      simp only [LayeredPC.walkVertex, LayeredPC.stepVertex, pcEdgeKey, Fin.val_castSucc, e.1.isLt,
        ↓reduceDIte]
      ext <;> simp [Fin.val_succ]
    exact ⟨h1, by simp [PerLayerCoTAlgorithm.layerSnap, canonicalPerLayerCoTAlg]⟩
  | j + 1, hj, p => by
    have hj' : j < L := Nat.lt_of_succ_lt hj
    have ih := canonicalPerLayerCoT_layerSnap_inv (L := L) (C := C) inst j hj'
    set prev := (canonicalPerLayerCoTAlg k m L C).layerSnap inst j hj'
    have hstep := canonicalKV_step_one inst prev.1 prev.2 (2 ^ j) ih (prev.1 p) (prev.2 p) (ih p).2
    have hwalk : inst.walkVertex (prev.2 p) (2 ^ j) =
        inst.walkVertex (pcEdgeKey p) (2 ^ (j + 1)) := by
      rw [(ih p).1, LayeredPC.walkVertex_add, pow_succ, mul_two]
    exact ⟨hstep.1.trans hwalk, hstep.2⟩

theorem canonicalPerLayerCoT_runPassLayers_inv {k m L C : ℕ} (inst : LayeredPC k m)
    (p : Fin (C + 1)) (q0 : Finset (PCVertex k m) × PCVertex k m) (h0 : ℕ)
    (hq0 : q0.2 = inst.walkVertex (0, inst.u0) h0 ∧ q0.2 ∈ q0.1) :
    ∀ (j : ℕ) (hj : j ≤ L),
      ((canonicalPerLayerCoTAlg k m L C).runPassLayers inst p q0 j hj).2 =
        inst.walkVertex (0, inst.u0) (h0 + (2 ^ j - 1)) ∧
      ((canonicalPerLayerCoTAlg k m L C).runPassLayers inst p q0 j hj).2 ∈
        ((canonicalPerLayerCoTAlg k m L C).runPassLayers inst p q0 j hj).1
  | 0, _ => by
    simp only [PerLayerCoTAlgorithm.runPassLayers, pow_zero, Nat.sub_self, add_zero]
    exact hq0
  | j + 1, hj => by
    have hj' : j ≤ L := Nat.le_of_succ_le hj
    have ih := canonicalPerLayerCoT_runPassLayers_inv inst p q0 h0 hq0 j hj'
    set prev := (canonicalPerLayerCoTAlg k m L C).runPassLayers inst p q0 j hj'
    set snap := (canonicalPerLayerCoTAlg k m L C).layerSnap inst j hj
    have hSnap := canonicalPerLayerCoT_layerSnap_inv (L := L) (C := C) inst j hj
    have hstep := canonicalKV_step_one inst snap.1 snap.2 (2 ^ j) hSnap prev.1 prev.2 ih.2
    have hpow : h0 + (2 ^ j - 1) + 2 ^ j = h0 + (2 ^ (j + 1) - 1) := by
      have hp : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]; omega
    have hwalk : inst.walkVertex prev.2 (2 ^ j) =
        inst.walkVertex (0, inst.u0) (h0 + (2 ^ (j + 1) - 1)) := by
      rw [ih.1, LayeredPC.walkVertex_add, hpow]
    exact ⟨hstep.1.trans hwalk, hstep.2⟩

theorem canonicalPerLayerCoT_runPasses_inv {k m L C : ℕ} (inst : LayeredPC k m) :
    ∀ (p : ℕ) (hp : p ≤ C + 1),
      ((canonicalPerLayerCoTAlg k m L C).runPasses inst p hp).2 =
        inst.walkVertex (0, inst.u0) (p * (2 ^ L - 1)) ∧
      ((canonicalPerLayerCoTAlg k m L C).runPasses inst p hp).2 ∈
        ((canonicalPerLayerCoTAlg k m L C).runPasses inst p hp).1
  | 0, _ => by simp [PerLayerCoTAlgorithm.runPasses, canonicalPerLayerCoTAlg, LayeredPC.walkVertex]
  | p + 1, hp => by
    have hp' : p ≤ C + 1 := Nat.le_of_succ_le hp
    have ih := canonicalPerLayerCoT_runPasses_inv (L := L) (C := C) inst p hp'
    have hpass := canonicalPerLayerCoT_runPassLayers_inv inst ⟨p, hp⟩ _ (p * (2 ^ L - 1)) ih
      L (Nat.le_refl L)
    have hmul : p * (2 ^ L - 1) + (2 ^ L - 1) = (p + 1) * (2 ^ L - 1) := by ring
    simpa [PerLayerCoTAlgorithm.runPasses, hmul] using hpass

theorem exists_PerLayerCoTAlgorithm_of_le_K_CoT {L C k m : ℕ} (hk : k ≤ K_CoT L C) :
    ∃ alg : PerLayerCoTAlgorithm k m L C, alg.SolvesPC := by
  refine ⟨canonicalPerLayerCoTAlg k m L C, ?_⟩
  intro inst
  have hinv := canonicalPerLayerCoT_runPasses_inv (L := L) (C := C) inst (C + 1) (Nat.le_refl (C + 1))
  unfold PerLayerCoTAlgorithm.eval
  rw [hinv.1]
  change (inst.walkVertex (0, inst.u0) (K_CoT L C)).2 = inst.answer
  rw [LayeredPC.walkVertex_from_zero_ge inst hk]

theorem perLayerCoT_layerSnap_horizon {k m L C : ℕ} (alg : PerLayerCoTAlgorithm k m L C)
    (inst : LayeredPC k m) :
    ∀ (j : ℕ) (hj : j < L),
      ∀ e : PCEdgeId k m, ∀ v ∈ (alg.layerSnap inst j hj).1 e, v.1.val ≤ e.1.val + 2 ^ j
  | 0, _ => by
    intro e v hv
    simp only [PerLayerCoTAlgorithm.layerSnap, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp
  | j + 1, hj => by
    have ih := perLayerCoT_layerSnap_horizon alg inst j (Nat.lt_of_succ_lt hj)
    intro p v hv
    simp only [PerLayerCoTAlgorithm.layerSnap, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter] at hv
    have hp1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
    have hp2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
    rw [hp2]
    rcases hv with hv0 | ⟨e, ⟨_, hkey⟩, hve⟩
    · have := ih p v hv0; omega
    · have hep := ih p (pcEdgeKey e) hkey
      have hvs := ih e v hve
      dsimp only [pcEdgeKey, Fin.val_castSucc] at hep
      omega

theorem perLayerCoT_runPassLayers_horizon {k m L C : ℕ} (alg : PerLayerCoTAlgorithm k m L C)
    (inst : LayeredPC k m) (p : Fin (C + 1))
    (q0 : Finset (PCVertex k m) × alg.State) (h0 : ℕ) (hq0 : ∀ v ∈ q0.1, v.1.val ≤ h0) :
    ∀ (j : ℕ) (hj : j ≤ L),
      ∀ v ∈ (alg.runPassLayers inst p q0 j hj).1, v.1.val ≤ h0 + (2 ^ j - 1)
  | 0, _ => by
    simp only [PerLayerCoTAlgorithm.runPassLayers, pow_zero, Nat.sub_self, add_zero]
    exact hq0
  | j + 1, hj => by
    have ih := perLayerCoT_runPassLayers_horizon alg inst p q0 h0 hq0 j (Nat.le_of_succ_le hj)
    intro v hv
    simp only [PerLayerCoTAlgorithm.runPassLayers, PerLayerCoTAlgorithm.queryLayerStep,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter] at hv
    have hp1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
    have hp2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
    rcases hv with hv0 | ⟨e, ⟨_, hkey⟩, hve⟩
    · have := ih v hv0; omega
    · have heq := ih (pcEdgeKey e) hkey
      have hvs := perLayerCoT_layerSnap_horizon alg inst j hj e v hve
      dsimp only [pcEdgeKey, Fin.val_castSucc] at heq
      omega

theorem perLayerCoT_runPasses_horizon {k m L C : ℕ} (alg : PerLayerCoTAlgorithm k m L C)
    (inst : LayeredPC k m) :
    ∀ (p : ℕ) (hp : p ≤ C + 1),
      ∀ v ∈ (alg.runPasses inst p hp).1, v.1.val ≤ p * (2 ^ L - 1)
  | 0, _ => by
    intro v hv
    simp only [PerLayerCoTAlgorithm.runPasses, Finset.mem_singleton] at hv
    subst hv; simp
  | p + 1, hp => by
    have ih := perLayerCoT_runPasses_horizon alg inst p (Nat.le_of_succ_le hp)
    have hpass := perLayerCoT_runPassLayers_horizon alg inst ⟨p, hp⟩ _ (p * (2 ^ L - 1)) ih
      L (Nat.le_refl L)
    have hmul : p * (2 ^ L - 1) + (2 ^ L - 1) = (p + 1) * (2 ^ L - 1) := by ring
    simpa [PerLayerCoTAlgorithm.runPasses, hmul] using hpass

theorem perLayerCoT_layerSnap_indist {k m L C : ℕ} (alg : PerLayerCoTAlgorithm k m L C)
    (inst₁ inst₂ : LayeredPC k m)
    (hfg : ∀ ℓ : Fin k, ℓ.val < k - 1 → inst₁.funcs ℓ = inst₂.funcs ℓ) :
    ∀ (j : ℕ) (hj : j < L),
      ∀ p : PCEdgeId k m, p.1.val + 2 ^ j ≤ k - 1 →
        (alg.layerSnap inst₁ j hj).1 p = (alg.layerSnap inst₂ j hj).1 p ∧
        (alg.layerSnap inst₁ j hj).2 p = (alg.layerSnap inst₂ j hj).2 p
  | 0, _ => by
    intro p hp
    have hf : inst₁.funcs p.1 p.2 = inst₂.funcs p.1 p.2 := congrFun (hfg p.1 (by omega)) p.2
    simp [PerLayerCoTAlgorithm.layerSnap, hf]
  | j + 1, hj => by
    have hj' : j < L := Nat.lt_of_succ_lt hj
    have ih := perLayerCoT_layerSnap_indist alg inst₁ inst₂ hfg j hj'
    have hHor := perLayerCoT_layerSnap_horizon alg inst₁ j hj'
    intro p hp
    have hp2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
    have hPprev := ih p (by omega)
    set prev₁ := alg.layerSnap inst₁ j hj'
    set prev₂ := alg.layerSnap inst₂ j hj'
    set jIdx : Fin (L - 1) := ⟨j, Nat.lt_sub_of_add_lt hj⟩
    have hAttEq :
        (alg.attendEdge jIdx p.1 p.2 (prev₁.2 p)).filter (fun e => pcEdgeKey e ∈ prev₁.1 p) =
        (alg.attendEdge jIdx p.1 p.2 (prev₂.2 p)).filter (fun e => pcEdgeKey e ∈ prev₂.1 p) := by
      rw [hPprev.1, hPprev.2]
    simp only [PerLayerCoTAlgorithm.layerSnap]
    constructor
    · rw [hAttEq, hPprev.1]
      congr 1
      refine Finset.biUnion_congr rfl ?_
      intro e he
      rw [← hAttEq] at he
      have hep : e.1.val ≤ p.1.val + 2 ^ j := hHor p (pcEdgeKey e) (Finset.mem_filter.mp he).2
      exact (ih e (by omega)).1
    · congr 1
      · exact hPprev.2
      · funext e
        by_cases he : e ∈ (alg.attendEdge jIdx p.1 p.2 (prev₁.2 p)).filter (fun e => pcEdgeKey e ∈ prev₁.1 p)
        · have he₂ : e ∈ (alg.attendEdge jIdx p.1 p.2 (prev₂.2 p)).filter (fun e => pcEdgeKey e ∈ prev₂.1 p) :=
            hAttEq ▸ he
          change (if e ∈ (alg.attendEdge jIdx p.1 p.2 (prev₁.2 p)).filter (fun e => pcEdgeKey e ∈ prev₁.1 p)
              then some (prev₁.2 e) else none) =
            (if e ∈ (alg.attendEdge jIdx p.1 p.2 (prev₂.2 p)).filter (fun e => pcEdgeKey e ∈ prev₂.1 p)
              then some (prev₂.2 e) else none)
          simp only [he, he₂, ↓reduceIte]
          have hep : e.1.val ≤ p.1.val + 2 ^ j := hHor p (pcEdgeKey e) (Finset.mem_filter.mp he).2
          rw [(ih e (by omega)).2]
        · have he₂ : e ∉ (alg.attendEdge jIdx p.1 p.2 (prev₂.2 p)).filter (fun e => pcEdgeKey e ∈ prev₂.1 p) := by
            intro h; exact he (hAttEq.symm ▸ h)
          change (if e ∈ (alg.attendEdge jIdx p.1 p.2 (prev₁.2 p)).filter (fun e => pcEdgeKey e ∈ prev₁.1 p)
              then some (prev₁.2 e) else none) =
            (if e ∈ (alg.attendEdge jIdx p.1 p.2 (prev₂.2 p)).filter (fun e => pcEdgeKey e ∈ prev₂.1 p)
              then some (prev₂.2 e) else none)
          simp only [he, he₂, ↓reduceIte]

theorem perLayerCoT_runPassLayers_indist {k m L C : ℕ} (alg : PerLayerCoTAlgorithm k m L C)
    (inst₁ inst₂ : LayeredPC k m)
    (hfg : ∀ ℓ : Fin k, ℓ.val < k - 1 → inst₁.funcs ℓ = inst₂.funcs ℓ)
    (p : Fin (C + 1)) (q0₁ q0₂ : Finset (PCVertex k m) × alg.State) (h0 : ℕ)
    (hqEq : q0₁ = q0₂) (hqHor : ∀ v ∈ q0₁.1, v.1.val ≤ h0) :
    ∀ (j : ℕ) (hj : j ≤ L),
      h0 + (2 ^ j - 1) ≤ k - 1 →
      alg.runPassLayers inst₁ p q0₁ j hj = alg.runPassLayers inst₂ p q0₂ j hj
  | 0, _, _ => by simpa [PerLayerCoTAlgorithm.runPassLayers] using hqEq
  | j + 1, hj, hle => by
    have hj' : j ≤ L := Nat.le_of_succ_le hj
    have hp1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
    have hp2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
    have hprevEq := perLayerCoT_runPassLayers_indist alg inst₁ inst₂ hfg p q0₁ q0₂ h0 hqEq hqHor
      j hj' (by omega)
    have hHor := perLayerCoT_runPassLayers_horizon alg inst₁ p q0₁ h0 hqHor j hj'
    set prev₁ := alg.runPassLayers inst₁ p q0₁ j hj'
    set prev₂ := alg.runPassLayers inst₂ p q0₂ j hj'
    have hAttEq :
        (alg.attendQuery p ⟨j, hj⟩ prev₁.2).filter (fun e => pcEdgeKey e ∈ prev₁.1) =
        (alg.attendQuery p ⟨j, hj⟩ prev₂.2).filter (fun e => pcEdgeKey e ∈ prev₂.1) := by
      rw [hprevEq]
    simp only [PerLayerCoTAlgorithm.runPassLayers, PerLayerCoTAlgorithm.queryLayerStep]
    change (prev₁.1 ∪ ((alg.attendQuery p ⟨j, hj⟩ prev₁.2).filter
        (fun e => pcEdgeKey e ∈ prev₁.1)).biUnion (fun e => (alg.layerSnap inst₁ j hj).1 e),
      alg.updateQuery p ⟨j, hj⟩ prev₁.2 (fun e =>
        if e ∈ (alg.attendQuery p ⟨j, hj⟩ prev₁.2).filter (fun e => pcEdgeKey e ∈ prev₁.1)
        then some ((alg.layerSnap inst₁ j hj).2 e) else none)) =
      (prev₂.1 ∪ ((alg.attendQuery p ⟨j, hj⟩ prev₂.2).filter
        (fun e => pcEdgeKey e ∈ prev₂.1)).biUnion (fun e => (alg.layerSnap inst₂ j hj).1 e),
      alg.updateQuery p ⟨j, hj⟩ prev₂.2 (fun e =>
        if e ∈ (alg.attendQuery p ⟨j, hj⟩ prev₂.2).filter (fun e => pcEdgeKey e ∈ prev₂.1)
        then some ((alg.layerSnap inst₂ j hj).2 e) else none))
    apply Prod.ext <;> dsimp only
    · rw [hAttEq, hprevEq]
      congr 1
      refine Finset.biUnion_congr rfl ?_
      intro e he
      rw [← hAttEq] at he
      have heq : e.1.val ≤ h0 + (2 ^ j - 1) := hHor (pcEdgeKey e) (Finset.mem_filter.mp he).2
      exact (perLayerCoT_layerSnap_indist alg inst₁ inst₂ hfg j hj e (by omega)).1
    · rw [hAttEq, hprevEq]
      congr 1
      funext e
      split_ifs with he
      · rw [← hAttEq] at he
        have heq : e.1.val ≤ h0 + (2 ^ j - 1) := hHor (pcEdgeKey e) (Finset.mem_filter.mp he).2
        rw [(perLayerCoT_layerSnap_indist alg inst₁ inst₂ hfg j hj e (by omega)).2]
      · rfl

theorem perLayerCoT_runPasses_indist {k m L C : ℕ} (alg : PerLayerCoTAlgorithm k m L C)
    (inst₁ inst₂ : LayeredPC k m)
    (hu0 : inst₁.u0 = inst₂.u0)
    (hfg : ∀ ℓ : Fin k, ℓ.val < k - 1 → inst₁.funcs ℓ = inst₂.funcs ℓ) :
    ∀ (p : ℕ) (hp : p ≤ C + 1),
      p * (2 ^ L - 1) ≤ k - 1 →
      alg.runPasses inst₁ p hp = alg.runPasses inst₂ p hp
  | 0, _, _ => by simp [PerLayerCoTAlgorithm.runPasses, hu0]
  | p + 1, hp, hle => by
    have hp' : p ≤ C + 1 := Nat.le_of_succ_le hp
    have hmul : p * (2 ^ L - 1) + (2 ^ L - 1) = (p + 1) * (2 ^ L - 1) := by ring
    have hprevEq := perLayerCoT_runPasses_indist alg inst₁ inst₂ hu0 hfg p hp' (by omega)
    have hHor := perLayerCoT_runPasses_horizon alg inst₁ p hp'
    exact perLayerCoT_runPassLayers_indist alg inst₁ inst₂ hfg ⟨p, hp⟩ _ _ (p * (2 ^ L - 1))
      hprevEq hHor L (Nat.le_refl L) (by omega)

theorem le_K_CoT_of_exists_PerLayerCoTAlgorithm {L C k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    (h : ∃ alg : PerLayerCoTAlgorithm k m L C, alg.SolvesPC) : k ≤ K_CoT L C := by
  rcases h with ⟨alg, hsol⟩
  by_contra hlt
  have hle : (C + 1) * (2 ^ L - 1) ≤ k - 1 := by unfold K_CoT at hlt; omega
  have hind := perLayerCoT_runPasses_indist alg (flipInstZero k m hm) (flipInstOne k m hm)
    rfl (flipInst_agree_lt k m hm) (C + 1) (Nat.le_refl (C + 1)) hle
  have heval : alg.eval (flipInstZero k m hm) = alg.eval (flipInstOne k m hm) := by
    unfold PerLayerCoTAlgorithm.eval
    rw [hind]
  rw [hsol (flipInstZero k m hm), hsol (flipInstOne k m hm)] at heval
  exact flipInst_answer_ne k m hk hm heval

theorem perLayerCoTAlgorithm_solvesPC_iff (L C k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m) :
    (∃ alg : PerLayerCoTAlgorithm k m L C, alg.SolvesPC) ↔ k ≤ K_CoT L C :=
  ⟨le_K_CoT_of_exists_PerLayerCoTAlgorithm hk hm, exists_PerLayerCoTAlgorithm_of_le_K_CoT⟩

/-! ### 5. Main Theorem 2(b) Bundled Verification -/

/-- Complete proof of **Main Theorem 2(b)** matching `MainTheorem2Spec` clauses 6–10 verbatim. -/
theorem mainTheorem2b :
    (∀ (σ : Schedule) (k m : ℕ), 1 ≤ k → 2 ≤ m →
        ((∃ alg : KVAlgorithm k m σ, alg.SolvesPC) ↔ k ≤ K_cap σ)) ∧
    (∀ (L C k m : ℕ), 1 ≤ L → 1 ≤ k → 2 ≤ m →
        ((∃ alg : PerLayerCoTAlgorithm k m L C, alg.SolvesPC) ↔ k ≤ K_CoT L C)) ∧
    (∀ L : ℕ, 1 ≤ L → K_cap (frontLoaded (L - 1) 1) = K_CoT L 0) ∧
    (∀ L C : ℕ, 2 ≤ L → 1 ≤ C →
        K_cap (frontLoaded (L - 1) (C * L + 1)) = K_CoT L C + C * ((L - 2) * 2 ^ (L - 1) + 1) ∧
        C ≤ C * ((L - 2) * 2 ^ (L - 1) + 1) ∧
        K_CoT L C < K_cap (frontLoaded (L - 1) (C * L + 1))) ∧
    (∀ L : ℕ, 2 ≤ L → L * (2 ^ L - 1) < 2 * (L * 2 ^ (L - 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ k m hk hm; exact kvAlgorithm_solvesPC_iff σ k m hk hm
  · intro L C k m _ hk hm; exact perLayerCoTAlgorithm_solvesPC_iff L C k m hk hm
  · exact K_cap_frontLoaded_eq_K_CoT_zero
  · exact K_cap_topLayerLoop_dominates_CoT
  · exact cot_slope_gt_half_L

end

end RefreshCoT
