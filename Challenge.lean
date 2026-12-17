module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log

/-!
# Refresh-Scheduled and Chain-of-Thought Transformers:
# Unconditional Multi-Layer CoT Lower Bounds, Exact Schedule Optimality,
# and Verification–Generation Phase Transitions
## Palomar Challenge Specification (`Challenge.lean`)

Mathlib-only formal specification and target theorem declarations for Palomar Registry
Comparator verification of `kpcpark/refresh-cot-transformers` (Zenodo Version DOI
`10.5281/zenodo.25143844`, Concept DOI `10.5281/zenodo.25143843`; archival `v1.0.0` PDF preserved
unchanged at `paper/Main.pdf`). Every definition and theorem type matches `RefreshCoT/Statement.lean`
and `RefreshCoT/Master.lean` verbatim; the six target theorems carry `sorry` here and are proved
without `sorry` in `Solution.lean` using strictly `{propext, Classical.choice, Quot.sound}`.

### Provenance & Model-Scope Notes
- **A1** (`arXiv:2402.09268v1`, Sanford–Hsu–Telgarsky, background): motivates pointer doubling
  (`2^r - 1` capacity formula) and the §5.4 depth-vs-CoT question; `MainTheorem1Spec` cl. 5 proves
  a finite-precision bit-budget lower bound and a separate exact-real (`ℝ`) execution upper bound
  without claiming a common fixed-precision realization.
- **A2** (`arXiv:2412.02975v1`, Chen–Peng–Wu, adapts): `MainTheorem1Spec` cl. 1–2 & 4 recover the
  `C = 0` causal `T-FuncComp` lower bound and adapt `Lem. 3.1`/`Thm. 1.1`/`Thm. 4.1` to multi-layer
  `C ≥ 0` CoT and causal block-refresh schedules (`f = 0` recovers causal block refresh only).
- **A3** (`arXiv:2612.12433v1`, Xie et al., adapts): `MainTheorem1Spec` cl. 3 & 6 reprove/adapt
  frozen-KV `PC` lower bounds without external NW93 axioms; `MainTheorem2Spec` cl. 4 recovers
  `(f+1)2^r - 1`; `MainTheorem3Spec` cl. 1 & 3 reprove `DISJ_m`; `MainTheorem4Spec` cl. 1 adapts
  exact-real width-9 `PC_{k,m}` to arbitrary schedules. Remaining clauses are original contributions.
-/

namespace RefreshCoT

@[expose] public section

open Finset

set_option genInjectivity false
set_option genSizeOfSpec false

/-! ### 1. Refresh Schedules & Exact Capacity (`StepKind`, `Schedule`, `K_cap`, `K_CoT`) -/

/-- A single attention step: full-context KV refresh (`R`, `isRefresh = true`) or frozen-KV query step (`F`). -/
structure StepKind : Type where
  isRefresh : Bool
  deriving DecidableEq, Repr

def StepKind.R : StepKind := ⟨true⟩
def StepKind.F : StepKind := ⟨false⟩

abbrev Schedule : Type := List StepKind
def refreshCount (σ : Schedule) : ℕ := σ.count StepKind.R
def frozenCount (σ : Schedule) : ℕ := σ.count StepKind.F
def frontLoaded (r f : ℕ) : Schedule := List.replicate r StepKind.R ++ List.replicate f StepKind.F
def backLoaded (r f : ℕ) : Schedule := List.replicate f StepKind.F ++ List.replicate r StepKind.R
def refreshBefore (σ : Schedule) (t : ℕ) : ℕ := (σ.take t).count StepKind.R

/-- Exact dynamical state `(c_t, q_t)` update along a refresh schedule `σ`. -/
def scheduleStepState (st : ℕ × ℕ) (s : StepKind) : ℕ × ℕ :=
  if s.isRefresh then (2 * st.1, st.2 + st.1) else (st.1, st.2 + st.1)

def scheduleRunState (σ : Schedule) : ℕ × ℕ := σ.foldl scheduleStepState (1, 0)
def scheduleHorizon (σ : Schedule) : ℕ := (scheduleRunState σ).2

/-- Frozen-step contribution `∑_{σ_t = F} 2^{r_{<t}(σ)}`, closed-form capacity `K_cap(σ)`,
inversion deficit, and Per-Layer Decoder CoT capacity `K_CoT(L, C) = (C + 1)(2^L - 1)`. -/
def frozenContribution (σ : Schedule) : ℕ :=
  ∑ i : Fin σ.length, if σ.get i = StepKind.F then 2 ^ refreshBefore σ i.val else 0

def K_cap (σ : Schedule) : ℕ := (2 ^ refreshCount σ - 1) + frozenContribution σ

def inversionDeficit (σ : Schedule) : ℕ :=
  ∑ i : Fin σ.length, if σ.get i = StepKind.F then 2 ^ refreshCount σ - 2 ^ refreshBefore σ i.val else 0

def K_CoT (L C : ℕ) : ℕ := (C + 1) * (2 ^ L - 1)

/-! ### 2. Layered Pointer Chasing (`PC_{k,m}`) & Known-Vertex Pointer-Closure -/

/-- Layered pointer-chasing instance `PC_{k,m}` (`A3 §2.3`): `k` maps `Fin m → Fin m` and `u0`. -/
structure LayeredPC (k m : ℕ) where
  funcs : Fin k → Fin m → Fin m
  u0 : Fin m

def LayeredPC.hop {k m : ℕ} (inst : LayeredPC k m) : (t : ℕ) → t ≤ k → Fin m
  | 0, _ => inst.u0
  | t + 1, ht => inst.funcs ⟨t, ht⟩ (inst.hop t (Nat.le_of_succ_le ht))

def LayeredPC.answer {k m : ℕ} (inst : LayeredPC k m) : Fin m := inst.hop k (Nat.le_refl k)
abbrev PCVertex (k m : ℕ) : Type := Fin (k + 1) × Fin m
abbrev PCEdgeId (k m : ℕ) : Type := Fin k × Fin m
def pcEdgeKey {k m : ℕ} (e : PCEdgeId k m) : PCVertex k m := (e.1.castSucc, e.2)

/-- Arbitrary-head content-addressed Known-Vertex Pointer-Closure algorithm over schedule `σ`. -/
structure KVAlgorithm (k m : ℕ) (σ : Schedule) where
  State : Type
  initEdge : Fin k → Fin m → Fin m → State
  initQuery : Fin m → State
  attendEdge : (t : Fin σ.length) → Fin k → Fin m → State → Finset (PCEdgeId k m)
  attendQuery : (t : Fin σ.length) → State → Finset (PCEdgeId k m)
  updateEdge : (t : Fin σ.length) → Fin k → Fin m → State → (PCEdgeId k m → Option State) → State
  updateQuery : (t : Fin σ.length) → State → (PCEdgeId k m → Option State) → State
  readout : State → Fin m

structure KVConfig (k m : ℕ) (State : Type) where
  edgeKnown : PCEdgeId k m → Finset (PCVertex k m)
  edgeSt : PCEdgeId k m → State
  snapKnown : PCEdgeId k m → Finset (PCVertex k m)
  snapSt : PCEdgeId k m → State
  queryKnown : Finset (PCVertex k m)
  querySt : State

def KVAlgorithm.initConfig {k m : ℕ} {σ : Schedule} (alg : KVAlgorithm k m σ)
    (inst : LayeredPC k m) : KVConfig k m alg.State where
  edgeKnown e := {(e.1.castSucc, e.2), (e.1.succ, inst.funcs e.1 e.2)}
  edgeSt e := alg.initEdge e.1 e.2 (inst.funcs e.1 e.2)
  snapKnown e := {(e.1.castSucc, e.2), (e.1.succ, inst.funcs e.1 e.2)}
  snapSt e := alg.initEdge e.1 e.2 (inst.funcs e.1 e.2)
  queryKnown := {(0, inst.u0)}
  querySt := alg.initQuery inst.u0

def KVAlgorithm.stepConfig {k m : ℕ} {σ : Schedule} (alg : KVAlgorithm k m σ)
    (t : Fin σ.length) (cfg : KVConfig k m alg.State) : KVConfig k m alg.State :=
  let qAtt := (alg.attendQuery t cfg.querySt).filter (fun e => pcEdgeKey e ∈ cfg.queryKnown)
  let qKnown' := cfg.queryKnown ∪ qAtt.biUnion (fun e => cfg.snapKnown e)
  let qSt' := alg.updateQuery t cfg.querySt (fun e => if e ∈ qAtt then some (cfg.snapSt e) else none)
  if (σ.get t).isRefresh then
    let eAtt (p : PCEdgeId k m) :=
      (alg.attendEdge t p.1 p.2 (cfg.edgeSt p)).filter (fun e => pcEdgeKey e ∈ cfg.edgeKnown p)
    let eKnown' (p : PCEdgeId k m) := cfg.edgeKnown p ∪ (eAtt p).biUnion (fun e => cfg.snapKnown e)
    let eSt' (p : PCEdgeId k m) :=
      alg.updateEdge t p.1 p.2 (cfg.edgeSt p) (fun e => if e ∈ eAtt p then some (cfg.snapSt e) else none)
    { edgeKnown := eKnown', edgeSt := eSt', snapKnown := eKnown', snapSt := eSt',
      queryKnown := qKnown', querySt := qSt' }
  else { cfg with queryKnown := qKnown', querySt := qSt' }

def KVAlgorithm.runPrefix {k m : ℕ} {σ : Schedule} (alg : KVAlgorithm k m σ)
    (inst : LayeredPC k m) : (n : ℕ) → n ≤ σ.length → KVConfig k m alg.State
  | 0, _ => alg.initConfig inst
  | n + 1, hn => alg.stepConfig ⟨n, hn⟩ (alg.runPrefix inst n (Nat.le_of_succ_le hn))

def KVAlgorithm.eval {k m : ℕ} {σ : Schedule} (alg : KVAlgorithm k m σ) (inst : LayeredPC k m) : Fin m :=
  alg.readout (alg.runPrefix inst σ.length (Nat.le_refl σ.length)).querySt

def KVAlgorithm.SolvesPC {k m : ℕ} {σ : Schedule} (alg : KVAlgorithm k m σ) : Prop :=
  ∀ inst : LayeredPC k m, alg.eval inst = inst.answer

/-- Standard `L`-layer per-layer-cached Decoder with `C` CoT tokens under Known-Vertex Pointer-Closure. -/
structure PerLayerCoTAlgorithm (k m L C : ℕ) where
  State : Type
  initEdge : Fin k → Fin m → Fin m → State
  initQuery : Fin m → State
  attendEdge : (j : Fin (L - 1)) → Fin k → Fin m → State → Finset (PCEdgeId k m)
  updateEdge : (j : Fin (L - 1)) → Fin k → Fin m → State → (PCEdgeId k m → Option State) → State
  attendQuery : (p : Fin (C + 1)) → (j : Fin L) → State → Finset (PCEdgeId k m)
  updateQuery : (p : Fin (C + 1)) → (j : Fin L) → State → (PCEdgeId k m → Option State) → State
  readout : State → Fin m

def PerLayerCoTAlgorithm.layerSnap {k m L C : ℕ} (alg : PerLayerCoTAlgorithm k m L C)
    (inst : LayeredPC k m) : (j : ℕ) → j < L →
    (PCEdgeId k m → Finset (PCVertex k m)) × (PCEdgeId k m → alg.State)
  | 0, _ =>
    (fun e => {(e.1.castSucc, e.2), (e.1.succ, inst.funcs e.1 e.2)},
     fun e => alg.initEdge e.1 e.2 (inst.funcs e.1 e.2))
  | j + 1, hj =>
    let prev := alg.layerSnap inst j (Nat.lt_of_succ_lt hj)
    let jIdx : Fin (L - 1) := ⟨j, Nat.lt_sub_of_add_lt hj⟩
    let att (p : PCEdgeId k m) :=
      (alg.attendEdge jIdx p.1 p.2 (prev.2 p)).filter (fun e => pcEdgeKey e ∈ prev.1 p)
    (fun p => prev.1 p ∪ (att p).biUnion (fun e => prev.1 e),
     fun p => alg.updateEdge jIdx p.1 p.2 (prev.2 p) (fun e => if e ∈ att p then some (prev.2 e) else none))

def PerLayerCoTAlgorithm.queryLayerStep {k m L C : ℕ} (alg : PerLayerCoTAlgorithm k m L C)
    (inst : LayeredPC k m) (p : Fin (C + 1)) (j : Fin L)
    (q : Finset (PCVertex k m) × alg.State) : Finset (PCVertex k m) × alg.State :=
  let snap := alg.layerSnap inst j.val j.isLt
  let att := (alg.attendQuery p j q.2).filter (fun e => pcEdgeKey e ∈ q.1)
  (q.1 ∪ att.biUnion (fun e => snap.1 e),
   alg.updateQuery p j q.2 (fun e => if e ∈ att then some (snap.2 e) else none))

def PerLayerCoTAlgorithm.runPassLayers {k m L C : ℕ} (alg : PerLayerCoTAlgorithm k m L C)
    (inst : LayeredPC k m) (p : Fin (C + 1)) (q0 : Finset (PCVertex k m) × alg.State) :
    (j : ℕ) → j ≤ L → Finset (PCVertex k m) × alg.State
  | 0, _ => q0
  | j + 1, hj => alg.queryLayerStep inst p ⟨j, hj⟩ (alg.runPassLayers inst p q0 j (Nat.le_of_succ_le hj))

def PerLayerCoTAlgorithm.runPasses {k m L C : ℕ} (alg : PerLayerCoTAlgorithm k m L C)
    (inst : LayeredPC k m) : (p : ℕ) → p ≤ C + 1 → Finset (PCVertex k m) × alg.State
  | 0, _ => ({(0, inst.u0)}, alg.initQuery inst.u0)
  | p + 1, hp =>
    alg.runPassLayers inst ⟨p, hp⟩ (alg.runPasses inst p (Nat.le_of_succ_le hp)) L (Nat.le_refl L)

def PerLayerCoTAlgorithm.eval {k m L C : ℕ} (alg : PerLayerCoTAlgorithm k m L C)
    (inst : LayeredPC k m) : Fin m :=
  alg.readout (alg.runPasses inst (C + 1) (Nat.le_refl (C + 1))).2

def PerLayerCoTAlgorithm.SolvesPC {k m L C : ℕ} (alg : PerLayerCoTAlgorithm k m L C) : Prop :=
  ∀ inst : LayeredPC k m, alg.eval inst = inst.answer

/-! ### 3. Discrete-Convex Pareto Frontier & Minimum Refresh SLA -/

def ceilHalf (a : ℕ) : ℕ := (a + 1) / 2
def paretoObj (lam : ℝ) (k r : ℕ) : ℝ := lam * (r : ℝ) + ((k / 2 ^ r : ℕ) : ℝ)
def paretoDelta (lam : ℝ) (k r : ℕ) : ℝ := paretoObj lam k (r + 1) - paretoObj lam k r
def IsParetoMin (lam : ℝ) (k rStar : ℕ) : Prop := ∀ r : ℕ, paretoObj lam k rStar ≤ paretoObj lam k r
def slaCap (L_max r : ℕ) : ℕ := (L_max - r + 1) * 2 ^ r - 1
def r_min (k L_max : ℕ) : ℕ :=
  ((List.range (L_max + 1)).find? (fun r => decide (k ≤ slaCap L_max r))).getD L_max

/-! ### 4. Two-Party Communication, Sparse-Bridge Hybrid Models, `DISJ_m` & `GateVerify_m` -/

abbrev Bits (m : ℕ) : Type := Fin m → Bool
def disjTask {m : ℕ} (x y : Bits m) : Bool := decide (∀ u : Fin m, !(x u && y u))
def gateVerifyTask {m : ℕ} (x y val : Bits m) : Bool := decide (∀ u : Fin m, val u = !(x u && y u))

structure Party : Type where
  isAlice : Bool
  deriving DecidableEq, Repr

def Party.alice : Party := ⟨true⟩
def Party.bob : Party := ⟨false⟩
def Party.other (p : Party) : Party := ⟨!p.isAlice⟩

/-- Deterministic `d`-bit two-party protocol tree (output party evaluates locally from `(input, τ)`). -/
def CommTree (X Y : Type) : ℕ → Type
  | 0 => (X → Bool) ⊕ (Y → Bool)
  | d + 1 => ((X → Bool) ⊕ (Y → Bool)) × CommTree X Y d × CommTree X Y d

def CommTree.eval {X Y : Type} : {d : ℕ} → CommTree X Y d → X → Y → Bool
  | 0, .inl out, x, _ => out x
  | 0, .inr out, _, y => out y
  | _ + 1, (.inl bit, lo, hi), x, y => if bit x then CommTree.eval hi x y else CommTree.eval lo x y
  | _ + 1, (.inr bit, lo, hi), x, y => if bit y then CommTree.eval hi x y else CommTree.eval lo x y

def CommTree.transcript {X Y : Type} : {d : ℕ} → CommTree X Y d → X → Y → (Fin d → Bool)
  | 0, _, _, _ => Fin.elim0
  | _ + 1, (.inl bit, lo, hi), x, y =>
    Fin.cons (bit x) (if bit x then CommTree.transcript hi x y else CommTree.transcript lo x y)
  | _ + 1, (.inr bit, lo, hi), x, y =>
    Fin.cons (bit y) (if bit y then CommTree.transcript hi x y else CommTree.transcript lo x y)

/-- Single-token cross-partition message round of `B_msg` bits covering `(h_q, M_owner)`. -/
structure MsgRound (X Y : Type) (prevBits B_msg : ℕ) where
  sender : Party
  sendA : X → (Fin prevBits → Bool) → (Fin B_msg → Bool)
  sendB : Y → (Fin prevBits → Bool) → (Fin B_msg → Bool)

def MsgRound.run {X Y : Type} {prevBits B_msg : ℕ} (r : MsgRound X Y prevBits B_msg)
    (x : X) (y : Y) (τ : Fin prevBits → Bool) : Fin (prevBits + B_msg) → Bool :=
  Fin.append τ (if r.sender.isAlice then r.sendA x τ else r.sendB y τ)

/-- One cross-cut non-query bridge token's 2-way round-trip (`2 · B_msg` bits). -/
structure BridgeExchange (X Y : Type) (prevBits B_msg : ℕ) where
  owner : Party
  fwdA : X → (Fin prevBits → Bool) → (Fin B_msg → Bool)
  fwdB : Y → (Fin prevBits → Bool) → (Fin B_msg → Bool)
  bwdA : X → (Fin (prevBits + B_msg) → Bool) → (Fin B_msg → Bool)
  bwdB : Y → (Fin (prevBits + B_msg) → Bool) → (Fin B_msg → Bool)

/-- `c` total cross-cut non-query bridge tokens across the cut. -/
def BridgeChain (X Y : Type) (B_msg : ℕ) : ℕ → ℕ → Type
  | _, 0 => Unit
  | prevBits, c + 1 =>
    BridgeExchange X Y prevBits B_msg × BridgeChain X Y B_msg (prevBits + B_msg + B_msg) c

def bridgeOutBits (prevBits B_msg : ℕ) : ℕ → ℕ
  | 0 => prevBits
  | c' + 1 => bridgeOutBits (prevBits + B_msg + B_msg) B_msg c'

def BridgeChain.run {X Y : Type} {B_msg : ℕ} :
    (c prevBits : ℕ) → BridgeChain X Y B_msg prevBits c →
    X → Y → (Fin prevBits → Bool) → (Fin (bridgeOutBits prevBits B_msg c) → Bool)
  | 0, _, (), _, _, τ => τ
  | c + 1, _, (ex, rest), x, y, τ =>
    let τ1 := (⟨ex.owner, ex.fwdA, ex.fwdB⟩ : MsgRound X Y _ B_msg).run x y τ
    BridgeChain.run c _ rest x y ((⟨ex.owner.other, ex.bwdA, ex.bwdB⟩ : MsgRound X Y _ B_msg).run x y τ1)

/-- Exact `c`-bridge hybrid communication protocol over schedule `σ`. -/
def SparseBridgeProto (X Y : Type) (c B_msg : ℕ) : ℕ → Schedule → Type
  | prevBits, [] => Party × (X → (Fin prevBits → Bool) → Bool) × (Y → (Fin prevBits → Bool) → Bool)
  | prevBits, ⟨false⟩ :: σ => MsgRound X Y prevBits B_msg × SparseBridgeProto X Y c B_msg (prevBits + B_msg) σ
  | prevBits, ⟨true⟩ :: σ =>
    MsgRound X Y prevBits B_msg × BridgeChain X Y B_msg (prevBits + B_msg) c ×
      SparseBridgeProto X Y c B_msg (bridgeOutBits (prevBits + B_msg) B_msg c) σ

def SparseBridgeProto.evalFrom {X Y : Type} {c B_msg : ℕ} :
    (σ : Schedule) → (prevBits : ℕ) → SparseBridgeProto X Y c B_msg prevBits σ →
    X → Y → (Fin prevBits → Bool) → Bool
  | [], _, (outParty, outA, outB), x, y, τ => if outParty.isAlice then outA x τ else outB y τ
  | ⟨false⟩ :: σ, _, (qMsg, next), x, y, τ => SparseBridgeProto.evalFrom σ _ next x y (qMsg.run x y τ)
  | ⟨true⟩ :: σ, _, (qMsg, bridges, next), x, y, τ =>
    SparseBridgeProto.evalFrom σ _ next x y (BridgeChain.run c _ bridges x y (qMsg.run x y τ))

def SparseBridgeProto.eval {X Y : Type} {c B_msg : ℕ} {σ : Schedule}
    (P : SparseBridgeProto X Y c B_msg 0 σ) (x : X) (y : Y) : Bool :=
  SparseBridgeProto.evalFrom σ 0 P x y Fin.elim0

/-! ### 5. `T-FuncComp`, `HybAR(σ, B)`, and Finite-Precision Causal/Frozen Models -/

def ceilLog2 (n : ℕ) : ℕ := Nat.clog 2 n
def funcCompDom (m : ℕ) (ns : ℕ → ℕ) : ℕ → ℕ | 0 => m | ℓ + 1 => ns ℓ * funcCompDom m ns ℓ

/-- Instance of `T-FuncComp` (`A2 Def. 2.1`): `z0 ∈ [m]`, gating vector `w`, tables `zf`. -/
structure FuncCompInst (T m : ℕ) (ns : ℕ → ℕ) where
  z0 : Fin (funcCompDom m ns 0)
  w : (j : Fin (T - 1)) → Fin (ns j.val)
  zf : (ℓ : Fin T) → Fin (funcCompDom m ns ℓ.val) → Fin (funcCompDom m ns ℓ.val)

def mixedRadixIdx {m : ℕ} {ns : ℕ → ℕ} (j : ℕ) (wj : Fin (ns j))
    (i : Fin (funcCompDom m ns j)) : Fin (funcCompDom m ns (j + 1)) :=
  ⟨wj.val * funcCompDom m ns j + i.val,
   Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt (wj.val * funcCompDom m ns j))
     (Nat.succ_mul wj.val (funcCompDom m ns j) ▸ Nat.mul_le_mul_right (funcCompDom m ns j) wj.isLt)⟩

def FuncCompInst.evalLayer {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) :
    (ℓ : ℕ) → ℓ < T → Fin (funcCompDom m ns ℓ)
  | 0, h0 => inst.zf ⟨0, h0⟩ inst.z0
  | ℓ + 1, hℓ =>
    inst.zf ⟨ℓ + 1, hℓ⟩ (mixedRadixIdx ℓ (inst.w ⟨ℓ, Nat.lt_sub_of_add_lt hℓ⟩)
      (inst.evalLayer ℓ (Nat.lt_of_succ_lt hℓ)))

def FuncCompInst.answer {T m : ℕ} {ns : ℕ → ℕ} (hT : 1 ≤ T)
    (inst : FuncCompInst T m ns) : Fin (funcCompDom m ns (T - 1)) :=
  inst.evalLayer (T - 1) (Nat.sub_lt hT Nat.zero_lt_one)

/-- Exact power-of-2 towers for Theorem 1b (`HybAR`) and Theorem 1c (single-exponential `r = 0`). -/
def hybarHalfK (T B : ℕ) : ℕ := ceilLog2 B + 3 * ceilLog2 T + 3 * T * T + 8
def hybarEK (T B : ℕ) : ℕ := 4 * ((hybarHalfK T B + 1) / 2)
def hybarEm (T B : ℕ) : ℕ := hybarEK T B * ((∑ j ∈ Finset.range T, 8 ^ j) + 1)
def hybarEn (T B : ℕ) (j : ℕ) : ℕ := 4 * hybarEK T B * 8 ^ (T - j - 2)
def hybarM (T B : ℕ) : ℕ := 2 ^ hybarEm T B
def hybarNs (T B : ℕ) (j : ℕ) : ℕ := 2 ^ hybarEn T B j
def frozenEx (f B : ℕ) : ℕ := max 8 (ceilLog2 B + ceilLog2 f + 3 * f + 6)
def frozenEm (f B : ℕ) : ℕ := 4 * ((1 + (f + 1) * frozenEx f B + 2) / 3 + 1)
def frozenM (f B : ℕ) : ℕ := 2 ^ frozenEm f B

/-- Hybrid Autoregressive Communication Protocol `HybAR(σ, B)` (`A2 Lem. 3.1` generalized to `σ`). -/
structure HybARProtocol (P : ℕ) (CtxIn : Fin P → Type) (QIn Out : Type)
    (tokCount : Fin P → ℕ) (σ : Schedule) (B : ℕ) where
  CtxState : Fin P → Type
  QState : Type
  initCtx : (i : Fin P) → CtxIn i → CtxState i
  initQ : QIn → QState
  msgCtx : (t : Fin σ.length) → (i j : Fin P) → i.val < j.val →
    CtxState j → CtxState i → (Fin (2 * B * tokCount i) → Bool)
  updateCtx : (t : Fin σ.length) → (i : Fin P) → CtxState i →
    ((j : Fin P) → i.val < j.val → (Fin (2 * B * tokCount i) → Bool)) → CtxState i
  msgToQ : (t : Fin σ.length) → (j : Fin P) → CtxState j → QState → (Fin (2 * B) → Bool)
  updateQ : (t : Fin σ.length) → QState → ((j : Fin P) → (Fin (2 * B) → Bool)) → QState
  readout : QState → Out

def HybARProtocol.runPrefix {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {σ : Schedule} {B : ℕ}
    (H : HybARProtocol P CtxIn QIn Out tokCount σ B) (x : (i : Fin P) → CtxIn i) (w : QIn) :
    (n : ℕ) → n ≤ σ.length → ((i : Fin P) → H.CtxState i) × H.QState
  | 0, _ => (fun i => H.initCtx i (x i), H.initQ w)
  | n + 1, hn =>
    let st := H.runPrefix x w n (Nat.le_of_succ_le hn)
    let t : Fin σ.length := ⟨n, hn⟩
    let q' := H.updateQ t st.2 (fun j => H.msgToQ t j (st.1 j) st.2)
    if (σ.get t).isRefresh then
      (fun i => H.updateCtx t i (st.1 i) (fun j hij => H.msgCtx t i j hij (st.1 j) (st.1 i)), q')
    else (st.1, q')

def HybARProtocol.eval {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {σ : Schedule} {B : ℕ}
    (H : HybARProtocol P CtxIn QIn Out tokCount σ B) (x : (i : Fin P) → CtxIn i) (w : QIn) : Out :=
  H.readout (H.runPrefix x w σ.length (Nat.le_refl σ.length)).2

def FuncCompCtxIn (T m : ℕ) (ns : ℕ → ℕ) (i : Fin (T + 1)) : Type :=
  match i.val with | 0 => Fin (funcCompDom m ns 0) | ℓ + 1 => Fin (funcCompDom m ns ℓ) → Fin (funcCompDom m ns ℓ)
def funcCompTokCount (T m : ℕ) (ns : ℕ → ℕ) (i : Fin (T + 1)) : ℕ :=
  match i.val with | 0 => 1 | ℓ + 1 => funcCompDom m ns ℓ
abbrev FuncCompQIn (T : ℕ) (ns : ℕ → ℕ) : Type := (j : Fin (T - 1)) → Fin (ns j.val)
def FuncCompInst.toCtx {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns)
    (i : Fin (T + 1)) : FuncCompCtxIn T m ns i :=
  match i with | ⟨0, _⟩ => inst.z0 | ⟨ℓ + 1, hℓ⟩ => inst.zf ⟨ℓ, Nat.lt_of_succ_lt_succ hℓ⟩

def PCConvACtxIn (f m : ℕ) (i : Fin (f + 1)) : Type :=
  match i.val with | 0 => Fin m | _ + 1 => Fin m → Fin m
def pcConvATokCount (f m : ℕ) (i : Fin (f + 1)) : ℕ :=
  match i.val with | 0 => 1 | _ + 1 => m
def LayeredPC.toConvACtx {f m : ℕ} (inst : LayeredPC f m) (i : Fin (f + 1)) : PCConvACtxIn f m i :=
  match i with | ⟨0, _⟩ => inst.u0 | ⟨ℓ + 1, hℓ⟩ => inst.funcs ⟨ℓ, Nat.lt_of_succ_lt_succ hℓ⟩
def PCConvBCtxIn (k m : ℕ) (_ : Fin k) : Type := Fin m → Fin m
def pcConvBTokCount (k m : ℕ) (_ : Fin k) : ℕ := m

/-- Finite-precision Causal Hybrid Refresh-Scheduled Transformer over `P` prompt blocks
(each refresh step updates block `i` only from strictly higher-indexed blocks `j > i`, so `f = 0`
recovers causal block refresh rather than bidirectional full refresh). -/
structure FinPrecCausalHybrid (P : ℕ) (CtxIn : Fin P → Type) (QIn Out : Type)
    (tokCount : Fin P → ℕ) (σ : Schedule) (B : ℕ) where
  Emb : Type
  initTok : (i : Fin P) → CtxIn i → Fin (tokCount i) → Emb
  initQ : QIn → Emb
  blockSummary : (t : Fin σ.length) → (j : Fin P) → (Fin (tokCount j) → Emb) → Emb → (Fin (2 * B) → Bool)
  updateTok : (t : Fin σ.length) → (i : Fin P) → (u : Fin (tokCount i)) →
    (Fin (tokCount i) → Emb) → ((j : Fin P) → i.val < j.val → (Fin (2 * B) → Bool)) → Emb
  updateQ : (t : Fin σ.length) → Emb → ((j : Fin P) → (Fin (2 * B) → Bool)) → Emb
  readout : Emb → Out

def FinPrecCausalHybrid.runPrefix {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {σ : Schedule} {B : ℕ}
    (M : FinPrecCausalHybrid P CtxIn QIn Out tokCount σ B) (x : (i : Fin P) → CtxIn i) (w : QIn) :
    (n : ℕ) → n ≤ σ.length → ((i : Fin P) → Fin (tokCount i) → M.Emb) × M.Emb
  | 0, _ => (fun i => M.initTok i (x i), M.initQ w)
  | n + 1, hn =>
    let st := M.runPrefix x w n (Nat.le_of_succ_le hn)
    let t : Fin σ.length := ⟨n, hn⟩
    let q' := M.updateQ t st.2 (fun j => M.blockSummary t j (st.1 j) st.2)
    if (σ.get t).isRefresh then
      (fun i u => M.updateTok t i u (st.1 i) (fun j _ => M.blockSummary t j (st.1 j) (st.1 i u)), q')
    else (st.1, q')

def FinPrecCausalHybrid.eval {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {σ : Schedule} {B : ℕ}
    (M : FinPrecCausalHybrid P CtxIn QIn Out tokCount σ B) (x : (i : Fin P) → CtxIn i) (w : QIn) : Out :=
  M.readout (M.runPrefix x w σ.length (Nat.le_refl σ.length)).2

/-- Finite-precision `L`-layer Causal Decoder with `C` explicit CoT tokens. -/
structure FinPrecCausalDecoderCoT (P : ℕ) (CtxIn : Fin P → Type) (QIn Out : Type)
    (tokCount : Fin P → ℕ) (L C B : ℕ) where
  Emb : Type
  Vocab : Type
  initTok : (i : Fin P) → CtxIn i → Fin (tokCount i) → Emb
  initQ : QIn → Emb
  prefillSummary : (ℓ : Fin L) → (j : Fin P) → (Fin (tokCount j) → Emb) → Emb → (Fin (2 * B) → Bool)
  prefillTok : (ℓ : Fin (L - 1)) → (i : Fin P) → (u : Fin (tokCount i)) →
    (Fin (tokCount i) → Emb) → ((j : Fin P) → i.val < j.val → (Fin (2 * B) → Bool)) → Emb
  prefillQ : (ℓ : Fin L) → Emb → ((j : Fin P) → (Fin (2 * B) → Bool)) → Emb
  emitCoT : Emb → Vocab
  embedCoT : (c : Fin C) → Vocab → Emb
  decodeSummary : (c : Fin C) → (ℓ : Fin L) → (j : Fin P) → (Fin (tokCount j) → Emb) → Emb → (Fin (2 * B) → Bool)
  decodeStep : (c : Fin C) → (ℓ : Fin L) → Emb → (Fin (c.val + 1) → Emb) → ((j : Fin P) → (Fin (2 * B) → Bool)) → Emb
  readout : Emb → Out

def FinPrecCausalDecoderCoT.prefillKV {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {L C B : ℕ}
    (M : FinPrecCausalDecoderCoT P CtxIn QIn Out tokCount L C B) (x : (i : Fin P) → CtxIn i) :
    (ℓ : ℕ) → ℓ < L → (i : Fin P) → Fin (tokCount i) → M.Emb
  | 0, _ => fun i => M.initTok i (x i)
  | ℓ + 1, hℓ =>
    let prev := M.prefillKV x ℓ (Nat.lt_of_succ_lt hℓ)
    fun i u => M.prefillTok ⟨ℓ, Nat.lt_sub_of_add_lt hℓ⟩ i u (prev i)
      (fun j _ => M.prefillSummary ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩ j (prev j) (prev i u))

def FinPrecCausalDecoderCoT.runPrefillQ {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {L C B : ℕ}
    (M : FinPrecCausalDecoderCoT P CtxIn QIn Out tokCount L C B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) : (ℓ : ℕ) → ℓ ≤ L → ((r : Fin ℓ) → M.Emb) × M.Emb
  | 0, _ => (Fin.elim0, M.initQ w)
  | ℓ + 1, hℓ =>
    let prev := M.runPrefillQ x w ℓ (Nat.le_of_succ_le hℓ)
    let kv := M.prefillKV x ℓ hℓ
    (Fin.snoc prev.1 prev.2,
     M.prefillQ ⟨ℓ, hℓ⟩ prev.2 (fun j => M.prefillSummary ⟨ℓ, hℓ⟩ j (kv j) prev.2))

def FinPrecCausalDecoderCoT.runDecodeLayers {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {L C B : ℕ}
    (M : FinPrecCausalDecoderCoT P CtxIn QIn Out tokCount L C B)
    (x : (i : Fin P) → CtxIn i) (c : Fin C) (tok : M.Vocab)
    (prevHist : (k : Fin (c.val + 1)) → (ℓ : Fin L) → M.Emb) :
    (ℓ : ℕ) → ℓ ≤ L → ((r : Fin ℓ) → M.Emb) × M.Emb
  | 0, _ => (Fin.elim0, M.embedCoT c tok)
  | ℓ + 1, hℓ =>
    let prev := M.runDecodeLayers x c tok prevHist ℓ (Nat.le_of_succ_le hℓ)
    let lFin : Fin L := ⟨ℓ, hℓ⟩
    let kv := M.prefillKV x ℓ hℓ
    (Fin.snoc prev.1 prev.2, M.decodeStep c lFin prev.2 (fun k => prevHist k lFin)
      (fun j => M.decodeSummary c lFin j (kv j) prev.2))

def FinPrecCausalDecoderCoT.runDecode {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {L C B : ℕ}
    (M : FinPrecCausalDecoderCoT P CtxIn QIn Out tokCount L C B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) :
    (c : ℕ) → c ≤ C → ((k : Fin (c + 1)) → Fin L → M.Emb) × M.Emb
  | 0, _ =>
    let pre := M.runPrefillQ x w L (Nat.le_refl L)
    (fun _ => pre.1, pre.2)
  | c + 1, hc =>
    let prev := M.runDecode x w c (Nat.le_of_succ_le hc)
    let dec := M.runDecodeLayers x ⟨c, hc⟩ (M.emitCoT prev.2) prev.1 L (Nat.le_refl L)
    (Fin.snoc prev.1 dec.1, dec.2)

def FinPrecCausalDecoderCoT.eval {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {L C B : ℕ}
    (M : FinPrecCausalDecoderCoT P CtxIn QIn Out tokCount L C B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) : Out :=
  M.readout (M.runDecode x w C (Nat.le_refl C)).2

/-- Finite-precision Bidirectional or Causal `r = 0` Frozen-KV Transformer `FLT_p(f, B)`. -/
structure FinPrecBidirectionalFLT (P : ℕ) (CtxIn : Fin P → Type) (QIn Out : Type)
    (tokCount : Fin P → ℕ) (f B : ℕ) where
  Emb : Type
  initTok : (i : Fin P) → CtxIn i → Fin (tokCount i) → Emb
  initQ : QIn → Emb
  blockSummary : (t : Fin f) → (j : Fin P) → (Fin (tokCount j) → Emb) → Emb → (Fin (2 * B) → Bool)
  updateQ : (t : Fin f) → Emb → ((j : Fin P) → (Fin (2 * B) → Bool)) → Emb
  readout : Emb → Out

def FinPrecBidirectionalFLT.runPrefix {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {f B : ℕ}
    (M : FinPrecBidirectionalFLT P CtxIn QIn Out tokCount f B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) : (n : ℕ) → n ≤ f → M.Emb
  | 0, _ => M.initQ w
  | n + 1, hn =>
    let q := M.runPrefix x w n (Nat.le_of_succ_le hn)
    M.updateQ ⟨n, hn⟩ q (fun j => M.blockSummary ⟨n, hn⟩ j (M.initTok j (x j)) q)

def FinPrecBidirectionalFLT.eval {P : ℕ} {CtxIn : Fin P → Type} {QIn Out : Type}
    {tokCount : Fin P → ℕ} {f B : ℕ}
    (M : FinPrecBidirectionalFLT P CtxIn QIn Out tokCount f B)
    (x : (i : Fin P) → CtxIn i) (w : QIn) : Out :=
  M.readout (M.runPrefix x w f (Nat.le_refl f))

/-! ### 6. Explicit Real & Integer Tiled-Softmax Constructions (Zero Unconstrained `encode`) -/

/-- Exact real-valued tiled-softmax numerator/denominator partition summary. -/
structure TiledSummary (d_v : ℕ) where
  num : Fin d_v → ℝ
  den : ℝ

/-- Additive order-independent merge `M_{A ⊔ B} = M_A + M_B` for real tiled-softmax summaries. -/
def TiledSummary.add {d_v : ℕ} (a b : TiledSummary d_v) : TiledSummary d_v where
  num c := a.num c + b.num c
  den := a.den + b.den

/-- Compute real tiled-softmax summary over token subset `S`. -/
noncomputable def tiledSummary {N d_k d_v : ℕ}
    (q : Fin d_k → ℝ) (K : Fin N → Fin d_k → ℝ) (V : Fin N → Fin d_v → ℝ)
    (S : Finset (Fin N)) : TiledSummary d_v where
  num c := ∑ j ∈ S, Real.exp (∑ a : Fin d_k, q a * K j a) * V j c
  den := ∑ j ∈ S, Real.exp (∑ a : Fin d_k, q a * K j a)

/-- Normalize a real tiled-softmax summary (`num / den`). -/
noncomputable def TiledSummary.normalize {d_v : ℕ} (s : TiledSummary d_v) : Fin d_v → ℝ :=
  fun c => s.num c / s.den

/-- Exact integer-weighted tiled-softmax partition summary. -/
structure IntTiledSummary (d_v : ℕ) where
  num : Fin d_v → ℤ
  den : ℤ

/-- Additive order-independent merge `M_{A ⊔ B} = M_A + M_B` for integer tiled-softmax summaries. -/
def IntTiledSummary.add {d_v : ℕ} (a b : IntTiledSummary d_v) : IntTiledSummary d_v where
  num c := a.num c + b.num c
  den := a.den + b.den

/-- Compute integer-weighted tiled-softmax summary over token subset `S`. -/
def intTiledSummary {N d_v : ℕ} (w : Fin N → ℤ) (V : Fin N → Fin d_v → ℤ)
    (S : Finset (Fin N)) : IntTiledSummary d_v where
  num c := ∑ j ∈ S, w j * V j c
  den := ∑ j ∈ S, w j

/-- Visible index set for token `i`: `{j | j ≤ i}` if `causal = true`, else `Finset.univ`. -/
def visibleSet {N : ℕ} (causal : Bool) (i : Fin N) : Finset (Fin N) :=
  if causal then Finset.univ.filter (fun j : Fin N => j.val ≤ i.val) else Finset.univ

/-- Parametric inverse-temperature scale `γ(k, m, L)` for width-9 tiled-softmax on `PC_{k,m}`. -/
noncomputable def pcGamma (k m L : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt (2 * Real.log (4 * (max 1 L : ℝ) * (((k + 1) * m + 1 : ℕ) : ℝ) ^ 2))) + 1

/-- Reverse-causal token key in `PC_{k,m}`: sinks `(k, v)` at `0..m-1`, edges `f_k..f_1` at
`m..(k+1)m-1`, query `-1` at `(k+1)m`. -/
def pcWidth9Key (k m : ℕ) (idx : Fin ((k + 1) * m + 1)) : ℝ :=
  if idx.val < (k + 1) * m then
    (((k - idx.val / m) * m + idx.val % m : ℕ) : ℝ)
  else -1

/-- Initial target pointer value `y_0` for width-9 token `idx` on `inst : LayeredPC k m`. -/
def pcWidth9InitY {k m : ℕ} (inst : LayeredPC k m) (idx : Fin ((k + 1) * m + 1)) : ℝ :=
  if idx.val < m then ((k * m + idx.val : ℕ) : ℝ)
  else if idx.val < (k + 1) * m then
    let layer := k - idx.val / m
    if hL : layer < k then
      if hm : 0 < m then
        (((layer + 1) * m + (inst.funcs ⟨layer, hL⟩ ⟨idx.val % m, Nat.mod_lt idx.val hm⟩).val : ℕ) : ℝ)
      else 0
    else 0
  else (inst.u0.val : ℝ)

/-- Width-9 single-head quadratic-matching key `(1, γ·key, γ²·key²)` and query `(-γ²·y², 2γ·y, -1)`. -/
def pcQuadKey (γ key : ℝ) : Fin 3 → ℝ := ![1, γ * key, γ * γ * key * key]
def pcQuadQuery (γ y y2 : ℝ) : Fin 3 → ℝ := ![-(γ * γ) * y2, 2 * γ * y, -1]

/-- One exact un-snapped real tiled-softmax step of width-9 model on schedule step `s`. -/
noncomputable def pcWidth9Step {k m : ℕ} (γ : ℝ) (causal : Bool) (s : StepKind)
    (st : Fin ((k + 1) * m + 1) → ℝ × ℝ) : Fin ((k + 1) * m + 1) → ℝ × ℝ :=
  let keys : Fin ((k + 1) * m + 1) → Fin 3 → ℝ := fun j => pcQuadKey γ (pcWidth9Key k m j)
  let vals : Fin ((k + 1) * m + 1) → Fin 2 → ℝ := fun j => ![(st j).1, (st j).2]
  let upd (i : Fin ((k + 1) * m + 1)) : ℝ × ℝ :=
    let out := (tiledSummary (pcQuadQuery γ (st i).1 (st i).2) keys vals (visibleSet causal i)).normalize
    (out 0, out 1)
  if s.isRefresh then upd else fun i => if i.val = (k + 1) * m then upd i else st i

/-- Final exact-real (`ℝ`) query pointer readout of width-9 single-head tiled-softmax on `PC_{k,m}`
along `σ` (feeds exact real outputs between steps; no intermediate fixed-point rounding analysis). -/
noncomputable def pcWidth9QueryOut (k m : ℕ) (inst : LayeredPC k m)
    (σ : Schedule) (causal : Bool) : ℝ :=
  let γ : ℝ := (pcGamma k m σ.length : ℝ)
  let init : Fin ((k + 1) * m + 1) → ℝ × ℝ := fun i => let y := pcWidth9InitY inst i; (y, y * y)
  (σ.foldl (fun st s => pcWidth9Step γ causal s st) init ⟨(k + 1) * m, Nat.lt_succ_self _⟩).1

/-- Parametric scales `γ(m)` and `β(m)` for width-11 `R^1 F^1` on `GateVerify_m`/`DISJ_m`. -/
noncomputable def gvGamma (m : ℕ) : ℕ := Nat.ceil (Real.sqrt (Real.log (8 * (m : ℝ) + 8))) + 1
noncomputable def gvBeta (m : ℕ) : ℕ := Nat.ceil (Real.log (6 * (m : ℝ) + 6))

/-- Token key and Bob `y`-value in causal `[Bob (0..m-1) | Alice (m..2m-1) | Query (2m)]`. -/
def gvKey (m : ℕ) (idx : Fin (2 * m + 1)) : ℝ :=
  if idx.val < m then ((2 * idx.val + 1 : ℕ) : ℝ)
  else if idx.val < 2 * m then ((2 * (idx.val - m) : ℕ) : ℝ)
  else -1

def gvInitY {m : ℕ} (y : Bits m) (idx : Fin (2 * m + 1)) : ℝ :=
  if h : idx.val < m then (if y ⟨idx.val, h⟩ then 1 else 0) else 0

/-- Exact real-valued (`ℝ`) 2-step (`R^1 F^1`) width-11 single-head tiled-softmax score on
`[Bob | Alice | Query]` in either `causal = true` or `causal = false` mode (separate from the
deterministic `SparseBridgeProto` communication lower bound). -/
noncomputable def gvScore (m : ℕ) (x y val : Bits m) (causal : Bool) : ℝ :=
  let γ : ℝ := (gvGamma m : ℝ)
  let β : ℝ := (gvBeta m : ℝ)
  let keys1 : Fin (2 * m + 1) → Fin 4 → ℝ := fun j => let kj := gvKey m j; ![1, γ * kj, γ * γ * kj * kj, 0]
  let vals1 : Fin (2 * m + 1) → Fin 1 → ℝ := fun j => ![gvInitY y j]
  let flags : Fin (2 * m + 1) → ℝ := fun idx =>
    if h1 : idx.val < m then 0
    else if h2 : idx.val < 2 * m then
      let u : Fin m := ⟨idx.val - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) (Nat.two_mul m ▸ h2)⟩
      let tgt : ℝ := ((2 * u.val + 1 : ℕ) : ℝ)
      let att := (tiledSummary ![-(γ * γ) * tgt * tgt, 2 * γ * tgt, -1, 0] keys1 vals1 (visibleSet causal idx)).normalize 0
      if val u = !(x u && decide ((1 : ℝ) / 2 ≤ att)) then 0 else 1
    else 0
  let keys2 : Fin (2 * m + 1) → Fin 4 → ℝ := fun j => let kj := gvKey m j; ![1, γ * kj, γ * γ * kj * kj, β * flags j]
  let vals2 : Fin (2 * m + 1) → Fin 1 → ℝ := fun j => ![flags j]
  (tiledSummary ![0, 0, 0, 1] keys2 vals2 (visibleSet causal ⟨2 * m, Nat.lt_succ_self _⟩)).normalize 0

/-- Cumulative base offset `base(ℓ) = ∑_{j < ℓ} N_j` and scale `γ` for `T-FuncComp`. -/
def fcBase (m : ℕ) (ns : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | ℓ + 1 => fcBase m ns ℓ + funcCompDom m ns ℓ

noncomputable def fcGamma (numToks : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt (2 * Real.log (4 * ((numToks + 2 : ℕ) : ℝ) ^ 2))) + 1

/-- Product `∏_{j < k} ns j` for canonical mixed-radix packing of prompt query vector `w`. -/
def fcWProd (ns : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => ns k * fcWProd ns k

/-- Canonical mixed-radix packing of `w : (j : Fin (T - 1)) → Fin (ns j.val)` into `ℕ`. -/
def fcEncodeWAux (T : ℕ) (ns : ℕ → ℕ) (w : (j : Fin (T - 1)) → Fin (ns j.val)) :
    (k : ℕ) → k ≤ T - 1 → ℕ
  | 0, _ => 0
  | k + 1, hk => (w ⟨k, hk⟩).val * fcWProd ns k + fcEncodeWAux T ns w k (Nat.le_of_succ_le hk)

def fcEncodeW {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) : ℕ :=
  fcEncodeWAux T ns inst.w (T - 1) (Nat.le_refl (T - 1))

/-- Canonical mixed-radix extraction of coordinate `w_r` from integer query value `wState`. -/
def fcDecodeW (ns : ℕ → ℕ) (wState r : ℕ) : ℕ :=
  (wState / fcWProd ns r) % ns r

/-- Canonical causal prompt tokens `[z_T | ... | z_1 | z_0 | w]` (storing `fcEncodeW inst` at
`wPos` with key `-1`; zero unconstrained `encode` and zero out-of-band `inst.w` smuggling). -/
def fcTableToks {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) : (ℓ : ℕ) → ℓ ≤ T → List (ℝ × ℝ)
  | 0, _ => []
  | ℓ + 1, hℓ =>
    let b := fcBase m ns ℓ
    (List.finRange (funcCompDom m ns ℓ)).map (fun idx => (((b + idx.val : ℕ) : ℝ), ((inst.zf ⟨ℓ, hℓ⟩ idx).val : ℝ))) ++
      fcTableToks inst ℓ (Nat.le_of_succ_le hℓ)

def fcPromptToks {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) : List (ℝ × ℝ) :=
  fcTableToks inst T (Nat.le_refl T) ++
    [(((fcBase m ns T : ℕ) : ℝ), (inst.z0.val : ℝ)), (-1, (fcEncodeW inst : ℝ))]

/-- Layer-1 updated KV table for `L ≥ 2` prefill: replaces `z_0`'s value at `wPos - 1` by
`z0Layer1Val` while keeping all keys and all other prompt tokens identical. -/
def fcPrefill1Toks {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) (z0Layer1Val : ℕ) :
    List (ℝ × ℝ) :=
  fcTableToks inst T (Nat.le_refl T) ++
    [(((fcBase m ns T : ℕ) : ℝ), (z0Layer1Val : ℝ)), (-1, (fcEncodeW inst : ℝ))]

/-- Single-head causal quadratic-matching tiled-softmax lookup over an arbitrary token list `toks`
and prefix `0..maxIdx` (no access to `inst`). -/
noncomputable def fcCausalLookupOn (toks : List (ℝ × ℝ)) (qKey : ℝ) (maxIdx : ℕ) : ℝ :=
  let γ : ℝ := (fcGamma toks.length : ℝ)
  let keys : Fin toks.length → Fin 3 → ℝ := fun j => pcQuadKey γ (toks.get j).1
  let vals : Fin toks.length → Fin 1 → ℝ := fun j => ![(toks.get j).2]
  (tiledSummary (pcQuadQuery γ qKey (qKey * qKey)) keys vals
    (Finset.univ.filter (fun j : Fin toks.length => j.val ≤ maxIdx))).normalize 0

/-- Nearest-natural integer readout `⌊x + 1/2⌋` of a real attention output. -/
noncomputable def roundNat (x : ℝ) : ℕ := Nat.floor (x + (1 : ℝ) / 2)

/-- Canonical mixed-radix causal lookup at hop `h` using ONLY `(toks, wState)` (no access to `inst`). -/
noncomputable def fcHopLookupWithW (T m : ℕ) (ns : ℕ → ℕ) (toks : List (ℝ × ℝ))
    (wPos wState h prevVal : ℕ) : ℝ :=
  let qKey : ℕ := match h with
    | 0 => fcBase m ns 0 + prevVal
    | r + 1 =>
      let wVal := if r < T - 1 then fcDecodeW ns wState r else 0
      fcBase m ns (r + 1) + wVal * funcCompDom m ns r + prevVal
  fcCausalLookupOn toks (qKey : ℝ) wPos

/-- Sequential `n` causal mixed-radix lookups starting at hop `h` using ONLY `(toks, wState)`. -/
noncomputable def fcRunSeqHopsWithW (T m : ℕ) (ns : ℕ → ℕ) (toks : List (ℝ × ℝ))
    (wPos wState : ℕ) : ℕ → ℕ → ℝ → ℝ
  | _, 0, cur => cur
  | h, n + 1, cur =>
    fcRunSeqHopsWithW T m ns toks wPos wState (h + 1) n
      (if h < T then fcHopLookupWithW T m ns toks wPos wState h (roundNat cur) else cur)

/-- Explicit `causal = true` `CausalFLT(T + 1)` (`r = 0, f = T + 1, H = 1`) readout on `T-FuncComp`.
The single query token at `wPos` holds its own initial `wState = fcEncodeW inst` and attends
causally to the frozen prompt `toks` for `T + 1` steps. -/
noncomputable def causalFLTOut {T m : ℕ} {ns : ℕ → ℕ} (inst : FuncCompInst T m ns) : ℝ :=
  let toks := fcPromptToks inst
  let wPos := toks.length - 1
  let wState := fcEncodeW inst
  let z0Raw := fcCausalLookupOn toks ((fcBase m ns T : ℕ) : ℝ) wPos
  fcRunSeqHopsWithW T m ns toks wPos wState 0 T z0Raw

/-- Execute up to `rem` (decode-pass budget) exact-real CoT decode passes of `DecoderCoT(L, C)`
(`L ≥ 1`) using ONLY the frozen prompt KV `toks` (no access to `inst`): whenever `hop < T`, the
pass emits discrete vocabulary index `yTok`, records `yTok < N_{T-1}` in the Boolean flag `ok`,
executes Head 1 (`fcCausalLookupOn toks (base(hop) + yTok) wPos`) and Head 2 (`wRaw`, `wState'`),
and runs layers `2..L` using ONLY `wState'`. Once `hop ≥ T`, remaining passes carry `(cur, ok)`
forward without emitting a token, checking vocabulary membership, or performing attention lookups. -/
noncomputable def decoderCoTPasses (T m : ℕ) (ns : ℕ → ℕ) (toks : List (ℝ × ℝ))
    (wPos L : ℕ) : ℕ → ℕ → ℝ → ℕ → Bool → ℝ × Bool
  | _, 0, cur, _, ok => (cur, ok)
  | hop, rem + 1, cur, prevWState, ok =>
    if hop < T then
      let yTok : ℕ := match hop with
        | 0 => roundNat cur
        | r + 1 =>
          let wVal := if r < T - 1 then fcDecodeW ns prevWState r else 0
          wVal * funcCompDom m ns r + roundNat cur
      let ok' := ok && decide (yTok < funcCompDom m ns (T - 1))
      let cur1 := fcCausalLookupOn toks ((fcBase m ns hop + yTok : ℕ) : ℝ) wPos
      let wRaw := fcCausalLookupOn toks (-1) wPos
      let wState' := roundNat wRaw
      let curL := fcRunSeqHopsWithW T m ns toks wPos wState' (hop + 1) (L - 1) cur1
      decoderCoTPasses T m ns toks wPos L (hop + L) rem curL wState' ok'
    else
      decoderCoTPasses T m ns toks wPos L (hop + L) rem cur prevWState ok

/-- Explicit exact-real (`ℝ`) `causal = true` `DecoderCoT(L, C)` execution on `T-FuncComp` with
decode-pass budget `C` (at most `C` passes):
- `L = 1`: prefill Layer 1 at `wPos` reads `z0`; passes with `hop < T` emit `yTok < N_{T-1}`
  (checked in `.2`) and recover table + `w` via Head 1 & Head 2.
- `L ≥ 2`: prefill Layer 1 at `wPos - 1` (`z_0`) reads `zf_0(z0)` causally, updates Layer-1 KV
  `fcPrefill1Toks`, prefill Layer 2 at `wPos` reads `z_0`'s Layer-1 KV, prefill Layers `3..L`
  advance `L - 2` hops, and active decode passes (`hop < T`) run `L` causal layers each via
  Head 1 + Head 2 (passes with `hop ≥ T` skip emission/attention; exact-real guarantee only). -/
noncomputable def decoderCoTExec {T m : ℕ} {ns : ℕ → ℕ} (L C : ℕ)
    (inst : FuncCompInst T m ns) : ℝ × Bool :=
  let toks := fcPromptToks inst
  let wPos := toks.length - 1
  let wState := fcEncodeW inst
  if L ≤ 1 then
    let z0Raw := fcCausalLookupOn toks ((fcBase m ns T : ℕ) : ℝ) wPos
    decoderCoTPasses T m ns toks wPos 1 0 C z0Raw wState true
  else
    let pre1 := fcCausalLookupOn toks ((fcBase m ns 0 + inst.z0.val : ℕ) : ℝ) (wPos - 1)
    let prefill1Toks := fcPrefill1Toks inst (roundNat pre1)
    let pre2 := fcCausalLookupOn prefill1Toks ((fcBase m ns T : ℕ) : ℝ) wPos
    let preL := fcRunSeqHopsWithW T m ns toks wPos wState 1 (L - 2) pre2
    decoderCoTPasses T m ns toks wPos L (L - 1) C preL wState true

/-! ### 7. Four Headline `∀` Theorem Specifications & Non-Vacuity (`NV1`–`NV5`) -/

/-- **Main Theorem 1 Specification** (Multi-Layer CoT & Hybrid Causal Lower Bounds +
Single-Exponential `r = 0` Frozen ID on Equal-Domain Un-Gated `PC_{f,m}`). -/
def MainTheorem1Spec : Prop :=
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
          ∀ x w, H.eval x w = M.eval x w) ∧
  (∀ (T B : ℕ) (hT : 1 ≤ T), 1 ≤ B → ∀ (σ : Schedule), σ.length ≤ T →
      ∀ (H : HybARProtocol (T + 1) (FuncCompCtxIn T (hybarM T B) (hybarNs T B))
          (FuncCompQIn T (hybarNs T B)) (Fin (funcCompDom (hybarM T B) (hybarNs T B) (T - 1)))
          (funcCompTokCount T (hybarM T B) (hybarNs T B)) σ B),
        ∃ inst : FuncCompInst T (hybarM T B) (hybarNs T B),
          H.eval inst.toCtx inst.w ≠ inst.answer hT) ∧
  (∀ (L₁ L₂ C₁ C₂ B : ℕ), 1 ≤ L₁ → 1 ≤ L₂ → 1 ≤ B → (C₁ + 1) * L₁ < (C₂ + 1) * L₂ →
      let T := (C₁ + 1) * L₁
      ∀ hT : 1 ≤ T,
        (∀ (M : FinPrecCausalDecoderCoT (T + 1) (FuncCompCtxIn T (hybarM T B) (hybarNs T B))
            (FuncCompQIn T (hybarNs T B)) (Fin (funcCompDom (hybarM T B) (hybarNs T B) (T - 1)))
            (funcCompTokCount T (hybarM T B) (hybarNs T B)) L₁ C₁ B),
          ∃ inst : FuncCompInst T (hybarM T B) (hybarNs T B),
            M.eval inst.toCtx inst.w ≠ inst.answer hT) ∧
        (∀ inst : FuncCompInst T (hybarM T B) (hybarNs T B),
          |(decoderCoTExec L₂ C₂ inst).1 - ((inst.answer hT).val : ℝ)| ≤ (1 : ℝ) / 4 ∧
          (decoderCoTExec L₂ C₂ inst).2 = true)) ∧
  (∀ (f B : ℕ), 1 ≤ f → 1 ≤ B →
      frozenEm f B ≤ 16 * (f * f + f * max 1 (ceilLog2 B)) ∧
      (∀ (H : HybARProtocol (f + 1) (PCConvACtxIn f (frozenM f B)) Unit (Fin (frozenM f B))
          (pcConvATokCount f (frozenM f B)) (List.replicate f StepKind.F) B),
        ∃ inst : LayeredPC f (frozenM f B), H.eval inst.toConvACtx () ≠ inst.answer) ∧
      (∀ (H : HybARProtocol (f + 1) (PCConvBCtxIn (f + 1) (frozenM f B)) (Fin (frozenM f B))
          (Fin (frozenM f B)) (pcConvBTokCount (f + 1) (frozenM f B))
          (List.replicate f StepKind.F) B),
        ∃ inst : LayeredPC (f + 1) (frozenM f B), H.eval inst.funcs inst.u0 ≠ inst.answer))

/-- **Main Theorem 2 Specification** (Exact Interleaved Schedule Optimality,
Known-Vertex Pointer-Closure `IFF` & CoT Dominance, and Discrete-Convex Pareto/SLA Laws). -/
def MainTheorem2Spec : Prop :=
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
      (1 ≤ r → 1 ≤ f → σ ≠ backLoaded r f → f + 2 ^ r - 1 < K_cap σ)) ∧
  (∀ (σ : Schedule) (k m : ℕ), 1 ≤ k → 2 ≤ m →
      ((∃ alg : KVAlgorithm k m σ, alg.SolvesPC) ↔ k ≤ K_cap σ)) ∧
  (∀ (L C k m : ℕ), 1 ≤ L → 1 ≤ k → 2 ≤ m →
      ((∃ alg : PerLayerCoTAlgorithm k m L C, alg.SolvesPC) ↔ k ≤ K_CoT L C)) ∧
  (∀ L : ℕ, 1 ≤ L → K_cap (frontLoaded (L - 1) 1) = K_CoT L 0) ∧
  (∀ L C : ℕ, 2 ≤ L → 1 ≤ C →
      K_cap (frontLoaded (L - 1) (C * L + 1)) = K_CoT L C + C * ((L - 2) * 2 ^ (L - 1) + 1) ∧
      C ≤ C * ((L - 2) * 2 ^ (L - 1) + 1) ∧
      K_CoT L C < K_cap (frontLoaded (L - 1) (C * L + 1))) ∧
  (∀ L : ℕ, 2 ≤ L → L * (2 ^ L - 1) < 2 * (L * 2 ^ (L - 1))) ∧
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
        σ ≠ frontLoaded rS (L_max - rS) → K_cap σ < K_cap (frontLoaded rS (L_max - rS))))

/-- **Main Theorem 3 Specification** (Self-Contained Constant-`1` Fooling-Set & `c`-Bridge
Deterministic Communication Bounds on `SparseBridgeProto`, and Separate Exact-Real `R^1 F^1`
`gvScore` Guarantee on `GateVerify_m`). -/
def MainTheorem3Spec : Prop :=
  (∀ (m d : ℕ), 1 ≤ m →
      (∃ P : CommTree (Bits m) (Bits m) d, ∀ x y, CommTree.eval P x y = disjTask x y) → m ≤ d) ∧
  (∀ (m c B_msg : ℕ) (σ : Schedule), 1 ≤ m →
      (∃ P : SparseBridgeProto (Bits m) (Bits m) c B_msg 0 σ,
        ∀ x y, SparseBridgeProto.eval P x y = disjTask x y) →
      m ≤ ((2 * c + 1) * refreshCount σ + frozenCount σ) * B_msg) ∧
  (∀ (m f B_msg : ℕ), 1 ≤ m →
      (∃ P : SparseBridgeProto (Bits m) (Bits m) 0 B_msg 0 (List.replicate f StepKind.F),
        ∀ x y, SparseBridgeProto.eval P x y = disjTask x y) → m ≤ f * B_msg) ∧
  (∀ (m c B_msg : ℕ) (σ : Schedule), 1 ≤ m →
      (∃ P : SparseBridgeProto (Bits m × Bits m) (Bits m) c B_msg 0 σ,
        ∀ x val y, SparseBridgeProto.eval P (x, val) y = gateVerifyTask x y val) →
      m ≤ ((2 * c + 1) * refreshCount σ + frozenCount σ) * B_msg) ∧
  (∀ (m : ℕ) (x y val : Bits m) (causal : Bool), 1 ≤ m →
      (gvScore m x y val causal < (1 : ℝ) / 2 ↔ gateVerifyTask x y val = true) ∧
      (1 : ℝ) / 4 ≤ |(1 : ℝ) / 2 - gvScore m x y val causal|)

/-- **Main Theorem 4 Specification** (Explicit Zero-`encode` Parametric Tiled-Softmax Constructions
and Exact Order-Independent Additive Merge `M_{A ⊔ B} = M_A + M_B`). -/
def MainTheorem4Spec : Prop :=
  (∀ (k m : ℕ) (inst : LayeredPC k m) (σ : Schedule) (causal : Bool),
      1 ≤ k → 1 ≤ m → k ≤ K_cap σ →
      |pcWidth9QueryOut k m inst σ causal - ((k * m + inst.answer.val : ℕ) : ℝ)| ≤ (1 : ℝ) / 4) ∧
  (∀ (T m : ℕ) (ns : ℕ → ℕ) (hT : 1 ≤ T), 1 ≤ m → (∀ j, 1 ≤ ns j) →
      ∀ (inst : FuncCompInst T m ns),
        |causalFLTOut inst - ((inst.answer hT).val : ℝ)| ≤ (1 : ℝ) / 4 ∧
        ∀ (L C : ℕ), 1 ≤ L → T + 1 ≤ (C + 1) * L →
          |(decoderCoTExec L C inst).1 - ((inst.answer hT).val : ℝ)| ≤ (1 : ℝ) / 4 ∧
          (decoderCoTExec L C inst).2 = true) ∧
  (∀ {N d_v : ℕ} (w : Fin N → ℤ) (V : Fin N → Fin d_v → ℤ) (A B : Finset (Fin N)),
      Disjoint A B →
      intTiledSummary w V (A ∪ B) = (intTiledSummary w V A).add (intTiledSummary w V B)) ∧
  (∀ {N d_k d_v : ℕ} (q : Fin d_k → ℝ) (K : Fin N → Fin d_k → ℝ) (V : Fin N → Fin d_v → ℝ)
      (A B : Finset (Fin N)),
      Disjoint A B →
      tiledSummary q K V (A ∪ B) = (tiledSummary q K V A).add (tiledSummary q K V B))

/-- **Non-Vacuity Specification (`NV1`–`NV5`)**: concrete non-trivial kernel witnesses. -/
def NonVacuitySpec : Prop :=
  (K_cap [StepKind.R, StepKind.R, StepKind.F] = 7 ∧
   K_cap [StepKind.R, StepKind.F, StepKind.R] = 5 ∧
   K_cap [StepKind.F, StepKind.R, StepKind.R] = 4 ∧
   ∃ inst : LayeredPC 7 2,
     inst.answer ≠ inst.u0 ∧
     |pcWidth9QueryOut 7 2 inst [StepKind.R, StepKind.R, StepKind.F] true -
       ((7 * 2 + inst.answer.val : ℕ) : ℝ)| ≤ (1 : ℝ) / 4) ∧
  (K_cap (frontLoaded 1 3) = 7 ∧ K_CoT 2 1 = 6 ∧ K_CoT 2 1 < K_cap (frontLoaded 1 3)) ∧
  (IsParetoMin 2 10 2 ∧ paretoObj 2 10 2 = 6 ∧ paretoObj 2 10 1 = 7 ∧
   paretoObj 2 10 3 = 7 ∧ r_min 15 6 = 2) ∧
  ((∃ x y val : Bits 4, gateVerifyTask x y val = true ∧ gvScore 4 x y val true < (1 : ℝ) / 4) ∧
   (∃ x y val : Bits 4, gateVerifyTask x y val = false ∧ (3 : ℝ) / 4 < gvScore 4 x y val true) ∧
   (Finset.univ : Finset (Bits 4)).card = 16) ∧
  ((∃ inst : FuncCompInst 1 2 (fun _ => 2),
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
      (decoderCoTExec 2 1 inst).2 = true))


/-- **Main Theorem 1**: Finite-precision `HybAR` reductions (`f = 0` causal block refresh),
full `T ≥ 1, B ≥ 1` `T-FuncComp` ID lower bound paired with separate exact-real `decoderCoTExec`
(decode-pass budget `C_2`), and single-exponential `r = 0` frozen ID lower bounds on un-gated
`PC_{f,m}`/`PC_{f+1,m}` without external NW93 axioms. -/
theorem mainTheorem1Spec : MainTheorem1Spec := by sorry

/-- **Main Theorem 2**: Exact interleaved refresh-schedule hop-capacity calculus, Known-Vertex
Pointer-Closure `IFF` & exact hop-capacity CoT dominance (arbitrary `State : Type`), and
discrete-convex Pareto/SLA optimality laws. -/
theorem mainTheorem2Spec : MainTheorem2Spec := by sorry

/-- **Main Theorem 3**: Self-contained constant-`1` fooling-set and `c`-bridge deterministic
communication lower bounds on `DISJ_m` / `GateVerify_m`, plus separate exact-real width-11
`R^1 F^1` `gvScore` guarantee (`margin ≥ 1/4`) in causal and bidirectional modes. -/
theorem mainTheorem3Spec : MainTheorem3Spec := by sorry

/-- **Main Theorem 4**: Explicit exact-real (`ℝ`) zero-`encode` parametric tiled-softmax
constructions on `PC_{k,m}` and `T-FuncComp` (pass budget `C`), plus exact order-independent
additive partition merge `M_{A ⊔ B} = M_A + M_B`. -/
theorem mainTheorem4Spec : MainTheorem4Spec := by sorry

/-- Concrete kernel-verified non-vacuity witnesses (`NV1`–`NV5`) across all four main theorems. -/
theorem nonVacuitySpec : NonVacuitySpec := by sorry

/-- Master conjunction discharging all four headline specifications and `NV1`–`NV5` verbatim. -/
theorem refreshCoTMaster :
    MainTheorem1Spec ∧ MainTheorem2Spec ∧ MainTheorem3Spec ∧ MainTheorem4Spec ∧ NonVacuitySpec := by
  sorry

end

end RefreshCoT
