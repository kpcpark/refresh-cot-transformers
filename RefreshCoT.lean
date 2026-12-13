module

public import RefreshCoT.Statement
public import RefreshCoT.ScheduleCalculus
public import RefreshCoT.PointerClosure
public import RefreshCoT.ParetoFrontier
public import RefreshCoT.FoolingVerify
public import RefreshCoT.IndistDecompCore
public import RefreshCoT.FrozenPCBound
public import RefreshCoT.HybARReductions
public import RefreshCoT.CausalCoTBound
public import RefreshCoT.ExplicitConstructions
public import RefreshCoT.Master

/-!
# RefreshCoT

Thin zero-declaration root barrel importing all 11 acyclic Lean 4.36.0 modules for
*Refresh-Scheduled and Chain-of-Thought Transformers: Unconditional Multi-Layer CoT Lower Bounds,
Exact Schedule Optimality, and Verification–Generation Phase Transitions*.
All proof-free definitions and top-level `: Prop` specifications live in
`RefreshCoT/Statement.lean`, and all top-level proofs are assembled in
`RefreshCoT/Master.lean` (`refreshCoTMaster`).
-/
