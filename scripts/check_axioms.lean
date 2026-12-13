module

public import Lean
public import RefreshCoT

/-!
Fail-closed `.olean` isolation, dual-tier axiom/computability, compiler-override, and
specification-lock audit for `RefreshCoT` (Lean 4.36.0 + Mathlib4 v4.36.0).

0. **Tier 0 — `RefreshCoT.Statement` `.olean` isolation check:**
   imports `RefreshCoT.Statement` independently via `Lean.importModules`
   (`trustLevel := 0, loadExts := false`) and asserts:
   (a) every direct import begins with `Init`, `Std`, or `Mathlib`, and the transitive
       `header.moduleNames` contains zero other `RefreshCoT.*` modules;
   (b) zero non-internal user `ConstantInfo.thmInfo` and zero `ConstantInfo.axiomInfo`
       among `RefreshCoT.Statement`'s own `modData.constNames` (filtering Lean 4
       compiler-auxiliary lemmas via `isCompilerAuxName`).
1. **Compile-time specification locks (`StatementLocks`):** confirm definitional equality
   between the proved master & headline specification theorems in `RefreshCoT/Master.lean`
   and every top-level `: Prop` specification in `RefreshCoT/Statement.lean`.
2. **Tier 1a — Computable real, Finset, and specification definitions (`!isNoncomputable && !isUnsafe`,
   standard `{propext, Classical.choice, Quot.sound}`):** covers 32 exported computable
   definitions whose Mathlib `ℝ` or `Finset` proof terms touch `Classical.choice`.
3. **Tier 1b — Choice-free discrete computable definitions (`!isNoncomputable && !isUnsafe`,
   strictly `{propext, Quot.sound}` — zero `Classical.choice`):** covers 60 pure
   `ℕ`/`ℤ`/`List`/`Bool` schedule, pointer-chasing, communication-protocol,
   mixed-radix, and integer tiled-softmax definitions in `RefreshCoT/Statement.lean`
   (together Tiers 1a + 1b audit 92 computable definitions).
4. **Tier 2 — Principal theorems (`!isUnsafe`, `{propext, Classical.choice, Quot.sound}`):**
   74 headline and principal theorems spanning all 10 proof modules.
5. **Tier 3 — Fail-closed compiler-override & `unsafe` source guard:**
   scans `RefreshCoT.lean` and all 11 `.lean` files in `RefreshCoT/` (12 total)
   after stripping nested block/line comments, string literals, raw strings, and char
   literals (keeping `«...»` guillemets atomic), failing closed if any `unsafe`,
   `implemented_by`, `csimp`, or attribute `implemented_by`/`extern`/`csimp` appears.
-/

section StatementLocks

example : RefreshCoT.MainTheorem1Spec :=
  RefreshCoT.mainTheorem1Spec

example : RefreshCoT.MainTheorem2Spec :=
  RefreshCoT.mainTheorem2Spec

example : RefreshCoT.MainTheorem3Spec :=
  RefreshCoT.mainTheorem3Spec

example : RefreshCoT.MainTheorem4Spec :=
  RefreshCoT.mainTheorem4Spec

example : RefreshCoT.NonVacuitySpec :=
  RefreshCoT.nonVacuitySpec

example :
    RefreshCoT.MainTheorem1Spec ∧ RefreshCoT.MainTheorem2Spec ∧
      RefreshCoT.MainTheorem3Spec ∧ RefreshCoT.MainTheorem4Spec ∧
      RefreshCoT.NonVacuitySpec :=
  RefreshCoT.refreshCoTMaster

end StatementLocks

namespace AuditHelpers

meta section

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Compiler-auxiliary name classifier (recursive component & `.isInternalDetail` check). -/
def hasInternalComponent : Lean.Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | n@(.str p _) => n.isInternalDetail || hasInternalComponent p

def isCompilerAuxName (declName : Lean.Name) : Bool :=
  if Lean.isPrivateName declName then
    match Lean.privateToUserName? declName with
    | some u => hasInternalComponent u
    | none => true
  else
    hasInternalComponent declName

def isAllowedStmtImport (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "Init" || s.startsWith "Init." ||
  s == "Std" || s.startsWith "Std." ||
  s == "Mathlib" || s.startsWith "Mathlib."

def isOwnPkgModule (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "RefreshCoT" || s.startsWith "RefreshCoT."

/-- Strip Lean line comments (`--`), nested block comments (`/- ... -/`), raw strings
    (`r#*"..."#*`), string literals (`"..."`), and char literals, keeping guillemet
    identifiers (`«...»`) atomic and preserving token boundaries with spaces. -/
def stripLeanCommentsAndStrings (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  let mut inLine : Bool := false
  while i < n do
    let c := cs[i]!
    let next? : Option Char := if i + 1 < n then some cs[i + 1]! else none
    if inLine then
      if c == '\n' then
        inLine := false
        out := out.push '\n'
      else
        out := out.push ' '
      i := i + 1
    else if blockDepth > 0 then
      if c == '/' && next? == some '-' then
        blockDepth := blockDepth + 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else if c == '-' && next? == some '/' then
        blockDepth := blockDepth - 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else
        out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
    else if c == '-' && next? == some '-' then
      inLine := true
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '/' && next? == some '-' then
      blockDepth := 1
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '«' then
      out := out.push c
      i := i + 1
      while i < n && cs[i]! != '»' do
        out := out.push cs[i]!
        i := i + 1
      if i < n then
        out := out.push '»'
        i := i + 1
    else if c == 'r' && (i == 0 || !isIdentChar cs[i - 1]!) then
      let mut j := i + 1
      while j < n && cs[j]! == '#' do
        j := j + 1
      if j < n && cs[j]! == '"' then
        let hashes := j - (i + 1)
        let mut k := j + 1
        let mut done := false
        while k < n && !done do
          if cs[k]! == '"' && k + hashes < n then
            let mut ok := true
            for h in [1:hashes + 1] do
              if cs[k + h]! != '#' then ok := false
            if ok then
              k := k + hashes + 1
              done := true
            else
              k := k + 1
          else
            k := k + 1
        for p in [i:k] do
          out := out.push (if cs[p]! == '\n' then '\n' else ' ')
        i := k
      else
        out := out.push c
        i := i + 1
    else if c == '"' then
      out := out.push ' '
      i := i + 1
      let mut closed := false
      while i < n && !closed do
        let ch := cs[i]!
        if ch == '\\' && i + 1 < n then
          out := out.push ' '; out := out.push ' '
          i := i + 2
        else if ch == '"' then
          out := out.push ' '
          i := i + 1
          closed := true
        else
          out := out.push (if ch == '\n' then '\n' else ' ')
          i := i + 1
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 4
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 2 < n && cs[i + 1]! != '\'' && cs[i + 2]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 3
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

def extractIdentTokens (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut toks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    if cs[i]! == '«' then
      let mut j := i + 1
      let mut buf : Array Char := #[]
      while j < n && cs[j]! != '»' do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := if j < n then j + 1 else j
    else if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := j
    else
      i := i + 1
  return toks

def extractAttrBlocks (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let kw := "attribute".toList.toArray
  let mut blocks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    let isAtBracket := cs[i]! == '@' && i + 1 < n && cs[i + 1]! == '['
    let prevNonIdent := i == 0 || !isIdentChar cs[i - 1]!
    let mut isAttrKw := false
    if prevNonIdent && i + kw.size < n then
      isAttrKw := true
      for k in [0:kw.size] do
        if cs[i + k]! != kw[k]! then
          isAttrKw := false
      if isAttrKw && isIdentChar cs[i + kw.size]! then
        isAttrKw := false
    if isAtBracket then
      let mut j := i + 2
      let mut depth : Nat := 1
      let mut buf : Array Char := #[]
      while j < n && depth > 0 do
        let ch := cs[j]!
        if ch == '[' then depth := depth + 1
        else if ch == ']' then depth := depth - 1
        if depth > 0 then buf := buf.push ch
        j := j + 1
      blocks := blocks.push (String.ofList buf.toList)
      i := j
    else if isAttrKw then
      let mut j := i + kw.size
      while j < n && cs[j]!.isWhitespace do
        j := j + 1
      if j < n && cs[j]! == '[' then
        j := j + 1
        let mut depth : Nat := 1
        let mut buf : Array Char := #[]
        while j < n && depth > 0 do
          let ch := cs[j]!
          if ch == '[' then depth := depth + 1
          else if ch == ']' then depth := depth - 1
          if depth > 0 then buf := buf.push ch
          j := j + 1
        blocks := blocks.push (String.ofList buf.toList)
        i := j
      else
        i := i + kw.size
    else
      i := i + 1
  return blocks

def resolveByUserName (env : Lean.Environment) (target : Lean.Name) :
    Except String (Lean.Name × Lean.ConstantInfo) :=
  match env.find? target with
  | some info => .ok (target, info)
  | none =>
    let hits := env.constants.fold (init := #[]) fun acc nm info =>
      if Lean.privateToUserName? nm == some target then acc.push (nm, info) else acc
    if hits.size == 1 then .ok hits[0]!
    else if hits.isEmpty then .error s!"missing declaration: {target}"
    else .error s!"ambiguous private declaration {target}: {hits.map (·.1)}"

end

end AuditHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut violations : Array String := #[]

  -- Tier 0: Statement.lean .olean isolation check (trustLevel := 0, loadExts := false)
  IO.println "=== Tier 0: RefreshCoT.Statement .olean Isolation Check ==="
  let stmtMod : Name := `RefreshCoT.Statement
  Lean.initSearchPath (← Lean.findSysroot)
  let stmtEnv ← Lean.importModules #[{ module := stmtMod }] {} (trustLevel := 0) (loadExts := false)
  let mut stmtDirectCount : Nat := 0
  let mut stmtTransCount : Nat := 0
  let mut stmtUserThmCount : Nat := 0
  let mut stmtIntThmCount : Nat := 0
  let mut stmtNonIntCount : Nat := 0
  let mut stmtTotalCount : Nat := 0
  match stmtEnv.getModuleIdx? stmtMod with
  | none => violations := violations.push s!"[Tier 0] module {stmtMod} missing after importModules"
  | some mIdx =>
    let modData := stmtEnv.header.moduleData[mIdx.toNat]!
    stmtDirectCount := modData.imports.size
    for imp in modData.imports do
      if !AuditHelpers.isAllowedStmtImport imp.module then
        violations := violations.push s!"[Tier 0] disallowed direct import in {stmtMod}: {imp.module}"
    for m in stmtEnv.header.moduleNames do
      if m != stmtMod then
        stmtTransCount := stmtTransCount + 1
        if AuditHelpers.isOwnPkgModule m then
          violations := violations.push s!"[Tier 0] transitive own-package import in {stmtMod}: {m}"
    let privStmtEnv := stmtEnv.setExporting false
    for cName in modData.constNames do
      let some cInfo := privStmtEnv.find? cName | continue
      stmtTotalCount := stmtTotalCount + 1
      let isAux := AuditHelpers.isCompilerAuxName cName
      if !isAux then stmtNonIntCount := stmtNonIntCount + 1
      match cInfo with
      | .thmInfo _ =>
        if isAux then stmtIntThmCount := stmtIntThmCount + 1
        else
          stmtUserThmCount := stmtUserThmCount + 1
          violations := violations.push s!"[Tier 0] non-internal theorem in {stmtMod}: {cName}"
      | .axiomInfo _ =>
        violations := violations.push s!"[Tier 0] custom axiom in {stmtMod}: {cName}"
      | _ => pure ()
    if stmtUserThmCount == 0 then
      IO.println s!"  [OK-T0] {stmtMod}: directImports={stmtDirectCount} (all Init/Std/Mathlib), transitiveOtherMods={stmtTransCount} (0 own-pkg), userThms=0, internalAuxThms={stmtIntThmCount}, nonIntDecls={stmtNonIntCount}, totalDecls={stmtTotalCount}"

  -- Tier 1a: Computable real/Finset/specification defs (standard 3 axioms, !isNoncomputable && !isUnsafe)
  let allowedStd : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let tier1aTargets : List Name := [
    `RefreshCoT.frozenContribution,
    `RefreshCoT.K_cap,
    `RefreshCoT.inversionDeficit,
    `RefreshCoT.KVAlgorithm.stepConfig,
    `RefreshCoT.KVAlgorithm.runPrefix,
    `RefreshCoT.KVAlgorithm.eval,
    `RefreshCoT.PerLayerCoTAlgorithm.layerSnap,
    `RefreshCoT.PerLayerCoTAlgorithm.queryLayerStep,
    `RefreshCoT.PerLayerCoTAlgorithm.runPassLayers,
    `RefreshCoT.PerLayerCoTAlgorithm.runPasses,
    `RefreshCoT.PerLayerCoTAlgorithm.eval,
    `RefreshCoT.hybarEm,
    `RefreshCoT.hybarM,
    `RefreshCoT.visibleSet,
    `RefreshCoT.paretoObj,
    `RefreshCoT.paretoDelta,
    `RefreshCoT.IsParetoMin,
    `RefreshCoT.TiledSummary.add,
    `RefreshCoT.pcWidth9Key,
    `RefreshCoT.pcWidth9InitY,
    `RefreshCoT.pcQuadKey,
    `RefreshCoT.pcQuadQuery,
    `RefreshCoT.gvKey,
    `RefreshCoT.gvInitY,
    `RefreshCoT.fcTableToks,
    `RefreshCoT.fcPromptToks,
    `RefreshCoT.fcPrefill1Toks,
    `RefreshCoT.MainTheorem1Spec,
    `RefreshCoT.MainTheorem2Spec,
    `RefreshCoT.MainTheorem3Spec,
    `RefreshCoT.MainTheorem4Spec,
    `RefreshCoT.NonVacuitySpec
  ]
  IO.println "=== Tier 1a: Computable Real/Spec Defs (standard 3 axioms, computable=true, unsafe=false) ==="
  for userNm in tier1aTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1a] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1a] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1a] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1a] {userNm} disallowed axioms: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1a] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 1b: Choice-free discrete computable defs (strictly [propext, Quot.sound], zero Classical.choice)
  let allowedChoiceFree : List Name := [``propext, ``Quot.sound]
  let tier1bTargets : List Name := [
    `RefreshCoT.StepKind.R,
    `RefreshCoT.StepKind.F,
    `RefreshCoT.refreshCount,
    `RefreshCoT.frozenCount,
    `RefreshCoT.frontLoaded,
    `RefreshCoT.backLoaded,
    `RefreshCoT.refreshBefore,
    `RefreshCoT.scheduleStepState,
    `RefreshCoT.scheduleRunState,
    `RefreshCoT.scheduleHorizon,
    `RefreshCoT.K_CoT,
    `RefreshCoT.LayeredPC.hop,
    `RefreshCoT.LayeredPC.answer,
    `RefreshCoT.pcEdgeKey,
    `RefreshCoT.KVAlgorithm.initConfig,
    `RefreshCoT.ceilHalf,
    `RefreshCoT.slaCap,
    `RefreshCoT.r_min,
    `RefreshCoT.disjTask,
    `RefreshCoT.gateVerifyTask,
    `RefreshCoT.Party.alice,
    `RefreshCoT.Party.bob,
    `RefreshCoT.Party.other,
    `RefreshCoT.CommTree.eval,
    `RefreshCoT.CommTree.transcript,
    `RefreshCoT.MsgRound.run,
    `RefreshCoT.bridgeOutBits,
    `RefreshCoT.BridgeChain.run,
    `RefreshCoT.SparseBridgeProto.evalFrom,
    `RefreshCoT.SparseBridgeProto.eval,
    `RefreshCoT.ceilLog2,
    `RefreshCoT.funcCompDom,
    `RefreshCoT.mixedRadixIdx,
    `RefreshCoT.FuncCompInst.evalLayer,
    `RefreshCoT.FuncCompInst.answer,
    `RefreshCoT.hybarHalfK,
    `RefreshCoT.hybarEK,
    `RefreshCoT.hybarEn,
    `RefreshCoT.hybarNs,
    `RefreshCoT.frozenEx,
    `RefreshCoT.frozenEm,
    `RefreshCoT.frozenM,
    `RefreshCoT.HybARProtocol.runPrefix,
    `RefreshCoT.HybARProtocol.eval,
    `RefreshCoT.FinPrecCausalHybrid.runPrefix,
    `RefreshCoT.FinPrecCausalHybrid.eval,
    `RefreshCoT.FinPrecCausalDecoderCoT.prefillKV,
    `RefreshCoT.FinPrecCausalDecoderCoT.runPrefillQ,
    `RefreshCoT.FinPrecCausalDecoderCoT.runDecodeLayers,
    `RefreshCoT.FinPrecCausalDecoderCoT.runDecode,
    `RefreshCoT.FinPrecCausalDecoderCoT.eval,
    `RefreshCoT.FinPrecBidirectionalFLT.runPrefix,
    `RefreshCoT.FinPrecBidirectionalFLT.eval,
    `RefreshCoT.IntTiledSummary.add,
    `RefreshCoT.intTiledSummary,
    `RefreshCoT.fcBase,
    `RefreshCoT.fcWProd,
    `RefreshCoT.fcEncodeWAux,
    `RefreshCoT.fcEncodeW,
    `RefreshCoT.fcDecodeW
  ]
  IO.println "=== Tier 1b: Choice-Free Discrete Computable Defs (strictly [propext, Quot.sound], zero choice) ==="
  for userNm in tier1bTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1b] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedChoiceFree.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1b] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1b] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1b] {userNm} axioms outside [propext, Quot.sound]: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1b] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 2: Headline & principal theorems across all 10 proof modules
  let tier2Targets : List Name := [
    -- Master (6)
    `RefreshCoT.mainTheorem1Spec,
    `RefreshCoT.mainTheorem2Spec,
    `RefreshCoT.mainTheorem3Spec,
    `RefreshCoT.mainTheorem4Spec,
    `RefreshCoT.nonVacuitySpec,
    `RefreshCoT.refreshCoTMaster,
    -- ScheduleCalculus (9)
    `RefreshCoT.scheduleHorizon_eq_K_cap,
    `RefreshCoT.K_cap_swap_FR_RF,
    `RefreshCoT.K_cap_add_inversionDeficit,
    `RefreshCoT.K_cap_frontLoaded,
    `RefreshCoT.K_cap_backLoaded,
    `RefreshCoT.K_cap_lt_frontLoaded_of_ne,
    `RefreshCoT.K_cap_topLayerLoop_dominates_CoT,
    `RefreshCoT.cot_slope_gt_half_L,
    `RefreshCoT.mainTheorem2a,
    -- PointerClosure (6)
    `RefreshCoT.exists_KVAlgorithm_of_le_K_cap,
    `RefreshCoT.le_K_cap_of_exists_KVAlgorithm,
    `RefreshCoT.kvAlgorithm_solvesPC_iff,
    `RefreshCoT.exists_PerLayerCoTAlgorithm_of_le_K_CoT,
    `RefreshCoT.perLayerCoTAlgorithm_solvesPC_iff,
    `RefreshCoT.mainTheorem2b,
    -- ParetoFrontier (9)
    `RefreshCoT.paretoDelta_eq,
    `RefreshCoT.paretoDelta_monotone,
    `RefreshCoT.isParetoMin_zero_iff,
    `RefreshCoT.isParetoMin_pos_iff,
    `RefreshCoT.sla_min_refresh_law,
    `RefreshCoT.mainTheorem2c,
    `RefreshCoT.mainTheorem2,
    `RefreshCoT.nv2_witness,
    `RefreshCoT.nv3_witness,
    -- FoolingVerify (7)
    `RefreshCoT.disjFoolingSet_isFooling,
    `RefreshCoT.commTree_disj_lower_bound,
    `RefreshCoT.sparseBridge_disj_lower_bound,
    `RefreshCoT.sparseBridge_flt_disj_lower_bound,
    `RefreshCoT.gateVerify_allOnes_eq_disj,
    `RefreshCoT.sparseBridge_gateVerify_lower_bound,
    `RefreshCoT.nv4_fooling_card,
    -- IndistDecompCore (6)
    `RefreshCoT.greedy_disjoint_cover,
    `RefreshCoT.rectangle_extract_step,
    `RefreshCoT.rectangle_sequence_extraction,
    `RefreshCoT.card_bad_image_avoid_mul,
    `RefreshCoT.card_bad_image_avoid_root,
    `RefreshCoT.extract_disjoint_lifts,
    -- FrozenPCBound (7)
    `RefreshCoT.frozenEm_single_exp_bound,
    `RefreshCoT.frozenLogDelta_closed,
    `RefreshCoT.four_mul_frozenX_le_delta,
    `RefreshCoT.frozen_id_level,
    `RefreshCoT.frozen_convA_lower_bound,
    `RefreshCoT.frozen_convB_lower_bound,
    `RefreshCoT.mainTheorem1c,
    -- HybARReductions (7)
    `RefreshCoT.causalHybrid_to_hybar,
    `RefreshCoT.bidirFLT_to_hybar,
    `RefreshCoT.decoderCoT_to_hybar,
    `RefreshCoT.normalizeHybARToAllR_eval,
    `RefreshCoT.hybar_T1_two_mul_B_lt_m,
    `RefreshCoT.hybar_step_next_delta_budget,
    `RefreshCoT.mainTheorem1a,
    -- CausalCoTBound (6)
    `RefreshCoT.hybar_T1_lower_bound,
    `RefreshCoT.hybar_id_base,
    `RefreshCoT.hybar_id_step,
    `RefreshCoT.hybar_id_induction,
    `RefreshCoT.hybar_funcComp_lower_bound,
    `RefreshCoT.decoderCoT_funcComp_lower_bound,
    -- ExplicitConstructions (11)
    `RefreshCoT.intTiledSummary_union_disjoint,
    `RefreshCoT.tiledSummary_union_disjoint,
    `RefreshCoT.gvScore_exact_and_margin,
    `RefreshCoT.pcWidth9QueryOut_exact,
    `RefreshCoT.fcDecodeW_fcEncodeW,
    `RefreshCoT.causalFLTOut_exact,
    `RefreshCoT.decoderCoTExec_exact,
    `RefreshCoT.mainTheorem4,
    `RefreshCoT.nv1_witness,
    `RefreshCoT.nv4_witness,
    `RefreshCoT.nv5_witness
  ]
  IO.println "=== Tier 2: Principal Theorems Across All 10 Proof Modules (standard 3 axioms, safe) ==="
  for userNm in tier2Targets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 2] {msg}"
    | .ok (declName, info) =>
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isUns then violations := violations.push s!"[Tier 2] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 2] {userNm} disallowed axioms: {disallowed.toList}"
      if !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T2] {userNm} : {axioms.toList}"

  -- Tier 3: Fail-closed compiler-override & unsafe source guard across all 12 exported .lean files
  IO.println "=== Tier 3: Exported .lean Compiler-Override & Unsafe Source Guard ==="
  let pkgDir : System.FilePath := "RefreshCoT"
  let entries ← pkgDir.readDir
  let mut leanFiles : Array System.FilePath := #["RefreshCoT.lean"]
  for entry in entries do
    if entry.fileName.endsWith ".lean" then
      leanFiles := leanFiles.push entry.path
  if leanFiles.size != 12 then
    violations := violations.push
      s!"[Tier 3] expected exactly 12 exported .lean files (11 modules + thin barrel), found {leanFiles.size}"
  let forbiddenIdents : List String := ["unsafe", "implemented_by", "csimp"]
  let forbiddenAttrTokens : List String := ["implemented_by", "extern", "csimp"]
  for fp in leanFiles do
    let vBefore := violations.size
    let raw ← IO.FS.readFile fp
    let stripped := AuditHelpers.stripLeanCommentsAndStrings raw
    let toks := AuditHelpers.extractIdentTokens stripped
    for bad in forbiddenIdents do
      if toks.contains bad then
        violations := violations.push s!"[Tier 3] {fp}: forbidden token `{bad}`"
    for blk in AuditHelpers.extractAttrBlocks stripped do
      let btoks := AuditHelpers.extractIdentTokens blk
      for bad in forbiddenAttrTokens do
        if btoks.contains bad then
          violations := violations.push s!"[Tier 3] {fp}: forbidden compiler attribute `[...{bad}...]`"
    if violations.size == vBefore then
      IO.println s!"  [OK-SRC] {fp} (0 unsafe / implemented_by / extern / csimp)"

  if !violations.isEmpty then
    throwError m!"FAIL-CLOSED AUDIT FAILED:\n{String.intercalate "\n" violations.toList}"
  IO.println s!"AXIOM_AUDIT_PASS: Tier 0 (Statement.olean isolated: {stmtDirectCount} Init/Std/Mathlib direct imports, 0 own-pkg transitive, 0 user thms, {stmtIntThmCount} compiler-aux thms, {stmtNonIntCount}/{stmtTotalCount} decls), Tier 1a ({tier1aTargets.length} computable real/spec defs, std axioms), Tier 1b ({tier1bTargets.length} choice-free discrete computable defs, [propext, Quot.sound]), Tier 2 ({tier2Targets.length} principal theorems across 10 proof modules), Tier 3 ({leanFiles.size} exported .lean files clean)."
