import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-!
Run with `lean --run Replay.lean DeterministicCPE.olean`. The first pass
reads the proof object as data and replays its logical declarations over
the imported libraries. The second checks these declarations and their
library dependencies starting with an empty kernel environment. Both
passes use Lean's kernel. Use a freshly compiled object from known source.
-/

open Lean

private def requiredRoots : Array Name := #[
  `Langford.deterministic_impossible, `Langford.operational_impossible,
  `Langford.grid_impossible, `Langford.matrix_bound, `Langford.scalar_machine_impossible,
  `Langford.operational_bound, `Langford.operational_counterexample,
  `Langford.operational_pooled_impossible, `Langford.grid_scalar_impossible,
  `Langford.operational_scalar_impossible, `Langford.Record.pooledBinaryRisk_eq,
  `Langford.Record.binaryRisk_expectedLoss, `Langford.StateOracle.run_after_return,
  `Langford.focused_bound, `Langford.diagonal_masking, `Langford.joint_bound,
  `Langford.shared_bound, `Langford.shared_scalar_exclusion, `Langford.shared_impossible,
  `Langford.Trainer.repeat_runs, `Langford.GridOracle.repeated_records,
  `Langford.shared_counterexample, `Langford.strict_coupling_cases,
  `Langford.Record.pooled_occurrences, `Langford.Record.mean_optimal,
  `Langford.bit_length_bound, `Langford.shared_rate, `Langford.Timing.runs,
  `Langford.Timing.initial_bound, `Langford.Timing.occurrence_bound,
  `Langford.select_paths_switch, `Langford.joint_replay, `Langford.private_extract,
  `Langford.private_scalar_impossible, `Langford.shared_above_cutoff]

private def allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

namespace FromEmpty

/- A second pass starts with zero imports. The already loaded declarations
are a repository of proof terms. Only the kernel's checked declaration
operation can extend the destination. -/
private def allowType (v : AxiomVal) : Bool := Id.run do
  let arg := fun (t body : Expr) => mkForall `x .implicit t body
  let arr := fun (t body : Expr) => mkForall `x .default t body
  let x := mkBVar
  let prop := mkSort Level.zero
  match v.name, v.levelParams with
  | `propext, [] =>
    let e := mkApp3 (mkConst `Eq [Level.succ Level.zero]) prop (x 2) (x 1)
    return v.type == arg prop (arg prop (arr (mkApp2 (mkConst `Iff) (x 1) (x 0)) e))
  | `Classical.choice, [a] =>
    let u := Level.param a
    return v.type == arg (mkSort u) (arr (mkApp (mkConst `Nonempty [u]) (x 0)) (x 1))
  | `Quot.sound, [a] =>
    let u := Level.param a
    let q := mkApp2 (mkConst `Quot [u]) (x 4) (x 3)
    let f := mkApp2 (mkConst `Quot.mk [u]) (x 4) (x 3)
    let eq := mkApp3 (mkConst `Eq [u]) q (mkApp f (x 2)) (mkApp f (x 1))
    let hyp := mkApp2 (x 2) (x 1) (x 0)
    let rel := arr (x 0) (arr (x 1) prop)
    return v.type == arg (mkSort u) (arg rel (arg (x 1) (arg (x 2) (arr hyp eq))))
  | _, _ => return false

private structure CheckState where
  dest : Kernel.Environment
  active : NameSet := {}
  admitted : NameSet := {}
  calls : Nat := 0

private abbrev CheckM := ReaderT Kernel.Environment (StateRefT CheckState IO)

private def fetch (n : Name) : CheckM ConstantInfo := do
  let some ci := (← read).find? n
    | throw (IO.userError s!"unresolved dependency {n}")
  if ci.isUnsafe || ci.isPartial || n == `Lean.reduceNat || n == `Lean.reduceBool then
    throw (IO.userError s!"unsupported dependency {n}")
  return ci

private def insertChecked (d : Declaration) (n : Name) : CheckM Unit := do
  match (← get).dest.addDeclCore 0 d none with
  | .ok dest => modify fun s => { s with dest, calls := s.calls + 1 }
  | .error e => throw (IO.userError s!"kernel rejected {n} {(← e.toMessageData {} |>.toString)}")

private def requireSame (n : Name) : CheckM Unit := do
  let old ← fetch n
  let some newInfo := (← get).dest.find? n
    | throw (IO.userError s!"kernel did not generate {n}")
  let same : Bool := match old, newInfo with
    | .defnInfo v, .defnInfo w => v == w
    | .thmInfo v, .thmInfo w => v == w
    | .opaqueInfo v, .opaqueInfo w => v == w
    | .inductInfo v, .inductInfo w => v.toConstantVal == w.toConstantVal &&
        v.numParams == w.numParams && v.numIndices == w.numIndices && v.all == w.all &&
        v.ctors == w.ctors && v.numNested == w.numNested && v.isRec == w.isRec &&
        v.isUnsafe == w.isUnsafe && v.isReflexive == w.isReflexive
    | .ctorInfo v, .ctorInfo w => v == w
    | .recInfo v, .recInfo w => v == w
    | .axiomInfo v, .axiomInfo w => v == w
    | .quotInfo v, .quotInfo w => v.toConstantVal == w.toConstantVal &&
        (match v.kind, w.kind with
         | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
         | _, _ => false)
    | _, _ => false
  unless same do throw (IO.userError s!"regenerated declaration mismatch {n}")

-- Check dependencies before each consumer. Mutual inductive definitions and
-- their constructors enter as a single declaration, in their original order.
private partial def visit (n : Name) : CheckM Unit := do
  if ((← get).dest.find? n).isSome then return
  if (← get).active.contains n then throw (IO.userError s!"dependency cycle {n}")
  modify fun s => {s with active := s.active.insert n}
  let ci ← fetch n
  match ci with
  | .quotInfo _ =>
    visit `Eq
    insertChecked .quotDecl n
    for q in [`Quot, `Quot.mk, `Quot.ind, `Quot.lift] do requireSame q
  | .ctorInfo v => visit v.induct
  | .recInfo v => for k in v.all do visit k
  | .inductInfo v =>
    let mut types : List InductiveType := []
    let mut deps : NameSet := {}
    for k in v.all do
      let .inductInfo b ← fetch k | throw (IO.userError s!"expected inductive {k}")
      unless b.all == v.all do throw (IO.userError s!"different mutual block {k}")
      deps := deps ++ b.type.getUsedConstantsAsSet
      let mut ctors : List Constructor := []
      for c in b.ctors do
        let .ctorInfo info ← fetch c | throw (IO.userError s!"expected constructor {c}")
        deps := deps ++ info.type.getUsedConstantsAsSet
        ctors := { name := c, type := info.type } :: ctors
      types := {name := k, type := b.type, ctors := ctors.reverse} :: types
    for k in deps do
      unless v.all.contains k do visit k
    insertChecked (.inductDecl v.levelParams v.numParams types.reverse false) n
    for b in types do
      requireSame b.name
      for c in b.ctors do requireSame c.name
  | _ =>
    for k in ci.getUsedConstantsAsSet do visit k
    match ci with
    | .defnInfo v => insertChecked (.defnDecl v) n
    | .thmInfo v => insertChecked (.thmDecl v) n
    | .opaqueInfo v => insertChecked (.opaqueDecl v) n
    | .axiomInfo v =>
      unless allowedAxioms.contains n && allowType v do
        throw (IO.userError s!"unexpected axiom name or type {n} {v.type}")
      insertChecked (.axiomDecl v) n
      modify fun s => { s with admitted := s.admitted.insert n }
    | _ => throw (IO.userError s!"unexpected declaration kind {n}")
  requireSame n
  modify fun s => {s with active := s.active.erase n}

private def allTerms (logical : Array Name) : CheckM Unit := do
  for n in [`Nat, `Bool, `Eq, `Quot, `String, `Char.ofNat] do visit n
  for n in logical do visit n
  for n in logical do requireSame n
  for n in requiredRoots do
    unless ((← get).dest.find? n matches some (.thmInfo _)) do
      throw (IO.userError s!"missing theorem in empty replay {n}")

def verify (repo : Environment) (logical : Array Name) : IO Unit := do
  let empty := (← importModules #[] {} (trustLevel := 0)).toKernelEnv
  unless empty.header.moduleNames.isEmpty && empty.header.imports.isEmpty &&
      empty.constants.toList.isEmpty && !empty.quotInit do
    throw (IO.userError "destination not empty")
  let (_, result) ← ((allTerms logical).run repo.toKernelEnv).run { dest := empty }
  for (n, _) in result.dest.constants.toList do
    let _ ← ((requireSame n).run repo.toKernelEnv).run result
  IO.println s!"from zero imports: kernel calls={result.calls} constants={result.dest.constants.toList.length}"
  for n in result.admitted do IO.println s!"checked axiom type {n}"

end FromEmpty

def main (paths : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path] := paths
    | throw (IO.userError "expected exactly one project .olean file")
  let object ← readModuleData ⟨path⟩
  let objects := [object]
  let first := object.1
  for dep in first.imports do
    unless Name.isPrefixOf `Init dep.module || Name.isPrefixOf `Mathlib dep.module do
      throw (IO.userError s!"unexpected library import {dep.module}")
  let mut env ← importModules first.imports {} (trustLevel := 0)
  for mod in env.header.moduleNames do
    if Name.isPrefixOf `Langford mod || Name.isPrefixOf `DeterministicCPE mod then
      throw (IO.userError s!"project module already imported {mod}")

  let mut project : NameSet := {}
  let mut logical : Array Name := #[]
  let mut skipped : Array Name := #[]
  let mut theorems := 0
  for (data, _) in objects do
    unless data.constNames == data.constants.map ConstantInfo.name do
      throw (IO.userError "inconsistent object declaration index")
    let mut block : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      let n := ci.name
      if project.contains n || (env.checked.get.find? n).isSome then
        throw (IO.userError s!"duplicate declaration {n}")
      project := project.insert n
      if (ci matches .axiomInfo _) || (ci matches .quotInfo _) then
        throw (IO.userError s!"project axiom or quotient primitive {n}")
      if ci.isUnsafe || ci.isPartial then
        match ci, n with
        | .defnInfo _, .str _ suffix =>
          -- Lean emits executable specializations even in noncomputable
          -- sections. None may be reachable from a logical declaration.
          unless (ci.isPartial && suffix == "_unsafe_rec") ||
              (ci.isUnsafe && (suffix == "_cstage1" || suffix == "_cstage2" ||
                 suffix.startsWith "_spec_" || suffix.startsWith "_elambda_")) do
            throw (IO.userError s!"unrecognized implementation name {n}")
          skipped := skipped.push n
        | _, _ => throw (IO.userError s!"unexpected unsafe or partial declaration {n}")
      else
        if ci matches .thmInfo _ then theorems := theorems + 1
        logical := logical.push n
        block := block.insert n ci
    env ← Environment.replay block env

  -- Collect from every submitted logical constant, sharing the visited set.
  let mut audit : CollectAxioms.State := {}
  for n in logical do
    unless (env.checked.get.find? n).isSome do
      throw (IO.userError s!"missing replayed declaration {n}")
    let (_, next) := ((CollectAxioms.collect n).run env).run audit
    audit := next
  for n in audit.visited do
    unless (env.checked.get.find? n).isSome do
      throw (IO.userError s!"unresolved logical dependency {n}")
  for n in skipped do
    if n.getString! == "_unsafe_rec" then
      unless project.contains n.getPrefix &&
          (env.checked.get.find? n.getPrefix matches some (.defnInfo _)) do
        throw (IO.userError s!"missing safe definition for {n}")
    if audit.visited.contains n then
      throw (IO.userError s!"logical dependency on skipped implementation {n}")
  for n in audit.axioms do
    unless allowedAxioms.contains n do
      throw (IO.userError s!"unapproved axiom {n}")
  for n in requiredRoots do
    unless project.contains n && (env.checked.get.find? n matches some (.thmInfo _)) do
      throw (IO.userError s!"missing required project theorem {n}")

  IO.println s!"objects={objects.length} replayed={logical.size} theorems={theorems}"
  IO.println s!"skipped implementations={skipped.size}"
  IO.println "no logical dependencies on skipped implementations"
  for n in allowedAxioms do
    if audit.axioms.contains n then IO.println s!"reachable axiom {n}"
  for n in requiredRoots do IO.println s!"checked root {n}"
  FromEmpty.verify env logical
  IO.println "PASS"
