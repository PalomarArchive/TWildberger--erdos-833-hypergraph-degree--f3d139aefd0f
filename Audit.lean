/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Declaration-Skeleton Audit (`Audit.lean`)

Verifies at elaboration time that:
1. All four public theorems in `Solution.lean` (`Erdos833.erdos_833`,
   `Erdos833.erdos_833.variants.erdos_lovasz_explicit`,
   `Erdos833.erdos_833.variants.fano_nonvacuity`, and
   `Erdos833.erdos_833.variants.degree_one_two_colorable`) depend strictly on standard Lean axioms
   inside `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool` /
   `native_decide`, and `0` custom axioms).
2. Every declaration segment in `Challenge.lean` from `@[expose] public section` through
   `end Erdos833` (splitting at the four `:= by` challenge placeholders) appears byte-for-byte
   verbatim and in exact order inside `Solution.lean`.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Erdos833.erdos_833,
    ``Erdos833.erdos_833.variants.erdos_lovasz_explicit,
    ``Erdos833.erdos_833.variants.fano_nonvacuity,
    ``Erdos833.erdos_833.variants.degree_one_two_colorable
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let startTag := "@[expose] public section"
  let stubSep := ":" ++ "= by\n  " ++ "sorry"
  match (chalSrc.splitOn startTag).drop 1, (solSrc.splitOn startTag).drop 1 with
  | [cBody], [sBody] =>
    let stubs := cBody.splitOn stubSep
    if stubs.length != 5 then
      throwError m!"Expected 4 challenge theorems (5 segments), found {stubs.length} segments"
    let mut cursor := sBody
    for idx in [:stubs.length] do
      let seg := stubs[idx]!
      if idx == 0 then
        if !(cursor.startsWith (seg ++ ":= by\n")) then
          throwError "Initial declaration prefix in Solution.lean diverges from Challenge.lean!"
        cursor := (cursor.drop (seg.length + ":= by\n".length)).toString
      else if idx + 1 < stubs.length then
        let needle := seg ++ ":= by\n"
        match cursor.splitOn needle with
        | _proofLine :: rest =>
          if rest.isEmpty then
            throwError m!"Missing declaration segment {idx} in Solution.lean!"
          cursor := String.intercalate needle rest
        | [] => throwError m!"Declaration segment {idx} missing in Solution.lean!"
      else
        if !(cursor.endsWith seg) then
          throwError "Trailing end-of-namespace block in Solution.lean diverges from Challenge.lean!"
  | _, _ =>
    throwError "Expected single `@[expose] public section` block in Challenge.lean and Solution.lean"

#check Erdos833.erdos_833
#check Erdos833.erdos_833.variants.erdos_lovasz_explicit
#check Erdos833.erdos_833.variants.fano_nonvacuity
#check Erdos833.erdos_833.variants.degree_one_two_colorable
#print axioms Erdos833.erdos_833
