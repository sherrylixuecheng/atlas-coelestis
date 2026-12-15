/-
Copyright (c) 2026 PhysProof Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- @dashboard
id: assert_pure_kernel
label: assert_pure_kernel command
phase: 0
difficulty: easy
blocks:
blockedBy:
desc: A build-gated command that fails compilation unless a declaration rests on nothing but Lean's three standard axioms (propext, Classical.choice, Quot.sound) — no project axiom, no sorry. The strongest mechanical-honesty assertion.
relevance: "Axiom-free at the kernel level" is the strongest honest claim a PhysProof declaration can make: it rests on classical logic alone, no project-specific debt and no sorry. assert_not_axiom checks against ONE named axiom; this checks against ALL of them at once, so a pure-kernel property surface (e.g. the Yang-Mills transfer-matrix path-β lemmas) is locked against any future contamination.
ref: PhysProof/Util/AssertNotAxiom.lean, Lean.collectAxioms
links:
  - de Moura & Ullrich, The Lean 4 Theorem Prover and Programming Language, CADE 28 (2021) | https://doi.org/10.1007/978-3-030-79876-5_37 | paper
integrity: 100
findings: 0
contagion: 0
---
# assert_pure_kernel

A build-gated command asserting a declaration rests only on Lean's three
standard axioms.
-/

/- NARRATIVE
This module supplies the strongest rung of PhysProof's mechanical-honesty ladder: a compile-time guarantee that a declaration rests on nothing but classical logic, with no project debt and no admitted gap. Where assert_no_sorry forbids sorryAx and assert_not_axiom rules out a single named axiom, the command defined here, assert_pure_kernel, rules out every axiom at once except Lean's three irreducible standard ones — propext, Classical.choice, and Quot.sound — the logical bedrock under all of Mathlib. A declaration that passes therefore depends on no PhysProof axiom, no Mathlib-debt axiom, and no sorry. The implementation is a Lean elaboration command (elab "assert_pure_kernel " n:ident : command) that resolves the named constant via realizeGlobalConstNoOverloadWithInfo, walks its transitive axiom set with Lean.collectAxioms, filters out the three permitted standard axioms, and throwErrors listing any offenders if the remainder is nonempty. Its intended use is locking a "pure-kernel property surface" — a family of lemmas proved from a hypothesis (for instance a transfer-matrix square-root property) rather than from an axiomatized theorem — so a future honest discharge leaves them untouched and "does not secretly depend on the spectral theorem" becomes a build invariant rather than a docstring. References: de Moura and Ullrich's Lean 4 CADE 28 paper and the companion AssertNotAxiom.lean. Formalization status: the file is fully implemented and complete — it contains zero sorry proof-terms and zero local axiom declarations, defining only the metaprogramming command itself, with nothing left open or admitted.
-/

/- PLAIN
Think of a strict ingredient-label inspector at the kitchen door: before a dish goes out, the inspector traces its full recipe branch by branch all the way down to the rawest ingredients, and waves it through only if every leaf is one of three approved pantry basics — anything else, even a single unlisted additive, gets the dish stopped and the offending item named. The **assert_pure_kernel** command is exactly that inspector for a mathematical proof, refusing to let a claim pass unless it rests on nothing but Lean's three standard logical axioms, with no project shortcuts and no unfinished steps.
confidence: 80
breaks: The pantry image hides that the three approved green leaves are logical bedrock axioms (propext, Classical.choice, Quot.sound) and that tracing the recipe down is a transitive dependency walk of a proof term, not a literal flat ingredient list.
<svg viewBox="0 0 80 80" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round">
  <circle cx="40" cy="11" r="3.2" stroke="var(--text2)"/>
  <line x1="38" y1="12.5" x2="27.5" y2="29" stroke="var(--text2)"/>
  <line x1="42" y1="12.5" x2="52.5" y2="29" stroke="var(--text2)"/>
  <circle cx="26" cy="31" r="2.6" stroke="var(--text2)"/>
  <circle cx="54" cy="31" r="2.6" stroke="var(--text2)"/>
  <line x1="24.5" y1="33" x2="16" y2="54.5" stroke="var(--green)"/>
  <line x1="27" y1="33.5" x2="33" y2="54.5" stroke="var(--green)"/>
  <line x1="54" y1="33.5" x2="51" y2="54.5" stroke="var(--green)"/>
  <circle cx="15" cy="58" r="3.6" fill="var(--green)" stroke="var(--green)"/>
  <circle cx="33" cy="58" r="3.6" fill="var(--green)" stroke="var(--green)"/>
  <circle cx="51" cy="58" r="3.6" fill="var(--green)" stroke="var(--green)"/>
  <line x1="56" y1="32.5" x2="66" y2="47" stroke="var(--red)"/>
  <circle cx="68" cy="50" r="3.6" stroke="var(--red)"/>
  <line x1="65.4" y1="47.4" x2="70.6" y2="52.6" stroke="var(--red)"/>
  <line x1="70.6" y1="47.4" x2="65.4" y2="52.6" stroke="var(--red)"/>
</svg>
-/

import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

/-- `assert_pure_kernel foo` throws an elaboration error unless every axiom
`foo` transitively depends on is one of Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). Any project axiom, Mathlib-debt
axiom, or `sorryAx` makes it fail, listing the offenders.

This is the strongest member of the mechanical-honesty family: where
`assert_not_axiom` rules out one named axiom, this rules out all non-standard
axioms at once. -/
elab "assert_pure_kernel " n:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let axs ← collectAxioms name
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let extra := axs.toList.filter (fun a => !standard.contains a)
  if !extra.isEmpty then
    throwError
      "assert_pure_kernel failed: '{name}' depends on non-standard axiom(s) \
       {extra} (only propext, Classical.choice, Quot.sound are allowed)."
