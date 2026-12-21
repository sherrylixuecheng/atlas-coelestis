# GR-27 scope freeze and coverage matrix

Date checked: 2026-12-20. This is a read-only scope audit of the current
working tree. It freezes the smallest conditional assembly visible for GR-27
and records why no catalogue or proof-queue promotion is made in this round.

## Scope freeze

The candidate is a prescribed null-cut area transport theorem. Measurable label
spaces, measures, old and new generator maps, cut densities, Jacobian factors,
and the Raychaudhuri/transport laws are supplied as hypotheses. The assembly
proves monotonicity of the old-plus-new cut area, equality rigidity for the
restricted real-valued density version, and strict growth when the new cohort or
the transported old cohort contributes positive area. Chart and clock bridges
are conditional interfaces with supplied injectivity, disjointness, derivative,
coverage, and hitting-time assumptions.

The frozen scope excludes construction of an event horizon from asymptotic
predictability, construction of general null cuts, joining or splitting
generators, derivation of area densities or Jacobians from spacetime geometry,
and derivation of the transport laws from Einstein equations and the null
energy condition. It is therefore a conditional child of the Hawking area
theorem and cannot promote the parent GR-27 claim by itself.

## Coverage matrix

| Component | Current declaration(s) | Files | Audit result |
|---|---|---|---|
| Restricted real-valued transport | `null_cut_restricted_area_assembly`, strict old/new variants | `CoelestisStatements/GeneralRelativity/NullCutAreaAssembly.lean`; `Coelestis/GeneralRelativity/NullCutAreaAssembly.lean` | Statement and proof text are present. Statement uses the expected `sorry`; proof-side file has no `sorry` in the inspected declarations. |
| Equality rigidity | `null_cut_area_eq_iff_ae`, `null_cut_area_assembly_rigidity` | `NullCutAreaEquality.lean`, `NullCutAreaAssembly.lean` | Present, with integrability and nonnegativity explicit. |
| New-generator measure assembly | `null_cut_area_assembly_with_new_generators` | `NullCutAreaAssembly.lean` | Present as a conditional measure-map assembly. |
| Chart/Jacobian bridge | `null_cut_chart_area_parent_assembly`, strictness bridge | `NullCutChartJacobian.lean`, `NullCutAreaAssembly.lean` | Present as a conditional interface. It assumes the chart maps, derivatives, injectivity, disjoint images, and pullback identity. |
| Clock bridge | `null_cut_global_area_monotone_of_clock_transport` | `NullCutClockCoordinates.lean`, `NullCutAreaAssembly.lean` | Present as a conditional clock/hitting-time interface. |
| Tests | witness for restricted monotonicity and positive new cohort | `CoelestisTest/GeneralRelativity/NullCutAreaAssembly.lean` | Present. |
| Catalogue child | no distinct GR-27 child entry | `catalog/35_GeneralRelativity.toml` | Absent. Parent remains `GR-27` `proved-partial`. |
| Proof queue record | no inspected queue row for the new assembly module | `docs/proof-queue.md` | Absent. Existing rows describe earlier GR-27 modules only. |

## Concurrency and verification gate

The GR-27 assembly statement, proof, and test files are untracked working-tree
artifacts, while `catalog/35_GeneralRelativity.toml`, the root import files, and
many unrelated modules are concurrently modified. The existing handoff also
records this concurrency gate. I did not overwrite or normalize those files.

The local `lake` executable is unavailable in this environment, so targeted
Lean builds and the unsandboxed comparator could not be run. Consequently the
statement/proof/test gate, permitted-axiom audit, comparator receipt, source
record, and human review gate are not closed. No catalogue status, proposition
map, proof-queue author record, root import, or verification snapshot was
changed.

## Freeze recommendation

Retain GR-27 as `proved-partial`. A future child may use this conditional
assembly only after the concurrent files settle, declarations are reviewed
against one another, targeted statement/proof/test builds pass, the comparator
and permitted-axiom checks pass, and a separate catalogue entry records the
conditional assumptions and exclusions. Any eventual proof-author field for a
new local proof must be `GPT-6.2 Sol medium`.
