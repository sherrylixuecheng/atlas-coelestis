# PL-11 handoff

Date: 2026-12-20

## Concurrency boundary

The working tree already contains broad concurrent edits before this handoff. In particular,
`catalog/45_Plasma.toml` is modified, along with many Lean, test, documentation, and generated-
input paths. The three PL-11 assembly files are untracked and have distinct recent modification
times (`statement` 01:52:24, `test` 01:53:58, `proof` 02:11:17 on 2026-12-20), which indicates
that another concurrent batch is still writing this scope. I did not overwrite any of those
files or the catalogue entry. No `lake build`, comparator, or snapshot command was run.

## Current PL-11 evidence

- `Coelestis/Plasma/GradShafranovFluxAssembly.lean` proves
  `gradShafranov_flux_pair_constant` for one supplied parameterized tangent curve. Its
  hypotheses include positive radius, regular flux gradient, tangent orthogonality, derivative
  formulas for `F` and `p`, permeability positivity, and the three supplied cylindrical static
  balance identities. The conclusion is `F = F 0` and `p = p 0` as functions of the curve
  parameter.
- `Coelestis/Plasma/GradShafranovConnectedFlux.lean` already proves the domain-level conditional
  factorization theorem `gradShafranov_flux_functions_of_static_balance`, under an open
  meridional domain, positive cylindrical radius, `ContDiffAt`/differentiability, everywhere
  nonzero Z derivative of `ψ`, preconnected level sets, and supplied static balance. It yields
  `∃ G P, ∀ x ∈ D, F x = G (ψ x) ∧ p x = P (ψ x)`.
- `Coelestis/Plasma/GradShafranovLocal.lean` proves PL-29.1,
  `gradShafranov_iff_poloidal_balance`, reducing the supplied meridional force balance at a
  regular point to `Δ*ψ + F Fψ + μ R² pψ = 0`.
- `CoelestisStatements/Plasma/GradShafranovFluxAssembly.lean` retains the same curve-level
  theorem with `sorry`, and `CoelestisTest/Plasma/GradShafranovFluxAssembly.lean` currently only
  witnesses positive radius, regularity, and positive permeability. It does not apply the
  assembly theorem or check a non-vacuous balance instance.

## Safe next edit after the concurrent batch settles

Add a parent-facing PL-11 theorem in the PL-11 assembly pair that explicitly combines the
existing domain-level factorization theorem with PL-29.1's scalar reduction, while retaining the
conditional scope. The theorem should state only the local transverse result on an open
meridional domain with connected levels and supplied field/current jets and balance identities.
It must not claim global nested surfaces, axis regularity, critical-point treatment, or derivation
of the MHD balance equations.

Then add a direct theorem application and a concrete compatible hypothesis instance to the
assembly test. Reconcile the statement and proof declarations before replacing `sorry`. Update
only the PL-11 catalogue record after checking the concurrent catalogue edits, adding explicit
assembly proposition/dependency metadata and retaining `proved-partial` until the required human
review and sandboxed gates are recorded.

## Unverified items

Human statement review, full Lake build, permitted-axiom audit, and sandboxed comparator remain
pending. The existing local proof and related PL-29/PL-41 artifacts were read but not re-run.

## 2026-12-20 concurrency check

The assembly statement still contains `sorry`, the proof still contains the curve-level
`gradShafranov_flux_pair_constant`, and the test still only witnesses compatible positivity and
regularity hypotheses. Because the proof mtime is newer than the statement and test, the files
are not a stable editing target. The requested local transverse connected-level conditional
assembly therefore remains pending. Resume only after the concurrent writer settles, then
reconcile declarations before adding any parent-facing theorem or catalogue metadata.
