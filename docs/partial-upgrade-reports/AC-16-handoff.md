# AC-16 handoff

**Scope:** Bondi accretion, shortest conditional closure path
**Date:** 2026-12-19

## Concurrency gate

The worktree is not stable for an AC-16 implementation. `catalog/47_Astrophysics.toml` already has an uncommitted change (an AC-37 catalogue append), and the repository contains a large concurrent partial-upgrade batch with many modified and untracked files. Existing AC-16 source files are currently clean in git, but their surrounding catalogue and generated/upgrade workspace are being edited concurrently. Per the task gate, no AC-16 Lean or catalogue files were changed in this handoff.

## Current AC-16 coverage

- `Coelestis/Astrophysics/BondiAccretion.lean` proves the isothermal wind equation, sonic radius and speed, sonic density, and the isothermal mass-flux formula under explicit differentiability, positivity, Bernoulli, continuity, and sonic-crossing hypotheses.
- `Coelestis/Astrophysics/BondiPolytropic.lean` proves the fixed-polytropic wind and sonic relations.
- `Coelestis/Astrophysics/BondiPolytropicGlobalBranch.lean` constructs a unique positive normalized Mach root for `1 < γ < 5/3` at each positive normalized radius and proves its dimensionless Bernoulli relation. This is a reduced profile theorem.
- `Coelestis/Astrophysics/BondiPolytropicSonicSlope.lean` and `BondiTransonicProfiles.lean` provide supporting sonic-slope/profile results. Existing tests cover the current modules, including the `γ = 4/3` selected branch at the sonic radius.
- The catalogue parent AC-16 remains `proved-partial`, with AC-25 and AC-27 registered as scoped derived results and AC-31 covering normalized profiles and sonic slopes.

## Smallest next assembly once the tree is stable

Add an AC-16-specific conditional child in its own statement, proof, and test files. Fix either the isothermal case or a constant `1 < γ < 5/3`. Take as explicit inputs a positive smooth transonic Mach profile on normalized radius, the normalized Bernoulli relation already proved by `bondi_polytropic_mach_bernoulli`, and a supplied physical normalization (`G`, central mass, asymptotic density and sound speed, with the relevant positivity equations). The theorem should conclude only:

1. the sonic point is `x = 1` and the Mach number there is `1`,
2. the sonic density/sound-speed relation from the chosen normalization,
3. the mass-flux identity `Mdot = 4 π λ(γ) G² M² ρ∞ / c∞³`, with `λ` defined by the supplied normalization.

Use the existing `BondiAccretion` and `BondiPolytropic` lemmas rather than reconstructing the differential equations. Keep profile smoothness and physical reconstruction as hypotheses. Do not claim construction or uniqueness of global physical density/velocity fields, far-field matching, or the `γ = 5/3` endpoint. Do not run `lake build`, comparator, or snapshot commands during this handoff.
