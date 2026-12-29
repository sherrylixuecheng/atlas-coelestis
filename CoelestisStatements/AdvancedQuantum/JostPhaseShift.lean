import CoelestisStatements.AdvancedQuantum.JostLevinson

/-!
# QA-07 · Levinson's theorem for the scattering phase shift of a compactly supported s-wave potential

**Theory.** For the s-wave radial Schrödinger equation `-u'' + V u = k² u` with a potential
supported in `[0, R]`, the physical regular solution is the regular solution `φ(k, ·)` of QA-43 on
`[0, R]`, continued beyond `R` as the free solution with the same value and slope at `R`
(`exteriorRegularSolution`). For real `V` and real `k > 0` this exterior wave has the standard
asymptotic form
`u(r) = A(k) sin(k r + δ(k))`, `r ≥ R`, with `A(k) = |F(k)|/k > 0` and `δ(k) = π - θ(k)`,
where `F` is the Jost function and `θ` an argument of `F` (`exteriorRegularSolution_eq_sin`).
So the scattering phase shift `δ`, defined from the wave function, is `π` minus the argument of
the Jost function (the free potential has `F ≡ -1`, `θ ≡ π`, `δ ≡ 0`). A continuous phase shift
exists (`exists_continuous_phaseShift`), and **Levinson's theorem** holds in its usual form
(`phaseShift_levinson`): for every continuous `δ` and positive amplitude `A` describing the
exterior wave, `δ` has limits at `0+` and `+∞` and
`δ(0+) - δ(∞) = π (N + ½·[F(0) = 0])`,
where `N` is the number of bound states (zeros of `F` in the open upper half-plane) and the half
counts a zero-energy resonance.

**Setting and assumptions.** `0 ≤ R`; `V : ℝ → ℂ` continuous and real-valued on `[0, R]` (values
outside `[0, R]` are not used; the potential is taken to vanish for `r > R`, which is built into
the exterior free continuation). s-wave only. The exterior uniqueness statement
(`exteriorRegularSolution_unique`) records that any solution of the free equation on `[R, ∞)` with
the regular solution's Cauchy data at `R` is this exterior wave, so the phase shift is the one of
the physical solution.

**Proof sketch.** Uniqueness: the Wronskians of `u` with `cos(k(r - R))` and `sin(k(r - R))/k`
are constant (QA-61), which expresses `u` through its data at `R`. The sine form: `φ(R)`, `φ'(R)`
are real for real `V` and `k`, and `|F| cos θ`, `|F| sin θ` are the real and imaginary parts of
`F = e^{ikR}(ik φ(R) - φ'(R))`; expanding `sin(kr + π - θ)` gives the exterior wave. Levinson:
two positive-amplitude sinusoids that agree on `[R, ∞)` have equal amplitude and equal phase mod
`2π`, so `π - δ` is a continuous argument of `F`; apply `jostFunction_levinson` (JostLevinson).

**Not covered.** Potentials without compact support; higher partial waves; complex potentials.

Catalogue: partial QA-07 (proposed QA-07.4–QA-07.5), built on QA-43, QA-61 and JostLevinson.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- Free continuation of the regular solution beyond the edge `R`: the solution of `-u'' = k² u`
with the value and slope of `φ(k, ·)` at `R`,
`φ(k, R) cos(k (r - R)) + φ'(k, R) sin(k (r - R)) / k`. -/
noncomputable def exteriorRegularSolution (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  regularSolution R V k R * Complex.cos (k * ((r : ℂ) - R)) +
    regularSolutionDeriv R V k R * (Complex.sin (k * ((r : ℂ) - R)) / k)

/-- Radial derivative of `exteriorRegularSolution` (for `k ≠ 0`). -/
noncomputable def exteriorRegularSolutionDeriv (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  -(regularSolution R V k R * k * Complex.sin (k * ((r : ℂ) - R))) +
    regularSolutionDeriv R V k R * Complex.cos (k * ((r : ℂ) - R))

/-- At the edge `R` the exterior wave has the regular solution's value and slope. -/
theorem exteriorRegularSolution_edge (R : ℝ) (V : ℝ → ℂ) (k : ℂ) :
    exteriorRegularSolution R V k R = regularSolution R V k R ∧
      exteriorRegularSolutionDeriv R V k R = regularSolutionDeriv R V k R := by
  sorry

/-- For `k ≠ 0` the exterior wave solves the free radial equation `u'' = -k² u` on all of `ℝ`. -/
theorem exteriorRegularSolution_hasDerivAt (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (hk : k ≠ 0) (r : ℝ) :
    HasDerivAt (exteriorRegularSolution R V k) (exteriorRegularSolutionDeriv R V k r) r ∧
      HasDerivAt (exteriorRegularSolutionDeriv R V k)
        (-(k ^ 2) * exteriorRegularSolution R V k r) r := by
  sorry

/-- Exterior uniqueness: for `k ≠ 0`, every solution of `u'' = -k² u` on `[R, ∞)` with the value
and slope of the regular solution at `R` is the exterior wave there. -/
theorem exteriorRegularSolution_unique (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (hk : k ≠ 0)
    (u du : ℝ → ℂ)
    (hu : ∀ r ∈ Ici R, HasDerivAt u (du r) r)
    (hdu : ∀ r ∈ Ici R, HasDerivAt du (-(k ^ 2) * u r) r)
    (huR : u R = regularSolution R V k R) (hduR : du R = regularSolutionDeriv R V k R) :
    ∀ r ∈ Ici R, u r = exteriorRegularSolution R V k r := by
  sorry

/-- **Exterior wave in phase-shift form.** For a real potential on `[0, R]` and real `k > 0`,
if `θ` is an argument of the Jost function at `k`, then for every `r`
`exteriorRegularSolution R V k r = (|F(k)|/k) sin(k r + (π - θ))`. -/
theorem exteriorRegularSolution_eq_sin (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℝ) (hk : 0 < k)
    (θ : ℝ) (hθ : jostFunction R V k = ‖jostFunction R V k‖ * exp (θ * I)) (r : ℝ) :
    exteriorRegularSolution R V k r =
      ((‖jostFunction R V k‖ / k * Real.sin (k * r + (π - θ)) : ℝ) : ℂ) := by
  sorry

/-- A continuous phase shift with positive amplitude exists: for a real potential on `[0, R]`
there are `δ` continuous on `(0, ∞)` and `A > 0` with
`exteriorRegularSolution R V k r = A(k) sin(k r + δ(k))` for all `k > 0` and `r ≥ R`. -/
theorem exists_continuous_phaseShift (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    ∃ δ A : ℝ → ℝ, ContinuousOn δ (Ioi 0) ∧ ∀ k : ℝ, 0 < k → 0 < A k ∧
      ∀ r : ℝ, R ≤ r → exteriorRegularSolution R V k r = ((A k * Real.sin (k * r + δ k) : ℝ) : ℂ) := by
  sorry

/-- **Levinson's theorem for the scattering phase shift** (real continuous s-wave potential
supported in `[0, R]`). Let `δ` be continuous on `(0, ∞)` and `A > 0` with
`exteriorRegularSolution R V k r = A(k) sin(k r + δ(k))` for `k > 0`, `r ≥ R`. Then `δ` has limits
`δ(0+)` and `δ(∞)`, and `δ(0+) - δ(∞) = π (N + ½·[F(0) = 0])`, with `N` the number of zeros of the
Jost function in the open upper half-plane (bound states). -/
theorem phaseShift_levinson (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (δ A : ℝ → ℝ)
    (hδc : ContinuousOn δ (Ioi 0)) (hA : ∀ k : ℝ, 0 < k → 0 < A k)
    (hwave : ∀ k : ℝ, 0 < k → ∀ r : ℝ, R ≤ r →
      exteriorRegularSolution R V k r = ((A k * Real.sin (k * r + δ k) : ℝ) : ℂ)) :
    ∃ δ₀ δ₁ : ℝ, Tendsto δ (𝓝[>] 0) (𝓝 δ₀) ∧ Tendsto δ atTop (𝓝 δ₁) ∧
      δ₀ - δ₁ = π * ((Set.ncard {k : ℂ | 0 < k.im ∧ jostFunction R V k = 0} : ℝ) +
        (if jostFunction R V 0 = 0 then 1 / 2 else 0)) := by
  sorry

end Coelestis.AdvancedQuantum
