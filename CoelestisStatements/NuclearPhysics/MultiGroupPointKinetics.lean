import Englib.Resources.Nuclear.PointKinetics

import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic

/-!
# NP-15 · General solution of point kinetics with finitely many delayed groups

Point kinetics at constant reactivity `ρ` with groups `i : ι`, generation time `Λ > 0`, fractions
`β_i ≥ 0`, decay constants `λ_i > 0` and total fraction `β = Σ β_i`:
`n' = ((ρ − β)/Λ) n + Σ λ_i C_i`, `C_i' = (β_i/Λ) n − λ_i C_i`.
Suppose the inhour equation `inhour ω = ρ` has `|ι| + 1` distinct real roots, none equal to a pole
`−λ_i`. Then every solution on `ℝ` is a combination of the corresponding exponential modes.

Assumptions: constant reactivity, the roots supplied as an injective family indexed by `Option ι`.
Their existence for distinct `λ_i` and `β_i > 0` follows from the intermediate value theorem and
is not proved here. Not covered: feedback, sources, repeated decay constants.

Proof sketch: for a root `ω` the combination `n + Σ λ_i C_i/(ω + λ_i)` has derivative `ω` times
itself. The rows of these combinations and the columns of mode vectors are biorthogonal with
positive diagonal, so the two square matrices are inverse to each other up to that diagonal.

Catalogue id: NP-15. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Englib.Nuclear

variable {ι : Type} [Fintype ι]

/-- The left mode functional evolves by a single exponential. -/
theorem delayed_left_mode_hasDerivAt (D : Delayed ι) {ρ ω : ℝ} (hRoot : D.inhour ω = ρ)
    (hPole : ∀ i, ω + D.decay i ≠ 0) (n : ℝ → ℝ) (C : ι → ℝ → ℝ)
    (hn : ∀ t, HasDerivAt n ((ρ - D.total) / D.Λ * n t + ∑ i, D.decay i * C i t) t)
    (hC : ∀ i t, HasDerivAt (C i) (D.β i / D.Λ * n t - D.decay i * C i t) t) (t : ℝ) :
    HasDerivAt (fun s => n s + ∑ i, D.decay i / (ω + D.decay i) * C i s)
      (ω * (n t + ∑ i, D.decay i / (ω + D.decay i) * C i t)) t := by
  sorry

/-- Biorthogonality of left and right mode vectors at two distinct inhour roots. -/
theorem delayed_modes_biorthogonal (D : Delayed ι) {ω ω' : ℝ} (hSame : D.inhour ω = D.inhour ω')
    (hNe : ω ≠ ω') (hPole : ∀ i, ω + D.decay i ≠ 0) (hPole' : ∀ i, ω' + D.decay i ≠ 0) :
    1 + ∑ i, D.decay i / (ω + D.decay i) * (D.β i / (D.Λ * (ω' + D.decay i))) = 0 := by
  sorry

/-- Every solution is a combination of the inhour modes when a full set of simple roots is given. -/
theorem delayed_general_solution [DecidableEq ι] (D : Delayed ι) {ρ : ℝ} (ω : Option ι → ℝ)
    (hInj : Function.Injective ω) (hRoot : ∀ a, D.inhour (ω a) = ρ)
    (hPole : ∀ a i, ω a + D.decay i ≠ 0) (n : ℝ → ℝ) (C : ι → ℝ → ℝ)
    (hn : ∀ t, HasDerivAt n ((ρ - D.total) / D.Λ * n t + ∑ i, D.decay i * C i t) t)
    (hC : ∀ i t, HasDerivAt (C i) (D.β i / D.Λ * n t - D.decay i * C i t) t) :
    ∃ A : Option ι → ℝ, ∀ t, n t = ∑ a, A a * Real.exp (ω a * t) ∧
      ∀ i, C i t = ∑ a, A a * (D.β i / (D.Λ * (ω a + D.decay i))) * Real.exp (ω a * t) := by
  sorry

/-- Two groups with the same decay constant `lam` and fraction `β`: `n = 0`,
`C₁ = e^{-lam t}`, `C₂ = -e^{-lam t}` solves the kinetics equations at every reactivity. Every
inhour mode has unit `n` component, so no combination of inhour modes with distinct rates equals
this solution. The decay constants must therefore be distinct for modal completeness. -/
theorem repeated_decay_silent_mode (Λ β lam ρ : ℝ) :
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((ρ - (β + β)) / Λ * 0 +
        (lam * Real.exp (-lam * t) + lam * -Real.exp (-lam * t))) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-lam * s))
        (β / Λ * 0 - lam * Real.exp (-lam * t)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => -Real.exp (-lam * s))
        (β / Λ * 0 - lam * -Real.exp (-lam * t)) t) ∧
      ∀ t : ℝ, Real.exp (-lam * t) ≠ 0 := by
  sorry

end Coelestis.NuclearPhysics
