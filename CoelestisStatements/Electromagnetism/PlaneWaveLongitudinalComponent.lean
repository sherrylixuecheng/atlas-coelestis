import Physlib.Electromagnetism.Vacuum.IsPlaneWave
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# Longitudinal component of a vacuum plane wave (EL-48)

For a smooth electric profile E(phase), each spatial derivative contributes
its corresponding wave-covector coefficient. Gauss's vacuum equation then
makes the longitudinal profile constant. One zero longitudinal datum
eliminates this constant and yields transversality at every phase.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

/-- Vacuum divergence fixes the longitudinal component of a plane wave across phases. -/
theorem plane_wave_longitudinal_constant {n : ℕ} (k : Fin n → ℝ)
    (E : Fin n → ℝ → ℝ) (hE : ∀ i, Differentiable ℝ (E i))
    (hGauss : ∀ z : ℝ, (∑ i, deriv (fun t : ℝ => E i (z + k i * t)) 0) = 0) :
    ∀ z z' : ℝ, (∑ i, k i * E i z) = ∑ i, k i * E i z'  := by
  sorry

end Coelestis.Electromagnetism

/-! ## Appended section: plane-wave speed and transversality from vacuum Maxwell (EL-06 restore)

Marker: EL-06 restore, propositions EL-48.2 to EL-48.7 (draft numbering), written by
Claude Opus 5.5 medium.

Physlib's `IsPlaneWave` fixes the phase velocity to `c`. Here the speed `v` of the plane wave
`E(t, x) = E₀(x·s − v t)`, `B(t, x) = B₀(x·s − v t)` is a free real parameter. In any spatial
dimension, Gauss's law in vacuum makes `E·s` constant (EL-48.3). Faraday's law
(`time_deriv_magneticFieldMatrix`) and Ampère's law in vacuum
(`time_deriv_electricField_of_isExtrema`) give `(v² − c²) E₀' = 0`, so a nonconstant electric
field forces `v² = c²` (EL-48.4) and `v = c` for a positive speed (EL-48.5). In three dimensions
the divergence-free magnetic vector field makes `B·s` constant (EL-48.6). At speed `c` the notion
coincides with Physlib's `IsPlaneWave` (EL-48.2), so a nonconstant vacuum plane wave of positive
speed satisfies Physlib's `IsPlaneWave` and its transverse field relations (EL-48.7).
-/

section PlaneWaveSpeed

open Electromagnetism ElectromagneticPotential Space Time InnerProductSpace
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- An electromagnetic plane wave along the direction `s` whose phase `x·s − v t` travels with
an arbitrary real speed `v`. Unlike Physlib's `IsPlaneWave`, the speed is not assumed to be `c`. -/
def IsPlaneWaveAtSpeed {d : ℕ} (𝓕 : FreeSpace) (A : ElectromagneticPotential d)
    (s : Direction d) (v : ℝ) : Prop :=
  (∃ E₀ : ℝ → EuclideanSpace ℝ (Fin d), ∀ (t : Time) (x : Space d),
    A.electricField 𝓕.c t x = E₀ (⟪x, s.unit⟫_ℝ - v * t.val)) ∧
  (∃ B₀ : ℝ → Fin d × Fin d → ℝ, ∀ (t : Time) (x : Space d),
    A.magneticFieldMatrix 𝓕.c t x = B₀ (⟪x, s.unit⟫_ℝ - v * t.val))

/-- A plane wave at speed `c` is exactly a plane wave in Physlib's sense (`IsPlaneWave`). -/
theorem isPlaneWaveAtSpeed_c_iff {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} {s : Direction d} :
    IsPlaneWaveAtSpeed 𝓕 A s 𝓕.c ↔ IsPlaneWave 𝓕 A s := by
  sorry

/-- Gauss's law in vacuum makes the longitudinal electric component `E·s` of a plane wave of
any speed constant over all of space-time, in every spatial dimension. -/
theorem planeWaveAtSpeed_longitudinal_electric_const {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} (hA : ContDiff ℝ ∞ A) (hVac : IsExtrema 𝓕 A 0)
    {s : Direction d} {v : ℝ} (hWave : IsPlaneWaveAtSpeed 𝓕 A s v) :
    ∃ C : ℝ, ∀ (t : Time) (x : Space d), ∑ i, A.electricField 𝓕.c t x i * s.unit i = C := by
  sorry

/-- A vacuum plane wave with a nonconstant electric field travels at the speed of light:
its speed satisfies `v² = c²` with `c² = 1/(ε₀ μ₀)`, in every spatial dimension. -/
theorem planeWaveAtSpeed_speed_sq {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} (hA : ContDiff ℝ ∞ A) (hVac : IsExtrema 𝓕 A 0)
    {s : Direction d} {v : ℝ} (hWave : IsPlaneWaveAtSpeed 𝓕 A s v)
    (hNonconst : ∃ (t₁ t₂ : Time) (x₁ x₂ : Space d),
      A.electricField 𝓕.c t₁ x₁ ≠ A.electricField 𝓕.c t₂ x₂) :
    v ^ 2 = (𝓕.c : ℝ) ^ 2 := by
  sorry

/-- A vacuum plane wave with a nonconstant electric field and positive speed `v` travels at
exactly `v = c = 1/√(ε₀ μ₀)`. -/
theorem planeWaveAtSpeed_speed_eq_c {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} (hA : ContDiff ℝ ∞ A) (hVac : IsExtrema 𝓕 A 0)
    {s : Direction d} {v : ℝ} (hWave : IsPlaneWaveAtSpeed 𝓕 A s v) (hv : 0 < v)
    (hNonconst : ∃ (t₁ t₂ : Time) (x₁ x₂ : Space d),
      A.electricField 𝓕.c t₁ x₁ ≠ A.electricField 𝓕.c t₂ x₂) :
    v = (𝓕.c : ℝ) := by
  sorry

/-- In three dimensions the magnetic vector field of a plane wave of any speed has constant
longitudinal component `B·s` (from `∇·B = 0`, which holds for every smooth potential). -/
theorem planeWaveAtSpeed_longitudinal_magnetic_const {𝓕 : FreeSpace}
    {A : ElectromagneticPotential 3} (hA : ContDiff ℝ ∞ A)
    {s : Direction 3} {v : ℝ} (hWave : IsPlaneWaveAtSpeed 𝓕 A s v) :
    ∃ C : ℝ, ∀ (t : Time) (x : Space 3), ∑ i, A.magneticField 𝓕.c t x i * s.unit i = C := by
  sorry

/-- A vacuum plane wave with a nonconstant electric field and positive speed is a plane wave in
Physlib's sense, so Physlib's relations `B = s × E / c` and `E = c B·s` (up to constants, EL-06.3)
apply to it with the speed derived rather than assumed. -/
theorem planeWaveAtSpeed_isPlaneWave {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} (hA : ContDiff ℝ ∞ A) (hVac : IsExtrema 𝓕 A 0)
    {s : Direction d} {v : ℝ} (hWave : IsPlaneWaveAtSpeed 𝓕 A s v) (hv : 0 < v)
    (hNonconst : ∃ (t₁ t₂ : Time) (x₁ x₂ : Space d),
      A.electricField 𝓕.c t₁ x₁ ≠ A.electricField 𝓕.c t₂ x₂) :
    IsPlaneWave 𝓕 A s := by
  sorry

end Coelestis.Electromagnetism

end PlaneWaveSpeed
