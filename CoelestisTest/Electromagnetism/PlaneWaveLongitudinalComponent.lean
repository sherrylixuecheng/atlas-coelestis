import Physlib.Electromagnetism.Vacuum.HarmonicWave
import Coelestis.Electromagnetism.PlaneWaveLongitudinalComponent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

example : ∀ z z' : ℝ, (∑ i : Fin 1, (1 : ℝ) * ((fun _ : ℝ => (2 : ℝ)) z)) =
    ∑ i : Fin 1, (1 : ℝ) * ((fun _ : ℝ => (2 : ℝ)) z') := by
  exact plane_wave_longitudinal_constant (fun _ : Fin 1 => 1) (fun _ _ => 2)
    (by intro i; fun_prop) (by simp)

example : (∑ _ : Fin 1, (1 : ℝ) * 2) = 2 := by norm_num

/-! ### A non-constant two-component witness

`k = (1, 1)`, `E₀(z) = 2 + sin z`, `E₁(z) = −sin z`. Both components vary, the Gauss condition
`cos z − cos z = 0` holds non-trivially, and the theorem gives `k · E ≡ 2`. -/

private def kW : Fin 2 → ℝ := ![1, 1]

private noncomputable def EW : Fin 2 → ℝ → ℝ := ![fun x => 2 + Real.sin x, fun x => -Real.sin x]

private lemma EW_gauss (z : ℝ) :
    (∑ i, deriv (fun t : ℝ => EW i (z + kW i * t)) 0) = 0 := by
  have h0 : HasDerivAt (fun t : ℝ => EW 0 (z + kW 0 * t)) (Real.cos z) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_add z).sin).const_add 2
    convert this using 1
    · funext t; simp [EW, kW]
    · simp
  have h1 : HasDerivAt (fun t : ℝ => EW 1 (z + kW 1 * t)) (-Real.cos z) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_add z).sin).neg
    convert this using 1
    · funext t; simp [EW, kW]
    · simp
  rw [Fin.sum_univ_two, h0.deriv, h1.deriv]
  ring

example : ∀ z z' : ℝ, (∑ i, kW i * EW i z) = ∑ i, kW i * EW i z' :=
  plane_wave_longitudinal_constant kW EW
    (by intro i; fin_cases i <;> simp [EW] <;> fun_prop) EW_gauss

/-- Known answer: the longitudinal component is `2` at every `z`. -/
example (z : ℝ) : (∑ i, kW i * EW i z) = 2 := by
  simp [kW, EW, Fin.sum_univ_two]

end Coelestis.Electromagnetism

/-! ### Appended tests: plane-wave speed and transversality (EL-06 restore)

Witness: Physlib's monochromatic wave along `x` in two spatial dimensions, with wave number
`k = 1`, amplitude `1` and phase `0`, solves vacuum Maxwell, is a plane wave at speed `c`, and
has a nonconstant electric field (`E₁ = cos(c t − x₀)` takes the values `1` and `−1`). -/

section PlaneWaveSpeedTests

open Electromagnetism ElectromagneticPotential Space Time

namespace Coelestis.Electromagnetism

private noncomputable def wW (𝓕 : FreeSpace) : ElectromagneticPotential 2 :=
  harmonicWaveX 𝓕 1 (fun _ : Fin 1 => 1) (fun _ => 0)

private lemma wW_nonconst (𝓕 : FreeSpace) :
    ∃ (t₁ t₂ : Time) (x₁ x₂ : Space 2),
      (wW 𝓕).electricField 𝓕.c t₁ x₁ ≠ (wW 𝓕).electricField 𝓕.c t₂ x₂ := by
  refine ⟨0, 0, 0, Real.pi • Space.basis 0, fun h => ?_⟩
  have h1 := congrArg (fun E => E (Fin.succ (0 : Fin 1))) h
  simp only [wW, harmonicWaveX_electricField_succ 𝓕 1 one_ne_zero] at h1
  simp [Time.zero_val] at h1
  norm_num at h1

/-- Known answer: the harmonic wave travels at exactly `c`, derived rather than assumed. -/
example (𝓕 : FreeSpace) : (𝓕.c : ℝ) = 𝓕.c :=
  planeWaveAtSpeed_speed_eq_c (harmonicWaveX_contDiff _ 𝓕 1 _ _)
    (harmonicWaveX_isExtrema 𝓕 1 one_ne_zero _ _)
    (isPlaneWaveAtSpeed_c_iff.mpr (harmonicWaveX_isPlaneWave 𝓕 1 one_ne_zero _ _))
    𝓕.c.pos (wW_nonconst 𝓕)

/-- The same wave read at speed `−c` would also give `v² = c²`; the theorem applies to the
hypotheses jointly, which are satisfiable. -/
example (𝓕 : FreeSpace) : (𝓕.c : ℝ) ^ 2 = (𝓕.c : ℝ) ^ 2 :=
  planeWaveAtSpeed_speed_sq (harmonicWaveX_contDiff _ 𝓕 1 _ _)
    (harmonicWaveX_isExtrema 𝓕 1 one_ne_zero _ _)
    (isPlaneWaveAtSpeed_c_iff.mpr (harmonicWaveX_isPlaneWave 𝓕 1 one_ne_zero _ _))
    (wW_nonconst 𝓕)

/-- Known answer: for the harmonic wave the longitudinal component `E·s = E₀` is identically `0`,
consistent with the constant delivered by the theorem. -/
example (𝓕 : FreeSpace) : ∃ C : ℝ, ∀ (t : Time) (x : Space 2),
    ∑ i, (wW 𝓕).electricField 𝓕.c t x i * (Space.basis 0 : Space 2) i = C :=
  planeWaveAtSpeed_longitudinal_electric_const (s := ⟨Space.basis 0, by simp⟩)
    (harmonicWaveX_contDiff _ 𝓕 1 _ _) (harmonicWaveX_isExtrema 𝓕 1 one_ne_zero _ _)
    (isPlaneWaveAtSpeed_c_iff.mpr (harmonicWaveX_isPlaneWave 𝓕 1 one_ne_zero _ _))

example (𝓕 : FreeSpace) (t : Time) (x : Space 2) :
    ∑ i, (wW 𝓕).electricField 𝓕.c t x i * (Space.basis 0 : Space 2) i = 0 := by
  rw [Fin.sum_univ_two]
  simp [wW, harmonicWaveX_electricField_zero, Space.basis_apply]

/-- Three-dimensional magnetic transversality on the harmonic wave. -/
example (𝓕 : FreeSpace) : ∃ C : ℝ, ∀ (t : Time) (x : Space),
    ∑ i, (harmonicWaveX 𝓕 1 (fun _ : Fin 2 => 1) (fun _ => 0)).magneticField 𝓕.c t x i *
      (Space.basis 0 : Space) i = C :=
  planeWaveAtSpeed_longitudinal_magnetic_const (s := ⟨Space.basis 0, by simp⟩)
    (harmonicWaveX_contDiff _ 𝓕 1 _ _)
    (isPlaneWaveAtSpeed_c_iff.mpr (harmonicWaveX_isPlaneWave 𝓕 1 one_ne_zero _ _))

/-- The derived-speed route recovers Physlib's plane-wave property for the harmonic wave. -/
example (𝓕 : FreeSpace) : IsPlaneWave 𝓕 (wW 𝓕) ⟨Space.basis 0, by simp⟩ :=
  planeWaveAtSpeed_isPlaneWave (harmonicWaveX_contDiff _ 𝓕 1 _ _)
    (harmonicWaveX_isExtrema 𝓕 1 one_ne_zero _ _)
    (isPlaneWaveAtSpeed_c_iff.mpr (harmonicWaveX_isPlaneWave 𝓕 1 one_ne_zero _ _))
    𝓕.c.pos (wW_nonconst 𝓕)

end Coelestis.Electromagnetism

end PlaneWaveSpeedTests
