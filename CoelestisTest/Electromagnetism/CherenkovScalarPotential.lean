import Coelestis.Electromagnetism.CherenkovScalarPotential

/-! EL-44 · Tests for the scalar potential with endpoint charges: clamped trajectory values,
the vanishing total-charge transform at ω ≠ 0, the switched end weights at T = 0, and
instances of the Lorenz gauge and far-zone theorems with satisfiable hypotheses. -/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.CherenkovScalarPotentialTest

open Coelestis.Electromagnetism Filter
open scoped Topology Matrix

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Known answer: the charge rests at ±T outside the track and moves inside. -/
example : cherenkovClampTime 1 5 = 1 ∧ cherenkovClampTime 1 (-5) = -1 ∧
    cherenkovClampTime 1 (1 / 2) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [cherenkovClampTime]

/-- Known answer: at ω ≠ 0 the transform of the total charge vanishes (a conserved charge has
only a zero-frequency component). -/
example (q v T ω : ℝ) (hω : ω ≠ 0) : cherenkovChargePairing q v T ω (fun _ => 1) = 0 := by
  have h := cherenkov_fourier_track_endpoint_terms T ω
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hr : (ω : ℂ) / ω = 1 := div_self hω'
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  unfold cherenkovChargePairing
  unfold cherenkovTrackAmplitude at h
  simp only [mul_one]
  rw [← h]
  set A := ∫ t in -T..T, Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)
  linear_combination ((q : ℂ) * A * ((ω : ℂ) / ω)) * hI + (-(q : ℂ) * A) * hr

/-- Known answer: for a track of zero duration the switched end weight is 1/(ε − iω). -/
example (ω ε : ℝ) : cherenkovEndCoeffPlus ω ε 0 = 1 / ((ε : ℂ) - ω * Complex.I) := by
  simp [cherenkovEndCoeffPlus]

/-- Witness: an off-axis point and nonzero ω, ε_m meet the Lorenz-gauge hypotheses. -/
example (q μ κ v T : ℝ) :
    (∑ i : Fin 3, deriv (fun h : ℝ => cherenkovTrackVectorPotential q μ 1 κ v T
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + h • EuclideanSpace.single i (1 : ℝ)) i) 0) =
      ((1 : ℝ) : ℂ) * Complex.I * μ * ((4 : ℝ) : ℂ) *
        cherenkovScalarPotential q 4 1 κ v T (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
  cherenkov_lorenz_gauge_div q μ 4 1 κ v T _ (Or.inl (by simp)) one_ne_zero (by norm_num)

/-- Witness: μ = 1, ε_m = 4, ω = 1, κ = 2 satisfy κ² = ω²με_m; the far-zone theorems apply
at u = 0, T = 1. -/
example (q v : ℝ) :
    Tendsto (fun R : ℝ => (R : ℂ) * (cherenkovFarDirection 0 ⬝ᵥ
        cherenkovElectricField q 1 4 1 2 v 1 (cherenkovObserver R 0))) atTop (𝓝 0) :=
  cherenkov_full_field_longitudinal_tendsto_zero q 1 4 1 2 v 1 0 zero_le_one (by norm_num)
    one_ne_zero (by norm_num) (by norm_num)

/-- Witness: the switching limit of the scalar potential at an off-axis point. -/
example (q κ v : ℝ) :
    Tendsto (fun ε => cherenkovSwitchedScalarPotential q 4 1 κ v 1 ε
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) (𝓝[>] 0)
      (𝓝 (cherenkovScalarPotential q 4 1 κ v 1 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))) :=
  cherenkov_switched_scalar_potential_tendsto q 4 1 κ v 1 zero_le_one one_ne_zero _
    (Or.inl (by simp))

end Coelestis.Electromagnetism.CherenkovScalarPotentialTest
