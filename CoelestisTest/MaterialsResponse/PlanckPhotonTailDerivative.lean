import Coelestis.MaterialsResponse.PlanckPhotonTailDerivative

set_option autoImplicit false
open Set
namespace Coelestis.MaterialsResponse

example : ContinuousOn (planckPhotonSpectrum 1) (Ici 1) :=
  continuousOn_planckPhotonSpectrum 1 1 (by norm_num) (by norm_num)

example : ContinuousOn (sqPhotonTail 1) (Ici 0) :=
  (planckPhotonTail_properties 1 (by norm_num)).1

example : AntitoneOn (sqPhotonTail 1) (Ici 0) :=
  (planckPhotonTail_properties 1 (by norm_num)).2.1

example : 0 < sqPhotonTail 1 0 :=
  (planckPhotonTail_properties 1 (by norm_num)).2.2 0 le_rfl


/-- Non-unit temperature `T = 3` and gap `g = 2`. -/
example : ContinuousOn (planckPhotonSpectrum 3) (Ici 2) :=
  continuousOn_planckPhotonSpectrum 3 2 (by norm_num) (by norm_num)

/-- At `T = 3` the tail is positive and decreasing: `0 < N(5) ≤ N(2)`. -/
example : sqPhotonTail 3 5 ≤ sqPhotonTail 3 2 ∧ 0 < sqPhotonTail 3 5 := by
  obtain ⟨-, hAnti, hPos⟩ := planckPhotonTail_properties 3 (by norm_num)
  exact ⟨hAnti (by norm_num : (2 : ℝ) ∈ Ici 0) (by norm_num : (5 : ℝ) ∈ Ici 0) (by norm_num),
    hPos 5 (by norm_num)⟩

/-- Known answer: at `E = T log 2` the occupation is `1/(2 − 1)`, so the spectrum at `T = 3` is
`(3 log 2)² = 9 (log 2)²`. -/
example : planckPhotonSpectrum 3 (3 * Real.log 2) = 9 * Real.log 2 ^ 2 := by
  unfold planckPhotonSpectrum
  rw [mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0), Real.exp_log (by norm_num)]
  ring

end Coelestis.MaterialsResponse
