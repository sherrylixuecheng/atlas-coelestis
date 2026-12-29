import Coelestis.SolidElectronic.EffectiveMassSpectralWeight

/-! BS-68 · A one-mode projected state has unit weight at the edge of the excluded energy window. -/

set_option autoImplicit false
open scoped BigOperators InnerProductSpace

namespace CoelestisTest.SolidElectronic

open Coelestis.SolidElectronic

private noncomputable def unitMode (i : Unit) : EuclideanSpace ℂ Unit :=
  EuclideanSpace.single i 1

/-- The single occupied mode has exactly unit spectral weight. -/
example : (∑ i ∈ (Finset.univ : Finset Unit), ‖⟪unitMode i, unitMode ()⟫_ℂ‖ ^ 2) = 1 := by
  simp [unitMode]

/-- The zero projected energy and quadratic energy two give a residual of size two.
The energy window of width two excludes that mode and the bound is attained. -/
example : (∑ i ∈ (Finset.univ : Finset Unit), ‖⟪unitMode i, unitMode ()⟫_ℂ‖ ^ 2) ≤ 1 := by
  have hEigen (i : Unit) :
      effectiveMassGridHamiltonian (fun _ : Unit => 1) 0 4 (fun _ => 0) (unitMode i) =
        (2 : ℂ) • unitMode i := by
    apply PiLp.ext
    intro k
    cases i
    cases k
    norm_num [effectiveMassGridHamiltonian, Matrix.toLpLin_apply, Matrix.add_mulVec,
      Matrix.mulVec, dotProduct, envelopeDispersion, unitMode, PiLp.single_apply]
  have h := effective_mass_grid_outside_spectral_weight
    (fun _ : Unit => 1) (fun _ => 0) (fun _ => 0) (fun _ _ => 1) (unitMode ())
    0 4 0 0 2 (fun _ => 2) (by norm_num)
    (fun _ => star_zero _) (fun _ => by simp [envelopeAction])
    (fun _ => by norm_num [envelopeDispersion]) (fun _ _ => by norm_num)
    Finset.univ unitMode (fun _ => 2) EuclideanSpace.orthonormal_single
    (fun i _ => hEigen i) (fun _ _ => by norm_num)
  refine h.trans ?_
  norm_num [unitMode, PiLp.single_apply]

end CoelestisTest.SolidElectronic
