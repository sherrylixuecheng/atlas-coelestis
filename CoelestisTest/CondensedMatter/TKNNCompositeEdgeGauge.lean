import CoelestisStatements.CondensedMatter.TKNNCompositeEdgeGauge

/-!
CD-12 witnesses for the composite edge gauge contract. The constant
rank-one frame and identity transition meet the edge hypotheses. Its
trace Berry connection vanishes in every tangent direction. A varying
rank-one test field checks the positive imaginary-part convention.
-/

set_option autoImplicit false

namespace CoelestisTest.CondensedMatter

open Coelestis.CondensedMatter Coelestis.SolidElectronic
open scoped Matrix BigOperators

example (v k : ℝ × ℝ) :
    tknnCompositeConnection (fun _ => (1 : Matrix Unit Unit ℂ)) v k = 0 := by
  simp [tknnCompositeConnection, berrySectionConnection]

example :
    tknnCompositeConnection
      (fun q => (Matrix.of fun _ _ => Complex.equivRealProdCLM.symm q : Matrix Unit Unit ℂ))
      (0, 1) (1, 0) = 1 := by
  let hd : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  change (∑ _ : Unit × Unit, star (hd (1, 0)) * fderiv ℝ hd (1, 0) (0, 1)).im = 1
  rw [ContinuousLinearMap.fderiv]
  simp [hd, Complex.equivRealProdCLM_symm_apply]

example (τ y : ℝ) :
    tknnCompositeConnection (fun _ => (1 : Matrix Unit Unit ℂ)) (0, 1) (τ, y) -
      tknnCompositeConnection (fun _ => (1 : Matrix Unit Unit ℂ)) (0, 1) (0, y) =
      deriv (fun _ : ℝ => (0 : ℝ)) y := by
  apply tknn_composite_right_connection_shift _ (fun _ => 1) (fun _ => 0) τ
  · exact fun _ _ => contDiff_const
  · intro k
    simp
  · exact fun _ _ => contDiff_const
  · intro t
    simp
  · exact contDiff_const
  · intro t
    simp
  · intro t
    simp

end CoelestisTest.CondensedMatter
