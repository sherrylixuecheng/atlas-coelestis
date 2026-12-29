import Coelestis.Elasticity.EshelbyKelvinVolumeKernel
import LiebThirring.Analysis.FundamentalSolutionIntegrability

/-!
# EA-14 · Off-pole derivatives of the scalar Kelvin kernels

In Cartesian coordinates the inverse-distance kernel has first
derivative proportional to the source displacement times inverse
distance cubed. The distance kernel has three explicit successive
coordinate derivatives, continuous away from the pole. The first
Newtonian derivative and third radius derivative are odd. The Newtonian
and radius kernels have the normalizations used in the scalar-potential
form of the isotropic Kelvin tensor of Thomson, DOI
10.1017/CBO9780511996009.038. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory Set

namespace Coelestis.Elasticity

/-- The first derivative of the normalized Newtonian kernel away from the pole. -/
noncomputable def eshelbyKelvinNewtonFirst (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * (-x i * kelvinInvRadius x ^ 3)

/-- The first derivative of the normalized radius kernel away from the pole. -/
noncomputable def eshelbyKelvinRadiusFirst (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  -(8 * Real.pi)⁻¹ * (x i * kelvinInvRadius x)

/-- The second derivative of the normalized radius kernel away from the pole. -/
noncomputable def eshelbyKelvinRadiusSecond (i j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  -(8 * Real.pi)⁻¹ * (((Pi.single j (1 : ℝ) : Fin 3 → ℝ) i) * kelvinInvRadius x -
    x i * x j * kelvinInvRadius x ^ 3)

/-- The third derivative of the normalized radius kernel away from the pole. -/
noncomputable def eshelbyKelvinRadiusThird (i j k : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  let d := fun a b : Fin 3 => ((Pi.single b (1 : ℝ) : Fin 3 → ℝ) a)
  let w := kelvinInvRadius x
  let C := -(8 * Real.pi)⁻¹
  C * (-(d i j * x k + d i k * x j + d j k * x i) * w ^ 3 +
    3 * x i * x j * x k * w ^ 5)

private abbrev Cartesian := Fin 3 → ℝ

private theorem kelvin_squared_radius_pos {x : Cartesian} (hx : x ≠ 0) : 0 < ∑ i, x i ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

private theorem kelvin_coordinate_line_at_zero (x : Cartesian) (i : Fin 3) :
    kelvinTranslate x i 0 = x := by
  funext j
  simp [kelvinTranslate]

private theorem kelvin_coordinate_line_derivative (x : Cartesian) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => kelvinTranslate x j t i) ((Pi.single j (1 : ℝ) : Cartesian) i) 0 := by
  simpa [kelvinTranslate, Pi.single_apply] using
    (((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add (x i))

private theorem kelvin_radius_continuous : Continuous (fun x : Cartesian => Real.sqrt (∑ l, x l ^ 2)) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun l _ => (continuous_apply l).pow 2)

private theorem kelvin_inv_radius_continuous_punctured :
    ContinuousOn kelvinInvRadius ({0}ᶜ : Set Cartesian) :=
  kelvin_radius_continuous.continuousOn.inv₀ fun _ hx => (Real.sqrt_pos.mpr (kelvin_squared_radius_pos hx)).ne'

private theorem kelvin_inv_radius_even : Function.Even kelvinInvRadius := by
  intro x
  simp only [kelvinInvRadius, Pi.neg_apply, neg_sq]

/-- The off-pole data for one Cartesian derivative of the actual normalized Newtonian kernel. -/
theorem eshelby_kelvin_newton_first_data (i : Fin 3) :
    ContinuousOn eshelbyKelvinNewtonKernel ({0}ᶜ : Set (Fin 3 → ℝ)) ∧
      ContinuousOn (eshelbyKelvinNewtonFirst i) ({0}ᶜ : Set (Fin 3 → ℝ)) ∧
      Function.Even eshelbyKelvinNewtonKernel ∧ Function.Odd (eshelbyKelvinNewtonFirst i) ∧
      ∀ x : Fin 3 → ℝ, x ≠ 0 →
        HasDerivAt (fun t : ℝ => eshelbyKelvinNewtonKernel (kelvinTranslate x i t))
          (eshelbyKelvinNewtonFirst i x) 0 := by
  refine ⟨kelvin_inv_radius_continuous_punctured.const_mul _, ?_, ?_, ?_, ?_⟩
  · exact (((continuous_apply i).continuousOn.neg).mul (kelvin_inv_radius_continuous_punctured.pow 3)).const_mul _
  · intro x
    simp only [eshelbyKelvinNewtonKernel, kelvin_inv_radius_even x]
  · intro x
    simp only [eshelbyKelvinNewtonFirst, kelvin_inv_radius_even x, Pi.neg_apply, neg_neg, neg_mul, mul_neg]
  · intro x hx
    exact (kelvin_invRadius_partial x i (kelvin_squared_radius_pos hx)).const_mul _

set_option maxHeartbeats 700000 in
/-- The first three off-pole derivatives of the actual radius kernel and their parity data. -/
theorem eshelby_kelvin_radius_third_data (i j k : Fin 3) :
    ContinuousOn eshelbyKelvinRadiusKernel ({0}ᶜ : Set (Fin 3 → ℝ)) ∧
      ContinuousOn (eshelbyKelvinRadiusFirst i) ({0}ᶜ : Set (Fin 3 → ℝ)) ∧
      ContinuousOn (eshelbyKelvinRadiusSecond i j) ({0}ᶜ : Set (Fin 3 → ℝ)) ∧
      ContinuousOn (eshelbyKelvinRadiusThird i j k) ({0}ᶜ : Set (Fin 3 → ℝ)) ∧
      Function.Even eshelbyKelvinRadiusKernel ∧ Function.Odd (eshelbyKelvinRadiusThird i j k) ∧
      ∀ x : Fin 3 → ℝ, x ≠ 0 →
        HasDerivAt (fun t : ℝ => eshelbyKelvinRadiusKernel (kelvinTranslate x i t))
          (eshelbyKelvinRadiusFirst i x) 0 ∧
        HasDerivAt (fun t : ℝ => eshelbyKelvinRadiusFirst i (kelvinTranslate x j t))
          (eshelbyKelvinRadiusSecond i j x) 0 ∧
        HasDerivAt (fun t : ℝ => eshelbyKelvinRadiusSecond i j (kelvinTranslate x k t))
          (eshelbyKelvinRadiusThird i j k x) 0 := by
  refine ⟨kelvin_radius_continuous.continuousOn.const_mul _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_apply i).continuousOn.mul kelvin_inv_radius_continuous_punctured).const_mul _
  · unfold eshelbyKelvinRadiusSecond
    have hX (l : Fin 3) : ContinuousOn (fun x : Cartesian => x l) {0}ᶜ := (continuous_apply l).continuousOn
    exact ((kelvin_inv_radius_continuous_punctured.const_mul _).sub
      (((hX i).mul (hX j)).mul (kelvin_inv_radius_continuous_punctured.pow 3))).const_mul _
  · unfold eshelbyKelvinRadiusThird
    have hX (l : Fin 3) : ContinuousOn (fun x : Cartesian => x l) {0}ᶜ := (continuous_apply l).continuousOn
    let d (i j : Fin 3) := ((Pi.single j (1 : ℝ) : Cartesian) i)
    have hA : ContinuousOn (fun x : Cartesian =>
        -(d i j * x k + d i k * x j + d j k * x i) * kelvinInvRadius x ^ 3) {0}ᶜ :=
      ((((hX k).const_mul (d i j)).add ((hX j).const_mul (d i k))).add
        ((hX i).const_mul (d j k))).neg.mul (kelvin_inv_radius_continuous_punctured.pow 3)
    have hB : ContinuousOn (fun x : Cartesian => 3 * x i * x j * x k * kelvinInvRadius x ^ 5) {0}ᶜ :=
      ((((hX i).const_mul 3).mul (hX j)).mul (hX k)).mul (kelvin_inv_radius_continuous_punctured.pow 5)
    exact (hA.add hB).const_mul _
  · intro x
    simp only [eshelbyKelvinRadiusKernel, Pi.neg_apply, neg_sq]
  · intro x
    simp only [eshelbyKelvinRadiusThird, kelvin_inv_radius_even x, Pi.neg_apply]
    ring
  · intro x hx
    have hR := kelvin_squared_radius_pos hx
    have hW (l : Fin 3) := kelvin_invRadius_partial x l hR
    have hw : kelvinInvRadius x ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hR).ne'
    refine ⟨?_, ?_, ?_⟩
    · have hw₀ : kelvinInvRadius (kelvinTranslate x i 0) ≠ 0 := by
        simpa only [kelvin_coordinate_line_at_zero] using hw
      have h := ((hW i).inv hw₀).const_mul (-(8 * Real.pi)⁻¹)
      convert h using 1
      · funext t
        change eshelbyKelvinRadiusKernel (kelvinTranslate x i t) =
          -(8 * Real.pi)⁻¹ * (kelvinInvRadius (kelvinTranslate x i t))⁻¹
        simp only [eshelbyKelvinRadiusKernel, kelvinInvRadius, inv_inv]
      · simp only [eshelbyKelvinRadiusFirst, kelvin_coordinate_line_at_zero]
        field_simp [hw] <;> ring
    · have h := ((kelvin_coordinate_line_derivative x i j).mul (hW j)).const_mul (-(8 * Real.pi)⁻¹)
      convert h using 1
      · funext t
        rfl
      · simp only [eshelbyKelvinRadiusSecond, kelvin_coordinate_line_at_zero]
        ring
    · have h := (((hW k).const_mul ((Pi.single j (1 : ℝ) : Cartesian) i)).sub
        (((kelvin_coordinate_line_derivative x i k).mul (kelvin_coordinate_line_derivative x j k)).mul
          ((hW k).pow 3))).const_mul (-(8 * Real.pi)⁻¹)
      convert h using 1
      · funext t
        rfl
      · simp only [eshelbyKelvinRadiusThird, Pi.mul_apply, Pi.pow_apply, kelvin_coordinate_line_at_zero,
          Nat.reduceSub, Nat.cast_ofNat]
        ring

end Coelestis.Elasticity
