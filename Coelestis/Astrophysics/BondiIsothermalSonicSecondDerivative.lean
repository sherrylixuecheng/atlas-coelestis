import Coelestis.Astrophysics.BondiPositiveRadiusRegularity
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# AC-59 · Second derivative of the isothermal Mach profile at the sonic point

For the selected steady spherical isothermal Bondi profile, the radius is measured
in units of the sonic radius. At the sonic point, the derivative of the actual Mach
derivative is 5/3. The Mach and radial potential differences have quadratic zeros.
Their quadratic factors extend differentiably, and the selected branch fixes the
negative sign of the Mach secant slope. These facts remove the apparent singularity
in the derivative formula on both sides of the sonic point.

Catalogue id AC-59 (child of AC-16). Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

private noncomputable def sonicQuadraticFactor (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 1 then 1 else (f x - f 1) / (x - 1) ^ 2

/-- Dividing out the quadratic zero leaves a derivative determined by the
linear term of the factor in the original first derivative. -/
private theorem sonicQuadraticFactor_hasDerivAt (f u : ℝ → ℝ) (k : ℝ)
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f ((x - 1) * u x) x)
    (hOne : u 1 = 2) (hu : HasDerivAt u k 1) :
    HasDerivAt (sonicQuadraticFactor f) (k / 3) 1 := by
  let remainder (x : ℝ) := f x - f 1 - (x - 1) ^ 2
  let cube (x : ℝ) := (x - 1) ^ 3
  have hRem (x : ℝ) (hx : 0 < x) :
      HasDerivAt remainder ((x - 1) * (u x - 2)) x := by
    apply (((hf x hx).sub_const (f 1)).sub (((hasDerivAt_id' x).sub_const 1).pow 2)).congr_deriv
    simp
    <;> ring
  have hCube (x : ℝ) : HasDerivAt cube (3 * (x - 1) ^ 2) x := by
    simpa [cube] using ((hasDerivAt_id' x).sub_const 1).fun_pow 3
  have hPos : ∀ᶠ x : ℝ in 𝓝[≠] 1, 0 < x :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)
  have hNe : ∀ᶠ x : ℝ in 𝓝[≠] 1, x ≠ 1 := self_mem_nhdsWithin
  have hRemZero : Tendsto remainder (𝓝[≠] 1) (𝓝 0) := by
    simpa [remainder] using
      ((hRem 1 zero_lt_one).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(1 : ℝ)}ᶜ)))
  have hCubeZero : Tendsto cube (𝓝[≠] 1) (𝓝 0) := by
    simpa [cube] using ((hCube 1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(1 : ℝ)}ᶜ)))
  have hRatio : Tendsto (fun x => ((x - 1) * (u x - 2)) / (3 * (x - 1) ^ 2))
      (𝓝[≠] 1) (𝓝 (k / 3)) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hu).div_const 3).congr' ?_
    filter_upwards [hNe] with x hx
    rw [slope_def_field, hOne]
    field_simp [sub_ne_zero.mpr hx]
    <;> ring
  have hLimit := HasDerivAt.lhopital_zero_nhdsNE
    (hPos.mono fun x hx => hRem x hx) (Eventually.of_forall hCube)
    (hNe.mono fun _ hx => mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hx)))
    hRemZero hCubeZero hRatio
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine hLimit.congr' ?_
  filter_upwards [hNe] with x hx
  have hFactorOne : sonicQuadraticFactor f 1 = 1 := by simp [sonicQuadraticFactor]
  rw [slope_def_field, hFactorOne]
  simp only [sonicQuadraticFactor, ite_eq_right hx, remainder, cube]
  field_simp [sub_ne_zero.mpr hx]
  <;> ring

/-- The selected isothermal Mach profile has actual second derivative 5/3 in sonic units. -/
theorem bondi_isothermal_sonic_second_derivative (m : ℝ → ℝ)
    (hm : ∀ x, 0 < x → IsBondiIsothermalMach x (m x)) :
    HasDerivAt (deriv m) (5 / 3) 1 := by
  let u (w : ℝ) := (w + 1) / w
  let v (x : ℝ) := 2 / x ^ 2
  have hMach (w : ℝ) (hw : 0 < w) :
      HasDerivAt bondiMachPotential ((w - 1) * u w) w := by
    apply ((((hasDerivAt_id' w).pow 2).div_const 2).sub
      (Real.hasDerivAt_log hw.ne')).congr_deriv
    dsimp [u]
    field_simp [hw.ne']
    <;> ring
  have hRadius (x : ℝ) (hx : 0 < x) :
      HasDerivAt bondiRadiusPotential ((x - 1) * v x) x := by
    apply (((((Real.hasDerivAt_log hx.ne').const_mul 2).add
      ((hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_id' x) hx.ne')).sub_const
        (3 / 2 : ℝ))).congr_deriv
    dsimp [v]
    field_simp [hx.ne']
    <;> ring
  have hu : HasDerivAt u (-1) 1 := by
    have h := ((hasDerivAt_id' (1 : ℝ)).add_const 1).div (hasDerivAt_id' (1 : ℝ)) one_ne_zero
    norm_num [u] at h ⊢
    exact h
  have hv : HasDerivAt v (-4) 1 := by
    have h := (hasDerivAt_const (1 : ℝ) (2 : ℝ)).div
      ((hasDerivAt_id' (1 : ℝ)).pow 2) (by norm_num)
    norm_num [v] at h ⊢
    exact h
  let A := sonicQuadraticFactor bondiMachPotential
  let B := sonicQuadraticFactor bondiRadiusPotential
  have hA : HasDerivAt A (-1 / 3) 1 :=
    sonicQuadraticFactor_hasDerivAt _ u (-1) hMach (by norm_num [u]) hu
  have hB : HasDerivAt B (-4 / 3) 1 :=
    sonicQuadraticFactor_hasDerivAt _ v (-4) hRadius (by norm_num [v]) hv
  have hOne : m 1 = 1 := (hm 1 zero_lt_one).2.2.2.2 rfl
  have hFirst := bondi_isothermal_sonic_derivative m hm
  have hAm : HasDerivAt (fun x => A (m x)) (1 / 3) 1 := by
    have hAtM : HasDerivAt A (-1 / 3) (m 1) := by simpa [hOne] using hA
    apply (hAtM.comp 1 hFirst).congr_deriv
    norm_num
  let Q (x : ℝ) := -Real.sqrt (B x / A (m x))
  have hRatio : HasDerivAt (fun x => B x / A (m x)) (-5 / 3) 1 := by
    apply (hB.div hAm (by norm_num [A, hOne, sonicQuadraticFactor])).congr_deriv
    norm_num [A, B, hOne, sonicQuadraticFactor]
    <;> ring
  have hQ : HasDerivAt Q (5 / 6) 1 := by
    apply (hRatio.sqrt (by norm_num [A, B, hOne, sonicQuadraticFactor])).neg.congr_deriv
    norm_num [A, B, hOne, sonicQuadraticFactor, Real.sqrt_one]
  let numerator (x : ℝ) := 2 * m x / (x ^ 2 * (m x + 1))
  have hNumerator : HasDerivAt numerator (-5 / 2) 1 := by
    apply ((hFirst.const_mul 2).div (((hasDerivAt_id' (1 : ℝ)).pow 2).mul
      (hFirst.add_const 1)) (by norm_num [hOne])).congr_deriv
    norm_num [hOne]
  have hQuotient : HasDerivAt (fun x => numerator x / Q x) (5 / 3) 1 := by
    apply (hNumerator.div hQ (by norm_num [Q, A, B, hOne, sonicQuadraticFactor])).congr_deriv
    norm_num [numerator, Q, A, B, hOne, sonicQuadraticFactor, Real.sqrt_one]
  apply hQuotient.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
  change 0 < x at hx
  by_cases hSonic : x = 1
  · subst x
    norm_num [hFirst.deriv, numerator, Q, A, B, hOne, sonicQuadraticFactor, Real.sqrt_one]
  have hRoot := hm x hx
  have hSide : m x ≠ 1 ∧ (m x - 1) / (x - 1) < 0 := by
    rcases lt_or_gt_of_ne hSonic with hInner | hOuter
    · have hAbove := hRoot.2.2.1 hInner
      exact ⟨hAbove.ne', div_neg_of_pos_of_neg (sub_pos.mpr hAbove) (sub_neg.mpr hInner)⟩
    · have hBelow := hRoot.2.2.2.1 hOuter
      exact ⟨hBelow.ne, div_neg_of_neg_of_pos (sub_neg.mpr hBelow) (sub_pos.mpr hOuter)⟩
  have hPot : bondiRadiusPotential x - 1 / 2 ≠ 0 :=
    (sub_pos.mpr (bondi_radiusPotential_gt hx hSonic)).ne'
  have hSquare : B x / A (m x) = ((m x - 1) / (x - 1)) ^ 2 := by
    simp only [A, B, sonicQuadraticFactor, ite_eq_right hSonic, ite_eq_right hSide.1]
    rw [hRoot.2.1, show bondiMachPotential 1 = 1 / 2 by norm_num [bondiMachPotential],
      show bondiRadiusPotential 1 = 1 / 2 by norm_num [bondiRadiusPotential]]
    generalize bondiRadiusPotential x - 1 / 2 = potentialDifference at hPot ⊢
    field_simp [sub_ne_zero.mpr hSonic, sub_ne_zero.mpr hSide.1, hPot]
    <;> ring
  have hQx : Q x = (m x - 1) / (x - 1) := by
    dsimp only [Q]
    rw [hSquare, Real.sqrt_sq_eq_abs, abs_of_neg hSide.2, neg_neg]
  have hChain := (hMach (m x) hRoot.1).comp x
    (bondi_isothermal_mach_differentiable m hm x hx).hasDerivAt
  have hChain' : HasDerivAt bondiRadiusPotential (((m x - 1) * u (m x)) * deriv m x) x := by
    apply hChain.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hm y hy).2.1.symm
  have hWind := hChain'.unique (hRadius x hx)
  apply (eq_div_iff (by rw [hQx]; exact hSide.2.ne)).2
  rw [hQx]
  dsimp [u, v] at hWind
  dsimp [numerator]
  field_simp [hx.ne', hRoot.1.ne', sub_ne_zero.mpr hSonic, (add_pos hRoot.1 one_pos).ne'] at hWind ⊢
  linear_combination hWind

end Coelestis.Astrophysics
