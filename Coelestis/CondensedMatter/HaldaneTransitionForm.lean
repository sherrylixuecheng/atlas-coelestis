import Coelestis.CondensedMatter.HaldaneExteriorBerryFlux

/-!
# CD-14 · Haldane north–south Berry connection difference

Use the occupied-projector convention of HaldaneExteriorBerryFlux. On the
overlap of the two charts, the south potential is the north potential on
the orientation-preservingly rotated texture `(X, -Y, -Z)`. The north
potential minus the south potential gives the differential of azimuth,
expressed globally on the overlap as a real differential form. The
radius cancels, so this form uses the original planar Bloch coefficients.
A winding computation and a punctured-domain Stokes argument are still
needed for the interior flux.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- The Haldane chart connection difference equals the angular form of the
original planar Bloch vector wherever that vector is nonzero. -/
theorem haldane_chart_connection_difference (m c : ℝ) (k v : ℝ × ℝ)
    (hPlanar : haldaneAngleX k ≠ 0 ∨ haldaneAngleY k ≠ 0) :
    let X := fun p => haldaneAngleX p / haldaneAngleRadius m c p
    let Y := fun p => haldaneAngleY p / haldaneAngleRadius m c p
    let Z := fun p => haldaneAngleZ m c p / haldaneAngleRadius m c p
    haldaneChartPotential v X Y Z k -
        haldaneChartPotential v X (fun p => -Y p) (fun p => -Z p) k =
      (haldaneAngleX k * haldanePartial v haldaneAngleY k -
        haldaneAngleY k * haldanePartial v haldaneAngleX k) /
        (haldaneAngleX k ^ 2 + haldaneAngleY k ^ 2) := by
  let x := haldaneAngleX
  let y := haldaneAngleY
  let z := haldaneAngleZ m c
  let S := fun p => x p ^ 2 + y p ^ 2 + z p ^ 2
  let R := haldaneAngleRadius m c
  let X := fun p => x p / R p
  let Y := fun p => y p / R p
  let Z := fun p => z p / R p
  change haldaneChartPotential v X Y Z k -
      haldaneChartPotential v X (fun p => -Y p) (fun p => -Z p) k = _
  have hxy : 0 < x k ^ 2 + y k ^ 2 := by
    rcases hPlanar with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  have hS : 0 < S k := add_pos_of_pos_of_nonneg hxy (sq_nonneg _)
  have hR : R k ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  have hR2 : R k ^ 2 = S k := Real.sq_sqrt hS.le
  have hx : DifferentiableAt ℝ x k := by unfold x haldaneAngleX; fun_prop
  have hy : DifferentiableAt ℝ y k := by unfold y haldaneAngleY; fun_prop
  have hz : DifferentiableAt ℝ z k := by unfold z haldaneAngleZ haldaneMass; fun_prop
  have hRs : DifferentiableAt ℝ R k :=
    (((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)).sqrt hS.ne'
  have hInv := (hasFDerivAt_inv hR).comp k hRs.hasFDerivAt
  have hY : DifferentiableAt ℝ Y k := by
    have hFun : Y = y * ((fun a : ℝ => a⁻¹) ∘ R) := by
      funext p
      exact div_eq_mul_inv _ _
    rw [hFun]
    exact (hy.hasFDerivAt.mul hInv).differentiableAt
  have hneg : haldanePartial v (fun p => -Y p) k = -haldanePartial v Y k := by
    change fderiv ℝ (-Y) k v = -fderiv ℝ Y k v
    rw [hY.hasFDerivAt.neg.fderiv, ContinuousLinearMap.neg_apply]
  have hdiv (f : ℝ × ℝ → ℝ) (hf : DifferentiableAt ℝ f k) :
      haldanePartial v (fun p => f p / R p) k =
        (haldanePartial v f k * R k - f k * haldanePartial v R k) / R k ^ 2 := by
    unfold haldanePartial
    rw [show (fun p => f p / R p) = f * ((fun a : ℝ => a⁻¹) ∘ R) by
      funext p
      exact div_eq_mul_inv _ _, (hf.hasFDerivAt.mul hInv).fderiv]
    simp [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      ContinuousLinearMap.toSpanSingleton_apply]
    field_simp [hR]
    <;> ring
  have hD : 1 - Z k ^ 2 = (x k ^ 2 + y k ^ 2) / R k ^ 2 := by
    change 1 - (z k / R k) ^ 2 = _
    rw [div_pow, sub_div' (pow_ne_zero 2 hR), hR2]
    congr 1
    unfold S
    ring
  have hDnz : 1 - Z k ^ 2 ≠ 0 :=
    fun he => div_ne_zero hxy.ne' (pow_ne_zero 2 hR) (hD.symm.trans he)
  have hPlus : 1 + Z k ≠ 0 := by
    intro he
    apply hDnz
    have : Z k = -1 := by linarith
    rw [this]
    norm_num
  have hMinus : 1 - Z k ≠ 0 := by
    intro he
    apply hDnz
    have : Z k = 1 := by linarith
    rw [this]
    norm_num
  calc
    _ = (X k * haldanePartial v Y k - Y k * haldanePartial v X k) /
        (1 - Z k ^ 2) := by
      unfold haldaneChartPotential
      rw [hneg]
      change _ - _ / (2 * (1 - Z k)) = _
      field_simp [hPlus, hMinus, hDnz]
      <;> ring
    _ = _ := by
      rw [hD]
      dsimp only [X, Y]
      rw [hdiv x hx, hdiv y hy]
      change _ = (x k * haldanePartial v y k - y k * haldanePartial v x k) /
        (x k ^ 2 + y k ^ 2)
      field_simp [hR, hxy.ne']
      <;> ring

end Coelestis.CondensedMatter
