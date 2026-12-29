import CoelestisStatements.Plasma.GradShafranovCriticalDirection

/-! A radial quadratic-in-squared-radius equilibrium and a saddle direction. -/

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace Coelestis.Plasma

example :
    let ψ : ℝ × ℝ → ℝ := fun q => q.1 ^ 4 - 2 * q.1 ^ 2
    let p : ℝ → ℝ := fun s => -8 * s
    let x : Fin 3 → ℝ := ![1, 0, 0]
    fderiv ℝ ψ (cylRadius x, x 2) = 0 ∧
      gradShafranovResidual ψ 0 p 1 (cylRadius x, x 2) = 0 := by
  let ψ : ℝ × ℝ → ℝ := fun q => q.1 ^ 4 - 2 * q.1 ^ 2
  let p : ℝ → ℝ := fun s => -8 * s
  let x : Fin 3 → ℝ := ![1, 0, 0]
  let d (q : ℝ × ℝ) := 4 * q.1 ^ 3 - 4 * q.1
  let v : ℝ × ℝ := (1, 0)
  have hR : cylRadius x = 1 := by norm_num [cylRadius, x]
  have hψ : ContDiff ℝ 2 ψ := by dsimp [ψ]; fun_prop
  have hp : ContDiff ℝ 1 p := by dsimp [p]; fun_prop
  have hD : fderiv ℝ ψ = fun q => d q • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    funext q
    dsimp only [ψ, d]
    rw [fderiv_fun_sub (by fun_prop) (by fun_prop), fderiv_fun_pow 4 (by fun_prop),
      fderiv_const_mul (by fun_prop), fderiv_fun_pow 2 (by fun_prop), fderiv_fst]
    rw [smul_smul, ← sub_smul]
    norm_num <;> congr 1 <;> ring
  have hd (q : ℝ × ℝ) : fderiv ℝ d q = (12 * q.1 ^ 2 - 4) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    dsimp [d]
    rw [fderiv_fun_sub (by fun_prop) (by fun_prop), fderiv_const_mul (by fun_prop),
      fderiv_const_mul (by fun_prop), fderiv_fun_pow 3 (by fun_prop), fderiv_fst,
      smul_smul, ← sub_smul]
    norm_num <;> congr 1 <;> ring
  have hDR : fluxDerivR ψ = d := by funext q; simp [fluxDerivR, hD]
  have hDZ : fluxDerivZ ψ = 0 := by funext q; simp [fluxDerivZ, hD]
  have hcrit : fderiv ℝ ψ (cylRadius x, x 2) = 0 := by norm_num [hD, d, hR]
  have hsecond : (fderiv ℝ (fderiv ℝ ψ) (cylRadius x, x 2) v) v ≠ 0 := by
    have hDiff : DifferentiableAt ℝ d (cylRadius x, x 2) := by
      unfold d
      fun_prop
    rw [hD, fderiv_smul_const hDiff (ContinuousLinearMap.fst ℝ ℝ ℝ), hd]
    norm_num [v, hR, ContinuousLinearMap.smulRight_apply]
  have hPressure (s : ℝ) : HasDerivAt p (-8) s := by
    simpa [p] using (hasDerivAt_id s).const_mul (-8)
  refine ⟨hcrit, gradShafranov_of_nonzero_second_direction ψ 0 p 1 x v hψ contDiff_const
    hp zero_lt_one (by rw [hR]; exact zero_lt_one) hcrit hsecond ?_⟩
  have hRadius : Continuous cylRadius := Real.continuous_sqrt.comp (by fun_prop)
  have hNear : ∀ᶠ y in 𝓝 x, 0 < cylRadius y := by
    have hPos : 0 < cylRadius x := by rw [hR]; exact zero_lt_one
    exact hRadius.continuousAt.eventually (lt_mem_nhds hPos)
  filter_upwards [hNear] with y hy hReg
  apply (gradShafranov_cartesian_iff ψ 0 0 p (fun _ => -8) 1 y hψ
    (fun s => hasDerivAt_const s 0) hPressure zero_lt_one hy hReg).mpr
  rw [hDR, hDZ]
  rw [hd]
  simp [gradShafranovOperator, d] <;> field_simp [hy.ne'] <;> ring

example :
    let ψ : ℝ × ℝ → ℝ := fun q => (q.1 - 1) ^ 2 - q.2 ^ 2
    ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ),
      fluxDerivR ψ ((1, 0) + s • ((0, 1) : ℝ × ℝ)) ≠ 0 ∨
        fluxDerivZ ψ ((1, 0) + s • ((0, 1) : ℝ × ℝ)) ≠ 0 := by
  let ψ : ℝ × ℝ → ℝ := fun q => (q.1 - 1) ^ 2 - q.2 ^ 2
  let v : ℝ × ℝ := (0, 1)
  have hD : fderiv ℝ ψ = fun q => (2 * (q.1 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    funext q
    dsimp only [ψ]
    rw [fderiv_fun_sub (by fun_prop) (by fun_prop), fderiv_fun_pow 2 (by fun_prop),
      fderiv_fun_pow 2 (by fun_prop), fderiv_fun_sub (by fun_prop) (differentiableAt_const (1 : ℝ)),
      fderiv_const_apply, fderiv_fst, fderiv_snd, sub_zero]
    norm_num
  apply gradShafranov_eventually_regular_direction ψ (1, 0) v (by dsimp [ψ]; fun_prop)
  · norm_num [hD]
  · have hRadial : DifferentiableAt ℝ (fun q : ℝ × ℝ => 2 * (q.1 - 1)) (1, 0) := by
      fun_prop
    have hAxial : DifferentiableAt ℝ (fun q : ℝ × ℝ => 2 * q.2) (1, 0) := by
      fun_prop
    rw [hD, fderiv_fun_sub (by fun_prop) (by fun_prop),
      fderiv_smul_const hRadial (ContinuousLinearMap.fst ℝ ℝ ℝ),
      fderiv_smul_const hAxial (ContinuousLinearMap.snd ℝ ℝ ℝ),
      fderiv_const_mul (by fun_prop), fderiv_const_mul (by fun_prop),
      fderiv_fun_sub (by fun_prop) (differentiableAt_const (1 : ℝ)),
      fderiv_const_apply, fderiv_fst, fderiv_snd]
    norm_num [v, ContinuousLinearMap.smulRight_apply]

end Coelestis.Plasma
