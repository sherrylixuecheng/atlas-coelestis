import Coelestis.Plasma.GradShafranovCartesian

/-!
# Grad–Shafranov equation at positive-radius critical points (PL-11)

For prescribed differentiable flux profiles the Cartesian force balance
at a positive-radius flux critical point is automatic: the field and its
curl are toroidal and the pressure gradient vanishes. If the profiles are
C¹ and balanced regular points accumulate there, the scalar equation
extends by continuity from those regular points. A quadratic flux with
zero toroidal and pressure profiles shows that pointwise balance alone is
insufficient. This treats magnetic flux critical points with R > 0. The
coordinate axis R = 0 and existence of flux profiles are outside the scope.
-/

set_option autoImplicit false

namespace Coelestis.Plasma


open Set Filter
open scoped Topology

/-- The scalar Grad–Shafranov equation's residual for given flux profiles. -/
noncomputable def gradShafranovResidual (ψ : ℝ × ℝ → ℝ) (F p : ℝ → ℝ) (μ : ℝ)
    (q : ℝ × ℝ) : ℝ :=
  gradShafranovOperator q.1 (fluxDerivR ψ q)
    (fluxDerivR (fluxDerivR ψ) q) (fluxDerivZ (fluxDerivZ ψ) q) +
    F (ψ q) * deriv F (ψ q) + μ * q.1 ^ 2 * deriv p (ψ q)

private theorem radius_differentiableAt {x : Fin 3 → ℝ} (hR : 0 < cylRadius x) :
    DifferentiableAt ℝ cylRadius x := by
  unfold cylRadius at hR ⊢
  exact (show DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y 0 ^ 2 + y 1 ^ 2) x by fun_prop).sqrt
    (Real.sqrt_pos.mp hR).ne'

/-- A positive-radius flux critical point is pointwise force-balanced for
any differentiable toroidal and pressure flux profiles. -/
theorem gradShafranov_critical_point_balance
    (ψ : ℝ × ℝ → ℝ) (F p : ℝ → ℝ) (μ : ℝ) (x : Fin 3 → ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hF : Differentiable ℝ F) (hp : Differentiable ℝ p)
    (hR : 0 < cylRadius x) (hCritical : fderiv ℝ ψ (cylRadius x, x 2) = 0) :
    ∀ i, crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ F) x) (axisymField ψ F x) i =
      partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x i := by
  let q := (cylRadius x, x 2)
  have hDR : fluxDerivR ψ q = 0 := by simp [fluxDerivR, q, hCritical]
  have hDZ : fluxDerivZ ψ q = 0 := by simp [fluxDerivZ, q, hCritical]
  obtain ⟨hc0, hc1, hc2⟩ := partialCurl3_axisymField ψ F (deriv F) x hψ
    (fun s => (hF s).hasDerivAt) hR
  change _ = _ * (-fluxDerivZ ψ q * x 0 / _) + _ at hc0
  change _ = _ * (-fluxDerivZ ψ q * x 1 / _) - _ at hc1
  change _ = _ * fluxDerivR ψ q / _ at hc2
  rw [hDZ] at hc0 hc1
  rw [hDR] at hc2
  have hCoord : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => (cylRadius y, y 2)) x :=
    (radius_differentiableAt hR).prodMk (by fun_prop)
  have hFlux : HasFDerivAt (𝕜 := ℝ) ψ 0 q := by
    rw [← hCritical]
    exact (hψ.differentiable (by decide) q).hasFDerivAt
  have hPressure (i : Fin 3) :
      partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x i = 0 := by
    have hLine := hasDerivAt_update x i (x i)
    have hTrace := hCoord.hasFDerivAt.comp_hasDerivAt_of_eq (x i) hLine
      (Function.update_eq_self i x).symm
    have hAlong := hFlux.comp_hasDerivAt_of_eq (x i) hTrace
      (by simp [q, Function.update_eq_self])
    simp only [zero_apply] at hAlong
    have hP := (hp (ψ q)).hasDerivAt.comp_of_eq (x i) hAlong
      (by simp [q, Function.comp_def, Function.update_eq_self])
    simpa [partialDeriv3, q, Function.comp_def, Function.update_eq_self] using hP.deriv
  have hDR' : fluxDerivR ψ (cylRadius x, x 2) = 0 := hDR
  have hDZ' : fluxDerivZ ψ (cylRadius x, x 2) = 0 := hDZ
  intro i
  rw [hPressure]
  fin_cases i
  · change μ⁻¹ * partialCurl3 (axisymField ψ F) x 1 * axisymFieldZ ψ x -
      μ⁻¹ * partialCurl3 (axisymField ψ F) x 2 * axisymFieldY ψ F x = 0
    simp [axisymFieldZ, hDR', hc2]
  · change μ⁻¹ * partialCurl3 (axisymField ψ F) x 2 * axisymFieldX ψ F x -
      μ⁻¹ * partialCurl3 (axisymField ψ F) x 0 * axisymFieldZ ψ x = 0
    simp [axisymFieldZ, hDR', hc2]
  · change μ⁻¹ * partialCurl3 (axisymField ψ F) x 0 * axisymFieldY ψ F x -
      μ⁻¹ * partialCurl3 (axisymField ψ F) x 1 * axisymFieldX ψ F x = 0
    rw [hc0, hc1, axisymFieldX, axisymFieldY]
    simp only [hDZ']
    ring

/-- The scalar equation holds at any positive-radius limit of regular
Cartesian force-balanced points when the flux is C² and the profiles are C¹. -/
theorem gradShafranov_of_regular_balance_limit
    (ψ : ℝ × ℝ → ℝ) (F p : ℝ → ℝ) (μ : ℝ) (x : Fin 3 → ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hF : ContDiff ℝ 1 F) (hp : ContDiff ℝ 1 p) (hμ : 0 < μ)
    (hR : 0 < cylRadius x)
    (hLimit : x ∈ closure {y : Fin 3 → ℝ | 0 < cylRadius y ∧
      (fluxDerivR ψ (cylRadius y, y 2) ≠ 0 ∨ fluxDerivZ ψ (cylRadius y, y 2) ≠ 0) ∧
      ∀ i, crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ F) y) (axisymField ψ F y) i =
        partialDeriv3 (fun z => p (ψ (cylRadius z, z 2))) y i}) :
    gradShafranovResidual ψ F p μ (cylRadius x, x 2) = 0 := by
  have hDerivative : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by decide)
  have hDR : ContDiff ℝ 1 (fluxDerivR ψ) :=
    hDerivative.clm_apply contDiff_const
  have hDZ : ContDiff ℝ 1 (fluxDerivZ ψ) :=
    hDerivative.clm_apply contDiff_const
  have hDRR : Continuous (fluxDerivR (fluxDerivR ψ)) :=
    (hDR.continuous_fderiv (by decide)).clm_apply continuous_const
  have hDZZ : Continuous (fluxDerivZ (fluxDerivZ ψ)) :=
    (hDZ.continuous_fderiv (by decide)).clm_apply continuous_const
  have hResidual : ContinuousAt (gradShafranovResidual ψ F p μ) (cylRadius x, x 2) := by
    unfold gradShafranovResidual gradShafranovOperator
    exact (((hDRR.continuousAt.sub (hDR.continuous.continuousAt.div continuous_fst.continuousAt hR.ne')).add
      hDZZ.continuousAt).add ((hF.continuous.comp hψ.continuous).mul
      ((hF.continuous_deriv (by decide)).comp hψ.continuous)).continuousAt).add
      ((continuous_const.mul (continuous_fst.pow 2)).mul
        ((hp.continuous_deriv (by decide)).comp hψ.continuous)).continuousAt
  let g : (Fin 3 → ℝ) → ℝ := fun y => gradShafranovResidual ψ F p μ (cylRadius y, y 2)
  have hCoord : ContinuousAt (fun y : Fin 3 → ℝ => (cylRadius y, y 2)) x :=
    (radius_differentiableAt hR).continuousAt.prodMk
      ((continuous_apply (A := fun _ : Fin 3 => ℝ) 2).continuousAt)
  have hg : ContinuousAt g x := hResidual.comp' (x := x) hCoord
  have hImage := mem_closure_image hg hLimit
  have hSub : g '' {y : Fin 3 → ℝ | 0 < cylRadius y ∧
      (fluxDerivR ψ (cylRadius y, y 2) ≠ 0 ∨ fluxDerivZ ψ (cylRadius y, y 2) ≠ 0) ∧
      ∀ i, crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ F) y) (axisymField ψ F y) i =
        partialDeriv3 (fun z => p (ψ (cylRadius z, z 2))) y i} ⊆ {0} := by
    rintro _ ⟨y, ⟨hyR, hyReg, hyBal⟩, rfl⟩
    exact (gradShafranov_cartesian_iff ψ F (deriv F) p (deriv p) μ y hψ
      (fun s => (hF.differentiable (by decide) s).hasDerivAt)
      (fun s => (hp.differentiable (by decide) s).hasDerivAt) hμ hyR hyReg).mp hyBal
  exact closure_minimal hSub isClosed_singleton hImage

/-- At (1, 0, 0), the flux ψ(R,Z) = Z² with zero toroidal and pressure
profiles is critical and satisfies pointwise balance, with residual 2. -/
theorem gradShafranov_critical_point_counterexample :
    let ψ : ℝ × ℝ → ℝ := fun q => q.2 ^ 2
    let F : ℝ → ℝ := 0
    let p : ℝ → ℝ := 0
    let x : Fin 3 → ℝ := ![1, 0, 0]
    cylRadius x = 1 ∧ fderiv ℝ ψ (cylRadius x, x 2) = 0 ∧
      (∀ i, crossProduct (partialCurl3 (axisymField ψ F) x) (axisymField ψ F x) i =
        partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x i) ∧
      gradShafranovResidual ψ F p 1 (cylRadius x, x 2) = 2 := by
  dsimp only
  let ψ : ℝ × ℝ → ℝ := fun q => q.2 ^ 2
  let x : Fin 3 → ℝ := ![1, 0, 0]
  change cylRadius x = 1 ∧ fderiv ℝ ψ (cylRadius x, x 2) = 0 ∧
    (∀ i, crossProduct (partialCurl3 (axisymField ψ 0) x) (axisymField ψ 0 x) i =
      partialDeriv3 (fun y => (0 : ℝ → ℝ) (ψ (cylRadius y, y 2))) x i) ∧
    gradShafranovResidual ψ 0 0 1 (cylRadius x, x 2) = 2
  have hR : cylRadius x = 1 := by norm_num [cylRadius, x]
  have hZ : x 2 = 0 := by norm_num [x]
  have hDeriv (q : ℝ × ℝ) : fderiv ℝ ψ q =
      (2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    dsimp only [ψ]
    rw [fderiv_fun_pow 2 (by fun_prop), fderiv_snd]
    simp
  have hCritical : fderiv ℝ ψ (cylRadius x, x 2) = 0 := by simp [hDeriv, hZ]
  have hDR : fluxDerivR ψ = 0 := by ext q; simp [fluxDerivR, hDeriv]
  have hDZ : fluxDerivZ ψ = fun q => 2 * q.2 := by ext q; simp [fluxDerivZ, hDeriv]
  have hBal := gradShafranov_critical_point_balance ψ 0 0 1 x (by dsimp [ψ]; fun_prop)
    (by fun_prop) (by fun_prop) (hR.symm ▸ zero_lt_one) hCritical
  refine ⟨hR, hCritical, ?_, ?_⟩
  · simpa using hBal
  · unfold gradShafranovResidual gradShafranovOperator
    rw [hDR, hDZ]
    norm_num [fluxDerivR, fluxDerivZ, fderiv_const_mul, fderiv_snd, hR, hZ]

end Coelestis.Plasma
