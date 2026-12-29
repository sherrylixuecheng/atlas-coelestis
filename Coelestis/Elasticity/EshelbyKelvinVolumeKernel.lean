import Coelestis.Elasticity.KelvinOffPoleNavier
import Coelestis.Elasticity.EshelbyEllipsoidCoulombContinuity

/-!
# EA-14 · Derivative of the Kelvin volume displacement kernel

For the isotropic Kelvin solution of Thomson, reissued DOI
10.1017/CBO9780511996009.038, decompose the Green tensor off its pole
into the Newtonian kernel and the Hessian of the normalized distance
kernel. The Cartesian derivative of this identity gives an exact
replacement for the kernel of the eigenstrain volume displacement of
Eshelby (1957), DOI 10.1098/rspa.1957.0133. The two volume expressions
agree since a single source point has zero volume.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Set WithLp
open scoped Topology

namespace Coelestis.Elasticity

/-- The matrix of stresses corresponding to an eigenstrain in an isotropic medium. -/
noncomputable def eshelbyIsotropicEigenstress (lam μ : ℝ) (E : Fin 3 → Fin 3 → ℝ)
    (j k : Fin 3) : ℝ :=
  lam * (∑ l, E l l) * ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) k) + 2 * μ * E j k

/-- The Newtonian kernel, normalized for the negative Laplacian. -/
noncomputable def eshelbyKelvinNewtonKernel (x : Fin 3 → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * kelvinInvRadius x

/-- The radius kernel whose Laplacian is minus the normalized Newtonian kernel. -/
noncomputable def eshelbyKelvinRadiusKernel (x : Fin 3 → ℝ) : ℝ :=
  -(8 * Real.pi)⁻¹ * Real.sqrt (∑ i, x i ^ 2)

/-- The two scalar kernels in the Kelvin Green tensor, written in Lamé parameters. -/
noncomputable def eshelbyKelvinScalarKernels (lam μ : ℝ) (i j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  μ⁻¹ * ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) i) * eshelbyKelvinNewtonKernel x +
    ((lam + μ) / (μ * (lam + 2 * μ))) *
      kelvinPartial (kelvinPartial eshelbyKelvinRadiusKernel i) j x

/-- The volume displacement obtained by contracting the differentiated Kelvin kernel with eigenstress. -/
noncomputable def eshelbyEllipsoidKelvinVolumeDisplacement (a : Fin 3 → ℝ) (lam μ ν : ℝ)
    (E : Fin 3 → Fin 3 → ℝ) (x : Position) (i : Fin 3) : ℝ :=
  -(∫ y in eshelbyEllipsoidRegion a, ∑ j : Fin 3, ∑ k : Fin 3,
      eshelbyIsotropicEigenstress lam μ E j k *
        kelvinPartial (fun z => kelvinDisplacement μ ν (Pi.single j 1) z i) k (ofLp (x - y)))

private abbrev Cartesian := Fin 3 → ℝ

private theorem eshelby_kelvin_path_continuous (x : Cartesian) (i : Fin 3) :
    Continuous (kelvinTranslate x i) := by
  apply continuous_pi
  intro j
  change Continuous (fun t : ℝ => x j + t * if j = i then 1 else 0)
  fun_prop

private theorem eshelby_kelvin_path_zero (x : Cartesian) (i : Fin 3) :
    kelvinTranslate x i 0 = x := by
  funext j
  simp [kelvinTranslate]

private theorem eshelby_kelvin_path_off_pole (x : Cartesian) (i : Fin 3)
    (hx : 0 < ∑ l, x l ^ 2) : ∀ᶠ t : ℝ in 𝓝 0, 0 < ∑ l, kelvinTranslate x i t l ^ 2 := by
  have h : Continuous (fun t : ℝ => ∑ l, kelvinTranslate x i t l ^ 2) := by
    simp only [Fin.sum_univ_three, kelvinTranslate]
    fun_prop
  have hx' : 0 < ∑ l, kelvinTranslate x i 0 l ^ 2 := by simpa only [eshelby_kelvin_path_zero] using hx
  exact h.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx')

private theorem eshelby_kelvin_radius_partial (x : Cartesian) (i : Fin 3)
    (hx : 0 < ∑ l, x l ^ 2) :
    kelvinPartial eshelbyKelvinRadiusKernel i x =
      -(8 * Real.pi)⁻¹ * (x i * kelvinInvRadius x) := by
  have hr : kelvinInvRadius x ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hx).ne'
  have hInv : kelvinInvRadius (kelvinTranslate x i 0) ≠ 0 := by
    simpa only [eshelby_kelvin_path_zero] using hr
  have h := ((kelvin_invRadius_partial x i hx).inv hInv).const_mul (-(8 * Real.pi)⁻¹)
  have hFun : (fun t : ℝ => eshelbyKelvinRadiusKernel (kelvinTranslate x i t)) =
      (fun t => -(8 * Real.pi)⁻¹ * (kelvinInvRadius (kelvinTranslate x i t))⁻¹) := by
    funext t
    simp only [eshelbyKelvinRadiusKernel, kelvinInvRadius, inv_inv]
  have hDerivative : deriv (fun t : ℝ => -(8 * Real.pi)⁻¹ * (kelvinInvRadius (kelvinTranslate x i t))⁻¹) 0 =
      -(8 * Real.pi)⁻¹ * (-(-x i * kelvinInvRadius x ^ 3) / kelvinInvRadius (kelvinTranslate x i 0) ^ 2) :=
    h.deriv
  unfold kelvinPartial
  rw [hFun, hDerivative, eshelby_kelvin_path_zero]
  field_simp [hr] <;> ring

private theorem eshelby_kelvin_radius_hessian (x : Cartesian) (i j : Fin 3)
    (hx : 0 < ∑ l, x l ^ 2) :
    kelvinPartial (kelvinPartial eshelbyKelvinRadiusKernel i) j x =
      -(8 * Real.pi)⁻¹ * (((Pi.single j (1 : ℝ) : Fin 3 → ℝ) i) * kelvinInvRadius x -
        x i * x j * kelvinInvRadius x ^ 3) := by
  have hEq : (fun t : ℝ => kelvinPartial eshelbyKelvinRadiusKernel i (kelvinTranslate x j t)) =ᶠ[𝓝 0]
      (fun t => -(8 * Real.pi)⁻¹ * (kelvinTranslate x j t i * kelvinInvRadius (kelvinTranslate x j t))) := by
    filter_upwards [eshelby_kelvin_path_off_pole x j hx] with t ht
    exact eshelby_kelvin_radius_partial (kelvinTranslate x j t) i ht
  have hXi : HasDerivAt (fun t : ℝ => kelvinTranslate x j t i)
      ((Pi.single j (1 : ℝ) : Cartesian) i) 0 := by
    simpa [kelvinTranslate, Pi.single_apply] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add (x i))
  have hProd : HasDerivAt
      (fun t : ℝ => -(8 * Real.pi)⁻¹ * (kelvinTranslate x j t i * kelvinInvRadius (kelvinTranslate x j t)))
      (-(8 * Real.pi)⁻¹ * (((Pi.single j (1 : ℝ) : Fin 3 → ℝ) i) * kelvinInvRadius x -
        x i * x j * kelvinInvRadius x ^ 3)) 0 := by
    have h := (hXi.mul (kelvin_invRadius_partial x j hx)).const_mul (-(8 * Real.pi)⁻¹)
    convert h using 1
    simp only [eshelby_kelvin_path_zero]
    ring
  exact hEq.deriv_eq.trans hProd.deriv

/-- The point-force Kelvin kernel is the sum of its two normalized scalar kernels off the pole. -/
theorem eshelby_kelvin_scalar_kernel_eq (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (hLong : lam + 2 * μ ≠ 0)
    (x : Fin 3 → ℝ) (i j : Fin 3) (hx : 0 < ∑ l, x l ^ 2) :
    kelvinDisplacement μ ν (Pi.single j 1) x i = eshelbyKelvinScalarKernels lam μ i j x := by
  have hDen : 1 - ν ≠ 0 := by linarith
  have hRatio : (lam + μ) / (lam + 2 * μ) = (2 * (1 - ν))⁻¹ := by
    rw [← one_div]
    apply (div_eq_div_iff hLong (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hDen)).2
    nlinarith [hLam]
  have hK : (lam + μ) / (μ * (lam + 2 * μ)) = (2 * μ * (1 - ν))⁻¹ := by
    rw [mul_comm μ (lam + 2 * μ), ← div_div, hRatio]
    field_simp [hμ.ne', hDen] <;> ring
  have hDot : (∑ l, x l * ((Pi.single j (1 : ℝ) : Cartesian) l)) = x j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp
  unfold kelvinDisplacement eshelbyKelvinScalarKernels eshelbyKelvinNewtonKernel
  rw [hDot, eshelby_kelvin_radius_hessian x i j hx, hK]
  field_simp [Real.pi_ne_zero, hμ.ne', hDen] <;> ring

/-- The actual Kelvin dipole volume integral equals its differentiated scalar kernel expression. -/
theorem eshelby_ellipsoid_kelvin_volume_kernel_eq (a : Fin 3 → ℝ) (lam μ ν : ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) (x : Position) (i : Fin 3) :
    eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E x i =
      -(∫ y in eshelbyEllipsoidRegion a, ∑ j : Fin 3, ∑ k : Fin 3,
        eshelbyIsotropicEigenstress lam μ E j k *
          kelvinPartial (eshelbyKelvinScalarKernels lam μ i j) k (ofLp (x - y))) := by
  unfold eshelbyEllipsoidKelvinVolumeDisplacement
  congr 1
  apply integral_congr_ae
  have hAE : ∀ᵐ y ∂(volume.restrict (eshelbyEllipsoidRegion a)), y ≠ x :=
    (volume.restrict (eshelbyEllipsoidRegion a)).ae_ne x
  filter_upwards [hAE] with y hy
  have hPole : 0 < ∑ l, ofLp (x - y) l ^ 2 := by
    have hne : ofLp (x - y) ≠ 0 := by
      intro h
      have h0 : x - y = 0 := by
        simpa only [WithLp.toLp_ofLp, WithLp.toLp_zero] using congrArg (WithLp.toLp 2) h
      exact hy.symm (sub_eq_zero.mp h0)
    obtain ⟨k, hk⟩ : ∃ k, ofLp (x - y) k ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    exact (sq_pos_of_ne_zero hk).trans_le
      (Finset.single_le_sum (fun l _ => sq_nonneg (ofLp (x - y) l)) (Finset.mem_univ k))
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  change deriv (fun t => kelvinDisplacement μ ν (Pi.single j 1) (kelvinTranslate (ofLp (x - y)) k t) i) 0 =
    deriv (fun t => eshelbyKelvinScalarKernels lam μ i j (kelvinTranslate (ofLp (x - y)) k t)) 0
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [eshelby_kelvin_path_off_pole (ofLp (x - y)) k hPole] with t ht
  exact eshelby_kelvin_scalar_kernel_eq lam μ ν hμ hν hLam hLong _ i j ht

end Coelestis.Elasticity
