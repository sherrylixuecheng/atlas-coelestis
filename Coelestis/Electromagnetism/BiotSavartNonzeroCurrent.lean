import Coelestis.Electromagnetism.BiotSavart
import CoelestisShared.SpaceNewtonKernel

/-!
# EL-17 · A non-zero current satisfying the magnetostatic hypotheses

The global Maxwell and Ampère results of `Electromagnetism.BiotSavart` assume that the Newton
potential `A = magnetostaticPotential μ₀ K J` is C², satisfies Coulomb gauge `∇ ⬝ A = 0` and the
vector Poisson equation `Δᵥ A = -μ₀ J`, and that `J` vanishes outside the compact region `K`.
This module shows that these hypotheses hold together for a non-zero, continuous,
divergence-free current, for every value of `μ₀`.

Construction: let `ψ` be a smooth bump on `Space 3` with support the closed ball of radius 2,
`f = (∂₂ψ, -∂₁ψ, 0)` (in Physlib's 0-based indices `(∂[1] ψ, -∂[0] ψ, 0)`) and `J = Δᵥ f`, with
`K` the closed ball of radius 2. The Newton kernel identity
`∫ ‖x - y‖⁻¹ Δg(y) dy = -4π g(x)` for C² compactly supported `g`
(`Coelestis.Shared.integral_inv_norm_sub_mul_space_laplacian`, transported from the vendored
LiebThirring fundamental solution) gives `A = -μ₀ f` exactly. Then C², Coulomb gauge (`∇ ⬝ f = 0`
by symmetry of second derivatives) and Poisson follow. `∇ ⬝ J = 0` because derivatives commute with
the Laplacian. `J ≠ 0`: if `J = 0`, the same identity forces `∂[1] ψ = 0`, so `ψ` is constant on
the second coordinate axis, contradicting `ψ 0 = 1` and `ψ (2 e₁) = 0`.

Not covered: the Stokes hypothesis `hStokes` of `magnetostatic_ampere_circulation`, and the
derivation of gauge and Poisson for a general C²_c current (this is one explicit current).
Catalogue id: EL-17. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Space MeasureTheory Set
open scoped ContDiff

/-- The bump function used to build the witness current. -/
private noncomputable def witnessBump : ContDiffBump (0 : Space 3) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- Components of the divergence-free field `f = (∂₂ψ, -∂₁ψ, 0)`. -/
private noncomputable def witnessComp : Fin 3 → Space 3 → ℝ :=
  ![∂[1] (witnessBump : Space 3 → ℝ), fun x => -∂[0] (witnessBump : Space 3 → ℝ) x, fun _ => 0]

/-- The divergence-free field `f = (∂₂ψ, -∂₁ψ, 0)`. -/
private noncomputable def witnessField (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => witnessComp i x

/-- The witness current `J = Δᵥ f`. -/
private noncomputable def witnessCurrent : Space 3 → EuclideanSpace ℝ (Fin 3) :=
  Δᵥ witnessField

private theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

private theorem contDiff_deriv' {g : Space 3 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    ContDiff ℝ ∞ (∂[i] g) :=
  (contDiff_infty_iff_fderiv.1 hg).2.clm_apply contDiff_const

private theorem contDiff_laplacian' {g : Space 3 → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (Δ g) := by
  rw [laplacian_eq_sum_snd_deriv]
  exact ContDiff.sum fun j _ => contDiff_deriv' (contDiff_deriv' hg j) j

private theorem tsupport_deriv_subset (g : Space 3 → ℝ) (i : Fin 3) :
    tsupport (∂[i] g) ⊆ tsupport g :=
  (tsupport_comp_subset (g := fun L : Space 3 →L[ℝ] ℝ => L (basis i)) (by simp)
    (fderiv ℝ g)).trans (tsupport_fderiv_subset ℝ)

private theorem laplacian_eq_zero_of_not_mem {g : Space 3 → ℝ} {x : Space 3}
    (hx : x ∉ tsupport g) : Δ g x = 0 := by
  rw [laplacian_eq_sum_snd_deriv]
  refine Finset.sum_eq_zero fun j _ => image_eq_zero_of_notMem_tsupport ?_
  exact fun h => hx ((tsupport_deriv_subset _ j).trans (tsupport_deriv_subset g j) h)

private theorem deriv_laplacian_comm {g : Space 3 → ℝ} (hg : ContDiff ℝ ∞ g) (k : Fin 3) :
    ∂[k] (Δ g) = Δ (∂[k] g) := by
  rw [laplacian_eq_sum_snd_deriv, laplacian_eq_sum_snd_deriv]
  funext x
  have hdiff : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      DifferentiableAt ℝ (∂[j] (∂[j] g)) x := fun j _ =>
    ((contDiff_deriv' (contDiff_deriv' hg j) j).differentiable (by simp)).differentiableAt
  have hsum : ∂[k] (fun x => ∑ j, ∂[j] (∂[j] g) x) x = ∑ j, ∂[k] (∂[j] (∂[j] g)) x := by
    rw [Space.deriv_eq, fderiv_fun_sum hdiff, _root_.sum_apply]
    rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Space.deriv_commute (u := k) (v := j) (∂[j] g)
      ((contDiff_deriv' hg j).of_le two_le_infty),
    Space.deriv_commute (u := k) (v := j) g (hg.of_le two_le_infty)]

private theorem witnessBump_contDiff : ContDiff ℝ ∞ (witnessBump : Space 3 → ℝ) :=
  witnessBump.contDiff

private theorem witnessBump_tsupport :
    tsupport (witnessBump : Space 3 → ℝ) = Metric.closedBall 0 2 :=
  witnessBump.tsupport_eq

private theorem witnessComp_contDiff (i : Fin 3) : ContDiff ℝ ∞ (witnessComp i) := by
  fin_cases i
  · exact contDiff_deriv' witnessBump_contDiff 1
  · exact (contDiff_deriv' witnessBump_contDiff 0).neg
  · exact contDiff_const

private theorem witnessComp_tsupport (i : Fin 3) :
    tsupport (witnessComp i) ⊆ Metric.closedBall 0 2 := by
  rw [← witnessBump_tsupport]
  fin_cases i
  · exact tsupport_deriv_subset _ 1
  · exact (tsupport_neg (∂[0] (witnessBump : Space 3 → ℝ))).subset.trans
      (tsupport_deriv_subset _ 0)
  · simp [witnessComp]

private theorem witnessComp_hasCompactSupport (i : Fin 3) : HasCompactSupport (witnessComp i) :=
  (isCompact_closedBall 0 2).of_isClosed_subset (isClosed_tsupport _) (witnessComp_tsupport i)

private theorem witnessCurrent_apply (x : Space 3) (i : Fin 3) :
    witnessCurrent x i = Δ (witnessComp i) x := rfl

private theorem witnessField_contDiff : ContDiff ℝ ∞ witnessField :=
  contDiff_euclidean.2 fun i => witnessComp_contDiff i

private theorem witnessCurrent_support (x : Space 3) (hx : x ∉ Metric.closedBall 0 2) :
    witnessCurrent x = 0 := by
  ext i
  rw [witnessCurrent_apply]
  exact laplacian_eq_zero_of_not_mem fun h => hx (witnessComp_tsupport i h)

/-- The Newton potential of the witness current is `-μ₀ f`. -/
private theorem witnessPotential_eq (μ₀ : ℝ) :
    magnetostaticPotential μ₀ (Metric.closedBall 0 2) witnessCurrent =
      fun x => (-μ₀) • witnessField x := by
  funext x
  ext i
  simp only [magnetostaticPotential, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [witnessCurrent_support y hy]; simp)]
  have hkey := Coelestis.Shared.integral_inv_norm_sub_mul_space_laplacian
    ((witnessComp_contDiff i).of_le two_le_infty) (witnessComp_hasCompactSupport i) x
  have hrw : (fun y => μ₀ / (4 * Real.pi) * ‖x - y‖⁻¹ * witnessCurrent y i) =
      fun y => μ₀ / (4 * Real.pi) * (‖y - x‖⁻¹ * Δ (witnessComp i) y) := by
    funext y
    rw [witnessCurrent_apply, norm_sub_rev, mul_assoc]
  rw [hrw, integral_const_mul, hkey]
  simp only [witnessField, PiLp.toLp_apply]
  field_simp [Real.pi_ne_zero]

private theorem witnessField_div : (∇ ⬝ witnessField) = 0 := by
  funext x
  simp only [Space.div, Fin.sum_univ_three, Pi.zero_apply]
  have h0 : (fun x => (witnessField x) 0) = ∂[1] (witnessBump : Space 3 → ℝ) := rfl
  have h1 : (fun x => (witnessField x) 1) =
      fun x => -∂[0] (witnessBump : Space 3 → ℝ) x := rfl
  have h2 : (fun x => (witnessField x) 2) = fun _ => (0 : ℝ) := rfl
  have hneg : ∂[1] (fun x => -∂[0] (witnessBump : Space 3 → ℝ) x) x =
      -∂[1] (∂[0] (witnessBump : Space 3 → ℝ)) x := by
    show fderiv ℝ (fun x => -∂[0] (witnessBump : Space 3 → ℝ) x) x (basis 1) =
      -(fderiv ℝ (∂[0] (witnessBump : Space 3 → ℝ)) x (basis 1))
    rw [fderiv_fun_neg]
    rfl
  rw [h0, h1, h2, hneg, Space.deriv_commute (u := 0) (v := 1) _
    (witnessBump_contDiff.of_le two_le_infty), Space.deriv_const]
  ring

private theorem witnessCurrent_div : (∇ ⬝ witnessCurrent) = 0 := by
  funext x
  simp only [Space.div, Fin.sum_univ_three, Pi.zero_apply]
  have hψ := witnessBump_contDiff
  have h0 : (fun x => (witnessCurrent x) 0) = Δ (∂[1] (witnessBump : Space 3 → ℝ)) := rfl
  have h1 : (fun x => (witnessCurrent x) 1) =
      fun x => -Δ (∂[0] (witnessBump : Space 3 → ℝ)) x := by
    funext y
    rw [witnessCurrent_apply]
    show Δ (fun x => -∂[0] (witnessBump : Space 3 → ℝ) x) y = _
    have hc0 : ContDiff ℝ 2 (∂[0] (witnessBump : Space 3 → ℝ)) :=
      (contDiff_deriv' hψ 0).of_le two_le_infty
    have hc0n : ContDiff ℝ 2 (fun x => -∂[0] (witnessBump : Space 3 → ℝ) x) := hc0.neg
    rw [Coelestis.Shared.space_laplacian_eq_laplacian hc0n,
      Coelestis.Shared.space_laplacian_eq_laplacian hc0]
    exact congrFun (InnerProductSpace.laplacian_neg (f := ∂[0] (witnessBump : Space 3 → ℝ))) y
  have h2 : (fun x => (witnessCurrent x) 2) = fun _ => (0 : ℝ) := by
    funext y
    rw [witnessCurrent_apply]
    show Δ (fun _ => (0 : ℝ)) y = 0
    have hc : ∀ j : Fin 3, ∂[j] (fun _ : Space 3 => (0 : ℝ)) = fun _ => 0 :=
      fun j => funext fun _ => Space.deriv_const 0 j
    rw [laplacian_eq_sum_snd_deriv]
    simp only [hc, Space.deriv_const, Finset.sum_const_zero]
  have hneg : ∂[1] (fun x => -Δ (∂[0] (witnessBump : Space 3 → ℝ)) x) x =
      -∂[1] (Δ (∂[0] (witnessBump : Space 3 → ℝ))) x := by
    show fderiv ℝ (fun x => -Δ (∂[0] (witnessBump : Space 3 → ℝ)) x) x (basis 1) =
      -(fderiv ℝ (Δ (∂[0] (witnessBump : Space 3 → ℝ))) x (basis 1))
    rw [fderiv_fun_neg]
    rfl
  rw [h0, h1, h2, hneg, deriv_laplacian_comm (contDiff_deriv' hψ 1) 0,
    deriv_laplacian_comm (contDiff_deriv' hψ 0) 1,
    Space.deriv_commute (u := 0) (v := 1) _ (hψ.of_le two_le_infty), Space.deriv_const]
  ring

private theorem witnessCurrent_continuous : Continuous witnessCurrent := by
  have : ContDiff ℝ ∞ witnessCurrent :=
    contDiff_euclidean.2 fun i => contDiff_laplacian' (witnessComp_contDiff i)
  exact this.continuous

private theorem witnessCurrent_ne_zero : witnessCurrent ≠ 0 := by
  intro hJ
  have hψ := witnessBump_contDiff
  -- The identity forces `∂[1] ψ = 0`.
  have hderiv : ∀ y : Space 3, ∂[1] (witnessBump : Space 3 → ℝ) y = 0 := by
    intro y
    have hkey := Coelestis.Shared.integral_inv_norm_sub_mul_space_laplacian
      ((witnessComp_contDiff 0).of_le two_le_infty) (witnessComp_hasCompactSupport 0) y
    have hzero : ∀ z, Δ (witnessComp 0) z = 0 := fun z => by
      rw [← witnessCurrent_apply, hJ]
      rfl
    simp only [hzero, mul_zero, integral_zero] at hkey
    have hpi := Real.pi_pos
    have : witnessComp 0 y = 0 := by nlinarith
    exact this
  -- Hence `ψ` is constant along the second coordinate axis.
  let b : Space 3 := basis 1
  have hdiff : Differentiable ℝ (witnessBump : Space 3 → ℝ) := hψ.differentiable (by simp)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (witnessBump : Space 3 → ℝ) (s • b)) 0 t := by
    intro t
    have h := (hdiff (t • b)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const b)
    have h0 : (fderiv ℝ (witnessBump : Space 3 → ℝ) (t • b)) b = 0 := hderiv (t • b)
    simpa [Function.comp_def, h0] using h
  have hconst : (witnessBump : Space 3 → ℝ) ((0 : ℝ) • b) =
      (witnessBump : Space 3 → ℝ) ((2 : ℝ) • b) := is_const_of_deriv_eq_zero
    (fun t => (hline t).differentiableAt) (fun t => (hline t).deriv) 0 2
  have hb : ‖b‖ = 1 := basis.orthonormal.1 1
  have hval0 : (witnessBump : Space 3 → ℝ) ((0 : ℝ) • b) = 1 := by
    rw [zero_smul]
    exact witnessBump.one_of_mem_closedBall (by simp [witnessBump])
  have hval2 : (witnessBump : Space 3 → ℝ) ((2 : ℝ) • b) = 0 := by
    refine witnessBump.zero_of_le_dist ?_
    simp [witnessBump, dist_zero_right, norm_smul, hb]
  rw [hval0, hval2] at hconst
  exact one_ne_zero hconst

/-- For every `μ₀` there is a non-zero, continuous, divergence-free current supported in a compact
set whose Newton potential is C² and satisfies Coulomb gauge and the vector Poisson equation, so the
hypotheses of `magnetostatic_maxwell` hold together with `J ≠ 0`. -/
theorem exists_nonzero_current_magnetostatic_hypotheses (μ₀ : ℝ) :
    ∃ (K : Set (Space 3)) (J : Space 3 → EuclideanSpace ℝ (Fin 3)),
      IsCompact K ∧ Continuous J ∧ (∀ x ∉ K, J x = 0) ∧ J ≠ 0 ∧ (∇ ⬝ J) = 0 ∧
      ContDiff ℝ 2 (magnetostaticPotential μ₀ K J) ∧
      (∇ ⬝ magnetostaticPotential μ₀ K J) = 0 ∧
      Δᵥ (magnetostaticPotential μ₀ K J) = fun x => -(μ₀ • J x) := by
  refine ⟨Metric.closedBall 0 2, witnessCurrent, isCompact_closedBall 0 2,
    witnessCurrent_continuous, witnessCurrent_support, witnessCurrent_ne_zero,
    witnessCurrent_div, ?_, ?_, ?_⟩
  · rw [witnessPotential_eq]
    exact (witnessField_contDiff.const_smul (-μ₀)).of_le two_le_infty
  · rw [witnessPotential_eq]
    show ∇ ⬝ ((-μ₀) • witnessField) = 0
    rw [Space.div_smul _ _ (witnessField_contDiff.differentiable (by simp)), witnessField_div,
      smul_zero]
  · rw [witnessPotential_eq]
    funext x
    ext i
    show Δ (fun y => (-μ₀) * witnessComp i y) x = -(μ₀ * witnessCurrent x i)
    rw [witnessCurrent_apply,
      Coelestis.Shared.space_laplacian_eq_laplacian
        ((contDiff_const.mul (witnessComp_contDiff i)).of_le two_le_infty),
      Coelestis.Shared.space_laplacian_eq_laplacian
        ((witnessComp_contDiff i).of_le two_le_infty)]
    have h := InnerProductSpace.laplacian_smul (-μ₀)
      (((witnessComp_contDiff i).of_le two_le_infty).contDiffAt (x := x))
    simp only [smul_eq_mul] at h
    rw [show (fun y => -μ₀ * witnessComp i y) = (-μ₀) • witnessComp i from rfl, h]
    ring

end Coelestis.Electromagnetism
