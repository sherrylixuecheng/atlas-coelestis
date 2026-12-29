import CoelestisStatements.Plasma.IdealMHDConservationParent
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The unit cube attains the six-face bound. A positive Gaussian cloud
at rest witnesses the conservation hypotheses with noncompact support. -/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Set Matrix Coelestis.ContinuumMechanics
open scoped BigOperators Matrix Topology

local notation "R3" => (Fin 3 → ℝ)

example :
    |mhdBoxFlux (fun _ => -1) (fun _ => 1) (id : R3 → R3)| ≤ 24 ∧
      mhdBoxFlux (fun _ => -1) (fun _ => 1) (id : R3 → R3) = 24 := by
  constructor
  · simpa using mhd_cube_flux_bound id 1 1 zero_lt_one
      (fun x j hx => by simp [hx])
  · have hArea : volume.real (Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1)) = 4 := by
      change (volume (Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1))).toReal = 4
      rw [Real.volume_Icc_pi_toReal (fun _ => by norm_num :
        (fun _ : Fin 2 => (-1 : ℝ)) ≤ (fun _ => 1))]
      norm_num [Fin.prod_univ_two]
    unfold mhdBoxFlux
    simp only [Function.comp_def, id_eq, Fin.insertNth_apply_same, setIntegral_const,
      smul_eq_mul, hArea]
    norm_num [Fin.sum_univ_three]

private noncomputable def cloud (x : R3) : ℝ := Real.exp (-∑ j, x j ^ 2)

private noncomputable def stationaryDensity (_ : ℝ) := cloud

private theorem cloud_product :
    cloud = fun x => ∏ i : Fin 3, Real.exp (-(x i ^ 2)) := by
  funext x
  rw [cloud, ← Real.exp_sum, Finset.sum_neg_distrib]

private theorem cloud_smooth : ContDiff ℝ 1 cloud := by
  unfold cloud
  fun_prop

private theorem cloud_gradient (x : R3) (j : Fin 3) :
    HasDerivAt (fun r : ℝ => cloud (x + r • Pi.single j 1))
      (fderiv ℝ cloud x (Pi.single j 1)) 0 := by
  let v : R3 := Pi.single j 1
  have hPath : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    rw [hasDerivAt_pi]
    intro k
    change HasDerivAt (fun r : ℝ => x k + r * v k) (v k) 0
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (x k)
  exact HasFDerivAt.comp_hasDerivAt_of_eq 0
    (cloud_smooth.differentiable (by decide) x).hasFDerivAt hPath (by simp)

private theorem cloud_integrable : Integrable cloud := by
  have hOne : Integrable (fun x : ℝ => Real.exp (-(x ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  have hProd :
      Integrable (fun x : R3 => ∏ i, Real.exp (-(x i ^ 2)))
        (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) :=
    Integrable.fin_nat_prod (f := fun _ (x : ℝ) => Real.exp (-(x ^ 2))) (fun _ => hOne)
  rwa [← volume_pi, ← cloud_product] at hProd

example : (∀ x, 0 < stationaryDensity 0 x) ∧
    (∫ x, stationaryDensity 1 x) = (Real.sqrt Real.pi) ^ 3 := by
  let g (_ : ℝ) (x : R3) (j : Fin 3) := fderiv ℝ cloud x (Pi.single j 1)
  let S (z : ℝ × ℝ) : R3 := ![z.1, z.2, 0]
  have hS : Differentiable ℝ S := by
    apply differentiable_pi.mpr
    intro j
    fin_cases j
    · exact differentiable_fst
    · exact differentiable_snd
    · exact differentiable_const _
  have hZeroVector : (![0, 0, 0] : R3) = 0 := by
    ext i
    fin_cases i <;> rfl
  have h := ideal_mhd_decaying_conservation_and_frozen_flux
    stationaryDensity 0 0 0 0 (cloud_smooth.comp contDiff_snd)
    contDiff_const contDiff_const contDiff_const contDiff_const
    0 0 0 0 g 0 0 0 0
    (by intro τ x; exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _,
      fun _ => hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _⟩)
    (by
      intro τ x j
      exact ⟨cloud_gradient x j, hasDerivAt_const _ _, hasDerivAt_const _ _,
        fun _ => hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _⟩)
    (by
      intro τ x
      simp [cartesianCurl, inductionCrossGradient, cross_apply, g, hZeroVector])
    (by intro τ; simpa using (contDiff_const : ContDiff ℝ 2 (fun _ : R3 => (0 : R3))))
    0 (by simp) Prod.snd contDiff_snd (by intro τ a; rw [fderiv_snd]; rfl) S hS volume 0 1
    (by
      intro τ _
      refine ⟨cloud_integrable, ?_, ?_⟩
      · intro i
        simp
      · simp [idealMHDEnergy]) 0
    (by intro τ hτ x j hx; simp [idealMHDMomentumFlux, idealMHDEnergyFlux])
  refine ⟨fun x => Real.exp_pos _, h.1.trans ?_⟩
  change (∫ x, cloud x) = _
  rw [cloud_product]
  have hKnown : (∫ x : ℝ, Real.exp (-(x ^ 2))) = Real.sqrt Real.pi := by
    simpa using integral_gaussian 1
  calc
    (∫ x : R3, ∏ i, Real.exp (-(x i ^ 2))) =
        (∫ x : ℝ, Real.exp (-(x ^ 2))) ^ 3 :=
      integral_fintype_prod_volume_eq_pow (ι := Fin 3) (fun x : ℝ => Real.exp (-(x ^ 2)))
    _ = (Real.sqrt Real.pi) ^ 3 := congrArg (fun mass : ℝ => mass ^ 3) hKnown

end Coelestis.Plasma
