import Coelestis.GeneralRelativity.RetardedLinearizedEinsteinAssembly
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! # GR-09 · A spatial stress switching on with conserved momentum -/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.CoordinateMetric
open Coelestis.GeneralRelativity Minkowski SpaceTime minkowskiMatrix TensorSpecies Tensor
  realLorentzTensor
open scoped ContDiff

local notation "I" => Fin 1 ⊕ Fin 3
local notation "X" => SpaceTime 3
local notation "τ" => (Sum.inl (0 : Fin 1) : I)
local notation "a" => (Sum.inr (0 : Fin 3) : I)

private noncomputable def switchedStress (x : X) : ℝT[3, .down, .down] :=
  covTensorOfComp (fun i j => if i = a ∧ j = a then Real.smoothTransition (x τ) else 0)

private lemma switched_stress_component (i j : I) :
    linearizedStressComponent switchedStress i j =
      fun x => if i = a ∧ j = a then Real.smoothTransition (x τ) else 0 := by
  funext x
  simp [linearizedStressComponent, switchedStress]

private lemma switched_stress_pastCompact :
    (causalRelation 3).IsPastCompact (tsupport switchedStress) := by
  let t := Lorentz.Vector.coordCLM (d := 3) τ
  have hTime : tsupport switchedStress ⊆ {x | 0 ≤ t x} := by
    apply closure_minimal _ (isClosed_le continuous_const t.continuous)
    intro x hx
    change 0 ≤ x τ
    by_contra! hNeg
    exact hx (by simp [switchedStress, covTensorOfComp, Real.smoothTransition.zero_of_nonpos hNeg.le])
  intro K hK
  obtain ⟨B, hB, hBound⟩ := hK.isBounded.exists_pos_norm_le
  let E := Lorentz.Vector.equivPi 3
  let K' : Set X := E.symm '' Metric.closedBall (0 : I → ℝ) (2 * B)
  have hK' : IsCompact K' := (isCompact_closedBall _ _).image E.symm.continuous
  apply hK'.of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_causalPast hK))
  rintro q ⟨hq, p, hp, hqp⟩
  refine ⟨E q, ?_, E.symm_apply_apply q⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |q i| ≤ 2 * B
  have hq0 : 0 ≤ q τ := hTime hq
  have hCausal := (causallyFollows_iff_norm q p).mp hqp
  change ‖(p - q).spatialPart‖ ≤ p τ - q τ at hCausal
  have hp0 := (Lorentz.Vector.abs_component_le_norm p τ).trans (hBound p hp)
  cases i with
  | inl i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [abs_of_nonneg hq0]
    linarith [norm_nonneg (p - q).spatialPart, (abs_le.mp hp0).2]
  | inr i =>
    have hd : |p (Sum.inr i) - q (Sum.inr i)| ≤ ‖(p - q).spatialPart‖ := by
      simpa only [Real.norm_eq_abs, Lorentz.Vector.apply_sub] using
        PiLp.norm_apply_le (p - q).spatialPart i
    have hpi := (Lorentz.Vector.abs_component_le_norm p (Sum.inr i)).trans (hBound p hp)
    have hqi : |q (Sum.inr i)| ≤ |q (Sum.inr i) - p (Sum.inr i)| + |p (Sum.inr i)| := by
      simpa only [sub_add_cancel] using abs_add_le (q (Sum.inr i) - p (Sum.inr i)) (p (Sum.inr i))
    rw [abs_sub_comm] at hqi
    linarith [(abs_le.mp hp0).2]

/-- The switched spatial stress yields a native retarded perturbation in
Lorenz gauge with actual Einstein component `8π` at unit time when `G=1`. -/
example :
    ∃ P : MetricPerturbation 3, (∀ x j, IsLorenzGauge P x j) ∧
      minkowskiDalembertian (fun y => P.traceReversed.hComp y a a)
        (Lorentz.Vector.basis τ) = -16 * Real.pi ∧
      linearizedEinstein P (Lorentz.Vector.basis τ) a a = 8 * Real.pi := by
  let t := Lorentz.Vector.coordCLM (d := 3) τ
  have hSmooth (i j : I) : ContDiff ℝ ∞ (linearizedStressComponent switchedStress i j) := by
    rw [switched_stress_component]
    by_cases hij : i = a ∧ j = a
    · simp only [hij, true_and, ite_true]
      change ContDiff ℝ ∞ (Real.smoothTransition ∘ (t : X → ℝ))
      exact Real.smoothTransition.contDiff.comp t.contDiff
    · simp only [hij, ite_false]
      exact contDiff_const
  have hSymm (i j : I) (x : X) :
      linearizedStressComponent switchedStress i j x = linearizedStressComponent switchedStress j i x := by
    simp only [switched_stress_component, and_comm]
  have hConserved (j : I) (x : X) :
      ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent switchedStress i j) x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [switched_stress_component]
    by_cases hij : i = a ∧ j = a
    · obtain ⟨rfl, rfl⟩ := hij
      have hDerivative : ∂_ a (fun y : X => Real.smoothTransition (y τ)) x = 0 := by
        change fderiv ℝ (Real.smoothTransition ∘ t) x (Lorentz.Vector.basis a) = 0
        have hTransition : Differentiable ℝ Real.smoothTransition :=
          (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
        rw [fderiv_comp _ hTransition.differentiableAt t.differentiableAt,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
        simp [t, Lorentz.Vector.coordCLM_apply, Lorentz.Vector.basis_apply]
      simp [hDerivative]
    · simp [hij, SpaceTime.deriv_const]
  obtain ⟨P, _, _, _, hGauge, hWave, hCurvature, _⟩ :=
    retarded_linearizedEinstein_exists_unique 1 switchedStress hSmooth hSymm
      switched_stress_pastCompact hConserved
  have hStress : linearizedStressComponent switchedStress a a (Lorentz.Vector.basis τ) = 1 := by
    rw [switched_stress_component]
    simp [Lorentz.Vector.basis_apply, Real.smoothTransition.one_of_one_le]
  refine ⟨P, hGauge, ?_, ?_⟩
  · rw [hWave, hStress]
    ring
  · rw [hCurvature, hStress]
    ring
