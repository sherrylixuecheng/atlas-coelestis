import Coelestis.Electromagnetism.RetardedPastCompactMaxwellAssembly
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! # EL-08 · A conserved current that turns on and persists -/

set_option autoImplicit false

open Coelestis.Electromagnetism Electromagnetism Minkowski SpaceTime minkowskiMatrix
open scoped ContDiff

private noncomputable def switchedCurrent : LorentzCurrentDensity 1 :=
  fun x => Real.smoothTransition (x (Sum.inl 0)) • Lorentz.Vector.basis (Sum.inr 0)

private lemma switchedCurrent_time (x : SpaceTime 1) : switchedCurrent x (Sum.inl 0) = 0 := by
  simp [switchedCurrent, Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply]

private lemma switchedCurrent_space (x : SpaceTime 1) :
    switchedCurrent x (Sum.inr 0) = Real.smoothTransition (x (Sum.inl 0)) := by
  simp [switchedCurrent, Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply]

private lemma switchedCurrent_pastCompact :
    (causalRelation 1).IsPastCompact (tsupport switchedCurrent) := by
  let t := Lorentz.Vector.coordCLM (d := 1) (Sum.inl 0)
  have hTime : tsupport switchedCurrent ⊆ {x | 0 ≤ t x} := by
    apply closure_minimal _ (isClosed_le continuous_const t.continuous)
    intro x hx
    change 0 ≤ x (Sum.inl 0)
    by_contra! hNeg
    exact hx (by simp [switchedCurrent, Real.smoothTransition.zero_of_nonpos hNeg.le])
  intro K hK
  obtain ⟨B, hB, hBound⟩ := hK.isBounded.exists_pos_norm_le
  let E := Lorentz.Vector.equivPi 1
  let K' : Set (SpaceTime 1) := E.symm '' Metric.closedBall (0 : Fin 1 ⊕ Fin 1 → ℝ) (2 * B)
  have hK' : IsCompact K' := (isCompact_closedBall _ _).image E.symm.continuous
  apply hK'.of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_causalPast hK))
  rintro q ⟨hq, p, hp, hqp⟩
  refine ⟨E q, ?_, E.symm_apply_apply q⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |q i| ≤ 2 * B
  have hq0 : 0 ≤ q (Sum.inl 0) := hTime hq
  have hCausal := (causallyFollows_iff_norm q p).mp hqp
  change ‖(p - q).spatialPart‖ ≤ p (Sum.inl 0) - q (Sum.inl 0) at hCausal
  have hp0 := (Lorentz.Vector.abs_component_le_norm p (Sum.inl 0)).trans (hBound p hp)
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

private lemma switchedCurrent_noncompact : ¬ HasCompactSupport switchedCurrent := by
  intro hCompact
  obtain ⟨B, hB, hBound⟩ := hCompact.isBounded.exists_pos_norm_le
  let x : SpaceTime 1 := (B + 1) • Lorentz.Vector.basis (Sum.inl 0)
  have hxTime : x (Sum.inl 0) = B + 1 := by
    simp [x, Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply]
  have hxCurrent : switchedCurrent x (Sum.inr 0) = 1 := by
    rw [switchedCurrent_space, hxTime, Real.smoothTransition.one_of_one_le (by linarith)]
  have hxSupp : x ∈ tsupport switchedCurrent := by
    apply subset_tsupport _
    intro hzero
    simp [hzero] at hxCurrent
  have h := (Lorentz.Vector.abs_component_le_norm x (Sum.inl 0)).trans (hBound x hxSupp)
  rw [hxTime, abs_of_nonneg (by positivity)] at h
  linarith

/-- The witness current is smooth and conserved, and it lies in the enlarged
support class. The retarded potential has spatial wave source one at unit time. -/
example : ¬ HasCompactSupport switchedCurrent ∧
    ∃ A : ElectromagneticPotential 1,
      (∀ x, ∑ μ, ∂_ μ (fun y => A y μ) x = 0) ∧
      (∑ ν, (η ν ν : ℝ) • ∂_ ν (∂_ ν (fun x => A x (Sum.inr 0))))
        (Lorentz.Vector.basis (Sum.inl 0)) = 1 := by
  let t := Lorentz.Vector.coordCLM (d := 1) (Sum.inl 0)
  have hSmooth : ContDiff ℝ ∞ switchedCurrent :=
    (Real.smoothTransition.contDiff.comp t.contDiff).smul contDiff_const
  have hConserved : ∀ x, ∑ μ, ∂_ μ (fun y => switchedCurrent y μ) x = 0 := by
    intro x
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [switchedCurrent_time, switchedCurrent_space, SpaceTime.deriv_const, Pi.zero_apply,
      zero_add]
    change fderiv ℝ (Real.smoothTransition ∘ t) x (Lorentz.Vector.basis (Sum.inr 0)) = 0
    have hTransition : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    rw [fderiv_comp _ hTransition.differentiableAt t.differentiableAt,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
    simp [t, Lorentz.Vector.coordCLM_apply, Lorentz.Vector.basis_apply]
  obtain ⟨A, _, hWave, _, hLorenz, _⟩ :=
    retarded_pastCompact_maxwell switchedCurrent hSmooth switchedCurrent_pastCompact hConserved
  refine ⟨switchedCurrent_noncompact, A, hLorenz, ?_⟩
  rw [hWave (Sum.inr 0)]
  change switchedCurrent (Lorentz.Vector.basis (Sum.inl 0)) (Sum.inr 0) = 1
  rw [switchedCurrent_space]
  apply Real.smoothTransition.one_of_one_le
  simp [Lorentz.Vector.basis_apply]
