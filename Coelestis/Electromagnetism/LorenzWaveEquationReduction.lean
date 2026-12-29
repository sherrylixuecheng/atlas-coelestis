import ContinuumMechanics.Elastostatics.Variational
import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.GreenOperators
import Physlib.Electromagnetism.Kinematics.EMPotential
import Physlib.Electromagnetism.Dynamics.CurrentDensity
import Physlib.Electromagnetism.Kinematics.GaugeTransformation
import PhyslibAlpha.Electromagnetism.BoxChargeConservation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-!
# The Lorenz-gauge wave reduction of Maxwell's equations (EL-52)

In flat Cartesian coordinates the field tensor is the antisymmetrized raised
gradient. Its ordinary divergence equals the wave operator of the potential
minus a raised gradient of its divergence. For a Lorenz-gauge potential the
last term vanishes, leaving the inhomogeneous wave equation componentwise.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open ContinuumMechanics.Korn Finset
open scoped ContDiff

/-- In Lorenz gauge the divergence of the field tensor is the wave operator on the potential. -/
theorem lorenz_field_divergence_wave {n : ℕ} (η : Fin n → ℝ)
    (A : Fin n → (Fin n → ℝ) → ℝ) (hA : ∀ i, ContDiff ℝ 2 (A i))
    (hLorenz : (fun x => ∑ i, pd (A i) i x) = 0) (j : Fin n) (x : Fin n → ℝ) :
    (∑ i, pd (fun y => η i * pd (A j) i y - η j * pd (A i) j y) i x) =
      ∑ i, η i * pd (pd (A j) i) i x := by
  have hDiff (a b : Fin n) : Differentiable ℝ (pd (A a) b) :=
    (contDiff_pd (hA a) b).differentiable one_ne_zero
  have hTerm (i : Fin n) :
      pd (fun y => η i * pd (A j) i y - η j * pd (A i) j y) i x =
        η i * pd (pd (A j) i) i x - η j * pd (pd (A i) i) j x := by
    have hEq := congrFun (pd_pd_comm (hA i) j i) x
    change (fderiv ℝ (fun y => η i * pd (A j) i y - η j * pd (A i) j y) x)
      (Pi.single i 1) = _
    rw [fderiv_fun_sub ((hDiff j i x).const_mul _) ((hDiff i j x).const_mul _),
      fderiv_const_mul (hDiff j i x), fderiv_const_mul (hDiff i j x)]
    change η i * pd (pd (A j) i) i x - η j * pd (pd (A i) j) i x = _
    rw [hEq]
  have hZero : (∑ i, pd (pd (A i) i) j x) = 0 := by
    have h := congrArg (fun f => pd f j x) hLorenz
    rw [pd_sum _ (fun i => hDiff i i)] at h
    simpa [pd] using h
  simp_rw [hTerm]
  rw [sum_sub_distrib, ← mul_sum, hZero, mul_zero, sub_zero]

end Coelestis.Electromagnetism

/-! ## Appended section: retarded potentials of a conserved current are in Lorenz gauge (EL-08 restore)

Marker: EL-08 restore, propositions EL-52.2 and EL-52.3 (draft numbering), written by
Claude Opus 5.5 medium.

Space-time is Physlib's `SpaceTime d` with `c = 1`; the d'Alembertian is PhyslibAlpha's
`smoothWaveOperator = ∑ ν, η ν ν ∂_ν ∂_ν = ∂ₜ² − Δ`. For a smooth compactly supported Lorentz
current `J`, each component of the retarded potential `A_ret^μ` is the real scalar retarded
solution of `□ u = J^μ` (PhyslibAlpha `realRetardedGreenOperator`, the scalar retarded solution of
EL-08.1/EL-08.2). The divergence `∂_μ A_ret^μ` solves `□ D = ∂_μ J^μ`, which vanishes by the
continuity equation; it is supported in the causal future of the compact support of `J`, so the
uniqueness of past-compact solutions of the wave equation (QF-17, `pastCompact_unique`) gives
`D = 0`. Units: `μ₀` is absorbed into `J`.
-/

section RetardedLorenz

open Electromagnetism Minkowski KleinGordon.Spacetime GreenOperator WaveEquation SpaceTime
  minkowskiMatrix
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- The `μ`-th component of a smooth compactly supported Lorentz current as a real test field. -/
noncomputable def currentComponent {d : ℕ} (J : LorentzCurrentDensity d)
    (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) (μ : Fin 1 ⊕ Fin d) : TestField d ℝ :=
  ⟨⟨fun x => J x μ, (Lorentz.Vector.coordCLM μ).contDiff.comp hJ⟩,
    hJc.comp_left (g := fun v : Lorentz.Vector d => v μ) rfl⟩

/-- The retarded potential of a smooth compactly supported current: componentwise, the real
scalar retarded solution of `□ A^μ = J^μ`. -/
noncomputable def retardedPotential {d : ℕ} (J : LorentzCurrentDensity d)
    (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) : ElectromagneticPotential d :=
  ⟨fun x => ⟨fun μ =>
    ((realRetardedGreenOperator (d := d) 0).toLinearMap (currentComponent J hJ hJc μ) :
      SpaceTime d → ℝ) x⟩⟩

private lemma smoothDerivative_comm {d : ℕ} (μ ν : Fin 1 ⊕ Fin d) :
    Commute (smoothDerivative (V := ℝ) (d := d) μ) (smoothDerivative ν) := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  exact SpaceTime.deriv_commute μ ν u.val ((smoothFields_contDiff u).of_le (by simp))

private lemma smoothDerivative_operator {d : ℕ} (μ : Fin 1 ⊕ Fin d) (u : smoothFields d ℝ) :
    smoothDerivative μ (KleinGordon.Spacetime.operator 0 u) =
      KleinGordon.Spacetime.operator 0 (smoothDerivative μ u) := by
  have hComm : Commute (smoothDerivative (V := ℝ) (d := d) μ)
      (KleinGordon.Spacetime.operator 0) := by
    unfold KleinGordon.Spacetime.operator smoothWaveOperator
    refine Commute.add_right (Commute.sum_right _ _ _ fun ν _ => ?_) ?_
    · exact ((smoothDerivative_comm μ ν).mul_right (smoothDerivative_comm μ ν)).smul_right _
    · exact (Commute.one_right _).smul_right _
  exact LinearMap.congr_fun hComm u

/-- Smoothness of the retarded potential. -/
private lemma retardedPotential_component {d : ℕ} (J : LorentzCurrentDensity d)
    (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) (μ : Fin 1 ⊕ Fin d) :
    (fun x => retardedPotential J hJ hJc x μ) =
      ((realRetardedGreenOperator (d := d) 0).toLinearMap (currentComponent J hJ hJc μ) :
        SpaceTime d → ℝ) := rfl

/-- Each component of the retarded potential solves the inhomogeneous wave equation
`(∂ₜ² − Δ) A^μ = J^μ` (with `c = 1`) and is supported in the causal future of the support of `J`. -/
theorem retardedPotential_wave_equation {d : ℕ} (J : LorentzCurrentDensity d)
    (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) (μ : Fin 1 ⊕ Fin d) :
    ContDiff ℝ ∞ (fun x => retardedPotential J hJ hJc x μ) ∧
    (∑ ν, (η ν ν : ℝ) • ∂_ ν (∂_ ν (fun x => retardedPotential J hJ hJc x μ))) =
      (fun x => J x μ) ∧
    tsupport (fun x => retardedPotential J hJ hJc x μ) ⊆
      (causalRelation d).causalFuture (tsupport J) := by
  rw [retardedPotential_component]
  set G := realRetardedGreenOperator (d := d) 0
  set f := currentComponent J hJ hJc μ
  refine ⟨smoothFields_contDiff _, ?_, ?_⟩
  · have hSolve := G.solves f
    have hOp : KleinGordon.Spacetime.operator 0 (G.toLinearMap f) =
        smoothWaveOperator (G.toLinearMap f) := by
      simp [KleinGordon.Spacetime.operator]
    have h := congrArg (fun u : smoothFields d ℝ => (u : SpaceTime d → ℝ)) hSolve
    change ((KleinGordon.Spacetime.operator 0 (G.toLinearMap f) : smoothFields d ℝ) :
      SpaceTime d → ℝ) = _ at h
    rw [hOp, smoothWaveOperator_coe] at h
    exact h
  · refine (G.support f).trans (CausalRelation.causalFuture_mono _ ?_)
    exact tsupport_comp_subset (g := fun v : Lorentz.Vector d => v μ) rfl J

/-- **Retarded potentials are in Lorenz gauge.** For a smooth compactly supported current obeying
the continuity equation `∂_μ J^μ = 0`, the componentwise retarded potential satisfies the Lorenz
condition `∂_μ A_ret^μ = 0` everywhere. -/
theorem retardedPotential_lorenz {d : ℕ} (J : LorentzCurrentDensity d)
    (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J)
    (hCont : ∀ x, ∑ μ, ∂_ μ (fun y => J y μ) x = 0) (x : SpaceTime d) :
    ∑ μ, ∂_ μ (fun y => retardedPotential J hJ hJc y μ) x = 0 := by
  set G := realRetardedGreenOperator (d := d) 0
  let A : Fin 1 ⊕ Fin d → smoothFields d ℝ := fun μ => G.toLinearMap (currentComponent J hJ hJc μ)
  let D : smoothFields d ℝ := ∑ μ, smoothDerivative μ (A μ)
  have hDcoe : (D : SpaceTime d → ℝ) = fun x => ∑ μ, ∂_ μ (fun y => retardedPotential J hJ hJc y μ) x := by
    funext y
    simp only [D, Submodule.coe_sum, Finset.sum_apply, smoothDerivative_coe]
    rfl
  -- `□ D = ∂_μ J^μ = 0`
  have hOpD : KleinGordon.Spacetime.operator 0 D = 0 := by
    simp only [D, map_sum, ← smoothDerivative_operator]
    have hA : ∀ μ, KleinGordon.Spacetime.operator 0 (A μ) = (currentComponent J hJ hJc μ).val :=
      fun μ => G.solves _
    simp only [hA]
    apply Subtype.ext
    funext y
    simp only [Submodule.coe_sum, Finset.sum_apply, smoothDerivative_coe, ZeroMemClass.coe_zero,
      Pi.zero_apply]
    exact hCont y
  -- `D` is supported in the causal future of the compact support of `J`
  have hSupp : tsupport (D : SpaceTime d → ℝ) ⊆ (causalRelation d).causalFuture (tsupport J) := by
    have hcoe : (D : SpaceTime d → ℝ) = ∑ μ, ((smoothDerivative μ (A μ) : smoothFields d ℝ) :
        SpaceTime d → ℝ) := by
      simp only [D, Submodule.coe_sum]
    rw [hcoe]
    apply smoothField_support_sum
    intro μ _
    exact (smoothDerivative_support μ (A μ)).trans
      (retardedPotential_wave_equation J hJ hJc μ).2.2
  have hDmem : D ∈ (equation (d := d) (V := ℝ) 0).pastCompactFields (causalRelation d) :=
    LocalOperator.futureSupportedFields_le_pastCompactFields _ _ (hasCompactCausalDiamonds d)
      ⟨tsupport J, hJc, hSupp⟩
  have h0mem : (0 : smoothFields d ℝ) ∈
      (equation (d := d) (V := ℝ) 0).pastCompactFields (causalRelation d) :=
    Submodule.zero_mem _
  have hD0 : D = 0 :=
    (Minkowski.smoothPastLocalization (equation (d := d) (V := ℝ) 0)).pastCompact_unique G
      hDmem h0mem (by
        change KleinGordon.Spacetime.operator 0 D = KleinGordon.Spacetime.operator 0 0
        rw [hOpD, map_zero])
  have h := congrFun hDcoe x
  rw [hD0] at h
  exact h.symm

end Coelestis.Electromagnetism

end RetardedLorenz

/-! ## Appended section: existence of the Lorenz gauge (EL-07 restore)

Marker: EL-07 restore, propositions EL-52.4 to EL-52.6 (draft numbering), written by
Claude Opus 5.5 medium.

Space-time is Physlib's `SpaceTime d` with `c = 1` and the d'Alembertian `□ = ∑ ν, η ν ν ∂_ν ∂_ν`
(PhyslibAlpha `smoothWaveOperator`). For a smooth potential `A` whose divergence `∂_μ A^μ` has
compact support in space-time, the gauge function `χ` is the real scalar retarded solution of
`□ χ = −∂_μ A^μ` (PhyslibAlpha `realRetardedGreenOperator`, the scalar retarded solution of EL-08 and
QF-17). Physlib's gauge transformation `A^μ ↦ A^μ + η^{μμ} ∂_μ χ` then has divergence
`∂_μ A^μ + □ χ = 0`, and leaves the field-strength tensor unchanged (EL-07.1). The same holds
for a divergence with past-compact support, using PhyslibAlpha's glued retarded solution on
past-compact sources (EL-52.5). For an arbitrary smooth potential (EL-52.6) a time cutoff splits
the divergence into a part supported after `t = 0`, solved retardedly, and a part supported before
`t = 1`, solved with the advanced solution.
-/

section LorenzGaugeExistence

open Electromagnetism ElectromagneticPotential Minkowski KleinGordon.Spacetime GreenOperator
  WaveEquation SpaceTime minkowskiMatrix
open scoped ContDiff

namespace Coelestis.Electromagnetism

private lemma potential_component_contDiff {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A) (μ : Fin 1 ⊕ Fin d) : ContDiff ℝ ∞ (fun x => A x μ) :=
  (Lorentz.Vector.coordCLM μ).contDiff.comp hA

/-- The space-time divergence `∂_μ A^μ` of a smooth potential as a smooth real field. -/
private noncomputable def potentialDivergence {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A) : smoothFields d ℝ :=
  ⟨fun x => ∑ μ, ∂_ μ (fun y => A y μ) x, by
    change ContDiff ℝ ∞ (fun x => ∑ μ, ∂_ μ (fun y => A y μ) x)
    exact ContDiff.sum fun μ _ =>
      SpaceTime.contDiff_deriv (n := ∞) μ _ (by simpa using potential_component_contDiff A hA μ)⟩

/-- A smooth `χ` with `□ χ = −∂_μ A^μ` puts `A` in Lorenz gauge without changing its field. -/
private lemma lorenz_of_box {d : ℕ} (A : ElectromagneticPotential d) (hA : ContDiff ℝ ∞ A)
    (χ : SpaceTime d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hBox : (∑ ν, (η ν ν : ℝ) • ∂_ ν (∂_ ν χ)) = fun x => -∑ μ, ∂_ μ (fun y => A y μ) x) :
    (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform χ A y μ) x = 0) ∧
      ∀ x, (gaugeTransform χ A).toFieldStrength x = A.toFieldStrength x := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have hComp : ∀ μ, (fun y => gaugeTransform χ A y μ) =
        (fun y => A y μ) + (η μ μ : ℝ) • ∂_ μ χ := by
      intro μ
      funext y
      simp [gaugeTransform_apply, ofGradient_apply]
    have hTerm : ∀ μ, ∂_ μ (fun y => gaugeTransform χ A y μ) x =
        ∂_ μ (fun y => A y μ) x + (η μ μ : ℝ) * ∂_ μ (∂_ μ χ) x := by
      intro μ
      rw [hComp, SpaceTime.deriv_add, SpaceTime.deriv_const_smul]
      · rfl
      · exact SpaceTime.differentiable_deriv μ _ (hχ.of_le (by simp))
      · exact (potential_component_contDiff A hA μ).differentiable (by simp)
      · exact (SpaceTime.differentiable_deriv μ _ (hχ.of_le (by simp))).const_smul _
    simp only [hTerm, Finset.sum_add_distrib]
    have h := congrFun hBox x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [h]
    ring
  · exact toFieldStrength_gaugeTransform A _ (hA.differentiable (by simp)) (hχ.of_le (by simp)) x

/-- The equation `□ χ = f` for the real scalar field `χ`, read off from the Klein–Gordon operator
at zero mass. -/
private lemma box_of_operator {d : ℕ} (χ f : smoothFields d ℝ)
    (hOp : KleinGordon.Spacetime.operator 0 χ = f) :
    (∑ ν, (η ν ν : ℝ) • ∂_ ν (∂_ ν (χ : SpaceTime d → ℝ))) = (f : SpaceTime d → ℝ) := by
  have hW : KleinGordon.Spacetime.operator 0 χ = smoothWaveOperator χ := by
    simp [KleinGordon.Spacetime.operator]
  rw [← smoothWaveOperator_coe, ← hW, hOp]

/-- **Existence of the Lorenz gauge.** Every smooth potential whose divergence `∂_μ A^μ` has
compact support in space-time is gauge-equivalent to a potential in Lorenz gauge: there is a
smooth gauge function `χ`, supported in the causal future of the support of `∂_μ A^μ`, such that
the gauge-transformed potential satisfies `∂_μ A'^μ = 0` and has the same field-strength tensor. -/
theorem lorenz_gauge_exists {d : ℕ} (A : ElectromagneticPotential d) (hA : ContDiff ℝ ∞ A)
    (hDiv : HasCompactSupport (fun x => ∑ μ, ∂_ μ (fun y => A y μ) x)) :
    ∃ χ : SpaceTime d → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ (causalRelation d).causalFuture
        (tsupport (fun x => ∑ μ, ∂_ μ (fun y => A y μ) x)) ∧
      (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform χ A y μ) x = 0) ∧
      ∀ x, (gaugeTransform χ A).toFieldStrength x = A.toFieldStrength x := by
  set G := realRetardedGreenOperator (d := d) 0
  let g : TestField d ℝ := ⟨potentialDivergence A hA, hDiv⟩
  let χf : smoothFields d ℝ := G.toLinearMap (-g)
  have hχ : ContDiff ℝ ∞ (χf : SpaceTime d → ℝ) := smoothFields_contDiff χf
  have hBox := box_of_operator χf _ (G.solves (-g))
  refine ⟨χf, hχ, ?_, lorenz_of_box A hA _ hχ (hBox.trans rfl)⟩
  exact G.support (-g) |>.trans (by
    apply CausalRelation.causalFuture_mono
    change tsupport (-(potentialDivergence A hA : SpaceTime d → ℝ)) ⊆ _
    rw [tsupport_neg]
    rfl)

/-- **Existence of the Lorenz gauge, past-compact divergence.** The same conclusion holds when the
support of `∂_μ A^μ` is only past-compact (its intersection with the causal past of every compact
set is compact), for instance when `A` is in Lorenz gauge before some time. The gauge function is
the glued retarded solution of `□ χ = −∂_μ A^μ` on past-compact sources (PhyslibAlpha
`retardedSection`). -/
theorem lorenz_gauge_exists_of_pastCompact {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A)
    (hDiv : (causalRelation d).IsPastCompact (tsupport (fun x => ∑ μ, ∂_ μ (fun y => A y μ) x))) :
    ∃ χ : SpaceTime d → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ (causalRelation d).causalFuture
        (tsupport (fun x => ∑ μ, ∂_ μ (fun y => A y μ) x)) ∧
      (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform χ A y μ) x = 0) ∧
      ∀ x, (gaugeTransform χ A).toFieldStrength x = A.toFieldStrength x := by
  set G := realRetardedGreenOperator (d := d) 0
  set L := Minkowski.smoothPastLocalization (equation (d := d) (V := ℝ) 0)
  have hNeg : tsupport (((-potentialDivergence A hA : smoothFields d ℝ)) : SpaceTime d → ℝ) =
      tsupport (fun x => ∑ μ, ∂_ μ (fun y => A y μ) x) := by
    change tsupport (-(potentialDivergence A hA : SpaceTime d → ℝ)) = _
    rw [tsupport_neg]
    rfl
  let f : (equation (d := d) (V := ℝ) 0).pastCompactFields (causalRelation d) :=
    ⟨-potentialDivergence A hA, by
      change (causalRelation d).IsPastCompact (tsupport _)
      rw [hNeg]
      exact hDiv⟩
  let χf : smoothFields d ℝ := L.retardedSection G f
  have hχ : ContDiff ℝ ∞ (χf : SpaceTime d → ℝ) := smoothFields_contDiff χf
  have hBox := box_of_operator χf _ (L.retardedSection_solves G f)
  refine ⟨χf, hχ, ?_, lorenz_of_box A hA _ hχ (hBox.trans rfl)⟩
  have h := L.retardedSection_support G f
  rw [show ((f.val : smoothFields d ℝ) : SpaceTime d → ℝ) =
    ((-potentialDivergence A hA : smoothFields d ℝ) : SpaceTime d → ℝ) from rfl, hNeg] at h
  exact h

/-- A closed set lying after the time `a` is past-compact for Minkowski causality. -/
private lemma isPastCompact_of_time_ge {d : ℕ} {S : Set (SpaceTime d)} (hS : IsClosed S) (a : ℝ)
    (hSa : ∀ x ∈ S, a ≤ x (Sum.inl 0)) : (causalRelation d).IsPastCompact S := by
  intro K hK
  obtain ⟨B, hB, hKB⟩ := hK.isBounded.exists_pos_norm_le
  let R := 2 * B + |a|
  let K' : Set (SpaceTime d) :=
    (Lorentz.Vector.equivPi d).symm '' Metric.closedBall (0 : Fin 1 ⊕ Fin d → ℝ) R
  have hK' : IsCompact K' :=
    (isCompact_closedBall _ _).image (Lorentz.Vector.equivPi d).symm.continuous
  apply (hasCompactCausalDiamonds d K' K hK' hK).of_isClosed_subset
    (hS.inter (isClosed_causalPast hK))
  rintro q ⟨hqS, p, hpK, hqp⟩
  refine ⟨?_, p, hpK, hqp⟩
  have hqa := hSa q hqS
  have hnorm := (causallyFollows_iff_norm q p).mp hqp
  change ‖(p - q).spatialPart‖ ≤ p (Sum.inl 0) - q (Sum.inl 0) at hnorm
  have hp0 := (Lorentz.Vector.abs_component_le_norm p (Sum.inl 0)).trans (hKB p hpK)
  let k : SpaceTime d := q + (a - q (Sum.inl 0)) • Lorentz.Vector.basis (Sum.inl 0)
  refine ⟨k, ⟨Lorentz.Vector.equivPi d k, ?_, (Lorentz.Vector.equivPi d).symm_apply_apply k⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change |k i| ≤ R
    cases i with
    | inl i =>
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        simp only [k, Lorentz.Vector.apply_add, Lorentz.Vector.apply_smul,
          Lorentz.Vector.basis_apply, ↓reduceIte, mul_one, add_sub_cancel]
        dsimp only [R]
        linarith [abs_nonneg a]
    | inr i =>
        simp only [k, Lorentz.Vector.apply_add, Lorentz.Vector.apply_smul,
          Lorentz.Vector.basis_apply, reduceCtorEq, ↓reduceIte, mul_zero, add_zero]
        have hd : |p (Sum.inr i) - q (Sum.inr i)| ≤ ‖(p - q).spatialPart‖ := by
          simpa only [Real.norm_eq_abs, Lorentz.Vector.apply_sub] using
            PiLp.norm_apply_le (p - q).spatialPart i
        have hpi := (Lorentz.Vector.abs_component_le_norm p (Sum.inr i)).trans (hKB p hpK)
        have hqi : |q (Sum.inr i)| ≤ |p (Sum.inr i) - q (Sum.inr i)| + |p (Sum.inr i)| := by
          calc |q (Sum.inr i)| = |-(p (Sum.inr i) - q (Sum.inr i)) + p (Sum.inr i)| := by ring_nf
            _ ≤ |-(p (Sum.inr i) - q (Sum.inr i))| + |p (Sum.inr i)| := abs_add_le _ _
            _ = _ := by rw [abs_neg]
        dsimp only [R]
        linarith [(abs_le.mp hp0).2, neg_abs_le a]
  · apply (causallyFollows_iff_norm k q).mpr
    have hsp : (q - k).spatialPart = 0 := by
      ext i
      simp [k, Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply]
    rw [hsp, norm_zero]
    change 0 ≤ (q - k) (Sum.inl 0)
    simp only [k, Lorentz.Vector.apply_sub, Lorentz.Vector.apply_add, Lorentz.Vector.apply_smul,
      Lorentz.Vector.basis_apply, ↓reduceIte, mul_one]
    linarith

/-- A closed set lying before the time `b` is future-compact (past-compact for the reversed
causal relation). -/
private lemma isPastCompact_reverse_of_time_le {d : ℕ} {S : Set (SpaceTime d)} (hS : IsClosed S)
    (b : ℝ) (hSb : ∀ x ∈ S, x (Sum.inl 0) ≤ b) : (causalRelation d).reverse.IsPastCompact S := by
  intro K hK
  obtain ⟨B, hB, hKB⟩ := hK.isBounded.exists_pos_norm_le
  let R := 2 * B + |b|
  let K' : Set (SpaceTime d) :=
    (Lorentz.Vector.equivPi d).symm '' Metric.closedBall (0 : Fin 1 ⊕ Fin d → ℝ) R
  have hK' : IsCompact K' :=
    (isCompact_closedBall _ _).image (Lorentz.Vector.equivPi d).symm.continuous
  apply (hasCompactCausalDiamonds d K K' hK hK').of_isClosed_subset
    (hS.inter (isClosed_causalFuture hK))
  rintro q ⟨hqS, p, hpK, hpq⟩
  change (causalRelation d).Precedes p q at hpq
  refine ⟨⟨p, hpK, hpq⟩, ?_⟩
  have hqb := hSb q hqS
  have hnorm := (causallyFollows_iff_norm p q).mp hpq
  change ‖(q - p).spatialPart‖ ≤ q (Sum.inl 0) - p (Sum.inl 0) at hnorm
  have hp0 := (Lorentz.Vector.abs_component_le_norm p (Sum.inl 0)).trans (hKB p hpK)
  let k : SpaceTime d := q + (b - q (Sum.inl 0)) • Lorentz.Vector.basis (Sum.inl 0)
  refine ⟨k, ⟨Lorentz.Vector.equivPi d k, ?_, (Lorentz.Vector.equivPi d).symm_apply_apply k⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change |k i| ≤ R
    cases i with
    | inl i =>
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        simp only [k, Lorentz.Vector.apply_add, Lorentz.Vector.apply_smul,
          Lorentz.Vector.basis_apply, ↓reduceIte, mul_one, add_sub_cancel]
        dsimp only [R]
        linarith [abs_nonneg b]
    | inr i =>
        simp only [k, Lorentz.Vector.apply_add, Lorentz.Vector.apply_smul,
          Lorentz.Vector.basis_apply, reduceCtorEq, ↓reduceIte, mul_zero, add_zero]
        have hd : |q (Sum.inr i) - p (Sum.inr i)| ≤ ‖(q - p).spatialPart‖ := by
          simpa only [Real.norm_eq_abs, Lorentz.Vector.apply_sub] using
            PiLp.norm_apply_le (q - p).spatialPart i
        have hpi := (Lorentz.Vector.abs_component_le_norm p (Sum.inr i)).trans (hKB p hpK)
        have hqi : |q (Sum.inr i)| ≤ |q (Sum.inr i) - p (Sum.inr i)| + |p (Sum.inr i)| := by
          calc |q (Sum.inr i)| = |(q (Sum.inr i) - p (Sum.inr i)) + p (Sum.inr i)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        dsimp only [R]
        linarith [(abs_le.mp hp0).1, le_abs_self b]
  · apply (causallyFollows_iff_norm q k).mpr
    have hsp : (k - q).spatialPart = 0 := by
      ext i
      simp [k, Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply]
    rw [hsp, norm_zero]
    change 0 ≤ (k - q) (Sum.inl 0)
    simp only [k, Lorentz.Vector.apply_sub, Lorentz.Vector.apply_add, Lorentz.Vector.apply_smul,
      Lorentz.Vector.basis_apply, ↓reduceIte, mul_one]
    linarith

/-- The time cutoff `ψ(x) = h(1 − x⁰)` with Mathlib's smooth transition `h`: `ψ = 1` for `x⁰ ≤ 0`
and `ψ = 0` for `x⁰ ≥ 1`. -/
private noncomputable def timeCutoff {d : ℕ} (x : SpaceTime d) : ℝ :=
  Real.smoothTransition (1 - x (Sum.inl 0))

private lemma timeCutoff_contDiff {d : ℕ} : ContDiff ℝ ∞ (timeCutoff (d := d)) := by
  have hT : ContDiff ℝ ∞ (fun x : SpaceTime d => x (Sum.inl 0)) :=
    (Lorentz.Vector.coordCLM (Sum.inl 0)).contDiff
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub hT)

/-- **Existence of the Lorenz gauge for every smooth potential.** For every smooth potential `A`
there is a smooth gauge function `χ` with `∂_μ (A + ∂χ)^μ = 0`; the field-strength tensor is
unchanged. The divergence is split by a time cutoff into a part supported after `t = 0`
(past-compact, retarded solution) and a part supported before `t = 1` (future-compact, advanced
solution). -/
theorem lorenz_gauge_exists_smooth {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A) :
    ∃ χ : SpaceTime d → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, ∑ μ, ∂_ μ (fun y => gaugeTransform χ A y μ) x = 0) ∧
      ∀ x, (gaugeTransform χ A).toFieldStrength x = A.toFieldStrength x := by
  let P := equation (d := d) (V := ℝ) 0
  let div : SpaceTime d → ℝ := (potentialDivergence A hA : SpaceTime d → ℝ)
  have hdiv : ContDiff ℝ ∞ div := smoothFields_contDiff _
  have hψ := timeCutoff_contDiff (d := d)
  have hT : Continuous (fun x : SpaceTime d => x (Sum.inl 0)) :=
    (Lorentz.Vector.coordCLM (Sum.inl 0)).continuous
  -- the late part `−(1 − ψ) div`, supported in `x⁰ ≥ 0`
  let u₁ : smoothFields d ℝ := ⟨fun x => -((1 - timeCutoff x) * div x), by
    change ContDiff ℝ ∞ _
    exact ((contDiff_const.sub hψ).mul hdiv).neg⟩
  have hu₁ : tsupport (u₁ : SpaceTime d → ℝ) ⊆ {x | 0 ≤ x (Sum.inl 0)} := by
    apply closure_minimal _ (isClosed_le continuous_const hT)
    intro x hx
    by_contra hneg
    apply hx
    have h1 : timeCutoff x = 1 :=
      Real.smoothTransition.one_of_one_le (by simp only [Set.mem_ofPred_eq] at hneg; linarith)
    change -((1 - timeCutoff x) * div x) = 0
    rw [h1]; ring
  -- the early part `−ψ div`, supported in `x⁰ ≤ 1`
  let u₂ : smoothFields d ℝ := ⟨fun x => -(timeCutoff x * div x), by
    change ContDiff ℝ ∞ _
    exact (hψ.mul hdiv).neg⟩
  have hu₂ : tsupport (u₂ : SpaceTime d → ℝ) ⊆ {x | x (Sum.inl 0) ≤ 1} := by
    apply closure_minimal _ (isClosed_le hT continuous_const)
    intro x hx
    by_contra hneg
    apply hx
    have h0 : timeCutoff x = 0 :=
      Real.smoothTransition.zero_of_nonpos (by simp only [Set.mem_ofPred_eq] at hneg; linarith)
    change -(timeCutoff x * div x) = 0
    rw [h0]; ring
  let f₁ : P.pastCompactFields (causalRelation d) :=
    ⟨u₁, isPastCompact_of_time_ge (isClosed_tsupport _) 0 fun x hx => hu₁ hx⟩
  let f₂ : P.pastCompactFields (causalRelation d).reverse :=
    ⟨u₂, isPastCompact_reverse_of_time_le (isClosed_tsupport _) 1 fun x hx => hu₂ hx⟩
  let L₁ := Minkowski.smoothPastLocalization P
  let L₂ := Minkowski.smoothFutureLocalization P
  let G₁ := realRetardedGreenOperator (d := d) 0
  let G₂ := (realGreenOperators (d := d) 0).reverse.retarded
  let χf : smoothFields d ℝ := L₁.retardedSection G₁ f₁ + L₂.retardedSection G₂ f₂
  have hχ : ContDiff ℝ ∞ (χf : SpaceTime d → ℝ) := smoothFields_contDiff χf
  have hOp : KleinGordon.Spacetime.operator 0 χf = u₁ + u₂ := by
    change P.operator χf = _
    rw [map_add, L₁.retardedSection_solves G₁ f₁, L₂.retardedSection_solves G₂ f₂]
  have hBox := box_of_operator χf _ hOp
  refine ⟨χf, hχ, lorenz_of_box A hA _ hχ (hBox.trans ?_)⟩
  funext x
  change -((1 - timeCutoff x) * div x) + -(timeCutoff x * div x) = _
  change _ = -div x
  ring

end Coelestis.Electromagnetism

end LorenzGaugeExistence

/-! ## Appended section: covariant continuity from the (t, x) continuity equation (EL-08 bridge)

Marker: EL-08 bridge, propositions EL-52.7 and EL-52.8 (draft numbering), written by
Claude Opus 5.5 medium.

With Physlib's `chargeDensity c J = (1/c) J⁰` and `currentDensity c J = (Jⁱ)`, read in the time and
space coordinates `toTimeAndSpace c`, the (t, x) continuity equation `∂ₜ ρ + ∇·j = 0` (EL-05.5)
is the covariant equation `∂_μ J^μ = 0` (EL-52.7). For a smooth compactly supported current that
sources a smooth Maxwell solution in three dimensions, EL-05.5 and EL-52.3 then put its retarded
potential in Lorenz gauge with no further hypothesis (EL-52.8).
-/

section ContinuityBridge

open Electromagnetism Minkowski SpaceTime Time Space
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- The (t, x) continuity equation for a differentiable Lorentz current, in any units `c`, is the
covariant continuity equation `∂_μ J^μ = 0`. -/
theorem covariant_continuity_of_timeSpace {d : ℕ} (c : SpeedOfLight)
    (J : LorentzCurrentDensity d) (hJ : Differentiable ℝ J)
    (hCont : ∀ (t : Time) (x : Space d),
      ∂ₜ (fun t => J.chargeDensity c t x) t + (∇ ⬝ J.currentDensity c t) x = 0)
    (x : SpaceTime d) : ∑ μ, ∂_ μ (fun y => J y μ) x = 0 := by
  have hJμ : ∀ μ, Differentiable ℝ (fun y => J y μ) := fun μ =>
    (Lorentz.Vector.coordCLM μ).differentiable.comp hJ
  set t := (toTimeAndSpace c x).1
  set y := (toTimeAndSpace c x).2
  have hF : Differentiable ℝ (fun s : Time => J ((toTimeAndSpace c).symm (s, y)) (Sum.inl 0)) :=
    (hJμ (Sum.inl 0)).comp ((toTimeAndSpace c).symm.differentiable.comp
      ((differentiable_id).prodMk (differentiable_const y)))
  have h0 : ∂_ (Sum.inl 0) (fun y => J y (Sum.inl 0)) x =
      ∂ₜ (fun t => J.chargeDensity c t y) t := by
    rw [SpaceTime.deriv_sum_inl c _ (hJμ _) x]
    change (1 / (c : ℝ)) • ∂ₜ (fun s => J ((toTimeAndSpace c).symm (s, y)) (Sum.inl 0)) t =
      ∂ₜ (fun s => (1 / (c : ℝ)) * J ((toTimeAndSpace c).symm (s, y)) (Sum.inl 0)) t
    rw [Time.deriv_eq, Time.deriv_eq, fderiv_const_mul (hF t)]
    rfl
  have hi : ∀ i, ∂_ (Sum.inr i) (fun y => J y (Sum.inr i)) x =
      ∂[i] (fun y' => J.currentDensity c t y' i) y := by
    intro i
    rw [SpaceTime.deriv_sum_inr c _ (hJμ _) x i]
    rfl
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, h0]
  simp only [hi]
  exact hCont t y

/-- **Retarded potentials of a Maxwell source are in Lorenz gauge.** In three dimensions, if a
smooth compactly supported current `J₄` sources a smooth Maxwell solution `V` (`IsExtrema`), its
retarded potential satisfies the Lorenz condition: the continuity equation is derived (EL-05.5)
rather than assumed. -/
theorem retardedPotential_lorenz_of_isExtrema {𝓕 : FreeSpace} (V : ElectromagneticPotential 3)
    (J₄ : LorentzCurrentDensity 3) (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J₄)
    (hJc : HasCompactSupport J₄) (hMax : ElectromagneticPotential.IsExtrema 𝓕 V J₄)
    (x : SpaceTime 3) :
    ∑ μ, ∂_ μ (fun y => retardedPotential J₄ hJ hJc y μ) x = 0 :=
  retardedPotential_lorenz J₄ hJ hJc
    (covariant_continuity_of_timeSpace 𝓕.c J₄ (hJ.differentiable (by simp))
      fun t y => ThreeDimension.continuityEquation V J₄ t y hMax hV hJ) x

end Coelestis.Electromagnetism

end ContinuityBridge
