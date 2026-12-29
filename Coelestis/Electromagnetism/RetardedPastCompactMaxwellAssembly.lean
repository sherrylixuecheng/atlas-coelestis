import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.GreenOperators
import Physlib.Electromagnetism.Kinematics.EMPotential
import Physlib.Electromagnetism.Dynamics.CurrentDensity

/-!
# EL-08 · Retarded Lorenz-gauge potentials for past-compact currents

In flat Minkowski spacetime with light speed one and the electromagnetic
coupling absorbed into the four-current, a smooth conserved current with
past-compact support has a smooth retarded potential. Each coordinate solves
the sourced wave equation, its support lies in the causal future of the
current, and the potential satisfies the Lorenz condition. Uniqueness holds
among smooth potentials with past-compact coordinate supports.

The construction uses the localized scalar retarded Green operator.
The divergence satisfies the homogeneous wave equation by current
conservation and vanishes by past-compact uniqueness.
Catalogue id: EL-08.
-/

set_option autoImplicit false

open Electromagnetism Minkowski KleinGordon.Spacetime GreenOperator WaveEquation SpaceTime
  minkowskiMatrix
open scoped ContDiff

namespace Coelestis.Electromagnetism

private lemma derivative_commutes_wave {d : ℕ} (μ : Fin 1 ⊕ Fin d) (u : smoothFields d ℝ) :
    smoothDerivative μ (KleinGordon.Spacetime.operator 0 u) =
      KleinGordon.Spacetime.operator 0 (smoothDerivative μ u) := by
  have hDeriv (ν : Fin 1 ⊕ Fin d) :
      Commute (smoothDerivative (V := ℝ) (d := d) μ) (smoothDerivative ν) := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact SpaceTime.deriv_commute μ ν f.val ((smoothFields_contDiff f).of_le (by simp))
  have hOp : Commute (smoothDerivative (V := ℝ) (d := d) μ)
      (KleinGordon.Spacetime.operator 0) := by
    unfold KleinGordon.Spacetime.operator smoothWaveOperator
    refine Commute.add_right (Commute.sum_right _ _ _ fun ν _ => ?_) ?_
    · exact ((hDeriv ν).mul_right (hDeriv ν)).smul_right _
    · exact (Commute.one_right _).smul_right _
  exact LinearMap.congr_fun hOp u

private lemma operator_zero_coe {d : ℕ} (u : smoothFields d ℝ) :
    (KleinGordon.Spacetime.operator 0 u : SpaceTime d → ℝ) =
      ∑ ν, (η ν ν : ℝ) • ∂_ ν (∂_ ν (u : SpaceTime d → ℝ)) := by
  simpa [KleinGordon.Spacetime.operator] using smoothWaveOperator_coe u

/-- A smooth conserved past-compact four-current has a causal retarded
potential in Lorenz gauge, unique among smooth past-compact solutions of the
component wave equations. -/
theorem retarded_pastCompact_maxwell {d : ℕ} (J : LorentzCurrentDensity d)
    (hJ : ContDiff ℝ ∞ J) (hJPC : (causalRelation d).IsPastCompact (tsupport J))
    (hConserved : ∀ x, ∑ μ, ∂_ μ (fun y => J y μ) x = 0) :
    ∃ A : ElectromagneticPotential d,
      ContDiff ℝ ∞ A ∧
      (∀ μ, (∑ ν, (η ν ν : ℝ) • ∂_ ν (∂_ ν (fun x => A x μ))) = fun x => J x μ) ∧
      (∀ μ, tsupport (fun x => A x μ) ⊆ (causalRelation d).causalFuture (tsupport J)) ∧
      (∀ x, ∑ μ, ∂_ μ (fun y => A y μ) x = 0) ∧
      ∀ B : ElectromagneticPotential d, ContDiff ℝ ∞ B →
        (∀ μ, (causalRelation d).IsPastCompact (tsupport (fun x => B x μ))) →
        (∀ μ, (∑ ν, (η ν ν : ℝ) • ∂_ ν (∂_ ν (fun x => B x μ))) = fun x => J x μ) →
        B = A := by
  let P := equation (d := d) (V := ℝ) 0
  let L := Minkowski.smoothPastLocalization P
  let G := realRetardedGreenOperator (d := d) 0
  let j (μ : Fin 1 ⊕ Fin d) : smoothFields d ℝ :=
    ⟨fun x => J x μ, (Lorentz.Vector.coordCLM μ).contDiff.comp hJ⟩
  have hjSupport (μ : Fin 1 ⊕ Fin d) : tsupport (j μ : SpaceTime d → ℝ) ⊆ tsupport J :=
    tsupport_comp_subset (g := fun v : Lorentz.Vector d => v μ) rfl J
  let f (μ : Fin 1 ⊕ Fin d) : P.pastCompactFields (causalRelation d) :=
    ⟨j μ, CausalRelation.IsPastCompact.mono _ hJPC (isClosed_tsupport _) (hjSupport μ)⟩
  let a (μ : Fin 1 ⊕ Fin d) : smoothFields d ℝ := L.retardedSection G (f μ)
  have haWave (μ : Fin 1 ⊕ Fin d) : KleinGordon.Spacetime.operator 0 (a μ) = j μ :=
    L.retardedSection_solves G (f μ)
  have haSupport (μ : Fin 1 ⊕ Fin d) :
      tsupport (a μ : SpaceTime d → ℝ) ⊆ (causalRelation d).causalFuture (tsupport J) :=
    (L.retardedSection_support G (f μ)).trans ((causalRelation d).causalFuture_mono (hjSupport μ))
  let A : ElectromagneticPotential d := ⟨fun x => ⟨fun μ => (a μ : SpaceTime d → ℝ) x⟩⟩
  have hA : ContDiff ℝ ∞ A := by
    change ContDiff ℝ ∞ (fun x => (A x : Lorentz.Vector d))
    exact (Lorentz.Vector.contDiff_apply _).1 (fun μ => smoothFields_contDiff (a μ))
  have hAWave (μ : Fin 1 ⊕ Fin d) :
      (∑ ν, (η ν ν : ℝ) • ∂_ ν (∂_ ν (fun x => A x μ))) = fun x => J x μ := by
    change (∑ ν, (η ν ν : ℝ) • ∂_ ν (∂_ ν (a μ : SpaceTime d → ℝ))) =
      (j μ : SpaceTime d → ℝ)
    rw [← operator_zero_coe, haWave]
  refine ⟨A, hA, hAWave, haSupport, ?_, ?_⟩
  · let D : smoothFields d ℝ := ∑ μ, smoothDerivative μ (a μ)
    have hDWave : KleinGordon.Spacetime.operator 0 D = 0 := by
      simp only [D, map_sum, ← derivative_commutes_wave, haWave]
      apply Subtype.ext
      funext x
      simp only [Submodule.coe_sum, Finset.sum_apply, smoothDerivative_coe, ZeroMemClass.coe_zero,
        Pi.zero_apply]
      exact hConserved x
    have hDSupport : tsupport (D : SpaceTime d → ℝ) ⊆
        (causalRelation d).causalFuture (tsupport J) := by
      simp only [D, Submodule.coe_sum]
      apply smoothField_support_sum
      intro μ _
      exact (smoothDerivative_support μ (a μ)).trans (haSupport μ)
    have hDPC : D ∈ P.pastCompactFields (causalRelation d) :=
      CausalRelation.IsPastCompact.mono _
        (CausalRelation.IsPastCompact.causalFuture _ (hasCompactCausalDiamonds d) hJPC)
        (isClosed_tsupport _) hDSupport
    have hDZero : D = 0 := L.pastCompact_unique G hDPC (Submodule.zero_mem _) (by
      change KleinGordon.Spacetime.operator 0 D = KleinGordon.Spacetime.operator 0 0
      rw [hDWave, map_zero])
    intro x
    have hx := congrArg (fun u : smoothFields d ℝ => (u : SpaceTime d → ℝ) x) hDZero
    simpa only [D, Submodule.coe_sum, Finset.sum_apply, smoothDerivative_coe,
      ZeroMemClass.coe_zero, Pi.zero_apply, A] using hx
  · intro B hB hBPC hBWave
    ext x μ
    let b : smoothFields d ℝ := ⟨fun y => B y μ, (Lorentz.Vector.coordCLM μ).contDiff.comp hB⟩
    have hSame : P.operator b = P.operator (a μ) := by
      change KleinGordon.Spacetime.operator 0 b = KleinGordon.Spacetime.operator 0 (a μ)
      apply Subtype.ext
      rw [operator_zero_coe, operator_zero_coe]
      exact (hBWave μ).trans (hAWave μ).symm
    have hba := L.pastCompact_unique G (u := b) (hBPC μ)
      (L.retardedSection_mem_pastCompactFields G (hasCompactCausalDiamonds d) (f μ)) hSame
    exact congrArg (fun u : smoothFields d ℝ => (u : SpaceTime d → ℝ) x) hba

end Coelestis.Electromagnetism
