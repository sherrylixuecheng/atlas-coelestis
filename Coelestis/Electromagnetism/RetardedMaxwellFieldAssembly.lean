import Coelestis.Electromagnetism.LorenzGaugeResidualAssembly
import Coelestis.Electromagnetism.RetardedPastCompactMaxwellAssembly
import Physlib.Electromagnetism.Dynamics.IsExtrema

/-!
# EL-08 · The sourced Maxwell field of retarded Lorenz-gauge potentials

For a smooth conserved four-current on flat Minkowski spacetime with
past-compact support, the causal Lorenz-gauge potential solves Physlib's
sourced Maxwell equation `∂_μ F^{μν} = μ₀ J^ν`. The wave operator uses
the Minkowski time coordinate with light speed one. The permeability
`μ₀` appears explicitly in the normalized wave source.

The divergence of the actual antisymmetric field-strength tensor is the
wave operator minus the raised derivative of the potential divergence.
For any competing smooth Maxwell potential with past-compact coordinate
supports, a retarded scalar correction puts it in Lorenz gauge and
preserves its field strength. Scalar wave uniqueness then identifies
the two field strengths without requiring the competing potential to
be in any prescribed gauge.

Catalogue id: EL-08.
-/

set_option autoImplicit false

open Electromagnetism ElectromagneticPotential Minkowski KleinGordon.Spacetime GreenOperator
  WaveEquation SpaceTime minkowskiMatrix realLorentzTensor TensorSpecies Tensor
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- In Lorenz gauge, Physlib's sourced Maxwell equation is equivalent to
the componentwise wave equation with source `μ₀ J`. -/
theorem lorenz_isExtrema_iff_wave {d : ℕ} (𝓕 : FreeSpace)
    (A : ElectromagneticPotential d) (J : LorentzCurrentDensity d)
    (hA : ContDiff ℝ ∞ A) (hJ : ContDiff ℝ ∞ J)
    (hLorenz : ∀ x, ∑ μ, ∂_ μ (fun y => A y μ) x = 0) :
    IsExtrema 𝓕 A J ↔
      ∀ ν, (∑ μ, (η μ μ : ℝ) • ∂_ μ (∂_ μ (fun x => A x ν))) = fun x => 𝓕.μ₀ * J x ν := by
  have hComp (μ : Fin 1 ⊕ Fin d) : ContDiff ℝ ∞ (fun x => A x μ) :=
    (Lorentz.Vector.coordCLM μ).contDiff.comp hA
  have hDeriv (μ ν : Fin 1 ⊕ Fin d) : Differentiable ℝ (∂_ μ (fun x => A x ν)) :=
    SpaceTime.differentiable_deriv μ _ ((hComp ν).of_le (by simp))
  have hFieldTerm (μ ν : Fin 1 ⊕ Fin d) :
      (fun x => toScalar {A.toFieldStrength x | [μ] [ν]}ᵀ) =
        fun x => η μ μ * ∂_ μ (fun y => A y ν) x - η ν ν * ∂_ ν (fun y => A y μ) x := by
    funext x
    rw [toFieldStrength_eval_apply_eq_single, SpaceTime.deriv_apply_eq μ ν A.val
      (hA.differentiable (by simp)), SpaceTime.deriv_apply_eq ν μ A.val
      (hA.differentiable (by simp))]
    rfl
  have hDerivative (μ ν : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
      ∂_ μ (fun y => toScalar {A.toFieldStrength y | [μ] [ν]}ᵀ) x =
        η μ μ * ∂_ μ (∂_ μ (fun y => A y ν)) x -
          η ν ν * ∂_ ν (∂_ μ (fun y => A y μ)) x := by
    rw [hFieldTerm, SpaceTime.deriv_eq, fderiv_fun_sub ((hDeriv μ ν x).const_mul _)
      ((hDeriv ν μ x).const_mul _), fderiv_const_mul (hDeriv μ ν x), fderiv_const_mul (hDeriv ν μ x)]
    change η μ μ * ∂_ μ (∂_ μ (fun y => A y ν)) x -
      η ν ν * ∂_ μ (∂_ ν (fun y => A y μ)) x = _
    rw [SpaceTime.deriv_commute μ ν _ ((hComp μ).of_le (by simp))]
  have hDiv (ν : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
      (∑ μ, ∂_ ν (∂_ μ (fun y => A y μ)) x) = 0 := by
    have hAt := congrArg (fun f : SpaceTime d → ℝ => ∂_ ν f x) (funext hLorenz)
    change ∂_ ν (fun y => ∑ μ, ∂_ μ (fun z => A z μ) y) x = ∂_ ν (fun _ => (0 : ℝ)) x at hAt
    rw [SpaceTime.deriv_zero, Pi.zero_apply, SpaceTime.deriv_eq,
      fderiv_fun_sum (fun μ _ => hDeriv μ μ x)] at hAt
    simpa only [_root_.sum_apply, SpaceTime.deriv_eq] using hAt
  have hReduction (ν : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
      (∑ μ, ∂_ μ (fun y => toScalar {A.toFieldStrength y | [μ] [ν]}ᵀ) x) =
        (∑ μ, (η μ μ : ℝ) • ∂_ μ (∂_ μ (fun y => A y ν))) x := by
    simp only [hDerivative, Finset.sum_sub_distrib, ← Finset.mul_sum, hDiv, mul_zero, sub_zero,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [isExtrema_iff_toFieldStrength_eval A hA J hJ]
  simp_rw [hReduction]
  exact ⟨fun h ν => funext (fun x => h x ν), fun h x ν => congrFun (h ν) x⟩

/-- Existence of a causal smooth Maxwell potential in Lorenz gauge and
uniqueness of its field strength within smooth Maxwell potentials with
past-compact coordinate supports. -/
theorem retarded_maxwell_field_exists_unique {d : ℕ} (𝓕 : FreeSpace)
    (J : LorentzCurrentDensity d) (hJ : ContDiff ℝ ∞ J)
    (hJPC : (causalRelation d).IsPastCompact (tsupport J))
    (hConserved : ∀ x, ∑ μ, ∂_ μ (fun y => J y μ) x = 0) :
    ∃ A : ElectromagneticPotential d,
      ContDiff ℝ ∞ A ∧ IsExtrema 𝓕 A J ∧
      (∀ μ, tsupport (fun x => A x μ) ⊆ (causalRelation d).causalFuture (tsupport J)) ∧
      (∀ x, ∑ μ, ∂_ μ (fun y => A y μ) x = 0) ∧
      ∀ B : ElectromagneticPotential d, ContDiff ℝ ∞ B →
        (∀ μ, (causalRelation d).IsPastCompact (tsupport (fun x => B x μ))) →
        IsExtrema 𝓕 B J → B.toFieldStrength = A.toFieldStrength := by
  let J' : LorentzCurrentDensity d := 𝓕.μ₀ • J
  have hJ'Smooth : ContDiff ℝ ∞ J' := contDiff_const.smul hJ
  have hJ'Supp : tsupport J' ⊆ tsupport J := tsupport_smul_subset_right (fun _ => 𝓕.μ₀) J
  have hJ'PC : (causalRelation d).IsPastCompact (tsupport J') :=
    CausalRelation.IsPastCompact.mono _ hJPC (isClosed_tsupport _) hJ'Supp
  have hJ'Comp (μ : Fin 1 ⊕ Fin d) :
      (fun x => J' x μ) = 𝓕.μ₀ • (fun x => J x μ) := by
    funext x
    simp [J', Lorentz.Vector.apply_smul]
  have hJ'CompMul (μ : Fin 1 ⊕ Fin d) : (fun x => J' x μ) = fun x => 𝓕.μ₀ * J x μ := by
    funext x
    exact congrFun (hJ'Comp μ) x
  have hJ'Conserved (x : SpaceTime d) : ∑ μ, ∂_ μ (fun y => J' y μ) x = 0 := by
    have hTerm (μ : Fin 1 ⊕ Fin d) :
        ∂_ μ (fun y => J' y μ) x = 𝓕.μ₀ * ∂_ μ (fun y => J y μ) x := by
      rw [hJ'Comp, SpaceTime.deriv_const_smul μ 𝓕.μ₀ (f := fun y => J y μ)
        ((Lorentz.Vector.coordCLM μ).differentiable.comp (hJ.differentiable (by simp)))]
      rfl
    simp only [hTerm, ← Finset.mul_sum, hConserved, mul_zero]
  obtain ⟨A, hA, hWave, hSupport, hLorenz, hUnique⟩ :=
    retarded_pastCompact_maxwell J' hJ'Smooth hJ'PC hJ'Conserved
  have hAExt : IsExtrema 𝓕 A J := by
    apply (lorenz_isExtrema_iff_wave 𝓕 A J hA hJ hLorenz).2
    intro ν
    exact (hWave ν).trans (hJ'CompMul ν)
  refine ⟨A, hA, hAExt, fun μ => (hSupport μ).trans
    ((causalRelation d).causalFuture_mono hJ'Supp), hLorenz, ?_⟩
  intro B hB hBPC hBExt
  let P := equation (d := d) (V := ℝ) 0
  let b (μ : Fin 1 ⊕ Fin d) : smoothFields d ℝ :=
    ⟨fun x => B x μ, (Lorentz.Vector.coordCLM μ).contDiff.comp hB⟩
  have hDerivPC (μ : Fin 1 ⊕ Fin d) (u : smoothFields d ℝ)
      (hu : u ∈ P.pastCompactFields (causalRelation d)) :
      smoothDerivative μ u ∈ P.pastCompactFields (causalRelation d) :=
    CausalRelation.IsPastCompact.mono _ hu (isClosed_tsupport _) (smoothDerivative_support μ u)
  have hDivPC : (causalRelation d).IsPastCompact
      (tsupport (fun x => ∑ μ, ∂_ μ (fun y => B y μ) x)) := by
    have hD : (∑ μ, smoothDerivative μ (b μ)) ∈ P.pastCompactFields (causalRelation d) :=
      Submodule.sum_mem _ (fun μ _ => hDerivPC μ (b μ) (hBPC μ))
    change (causalRelation d).IsPastCompact
      (tsupport ((∑ μ, smoothDerivative μ (b μ) : smoothFields d ℝ) : SpaceTime d → ℝ)) at hD
    have hDCoe : ((∑ μ, smoothDerivative μ (b μ) : smoothFields d ℝ) : SpaceTime d → ℝ) =
        fun x => ∑ μ, ∂_ μ (fun y => B y μ) x := by
      funext x
      simp only [Submodule.coe_sum, Finset.sum_apply, smoothDerivative_coe, b]
    rwa [hDCoe] at hD
  obtain ⟨χ, hχPC, _, hLorenzC, hField, _⟩ := lorenz_gauge_retarded_unique B hB hDivPC
  let C := gaugeTransform (χ : SpaceTime d → ℝ) B
  let c (μ : Fin 1 ⊕ Fin d) : smoothFields d ℝ := b μ + (η μ μ : ℝ) • smoothDerivative μ χ
  have hCComp (μ : Fin 1 ⊕ Fin d) : (fun x => C x μ) = (c μ : SpaceTime d → ℝ) := by
    funext x
    simp [C, c, b, gaugeTransform_apply, ofGradient_apply, Lorentz.Vector.apply_add]
  have hC : ContDiff ℝ ∞ C := by
    change ContDiff ℝ ∞ (fun x => (C x : Lorentz.Vector d))
    apply (Lorentz.Vector.contDiff_apply _).1
    intro μ
    rw [hCComp]
    exact smoothFields_contDiff (c μ)
  have hCPC (μ : Fin 1 ⊕ Fin d) : (causalRelation d).IsPastCompact (tsupport (fun x => C x μ)) := by
    rw [hCComp]
    exact (P.pastCompactFields (causalRelation d)).add_mem (hBPC μ)
      ((P.pastCompactFields (causalRelation d)).smul_mem _ (hDerivPC μ χ hχPC))
  have hCExt : IsExtrema 𝓕 C J := by
    rw [isExtrema_iff_toFieldStrength_eval C hC J hJ]
    simp_rw [show ∀ x, C.toFieldStrength x = B.toFieldStrength x from hField]
    exact (isExtrema_iff_toFieldStrength_eval B hB J hJ).1 hBExt
  have hCWave := (lorenz_isExtrema_iff_wave 𝓕 C J hC hJ hLorenzC).1 hCExt
  have hCA : C = A := hUnique C hC hCPC (fun ν => (hCWave ν).trans (hJ'CompMul ν).symm)
  funext x
  rw [← hCA]
  exact (hField x).symm

end Coelestis.Electromagnetism
