import Coelestis.Electromagnetism.RetardedMaxwellFieldAssembly
import Mathlib.Tactic

/-! # EL-08 · An affine Lorenz potential with a constant nonzero field -/

set_option autoImplicit false

open Coelestis.Electromagnetism Electromagnetism ElectromagneticPotential SpaceTime
  minkowskiMatrix realLorentzTensor TensorSpecies Tensor
open scoped ContDiff

private def unitSpace : FreeSpace := ⟨1, 1, by norm_num, by norm_num⟩

private noncomputable def affinePotential : ElectromagneticPotential 1 :=
  ⟨fun x => x (Sum.inl 0) • Lorentz.Vector.basis (Sum.inr 0)⟩

private lemma affine_component (x : SpaceTime 1) (μ : Fin 1 ⊕ Fin 1) :
    affinePotential x μ = if μ = Sum.inr 0 then x (Sum.inl 0) else 0 := by
  simp [affinePotential, Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply, eq_comm, mul_ite]

private lemma affine_component_deriv (μ ν : Fin 1 ⊕ Fin 1) :
    ∂_ μ (fun x => affinePotential x ν) =
      fun _ => if ν = Sum.inr 0 ∧ μ = Sum.inl 0 then 1 else 0 := by
  simp only [affine_component]
  by_cases hν : ν = Sum.inr 0
  · simp only [hν, if_true, true_and, SpaceTime.deriv_coord]
    funext x
    by_cases hμ : μ = Sum.inl 0 <;> simp [hμ]
  · funext x
    simp [hν, SpaceTime.deriv_const]

/-- The affine spatial potential solves the vacuum Maxwell equation in Lorenz
gauge. Its actual mixed time/spatial field-strength component is one. -/
example : IsExtrema unitSpace affinePotential (0 : LorentzCurrentDensity 1) ∧
    toScalar {affinePotential.toFieldStrength 0 | [Sum.inl 0] [Sum.inr 0]}ᵀ = 1 := by
  have hA : ContDiff ℝ ∞ affinePotential :=
    (Lorentz.Vector.coordCLM (Sum.inl 0)).contDiff.smul contDiff_const
  have hJ : ContDiff ℝ ∞ (0 : LorentzCurrentDensity 1) := contDiff_const
  have hLorenz (x : SpaceTime 1) : ∑ μ, ∂_ μ (fun y => affinePotential y μ) x = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [affine_component_deriv]
  refine ⟨(lorenz_isExtrema_iff_wave unitSpace _ _ hA hJ hLorenz).2 ?_, ?_⟩
  · intro ν
    funext x
    simp [affine_component_deriv, SpaceTime.deriv_const]
  · rw [toFieldStrength_eval_apply_eq_single, SpaceTime.deriv_apply_eq (Sum.inl 0) (Sum.inr 0)
      affinePotential.val (hA.differentiable (by simp)), SpaceTime.deriv_apply_eq (Sum.inr 0)
      (Sum.inl 0) affinePotential.val (hA.differentiable (by simp))]
    change η (Sum.inl 0) (Sum.inl 0) * ∂_ (Sum.inl 0) (fun x => affinePotential x (Sum.inr 0)) 0 -
      η (Sum.inr 0) (Sum.inr 0) * ∂_ (Sum.inr 0) (fun x => affinePotential x (Sum.inl 0)) 0 = 1
    simp [affine_component_deriv, minkowskiMatrix.inl_0_inl_0]
