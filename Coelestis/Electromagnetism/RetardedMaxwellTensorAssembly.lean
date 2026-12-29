import Coelestis.Electromagnetism.RetardedMaxwellFieldAssembly

/-!
# EL-08 · Existence and uniqueness of the retarded Maxwell tensor

In flat Minkowski spacetime with unit light speed, a smooth conserved
four-current with past-compact support gives a retarded electromagnetic
field tensor. Its components satisfy the sourced divergence equation with
the permeability `μ₀`, and the raised cyclic equation follows from the
antisymmetric gradient of the smooth retarded potential.

Uniqueness compares native tensors with smooth, past-compact components
satisfying antisymmetry and both Maxwell equations. The difference has
homogeneous divergence and cyclic equations. Commuting mixed derivatives
shows that each component of the difference solves a homogeneous scalar
wave equation, and past-compact uniqueness forces it to vanish.
Catalogue id: EL-08.
-/

set_option autoImplicit false

open Electromagnetism ElectromagneticPotential Minkowski KleinGordon.Spacetime GreenOperator
  WaveEquation SpaceTime minkowskiMatrix realLorentzTensor TensorSpecies Tensor TensorProduct
  Tensorial
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- The `(μ, ν)` raised component of a Physlib electromagnetic tensor. -/
noncomputable def maxwellTensorComponent {d : ℕ}
    (F : SpaceTime d → Lorentz.Vector d ⊗[ℝ] Lorentz.Vector d) (μ ν : Fin 1 ⊕ Fin d) :
    SpaceTime d → ℝ := fun x => toScalar {F x | [μ] [ν]}ᵀ

private lemma smooth_partial_commute {d : ℕ} (μ ν : Fin 1 ⊕ Fin d) (u : smoothFields d ℝ) :
    smoothDerivative μ (smoothDerivative ν u) = smoothDerivative ν (smoothDerivative μ u) :=
  Subtype.ext (SpaceTime.deriv_commute μ ν u.val ((smoothFields_contDiff u).of_le (by simp)))

private lemma pastCompact_homogeneous_tensor_zero {d : ℕ}
    (u : (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → smoothFields d ℝ)
    (hPC : ∀ μ ν, (causalRelation d).IsPastCompact (tsupport (u μ ν : SpaceTime d → ℝ)))
    (hSkew : ∀ μ ν, u μ ν = -u ν μ)
    (hDiv : ∀ ν, ∑ κ, smoothDerivative κ (u κ ν) = 0)
    (hCyclic : ∀ κ μ ν, (η κ κ : ℝ) • smoothDerivative κ (u μ ν) +
      (η μ μ : ℝ) • smoothDerivative μ (u ν κ) +
      (η ν ν : ℝ) • smoothDerivative ν (u κ μ) = 0) (μ ν : Fin 1 ⊕ Fin d) :
    u μ ν = 0 := by
  have hTerm (κ : Fin 1 ⊕ Fin d) :
      (η κ κ : ℝ) • smoothDerivative κ (smoothDerivative κ (u μ ν)) =
        (η μ μ : ℝ) • smoothDerivative μ (smoothDerivative κ (u κ ν)) -
        (η ν ν : ℝ) • smoothDerivative ν (smoothDerivative κ (u κ μ)) := by
    have h := congrArg (smoothDerivative κ) (hCyclic κ μ ν)
    simp only [map_add, map_smul, map_zero, smooth_partial_commute κ μ (u ν κ),
      smooth_partial_commute κ ν (u κ μ)] at h
    rw [hSkew ν κ, map_neg, map_neg, smul_neg] at h
    calc
      _ = ((η κ κ : ℝ) • smoothDerivative κ (smoothDerivative κ (u μ ν)) +
        -((η μ μ : ℝ) • smoothDerivative μ (smoothDerivative κ (u κ ν))) +
        (η ν ν : ℝ) • smoothDerivative ν (smoothDerivative κ (u κ μ))) +
        (η μ μ : ℝ) • smoothDerivative μ (smoothDerivative κ (u κ ν)) -
        (η ν ν : ℝ) • smoothDerivative ν (smoothDerivative κ (u κ μ)) := by abel
      _ = _ := by rw [h, zero_add]
  have hWave : smoothWaveOperator (u μ ν) = 0 := by
    simp only [smoothWaveOperator, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      hTerm, Finset.sum_sub_distrib, ← Finset.smul_sum, ← map_sum, hDiv, map_zero,
      smul_zero, sub_self]
  let P := equation (d := d) (V := ℝ) 0
  refine (Minkowski.smoothPastLocalization P).pastCompact_unique
    (realRetardedGreenOperator (d := d) 0) (hPC μ ν) (Submodule.zero_mem _) ?_
  change KleinGordon.Spacetime.operator 0 (u μ ν) = KleinGordon.Spacetime.operator 0 0
  simp [KleinGordon.Spacetime.operator, hWave]

private lemma potential_tensor_component {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A) (μ ν : Fin 1 ⊕ Fin d) :
    maxwellTensorComponent A.toFieldStrength μ ν =
      (η μ μ : ℝ) • ∂_ μ (fun x => A x ν) - (η ν ν : ℝ) • ∂_ ν (fun x => A x μ) := by
  funext x
  rw [maxwellTensorComponent, toFieldStrength_eval_apply_eq_single,
    SpaceTime.deriv_apply_eq μ ν A.val (hA.differentiable (by simp)),
    SpaceTime.deriv_apply_eq ν μ A.val (hA.differentiable (by simp))]
  rfl

private lemma potential_tensor_cyclic {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A) (κ μ ν : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
    η κ κ * ∂_ κ (maxwellTensorComponent A.toFieldStrength μ ν) x +
      η μ μ * ∂_ μ (maxwellTensorComponent A.toFieldStrength ν κ) x +
      η ν ν * ∂_ ν (maxwellTensorComponent A.toFieldStrength κ μ) x = 0 := by
  have hComp (i : Fin 1 ⊕ Fin d) : ContDiff ℝ 2 (fun y => A y i) :=
    ((Lorentz.Vector.coordCLM i).contDiff.comp hA).of_le (by simp)
  have hD (i j : Fin 1 ⊕ Fin d) : Differentiable ℝ (∂_ i (fun y => A y j)) :=
    SpaceTime.differentiable_deriv i _ (hComp j)
  have hTerm (i j k : Fin 1 ⊕ Fin d) :
      ∂_ i (maxwellTensorComponent A.toFieldStrength j k) x =
        η j j * ∂_ i (∂_ j (fun y => A y k)) x -
        η k k * ∂_ i (∂_ k (fun y => A y j)) x := by
    rw [potential_tensor_component A hA, SpaceTime.deriv_eq,
      fderiv_sub ((hD j k x).const_smul _) ((hD k j x).const_smul _),
      fderiv_const_smul (hD j k x), fderiv_const_smul (hD k j x)]
    rfl
  simp only [hTerm]
  rw [SpaceTime.deriv_commute κ μ _ (hComp ν), SpaceTime.deriv_commute κ ν _ (hComp μ),
    SpaceTime.deriv_commute μ ν _ (hComp κ)]
  ring

private lemma potential_tensor_support {d : ℕ} (A : ElectromagneticPotential d)
    (hA : ContDiff ℝ ∞ A) (S : Set (SpaceTime d))
    (hASupport : ∀ i, tsupport (fun x => A x i) ⊆ S) (μ ν : Fin 1 ⊕ Fin d) :
    tsupport (maxwellTensorComponent A.toFieldStrength μ ν) ⊆ S := by
  let a (i : Fin 1 ⊕ Fin d) : smoothFields d ℝ :=
    ⟨fun x => A x i, (Lorentz.Vector.coordCLM i).contDiff.comp hA⟩
  have hLocal (i j : Fin 1 ⊕ Fin d) : tsupport ((η i i : ℝ) • ∂_ i (fun x => A x j)) ⊆ S := by
    have hS : ((η i i : ℝ) • ∂_ i (fun x => A x j)) =
        fun x => (η i i : ℝ) • (smoothDerivative i (a j) : SpaceTime d → ℝ) x := by
      funext x
      rfl
    rw [hS]
    exact (tsupport_smul_subset_right (fun _ => (η i i : ℝ)) _).trans
      ((smoothDerivative_support i (a j)).trans (hASupport j))
  rw [potential_tensor_component A hA]
  exact (tsupport_sub _ _).trans (Set.union_subset (hLocal μ ν) (hLocal ν μ))

private lemma tensor_eq_of_components_eq {d : ℕ}
    (G F : SpaceTime d → Lorentz.Vector d ⊗[ℝ] Lorentz.Vector d)
    (hEq : ∀ μ ν x, maxwellTensorComponent G μ ν x = maxwellTensorComponent F μ ν x) :
    G = F := by
  funext x
  have hExpansion (T : Lorentz.Vector d ⊗[ℝ] Lorentz.Vector d) :
      T = ∑ μ, ∑ ν, maxwellTensorComponent (fun _ => T) μ ν x •
        Lorentz.Vector.basis μ ⊗ₜ[ℝ] Lorentz.Vector.basis ν :=
    prod_eq_sum_eval Lorentz.Vector.basis_eq_map_tensor_basis
      Lorentz.Vector.basis_eq_map_tensor_basis T
  rw [hExpansion (G x), hExpansion (F x)]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  exact congrArg (fun a : ℝ => a • Lorentz.Vector.basis μ ⊗ₜ[ℝ] Lorentz.Vector.basis ν)
    (hEq μ ν x)

private lemma pastCompact_maxwell_tensor_unique {d : ℕ}
    (G F : SpaceTime d → Lorentz.Vector d ⊗[ℝ] Lorentz.Vector d)
    (hGSmooth : ∀ μ ν, ContDiff ℝ ∞ (maxwellTensorComponent G μ ν))
    (hFSmooth : ∀ μ ν, ContDiff ℝ ∞ (maxwellTensorComponent F μ ν))
    (hGSkew : ∀ μ ν x, maxwellTensorComponent G μ ν x = -maxwellTensorComponent G ν μ x)
    (hFSkew : ∀ μ ν x, maxwellTensorComponent F μ ν x = -maxwellTensorComponent F ν μ x)
    (hGPC : ∀ μ ν, (causalRelation d).IsPastCompact (tsupport (maxwellTensorComponent G μ ν)))
    (hFPC : ∀ μ ν, (causalRelation d).IsPastCompact (tsupport (maxwellTensorComponent F μ ν)))
    (hEqualDiv : ∀ ν x, (∑ μ, ∂_ μ (maxwellTensorComponent G μ ν) x) =
      ∑ μ, ∂_ μ (maxwellTensorComponent F μ ν) x)
    (hGCyclic : ∀ κ μ ν x, η κ κ * ∂_ κ (maxwellTensorComponent G μ ν) x +
      η μ μ * ∂_ μ (maxwellTensorComponent G ν κ) x +
      η ν ν * ∂_ ν (maxwellTensorComponent G κ μ) x = 0)
    (hFCyclic : ∀ κ μ ν x, η κ κ * ∂_ κ (maxwellTensorComponent F μ ν) x +
      η μ μ * ∂_ μ (maxwellTensorComponent F ν κ) x +
      η ν ν * ∂_ ν (maxwellTensorComponent F κ μ) x = 0) : G = F := by
  let f (μ ν : Fin 1 ⊕ Fin d) : smoothFields d ℝ :=
    ⟨maxwellTensorComponent F μ ν, hFSmooth μ ν⟩
  let g (μ ν : Fin 1 ⊕ Fin d) : smoothFields d ℝ :=
    ⟨maxwellTensorComponent G μ ν, hGSmooth μ ν⟩
  let u (μ ν : Fin 1 ⊕ Fin d) : smoothFields d ℝ := g μ ν - f μ ν
  have hPC (μ ν : Fin 1 ⊕ Fin d) : (causalRelation d).IsPastCompact
      (tsupport (u μ ν : SpaceTime d → ℝ)) := by
    let P := equation (d := d) (V := ℝ) 0
    exact (P.pastCompactFields (causalRelation d)).sub_mem (hGPC μ ν) (hFPC μ ν)
  have hSkew (μ ν : Fin 1 ⊕ Fin d) : u μ ν = -u ν μ := by
    apply Subtype.ext
    funext x
    change maxwellTensorComponent G μ ν x - maxwellTensorComponent F μ ν x =
      -(maxwellTensorComponent G ν μ x - maxwellTensorComponent F ν μ x)
    rw [hGSkew μ ν x, hFSkew μ ν x]
    ring
  have hDiv (ν : Fin 1 ⊕ Fin d) : ∑ κ, smoothDerivative κ (u κ ν) = 0 := by
    apply Subtype.ext
    funext x
    simp only [u, map_sub, Finset.sum_sub_distrib, Submodule.coe_sub, Submodule.coe_sum,
      Pi.sub_apply, Finset.sum_apply, smoothDerivative_coe, f, g, ZeroMemClass.coe_zero,
      Pi.zero_apply]
    exact sub_eq_zero.mpr (hEqualDiv ν x)
  have hCyclic (κ μ ν : Fin 1 ⊕ Fin d) :
      (η κ κ : ℝ) • smoothDerivative κ (u μ ν) +
      (η μ μ : ℝ) • smoothDerivative μ (u ν κ) +
      (η ν ν : ℝ) • smoothDerivative ν (u κ μ) = 0 := by
    apply Subtype.ext
    funext x
    simp only [u, map_sub, smul_sub, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smoothDerivative_coe, f, g,
      ZeroMemClass.coe_zero, Pi.zero_apply]
    linarith [hGCyclic κ μ ν x, hFCyclic κ μ ν x]
  apply tensor_eq_of_components_eq G F
  intro μ ν x
  have h := congrArg (fun h : smoothFields d ℝ => (h : SpaceTime d → ℝ) x)
    (pastCompact_homogeneous_tensor_zero u hPC hSkew hDiv hCyclic μ ν)
  change maxwellTensorComponent G μ ν x - maxwellTensorComponent F μ ν x = 0 at h
  exact sub_eq_zero.mp h

/-- A conserved past-compact current has a retarded Maxwell tensor. Any
smooth past-compact skew tensor that solves the same sourced divergence
equation and the homogeneous cyclic equation equals it. -/
theorem retarded_maxwell_tensor_exists_unique {d : ℕ} (𝓕 : FreeSpace)
    (J : LorentzCurrentDensity d) (hJ : ContDiff ℝ ∞ J)
    (hJPC : (causalRelation d).IsPastCompact (tsupport J))
    (hConserved : ∀ x, ∑ μ, ∂_ μ (fun y => J y μ) x = 0) :
    ∃ F : SpaceTime d → Lorentz.Vector d ⊗[ℝ] Lorentz.Vector d,
      (∀ μ ν, ContDiff ℝ ∞ (maxwellTensorComponent F μ ν)) ∧
      (∀ μ ν x, maxwellTensorComponent F μ ν x = -maxwellTensorComponent F ν μ x) ∧
      (∀ μ ν, tsupport (maxwellTensorComponent F μ ν) ⊆
        (causalRelation d).causalFuture (tsupport J)) ∧
      (∀ ν x, ∑ μ, ∂_ μ (maxwellTensorComponent F μ ν) x = 𝓕.μ₀ * J x ν) ∧
      (∀ κ μ ν x, η κ κ * ∂_ κ (maxwellTensorComponent F μ ν) x +
        η μ μ * ∂_ μ (maxwellTensorComponent F ν κ) x +
        η ν ν * ∂_ ν (maxwellTensorComponent F κ μ) x = 0) ∧
      ∀ G : SpaceTime d → Lorentz.Vector d ⊗[ℝ] Lorentz.Vector d,
        (∀ μ ν, ContDiff ℝ ∞ (maxwellTensorComponent G μ ν)) →
        (∀ μ ν x, maxwellTensorComponent G μ ν x = -maxwellTensorComponent G ν μ x) →
        (∀ μ ν, (causalRelation d).IsPastCompact (tsupport (maxwellTensorComponent G μ ν))) →
        (∀ ν x, ∑ μ, ∂_ μ (maxwellTensorComponent G μ ν) x = 𝓕.μ₀ * J x ν) →
        (∀ κ μ ν x, η κ κ * ∂_ κ (maxwellTensorComponent G μ ν) x +
          η μ μ * ∂_ μ (maxwellTensorComponent G ν κ) x +
          η ν ν * ∂_ ν (maxwellTensorComponent G κ μ) x = 0) →
        G = F := by
  obtain ⟨A, hA, hMaxwell, hASupport, _, _⟩ :=
    retarded_maxwell_field_exists_unique 𝓕 J hJ hJPC hConserved
  let F := A.toFieldStrength
  have hFSmooth (μ ν : Fin 1 ⊕ Fin d) : ContDiff ℝ ∞ (maxwellTensorComponent F μ ν) :=
    toFieldStrength_eval_contDiff (by simpa using hA)
  have hFSkew (μ ν : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
      maxwellTensorComponent F μ ν x = -maxwellTensorComponent F ν μ x :=
    toFieldStrength_eval_antisymm A x μ ν
  have hFSupport := potential_tensor_support A hA ((causalRelation d).causalFuture (tsupport J)) hASupport
  have hFDiv (ν : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
      ∑ μ, ∂_ μ (maxwellTensorComponent F μ ν) x = 𝓕.μ₀ * J x ν :=
    (isExtrema_iff_toFieldStrength_eval A hA J hJ).1 hMaxwell x ν
  have hFCyclic (κ μ ν : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
      η κ κ * ∂_ κ (maxwellTensorComponent F μ ν) x +
      η μ μ * ∂_ μ (maxwellTensorComponent F ν κ) x +
      η ν ν * ∂_ ν (maxwellTensorComponent F κ μ) x = 0 :=
    potential_tensor_cyclic A hA κ μ ν x
  refine ⟨F, hFSmooth, hFSkew, hFSupport, hFDiv, hFCyclic, ?_⟩
  intro G hGSmooth hGSkew hGPC hGDiv hGCyclic
  have hFPC (μ ν : Fin 1 ⊕ Fin d) : (causalRelation d).IsPastCompact
      (tsupport (maxwellTensorComponent F μ ν)) :=
    CausalRelation.IsPastCompact.mono _
      (CausalRelation.IsPastCompact.causalFuture _ (hasCompactCausalDiamonds d) hJPC)
      (isClosed_tsupport _) (hFSupport μ ν)
  exact pastCompact_maxwell_tensor_unique G F hGSmooth hFSmooth hGSkew hFSkew hGPC hFPC
    (fun ν x => (hGDiv ν x).trans (hFDiv ν x).symm) hGCyclic hFCyclic

end Coelestis.Electromagnetism
