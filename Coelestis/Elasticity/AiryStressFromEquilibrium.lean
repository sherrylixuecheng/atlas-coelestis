import LeanSolid.Plane.Airy.Definitions
import LeanSolid.Math.Calculus.Theorems
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Basic

/-!
# EA-57 · Airy stress reconstructed from planar equilibrium

A symmetric C¹ in-plane stress tensor on an open convex subset of the Cartesian
plane with vanishing row divergences has a C³ Airy potential there. First
integrate the two rotated stress rows. Their primitives form a closed 1-form
by stress symmetry, and a second integration gives the potential. The stress
components agree with the existing LeanSolid Airy definitions. The theorem
uses classical local derivatives and includes the empty domain.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.Plane.Airy
open scoped Topology

local notation "V₂" => LeanSolid.Math.Vector 2

-- The coordinate Poincaré argument is adapted from PlaneDisplacementFromCompatibility.
/-- Coordinate projection `v ↦ v i` as a continuous linear form on the plane. -/
private noncomputable def coordProj (i : Fin 2) : V₂ →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private lemma coordProj_apply (i : Fin 2) (v : V₂) :
    coordProj i v = v i := rfl

/-- The 1-form `g₀ dx + g₁ dy`. -/
private noncomputable def coordForm (g₀ g₁ : V₂ → ℝ)
    (a : V₂) : V₂ →L[ℝ] ℝ :=
  g₀ a • coordProj 0 + g₁ a • coordProj 1

/-- A derivative in direction `v` is the combination of the two partial derivatives. -/
private lemma fderiv_apply_eq {f : V₂ → ℝ} (a v : V₂) :
    fderiv ℝ f a v = v 0 * partialDeriv f 0 a + v 1 * partialDeriv f 1 a := by
  have hv : v = v 0 • (Pi.single 0 1 : V₂) +
      v 1 • (Pi.single 1 1 : V₂) := by
    funext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, partialDeriv]

private lemma differentiableAt_of_contDiffOn {Ω : Set (V₂)}
    (hOpen : IsOpen Ω) {f : V₂ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ k f Ω) {a : V₂} (ha : a ∈ Ω) :
    DifferentiableAt ℝ f a := by
  have h1 : (1 : WithTop ℕ∞) ≤ k := mod_cast hk
  exact ((hf.of_le h1).differentiableOn one_ne_zero a ha).differentiableAt (hOpen.mem_nhds ha)

/-- **Poincaré lemma in coordinates.** On an open convex subset of the plane, a closed `C^k`
1-form `g₀ dx + g₁ dy` (`k ≥ 1`) has a `C^(k+1)` primitive. -/
private lemma exists_airy_primitive {Ω : Set (V₂)} (hConvex : Convex ℝ Ω)
    (hOpen : IsOpen Ω) (k : ℕ) (hk : 1 ≤ k) {g₀ g₁ : V₂ → ℝ}
    (h₀ : ContDiffOn ℝ k g₀ Ω) (h₁ : ContDiffOn ℝ k g₁ Ω)
    (hClosed : ∀ a ∈ Ω, partialDeriv g₀ 1 a = partialDeriv g₁ 0 a) :
    ∃ f : V₂ → ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f Ω ∧
      ∀ a ∈ Ω, partialDeriv f 0 a = g₀ a ∧ partialDeriv f 1 a = g₁ a := by
  have hω : ∀ a ∈ Ω, HasFDerivAt (coordForm g₀ g₁)
      ((fderiv ℝ g₀ a).smulRight (coordProj 0) + (fderiv ℝ g₁ a).smulRight (coordProj 1)) a :=
    fun a ha =>
      (((differentiableAt_of_contDiffOn hOpen hk h₀ ha).hasFDerivAt.smul_const (coordProj 0)).add
        ((differentiableAt_of_contDiffOn hOpen hk h₁ ha).hasFDerivAt.smul_const (coordProj 1)))
  obtain ⟨f, hf⟩ := hConvex.exists_forall_hasFDerivAt_of_fderiv_symmetric
    (ω := coordForm g₀ g₁) hOpen
    (fun a ha => (hω a ha).differentiableAt.differentiableWithinAt)
    (fun a ha x y => by
      have hc := hClosed a ha
      rw [(hω a ha).fderiv]
      simp [ContinuousLinearMap.smulRight_apply, coordProj_apply, fderiv_apply_eq]
      linear_combination (x 1 * y 0 - x 0 * y 1) * hc)
  refine ⟨f, ?_, fun a ha => ⟨?_, ?_⟩⟩
  · rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hOpen]
    refine ⟨fun a ha => (hf a ha).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    have hωC : ContDiffOn ℝ k (coordForm g₀ g₁) Ω :=
      (h₀.smul_const (coordProj 0)).add (h₁.smul_const (coordProj 1))
    exact hωC.congr fun a ha => (hf a ha).fderiv
  · show fderiv ℝ f a (Pi.single 0 1) = g₀ a
    rw [(hf a ha).fderiv]
    simp [coordForm, coordProj_apply]
  · show fderiv ℝ f a (Pi.single 1 1) = g₁ a
    rw [(hf a ha).fderiv]
    simp [coordForm, coordProj_apply]

private lemma partial_eq_of_eqOn {Ω : Set V₂} (hOpen : IsOpen Ω) {f g : V₂ → ℝ}
    (hEq : Set.EqOn f g Ω) {x : V₂} (hx : x ∈ Ω) (i : Fin 2) :
    partialDeriv f i x = partialDeriv g i x := by
  have hNear : f =ᶠ[𝓝 x] g := by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact hEq hy
  unfold partialDeriv
  rw [hNear.fderiv_eq]

/-- A symmetric stress in body-force-free equilibrium on an open convex plane
is represented by a classical Airy stress function. -/
theorem airy_stress_of_equilibrium_on_convex {Ω : Set V₂}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω) (σ : V₂ → LeanSolid.Math.Tensor 2)
    (hSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => σ x i j) Ω)
    (hSymm : ∀ x ∈ Ω, σ x 0 1 = σ x 1 0)
    (hEquilibrium : ∀ x ∈ Ω, ∀ i,
      partialDeriv (fun y => σ y i 0) 0 x + partialDeriv (fun y => σ y i 1) 1 x = 0) :
    ∃ φ : V₂ → ℝ, ContDiffOn ℝ 3 φ Ω ∧
      ∀ x ∈ Ω, normalStressX φ x = σ x 0 0 ∧ normalStressY φ x = σ x 1 1 ∧
        shearStress φ x = σ x 0 1 := by
  obtain ⟨p, hPC, hP⟩ := exists_airy_primitive hConvex hOpen 1 le_rfl
    (hSmooth 1 1) (hSmooth 1 0).neg (fun x hx => by
      rw [partial_neg]
      linarith [hEquilibrium x hx 1])
  obtain ⟨q, hQC, hQ⟩ := exists_airy_primitive hConvex hOpen 1 le_rfl
    (hSmooth 0 1).neg (hSmooth 0 0) (fun x hx => by
      rw [partial_neg]
      linarith [hEquilibrium x hx 0])
  have hClosed (x : V₂) (hx : x ∈ Ω) : partialDeriv p 1 x = partialDeriv q 0 x := by
    rw [(hP x hx).2, (hQ x hx).1, hSymm x hx]
  obtain ⟨φ, hφC, hGrad⟩ := exists_airy_primitive hConvex hOpen 2 (by decide)
    (by simpa using hPC) (by simpa using hQC) hClosed
  have hDx : Set.EqOn (partialDeriv φ 0) p Ω := fun x hx => (hGrad x hx).1
  have hDy : Set.EqOn (partialDeriv φ 1) q Ω := fun x hx => (hGrad x hx).2
  refine ⟨φ, by simpa using hφC, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · exact (partial_eq_of_eqOn hOpen hDy hx 1).trans (hQ x hx).2
  · exact (partial_eq_of_eqOn hOpen hDx hx 0).trans (hP x hx).1
  · unfold shearStress
    rw [partial_eq_of_eqOn hOpen hDx hx 1, (hP x hx).2, neg_neg, hSymm x hx]

end Coelestis.Elasticity
