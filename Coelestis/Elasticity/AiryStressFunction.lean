import LeanSolid.Plane.Airy.Definitions
import LeanSolid.Math.Calculus.Theorems

/-!
# EA-57 · Airy stress function: equilibrium and the biharmonic compatibility condition

**Theory.** For a scalar function `φ` on the plane, the stresses `σ_xx = ∂²φ/∂y²`,
`σ_yy = ∂²φ/∂x²`, `σ_xy = −∂²φ/∂x∂y` satisfy the two plane equilibrium equations without body
force, `∂σ_xx/∂x + ∂σ_xy/∂y = 0` and `∂σ_xy/∂x + ∂σ_yy/∂y = 0` (Airy 1863). If the in-plane strains
follow from these stresses by isotropic linear elasticity, the Saint-Venant compatibility
condition `∂²ε_xx/∂y² + ∂²ε_yy/∂x² = 2 ∂²ε_xy/∂x∂y` holds exactly when `φ` is biharmonic,
`∇⁴φ = ∂⁴φ/∂x⁴ + 2 ∂⁴φ/∂x²∂y² + ∂⁴φ/∂y⁴ = 0`.

**Setting and assumptions** (explicit hypotheses):
* `φ : ℝ² → ℝ` on the whole plane, written `Vector 2 = Fin 2 → ℝ` with index `0` for `x` and
  `1` for `y`, as in the vendored LeanSolid library whose Airy definitions
  (`normalStressX`, `normalStressY`, `shearStress`, `compatibility`, `strainXX`, `strainYY`,
  `strainXY`) are reused verbatim. Partial derivatives are LeanSolid's `partialDeriv`, the Fréchet
  derivative in a coordinate direction.
* Equilibrium needs `φ ∈ C³`; compatibility needs `φ ∈ C⁴` (symmetry of mixed partials).
* Strains from stresses through compliance coefficients `a`, `b`:
  `ε_xx = a σ_xx − b σ_yy`, `ε_yy = a σ_yy − b σ_xx`, `ε_xy = (a + b) σ_xy` (tensor shear strain).
  The general identity holds for every `a`, `b`; the biharmonic equivalence needs `a ≠ 0`.
* Isotropic plane strain (stated version): `a = (1 − ν²)/E`, `b = ν (1 + ν)/E` with Young's
  modulus `E > 0` and Poisson ratio `−1 < ν < 1/2`. (Plane stress is `a = 1/E`, `b = ν/E`, also
  covered by the general identity.)

Version: smooth stress function on the whole plane, no body force, isotropic homogeneous
compliance. The compatibility residual equals `a ∇⁴φ` pointwise.

Proof sketch: expand every derivative of the linear combinations with LeanSolid's sum and
constant-factor rules, then bring all third and fourth mixed partials to a canonical order with
`partial_partial_comm` (symmetry of second derivatives of `C²` functions).

Not covered: body forces (potential `V` with `σ_xx = φ_yy + V`); the converse that every
equilibrated smooth stress field on a simply connected domain comes from some `φ`; the
equivalence of compatibility with the existence of a displacement field (LeanSolid's
`planeCompatibility_of_displacement` gives one direction for `C³` displacements); multiply
connected domains and Michell conditions; polar-coordinate forms (used for EA-20 in
`Elasticity.EdgeAiryStress`); anisotropic compliances.

Catalogue id: not yet assigned (canon batch B, direction 52). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.Plane.Airy

/-- Biharmonic operator `∇⁴φ = φ_xxxx + 2 φ_xxyy + φ_yyyy` in LeanSolid coordinates. -/
noncomputable def airyBilaplacian (φ : LeanSolid.Math.Vector 2 → ℝ)
    (x : LeanSolid.Math.Vector 2) : ℝ :=
  partialDeriv (partialDeriv (partialDeriv (partialDeriv φ 0) 0) 0) 0 x +
    2 * partialDeriv (partialDeriv (partialDeriv (partialDeriv φ 0) 0) 1) 1 x +
    partialDeriv (partialDeriv (partialDeriv (partialDeriv φ 1) 1) 1) 1 x

/-- Plane-strain compliance `a = (1 − ν²)/E` multiplying the parallel stress. -/
noncomputable def planeStrainComplianceA (E ν : ℝ) : ℝ :=
  (1 - ν ^ 2) / E

/-- Plane-strain compliance `b = ν (1 + ν)/E` multiplying the transverse stress. -/
noncomputable def planeStrainComplianceB (E ν : ℝ) : ℝ :=
  ν * (1 + ν) / E

/-- **Equilibrium.** The Airy stresses of a `C³` function satisfy both plane equilibrium equations
without body force at every point. -/
theorem airy_equilibrium (φ : LeanSolid.Math.Vector 2 → ℝ) (hφ : ContDiff ℝ 3 φ)
    (x : LeanSolid.Math.Vector 2) :
    partialDeriv (normalStressX φ) 0 x + partialDeriv (shearStress φ) 1 x = 0 ∧
      partialDeriv (shearStress φ) 0 x + partialDeriv (normalStressY φ) 1 x = 0 := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hd : ∀ i : Fin 2, ContDiff ℝ 2 (partialDeriv φ i) := fun i =>
    contDiff_partial hφ (by norm_num) i
  have hc0 := partial_partial_comm (hd 0) 1 0
  have hc1 := partial_partial_comm (hd 1) 1 0
  have hcφ := partial_partial_comm hφ2 1 0
  unfold normalStressX normalStressY shearStress
  rw [partial_neg, partial_neg, hc1, hcφ, hc0]
  constructor <;> ring

/-- **Compatibility identity.** For any compliances `a`, `b` the Saint-Venant residual of the
strains derived from the Airy stresses of a `C⁴` function is `a ∇⁴φ`. -/
theorem airy_compatibility_eq (a b : ℝ) (φ : LeanSolid.Math.Vector 2 → ℝ) (hφ : ContDiff ℝ 4 φ)
    (x : LeanSolid.Math.Vector 2) :
    compatibility (strainXX a b φ) (strainYY a b φ) (strainXY a b φ) x =
      a * airyBilaplacian φ x := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have d1 : ∀ i : Fin 2, ContDiff ℝ 3 (partialDeriv φ i) := fun i =>
    contDiff_partial hφ (by norm_num) i
  have d2 : ∀ i j : Fin 2, ContDiff ℝ 2 (partialDeriv (partialDeriv φ i) j) := fun i j =>
    contDiff_partial (d1 i) (by norm_num) j
  have d3 : ∀ i j k : Fin 2,
      ContDiff ℝ 1 (partialDeriv (partialDeriv (partialDeriv φ i) j) k) := fun i j k =>
    contDiff_partial (d2 i j) (by norm_num) k
  -- differentiability of the stresses and of their first derivatives
  have hX : Differentiable ℝ (normalStressX φ) := (d2 1 1).differentiable (by norm_num)
  have hY : Differentiable ℝ (normalStressY φ) := (d2 0 0).differentiable (by norm_num)
  have hS : Differentiable ℝ (partialDeriv (partialDeriv φ 0) 1) :=
    (d2 0 1).differentiable (by norm_num)
  have hX' : ∀ j, Differentiable ℝ (partialDeriv (normalStressX φ) j) := fun j =>
    (d3 1 1 j).differentiable (by norm_num)
  have hY' : ∀ j, Differentiable ℝ (partialDeriv (normalStressY φ) j) := fun j =>
    (d3 0 0 j).differentiable (by norm_num)
  have hS' : ∀ j, Differentiable ℝ (partialDeriv (partialDeriv (partialDeriv φ 0) 1) j) :=
    fun j => (d3 0 1 j).differentiable (by norm_num)
  -- expand the three strain terms
  have eXX : partialDeriv (partialDeriv (strainXX a b φ) 1) 1 x =
      a * partialDeriv (partialDeriv (normalStressX φ) 1) 1 x -
        b * partialDeriv (partialDeriv (normalStressY φ) 1) 1 x := by
    unfold strainXX
    rw [partial_linear_sub a b hX hY, partial_linear_sub a b (hX' 1) (hY' 1)]
  have eYY : partialDeriv (partialDeriv (strainYY a b φ) 0) 0 x =
      a * partialDeriv (partialDeriv (normalStressY φ) 0) 0 x -
        b * partialDeriv (partialDeriv (normalStressX φ) 0) 0 x := by
    unfold strainYY
    rw [partial_linear_sub a b hY hX, partial_linear_sub a b (hY' 0) (hX' 0)]
  have eXY : partialDeriv (partialDeriv (strainXY a b φ) 0) 1 x =
      -((a + b) * partialDeriv (partialDeriv (partialDeriv (partialDeriv φ 0) 1) 0) 1 x) := by
    have hfun : strainXY a b φ =
        fun y => -(a + b) * partialDeriv (partialDeriv φ 0) 1 y := by
      funext y
      unfold strainXY shearStress
      ring
    rw [hfun, partial_const_mul (-(a + b)) hS, partial_const_mul (-(a + b)) (hS' 0)]
    ring
  -- canonical order of the mixed fourth partials
  have hcφ := partial_partial_comm hφ2 1 0
  have d1' : ∀ i : Fin 2, ContDiff ℝ 2 (partialDeriv φ i) := fun i =>
    (d1 i).of_le (by norm_num)
  have m1 : partialDeriv (partialDeriv (normalStressX φ) 0) 0 x =
      partialDeriv (partialDeriv (partialDeriv (partialDeriv φ 0) 0) 1) 1 x := by
    unfold normalStressX
    rw [partial_partial_comm (d1' 1) 1 0, hcφ, partial_partial_comm (d2 0 1) 1 0,
      partial_partial_comm (d1' 0) 1 0]
  have m2 : partialDeriv (partialDeriv (partialDeriv (partialDeriv φ 0) 1) 0) 1 x =
      partialDeriv (partialDeriv (partialDeriv (partialDeriv φ 0) 0) 1) 1 x := by
    rw [partial_partial_comm (d1' 0) 1 0]
  unfold compatibility airyBilaplacian
  rw [eXX, eYY, eXY, m1, m2]
  unfold normalStressX normalStressY
  ring

/-- **Biharmonic condition, isotropic plane strain.** For `E > 0` and `−1 < ν < 1/2` the plane-strain
strains of the Airy stresses are compatible everywhere iff `φ` is biharmonic everywhere. -/
theorem airy_planeStrain_compatible_iff_biharmonic (E ν : ℝ) (hE : 0 < E)
    (hνLower : -1 < ν) (hνUpper : ν < 1 / 2)
    (φ : LeanSolid.Math.Vector 2 → ℝ) (hφ : ContDiff ℝ 4 φ) :
    (∀ x, compatibility (strainXX (planeStrainComplianceA E ν) (planeStrainComplianceB E ν) φ)
        (strainYY (planeStrainComplianceA E ν) (planeStrainComplianceB E ν) φ)
        (strainXY (planeStrainComplianceA E ν) (planeStrainComplianceB E ν) φ) x = 0) ↔
      ∀ x, airyBilaplacian φ x = 0 := by
  have hA : planeStrainComplianceA E ν ≠ 0 := by
    unfold planeStrainComplianceA
    have : 0 < 1 - ν ^ 2 := by nlinarith
    positivity
  simp only [airy_compatibility_eq _ _ φ hφ, mul_eq_zero, hA, false_or]

end Coelestis.Elasticity
