import LeanSolid.LinearElasticity.Kinematics
import LeanSolid.LinearElasticity.SmallStrain
import LeanSolid.Math.Calculus.Theorems
import LeanSolid.Plane.Airy.Definitions
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Plane strain compatibility is sufficient for a displacement field on a convex domain

**Theory.** In plane linear elasticity, a field of small strains `ε_xx, ε_yy, ε_xy` is the
symmetrised gradient of a displacement `u = (u_x, u_y)`,
`ε_xx = ∂_x u_x`, `ε_yy = ∂_y u_y`, `ε_xy = ½ (∂_y u_x + ∂_x u_y)`,
exactly when it satisfies the Saint-Venant compatibility condition
`∂²ε_xx/∂y² + ∂²ε_yy/∂x² − 2 ∂²ε_xy/∂x∂y = 0`. Necessity for `C³` displacements of the whole
plane is LeanSolid's `planeCompatibility_of_displacement`; this file proves sufficiency.

**Setting and assumptions** (explicit hypotheses):
* Coordinates `LeanSolid.Math.Vector 2 = Fin 2 → ℝ`, index `0` for `x` and `1` for `y`; partial
  derivatives are LeanSolid's `partialDeriv`, the residual is LeanSolid's `compatibility` (the
  one used by EA-57) and the small strain is LeanSolid's `strainField` (tensor shear strain).
* The domain `Ω` is **open and convex** (`hOpen`, `hConvex`). This is narrower than the classical
  simply connected domain: a convex set is simply connected, not conversely.
* Each strain component is `C²` on `Ω` (`hSmoothXX`, `hSmoothYY`, `hSmoothXY`) and the
  compatibility residual vanishes at every point of `Ω` (`hCompat`).

Conclusion: there is a displacement whose two components are `C³` on `Ω` and whose small strain
equals the given field at every point of `Ω` (the component `ε_yx` then agrees by symmetry of
`strainField`). On the whole plane this combines with the LeanSolid direction into an equivalence:
a `C²` strain field on `ℝ²` is compatible iff it is the strain of a `C³` displacement.

Version: two dimensions, open convex domain, classical (pointwise) derivatives.

Proof sketch: the rotation `w = ½ (∂_y u_x − ∂_x u_y)` must satisfy
`∂_x w = ∂_y ε_xx − ∂_x ε_xy` and `∂_y w = ∂_y ε_xy − ∂_x ε_yy`; this 1-form is closed exactly by
compatibility (with symmetry of the mixed partials of `ε_xy`). Mathlib's Poincaré lemma for closed
1-forms on open convex sets (`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`) gives `w`.
The 1-forms `(ε_xx, ε_xy + w)` and `(ε_xy − w, ε_yy)` are then closed, and the same lemma gives
`u_x` and `u_y`. Regularity: a primitive of a `C^k` 1-form on an open set is `C^(k+1)`.

Not covered: simply connected but non-convex domains (and star-shaped ones); multiply connected
domains, the Michell/Cesàro conditions and dislocation-type multivalued displacements; uniqueness
of the displacement up to an infinitesimal rigid motion; the converse that every equilibrated
stress field comes from an Airy function (also listed in EA-57); the three-dimensional converse
(EA-61); weak or Sobolev strains.

Catalogue id: EA-65 (extension of EA-57). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.Plane.Airy LeanSolid.LinearElasticity

/-- Coordinate projection `v ↦ v i` as a continuous linear form on the plane. -/
private noncomputable def coordProj (i : Fin 2) : LeanSolid.Math.Vector 2 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private lemma coordProj_apply (i : Fin 2) (v : LeanSolid.Math.Vector 2) :
    coordProj i v = v i := rfl

/-- The 1-form `g₀ dx + g₁ dy`. -/
private noncomputable def coordForm (g₀ g₁ : LeanSolid.Math.Vector 2 → ℝ)
    (a : LeanSolid.Math.Vector 2) : LeanSolid.Math.Vector 2 →L[ℝ] ℝ :=
  g₀ a • coordProj 0 + g₁ a • coordProj 1

/-- A derivative in direction `v` is the combination of the two partial derivatives. -/
private lemma fderiv_apply_eq {f : LeanSolid.Math.Vector 2 → ℝ} (a v : LeanSolid.Math.Vector 2) :
    fderiv ℝ f a v = v 0 * partialDeriv f 0 a + v 1 * partialDeriv f 1 a := by
  have hv : v = v 0 • (Pi.single 0 1 : LeanSolid.Math.Vector 2) +
      v 1 • (Pi.single 1 1 : LeanSolid.Math.Vector 2) := by
    funext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, partialDeriv]

private lemma partial_sub_at {f g : LeanSolid.Math.Vector 2 → ℝ} {x : LeanSolid.Math.Vector 2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 2) :
    partialDeriv (fun y => f y - g y) j x = partialDeriv f j x - partialDeriv g j x := by
  unfold partialDeriv
  rw [fderiv_fun_sub hf hg]
  rfl

private lemma differentiableAt_of_contDiffOn {Ω : Set (LeanSolid.Math.Vector 2)}
    (hOpen : IsOpen Ω) {f : LeanSolid.Math.Vector 2 → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ k f Ω) {a : LeanSolid.Math.Vector 2} (ha : a ∈ Ω) :
    DifferentiableAt ℝ f a := by
  have h1 : (1 : WithTop ℕ∞) ≤ k := mod_cast hk
  exact ((hf.of_le h1).differentiableOn one_ne_zero a ha).differentiableAt (hOpen.mem_nhds ha)

/-- First partials of a `C²` function on an open set are `C¹` there. -/
private lemma partial_contDiffOn_one {Ω : Set (LeanSolid.Math.Vector 2)} (hOpen : IsOpen Ω)
    {e : LeanSolid.Math.Vector 2 → ℝ} (he : ContDiffOn ℝ 2 e Ω) (j : Fin 2) :
    ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (partialDeriv e j) Ω :=
  (he.fderiv_of_isOpen hOpen (by norm_num)).clm_apply contDiffOn_const

/-- **Poincaré lemma in coordinates.** On an open convex subset of the plane, a closed `C^k`
1-form `g₀ dx + g₁ dy` (`k ≥ 1`) has a `C^(k+1)` primitive. -/
private lemma exists_potential {Ω : Set (LeanSolid.Math.Vector 2)} (hConvex : Convex ℝ Ω)
    (hOpen : IsOpen Ω) (k : ℕ) (hk : 1 ≤ k) {g₀ g₁ : LeanSolid.Math.Vector 2 → ℝ}
    (h₀ : ContDiffOn ℝ k g₀ Ω) (h₁ : ContDiffOn ℝ k g₁ Ω)
    (hClosed : ∀ a ∈ Ω, partialDeriv g₀ 1 a = partialDeriv g₁ 0 a) :
    ∃ f : LeanSolid.Math.Vector 2 → ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f Ω ∧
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

/-- **Sufficiency of plane compatibility.** On an open convex subset `Ω` of the plane, a `C²`
field of small strains satisfying the Saint-Venant compatibility condition at every point is the
small strain of a displacement whose components are `C³` on `Ω`. -/
theorem plane_displacement_of_compatibility {Ω : Set (LeanSolid.Math.Vector 2)}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω)
    (exx eyy exy : LeanSolid.Math.Vector 2 → ℝ)
    (hSmoothXX : ContDiffOn ℝ 2 exx Ω) (hSmoothYY : ContDiffOn ℝ 2 eyy Ω)
    (hSmoothXY : ContDiffOn ℝ 2 exy Ω)
    (hCompat : ∀ x ∈ Ω, compatibility exx eyy exy x = 0) :
    ∃ u : LeanSolid.Math.Vector 2 → LeanSolid.Math.Vector 2,
      (∀ i, ContDiffOn ℝ 3 (fun x => u x i) Ω) ∧
      ∀ x ∈ Ω, strainField u x 0 0 = exx x ∧ strainField u x 1 1 = eyy x ∧
        strainField u x 0 1 = exy x := by
  have hXX2 : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) exx Ω := by simpa using hSmoothXX
  have hYY2 : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) eyy Ω := by simpa using hSmoothYY
  have hXY2 : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) exy Ω := by simpa using hSmoothXY
  have dP : ∀ {e : LeanSolid.Math.Vector 2 → ℝ}, ContDiffOn ℝ 2 e Ω → ∀ j : Fin 2,
      ∀ a ∈ Ω, DifferentiableAt ℝ (partialDeriv e j) a := fun he j a ha =>
    differentiableAt_of_contDiffOn hOpen le_rfl (partial_contDiffOn_one hOpen he j) ha
  -- Step 1: the rotation `w`.
  obtain ⟨w, hwC, hw⟩ := exists_potential hConvex hOpen 1 le_rfl
    ((partial_contDiffOn_one hOpen hSmoothXX 1).sub (partial_contDiffOn_one hOpen hSmoothXY 0))
    ((partial_contDiffOn_one hOpen hSmoothXY 1).sub (partial_contDiffOn_one hOpen hSmoothYY 0))
    (fun a ha => by
      rw [partial_sub_at (dP hSmoothXX 1 a ha) (dP hSmoothXY 0 a ha),
        partial_sub_at (dP hSmoothXY 1 a ha) (dP hSmoothYY 0 a ha)]
      have hc := hCompat a ha
      unfold compatibility at hc
      have hs := partial_partial_comm_at (hSmoothXY.contDiffAt (hOpen.mem_nhds ha)) 1 0
      linarith)
  have hw0 : ∀ a ∈ Ω, partialDeriv w 0 a = partialDeriv exx 1 a - partialDeriv exy 0 a :=
    fun a ha => (hw a ha).1
  have hw1 : ∀ a ∈ Ω, partialDeriv w 1 a = partialDeriv exy 1 a - partialDeriv eyy 0 a :=
    fun a ha => (hw a ha).2
  have hwC2 : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) w Ω := hwC
  have dXY : ∀ a ∈ Ω, DifferentiableAt ℝ exy a := fun a ha =>
    differentiableAt_of_contDiffOn hOpen (by norm_num) hXY2 ha
  have dW : ∀ a ∈ Ω, DifferentiableAt ℝ w a := fun a ha =>
    differentiableAt_of_contDiffOn hOpen (by norm_num) hwC2 ha
  -- Step 2: the displacement components.
  obtain ⟨u₀, hu₀C, hu₀⟩ := exists_potential hConvex hOpen 2 (by norm_num) hXX2
    (hXY2.add hwC2)
    (fun a ha => by
      rw [partial_add_at (dXY a ha) (dW a ha), hw0 a ha]
      ring)
  obtain ⟨u₁, hu₁C, hu₁⟩ := exists_potential hConvex hOpen 2 (by norm_num)
    (hXY2.sub hwC2) hYY2
    (fun a ha => by
      rw [partial_sub_at (dXY a ha) (dW a ha), hw1 a ha]
      ring)
  refine ⟨fun x => ![u₀ x, u₁ x],
    Fin.forall_fin_two.mpr ⟨by simpa using hu₀C, by simpa using hu₁C⟩, fun x hx => ?_⟩
  have h00 : partialDeriv u₀ 0 x = exx x := (hu₀ x hx).1
  have h01 : partialDeriv u₀ 1 x = exy x + w x := (hu₀ x hx).2
  have h10 : partialDeriv u₁ 0 x = exy x - w x := (hu₁ x hx).1
  have h11 : partialDeriv u₁ 1 x = eyy x := (hu₁ x hx).2
  -- `strainField_apply` is `rfl`, and `![u₀ y, u₁ y] i` reduces to `u₀ y`, `u₁ y`.
  show (1 / 2 : ℝ) * (partialDeriv u₀ 0 x + partialDeriv u₀ 0 x) = exx x ∧
    (1 / 2 : ℝ) * (partialDeriv u₁ 1 x + partialDeriv u₁ 1 x) = eyy x ∧
    (1 / 2 : ℝ) * (partialDeriv u₀ 1 x + partialDeriv u₁ 0 x) = exy x
  rw [h00, h01, h10, h11]
  refine ⟨by ring, by ring, by ring⟩

/-- **Equivalence on the whole plane.** A `C²` strain field on `ℝ²` satisfies the Saint-Venant
compatibility condition everywhere iff it is the small strain of a displacement with `C³`
components (sufficiency from `plane_displacement_of_compatibility` on `Set.univ`, necessity from
LeanSolid's `planeCompatibility_of_displacement`). -/
theorem plane_compatible_iff_exists_displacement (exx eyy exy : LeanSolid.Math.Vector 2 → ℝ)
    (hSmoothXX : ContDiff ℝ 2 exx) (hSmoothYY : ContDiff ℝ 2 eyy)
    (hSmoothXY : ContDiff ℝ 2 exy) :
    (∀ x, compatibility exx eyy exy x = 0) ↔
      ∃ u : LeanSolid.Math.Vector 2 → LeanSolid.Math.Vector 2,
        (∀ i, ContDiff ℝ 3 (fun x => u x i)) ∧
        ∀ x, strainField u x 0 0 = exx x ∧ strainField u x 1 1 = eyy x ∧
          strainField u x 0 1 = exy x := by
  constructor
  · intro hCompat
    obtain ⟨u, hu, hStrain⟩ := plane_displacement_of_compatibility convex_univ isOpen_univ
      exx eyy exy hSmoothXX.contDiffOn hSmoothYY.contDiffOn hSmoothXY.contDiffOn
      (fun x _ => hCompat x)
    exact ⟨u, fun i => contDiffOn_univ.mp (hu i), fun x => hStrain x (Set.mem_univ x)⟩
  · rintro ⟨u, hu, hStrain⟩ x
    have h0 : exx = fun y => strainField u y 0 0 := funext fun y => (hStrain y).1.symm
    have h1 : eyy = fun y => strainField u y 1 1 := funext fun y => (hStrain y).2.1.symm
    have h2 : exy = fun y => strainField u y 0 1 := funext fun y => (hStrain y).2.2.symm
    rw [h0, h1, h2]
    exact planeCompatibility_of_displacement u hu x

end Coelestis.Elasticity
