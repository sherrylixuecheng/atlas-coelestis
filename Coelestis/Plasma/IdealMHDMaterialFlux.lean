import Coelestis.ContinuumMechanics.ReynoldsFlowMap
import Coelestis.Plasma.InductionMaterialStretching
import Coelestis.Plasma.MaterialPatchPullback

/-!
# PL-06 · Flux conservation from the ideal induction equation

For a smooth material flow, both tangents of the transported parametrization
are obtained by differentiating that parametrization in its labels. They
satisfy the same deformation evolution. The Eulerian solenoidal induction
equation gives the material derivative of the field, so the signed flux
density and its parameter integral are constant. The theorem assumes a
smooth flow and a chosen parametrized surface. It treats the magnetic
flux law; the mass, momentum and total energy laws are separate.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Coelestis.ContinuumMechanics MeasureTheory Matrix
open scoped Matrix BigOperators

/-- The cross-product gradient written using the Cartesian derivative matrices. -/
theorem induction_cross_fderiv_matrix
    (u B : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ)
    (hu : DifferentiableAt ℝ u x) (hB : DifferentiableAt ℝ B x) :
    patchDeformationMatrix (fderiv ℝ (fun y => u y ⨯₃ B y) x) =
      inductionCrossGradient (u x) (B x)
        (patchDeformationMatrix (fderiv ℝ u x))
        (patchDeformationMatrix (fderiv ℝ B x)) := by
  let P := fun i : Fin 3 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  have huv (i : Fin 3) := (P i).hasFDerivAt.comp x hu.hasFDerivAt
  have hBv (i : Fin 3) := (P i).hasFDerivAt.comp x hB.hasFDerivAt
  let C (i k : Fin 3) := ((huv i).mul (hBv k))
  let c (i k : Fin 3) :=
    u x i • (P k).comp (fderiv ℝ B x) + B x k • (P i).comp (fderiv ℝ u x)
  let L := ContinuousLinearMap.pi (fun i : Fin 3 =>
    (![c 1 2 - c 2 1, c 2 0 - c 0 2, c 0 1 - c 1 0] :
      Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ)) i)
  have hd : HasFDerivAt (fun y => u y ⨯₃ B y) L x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact (C 1 2).sub (C 2 1)
    · exact (C 2 0).sub (C 0 2)
    · exact (C 0 1).sub (C 1 0)
  rw [hd.fderiv]
  ext i j
  fin_cases i <;>
    simp [patchDeformationMatrix, inductionCrossGradient, cross_apply, L, c, P] <;> ring

/-- Alfvén's flux theorem on smooth material parametrizations, with the
Eulerian induction and solenoidal equations as field hypotheses. -/
theorem ideal_mhd_flux_of_smooth_flow
    (X : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (B : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hX : ContDiff ℝ 2 X) (hu : ∀ t, Differentiable ℝ (u t))
    (hB : Differentiable ℝ B)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = u t (X (t, a)))
    (hdiv : ∀ t x, (patchDeformationMatrix (fderiv ℝ (fun y => B (t, y)) x)).trace = 0)
    (hInd : ∀ t x, fderiv ℝ B (t, x) (1, 0) =
      cartesianCurl (patchDeformationMatrix (fderiv ℝ (fun y => u t y ⨯₃ B (t, y)) x)))
    (S : ℝ × ℝ → Fin 3 → ℝ) (hS : Differentiable ℝ S)
    (m : Measure (ℝ × ℝ)) (s t : ℝ) :
    (∫ z, (materialFluxFrame (B (t, X (t, S z)))
      (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det ∂m) =
    ∫ z, (materialFluxFrame (B (s, X (s, S z)))
      (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m := by
  let A := fun (z : ℝ × ℝ) (τ : ℝ) =>
    patchDeformationMatrix (fderiv ℝ (u τ) (X (τ, S z)))
  have hpatch (τ : ℝ) (z : ℝ × ℝ) :
      fderiv ℝ (fun w => X (τ, S w)) z =
        (materialDeformation X τ (S z)).comp (fderiv ℝ S z) :=
    ((material_deformation_hasFDerivAt X hX τ (S z)).comp z (hS z).hasFDerivAt).fderiv
  have htan (d : ℝ × ℝ) (z : ℝ × ℝ) (τ : ℝ) (i : Fin 3) :
      HasDerivAt (fun σ => fderiv ℝ (fun w => X (σ, S w)) z d i)
        ((A z τ).mulVec (fderiv ℝ (fun w => X (τ, S w)) z d) i) τ := by
    simp only [hpatch, ContinuousLinearMap.comp_apply, A, patch_deformation_mulVec]
    exact (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt τ
      (material_deformation_hasDerivAt X u hX hu hflow τ (S z) (fderiv ℝ S z d))
  have hmag (z : ℝ × ℝ) (τ : ℝ) (i : Fin 3) :
      HasDerivAt (fun σ => B (σ, X (σ, S z)) i)
        ((A z τ).mulVec (B (τ, X (τ, S z))) i -
          (A z τ 0 0 + A z τ 1 1 + A z τ 2 2) * B (τ, X (τ, S z)) i) τ := by
    let x := X (τ, S z)
    let G := fderiv ℝ B (τ, x)
    have hpath : HasDerivAt (fun σ => X (σ, S z)) (u τ x) τ := by
      have hh := (((hX.differentiable (by norm_num)) (τ, S z)).hasFDerivAt.comp τ
        (hasFDerivAt_prodMk_left τ (S z))).hasDerivAt
      exact hh.congr_deriv (hflow τ (S z))
    have hcurve := (hasDerivAt_id τ).prodMk hpath
    have hmat := (hB (τ, x)).hasFDerivAt.comp_hasDerivAt τ hcurve
    have hBs : HasFDerivAt (fun y => B (τ, y))
        (G.comp (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ))) x :=
      (hB (τ, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right τ x)
    let C := patchDeformationMatrix (fderiv ℝ (fun y => B (τ, y)) x)
    have hspace : C.mulVec (u τ x) = G (0, u τ x) := by
      rw [patch_deformation_mulVec, hBs.fderiv]
      rfl
    have hI := hInd τ x
    rw [induction_cross_fderiv_matrix (u τ) (fun y => B (τ, y)) x
      (hu τ x) hBs.differentiableAt] at hI
    have hstretch := induction_material_stretching (u τ x) (B (τ, x))
      (G (1, 0)) (A z τ) C (hdiv τ x) hI
    have hsplit : G (1, u τ x) = G (1, 0) + G (0, u τ x) := by
      rw [← map_add]
      simp
    have hrate : G (1, u τ x) =
        (A z τ).mulVec (B (τ, x)) - (A z τ).trace • B (τ, x) := by
      rw [hsplit, ← hspace]
      exact hstretch
    have h := (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt τ hmat
    change HasDerivAt (fun σ => B (σ, X (σ, S z)) i) (G (1, u τ x) i) τ at h
    rw [hrate] at h
    simpa [Matrix.trace, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] using h
  exact material_surface_flux_eq m (fun z τ => B (τ, X (τ, S z)))
    (fun z τ => fderiv ℝ (fun w => X (τ, S w)) z (1, 0))
    (fun z τ => fderiv ℝ (fun w => X (τ, S w)) z (0, 1))
    A hmag (htan (1, 0)) (htan (0, 1)) s t

end Coelestis.Plasma
