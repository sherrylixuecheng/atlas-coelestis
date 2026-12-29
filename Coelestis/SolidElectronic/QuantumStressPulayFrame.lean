import Coelestis.SolidElectronic.QuantumStressPulayBasis
import Mathlib.Analysis.Normed.Ring.Units

/-!
# BS-19 · Invariance of the Pulay residual under a moving change of basis

The projected eigenpair equation says the ambient residual is orthogonal
to the synthesized trial space. An invertible coordinate change preserves
the ambient state and the projected equation. For a differentiable change
of basis G, the basis velocity in the new coordinates includes the extra
term B G′ G⁻¹c, which lies in the trial space and pairs to zero with the
residual. The statement concerns the finite-dimensional path formula of
BS-63 and thus applies along a displacement or a chosen strain direction.

The coefficient branch is supplied, and continuity suffices. Variations
that change the trial subspace and self-consistent models are separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter ContinuousLinearMap
open scoped InnerProduct InnerProductSpace Topology

namespace Coelestis.SolidElectronic

variable {C V : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ C] [FiniteDimensional ℂ V]

local instance pulayFrameCompleteCoeff : CompleteSpace C := FiniteDimensional.completeSpace ℂ C
local instance pulayFrameCompleteAmbient : CompleteSpace V := FiniteDimensional.completeSpace ℂ V

/-- The projected eigenpair equation excludes any pairing of the ambient
residual with a vector synthesized from the trial coefficient space. -/
theorem nm_pulay_residual_orthogonal_to_basis
    (A : V →L[ℂ] V) (B : C →L[ℂ] V) (E : ℝ) (c u : C)
    (hEig : (B†) (A (B c)) = (E : ℂ) • (B†) (B c)) :
    ⟪B u, A (B c) - (E : ℂ) • B c⟫_ℂ = 0 := by
  rw [← adjoint_inner_right, map_sub, map_smul, hEig, sub_self, inner_zero_right]

/-- Under an invertible coordinate change both the ambient state and the
projected eigenpair equation are preserved. -/
theorem nm_pulay_projected_eigenpair_change_basis
    (A : V →L[ℂ] V) (B : C →L[ℂ] V) (G : C ≃L[ℂ] C) (E : ℝ) (c : C) :
    let Bnew := B.comp G.toContinuousLinearMap
    let cnew := G.symm c
    Bnew cnew = B c ∧
    (((Bnew†) (A (Bnew cnew)) = (E : ℂ) • (Bnew†) (Bnew cnew)) ↔
      ((B†) (A (B c)) = (E : ℂ) • (B†) (B c))) := by
  dsimp only
  have hState : (B.comp G.toContinuousLinearMap) (G.symm c) = B c := by
    simp
  refine ⟨hState, ?_⟩
  rw [hState, adjoint_comp]
  simp only [comp_apply, ← map_smul]
  have hInverse : G.toContinuousLinearMap.comp G.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ C := by
    ext x
    simp
  have hAdjComp : (G.symm.toContinuousLinearMap†).comp (G.toContinuousLinearMap†) =
      ContinuousLinearMap.id ℂ C := by
    rw [← adjoint_comp, hInverse, adjoint_id]
  have hInj : Function.Injective (G.toContinuousLinearMap†) := by
    intro x y h
    have hx : (G.symm.toContinuousLinearMap†) ((G.toContinuousLinearMap†) x) = x :=
      DFunLike.congr_fun hAdjComp x
    have hy : (G.symm.toContinuousLinearMap†) ((G.toContinuousLinearMap†) y) = y :=
      DFunLike.congr_fun hAdjComp y
    rw [← hx, ← hy, h]
  exact hInj.eq_iff

/-- Differentiable reparameterization preserves the Pulay correction. The
basis-motion derivative is taken with the new coefficients frozen at the
reference point, so the extra derivative is a vector in the trial space. -/
theorem nm_moving_basis_pulay_change_basis
    (A : ℝ → V →L[ℂ] V) (B : ℝ → C →L[ℂ] V) (G : ℝ → C ≃L[ℂ] C)
    (Ev : ℝ → ℝ) (c : ℝ → C) (t : ℝ) (B' : C →L[ℂ] V) (G' : C →L[ℂ] C)
    (hB : HasDerivAt B B' t)
    (hG : HasDerivAt (fun s => (G s).toContinuousLinearMap) G' t)
    (hc : ContinuousAt c t)
    (hEig : ∀ᶠ s in 𝓝 t, ((B s)†) (A s (B s (c s))) =
      (Ev s : ℂ) • ((B s)†) (B s (c s))) :
    let Bnew (s : ℝ) := (B s).comp (G s).toContinuousLinearMap
    let cnew (s : ℝ) := (G s).symm (c s)
    let vnew := B' (c t) + B t (G' (cnew t))
    ContinuousAt cnew t ∧
    (∀ᶠ s in 𝓝 t, ((Bnew s)†) (A s (Bnew s (cnew s))) =
      (Ev s : ℂ) • ((Bnew s)†) (Bnew s (cnew s))) ∧
    HasDerivAt (fun s => Bnew s (cnew t)) vnew t ∧
    2 * (⟪vnew, A t (Bnew t (cnew t)) - (Ev t : ℂ) • Bnew t (cnew t)⟫_ℂ).re =
      2 * (⟪B' (c t), A t (B t (c t)) - (Ev t : ℂ) • B t (c t)⟫_ℂ).re := by
  dsimp only
  have hInv : ContinuousAt (fun s => (G s).symm.toContinuousLinearMap) t := by
    have hI (s : ℝ) : Ring.inverse (G s).toContinuousLinearMap =
        (G s).symm.toContinuousLinearMap :=
      Ring.inverse_unit (G s).toUnit
    have hAt : ContinuousAt (Ring.inverse : (C →L[ℂ] C) → (C →L[ℂ] C))
        (G t).toContinuousLinearMap :=
      NormedRing.inverse_continuousAt (G t).toUnit
    have h : ContinuousAt (Ring.inverse ∘ fun s : ℝ => (G s).toContinuousLinearMap) t :=
      hAt.comp (f := fun s : ℝ => (G s).toContinuousLinearMap) hG.continuousAt
    simpa only [Function.comp_def, hI] using h
  have hNewC : ContinuousAt (fun s => (G s).symm (c s)) t := hInv.clm_apply hc
  have hBranch : ∀ᶠ s in 𝓝 t,
      (((B s).comp (G s).toContinuousLinearMap)†)
          (A s (((B s).comp (G s).toContinuousLinearMap) ((G s).symm (c s)))) =
        (Ev s : ℂ) • (((B s).comp (G s).toContinuousLinearMap)†)
          (((B s).comp (G s).toContinuousLinearMap) ((G s).symm (c s))) := by
    exact hEig.mono fun s hs =>
      (nm_pulay_projected_eigenpair_change_basis (A s) (B s) (G s) (Ev s) (c s)).2.mpr hs
  let c₀ := (G t).symm (c t)
  let restrictB := restrictScalarsL ℂ C V ℝ ℝ
  let restrictG := restrictScalarsL ℂ C C ℝ ℝ
  have hBR : HasDerivAt (fun s => restrictB (B s)) (restrictB B') t :=
    restrictB.hasFDerivAt.comp_hasDerivAt t hB
  have hGR : HasDerivAt (fun s => restrictG (G s).toContinuousLinearMap) (restrictG G') t :=
    restrictG.hasFDerivAt.comp_hasDerivAt t hG
  have hGc : HasDerivAt (fun s => (G s) c₀) (G' c₀) t := by
    have h := hGR.clm_apply (hasDerivAt_const t c₀)
    change HasDerivAt (fun s => (G s) c₀) (G' c₀ + (G t) 0) t at h
    simpa only [map_zero, add_zero] using h
  have hVel : HasDerivAt (fun s => ((B s).comp (G s).toContinuousLinearMap) c₀)
      (B' (c t) + B t (G' c₀)) t := by
    have h := hBR.clm_apply hGc
    change HasDerivAt (fun s => B s ((G s) c₀))
      (B' ((G t) c₀) + B t (G' c₀)) t at h
    simpa only [comp_apply, ContinuousLinearEquiv.coe_coe, c₀,
      ContinuousLinearEquiv.apply_symm_apply] using h
  have hState := (nm_pulay_projected_eigenpair_change_basis (A t) (B t) (G t) (Ev t) (c t)).1
  have hVanishing := nm_pulay_residual_orthogonal_to_basis (A t) (B t) (Ev t) (c t)
    (G' c₀) hEig.self_of_nhds
  refine ⟨hNewC, hBranch, hVel, ?_⟩
  rw [hState, inner_add_left, hVanishing, add_zero]

end Coelestis.SolidElectronic
