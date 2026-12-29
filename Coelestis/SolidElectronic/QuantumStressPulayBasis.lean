import Coelestis.SolidElectronic.QuantumStressPulayOverlap
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# BS-19 · Moving finite basis, ambient residual and Pulay stress

Let the synthesis operator B map coefficients into a finite-dimensional
ambient complex inner-product space. The projected Hamiltonian is B†AB and
the overlap is B†B. For a continuous normalized generalized eigenbranch,
differentiating both projected operators gives the ambient expectation of
A′ plus twice the real pairing of B′c with the ambient residual (A−E)Bc.
An exact ambient eigenpair kills the residual. A line in strain space
converts this formula to the energy derivative per reference volume.

The result assumes a supplied branch and a scalar derivative along the
chosen path. It applies to the negative energy derivative used for force.
Self-consistent many-electron energies and the continuum limit are separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter ContinuousLinearMap
open scoped InnerProduct InnerProductSpace Topology

namespace Coelestis.SolidElectronic

variable {C V : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ C] [FiniteDimensional ℂ V]

local instance instCompleteSpaceC : CompleteSpace C := FiniteDimensional.completeSpace ℂ C
local instance instCompleteSpaceV : CompleteSpace V := FiniteDimensional.completeSpace ℂ V

private noncomputable def pulayAdjointReal : (C →L[ℂ] V) →L[ℝ] V →L[ℂ] C :=
  LinearMap.mkContinuous
    { toFun := fun B => B†
      map_add' := fun B D => map_add ContinuousLinearMap.adjoint B D
      map_smul' := fun r B => by
        change (r • B)† = r • B†
        have hStar : starRingEnd ℂ (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r B,
          RCLike.real_smul_eq_coe_smul (K := ℂ) r (B†), map_smulₛₗ]
        exact congrArg (fun z : ℂ => z • (B†)) hStar }
    1 (fun B => by
      change ‖B†‖ ≤ 1 * ‖B‖
      rw [one_mul, (ContinuousLinearMap.adjoint : (C →L[ℂ] V) ≃ₗᵢ⋆[ℂ] V →L[ℂ] C).norm_map])

private theorem pulay_comp_deriv
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
    {f : ℝ → Y →L[ℂ] Z} {g : ℝ → X →L[ℂ] Y}
    {f' : Y →L[ℂ] Z} {g' : X →L[ℂ] Y} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s).comp (g s)) (f'.comp (g t) + (f t).comp g') t := by
  have hComplex := isBoundedBilinearMap_comp (𝕜 := ℂ) (E := X) (F := Y) (G := Z)
  have hReal : IsBoundedBilinearMap ℝ
      (fun p : (Y →L[ℂ] Z) × (X →L[ℂ] Y) => p.1.comp p.2) :=
    { add_left := hComplex.add_left
      add_right := hComplex.add_right
      smul_left := fun r x y => by
        simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
        exact hComplex.smul_left (r : ℂ) x y
      smul_right := fun r x y => by
        simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
        exact hComplex.smul_right (r : ℂ) x y
      bound := hComplex.bound }
  have h := (hReal.hasFDerivAt (f t, g t)).comp t (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.toSpanSingleton_apply_one, add_comm] using h.hasDerivAt

/-- Differentiate the moving synthesis and the ambient Hamiltonian. The
basis motion appears through its pairing with the ambient residual. -/
theorem nm_moving_basis_pulay_deriv
    (A : ℝ → V →L[ℂ] V) (B : ℝ → C →L[ℂ] V) (Ev : ℝ → ℝ) (c : ℝ → C)
    (t : ℝ) (A' : V →L[ℂ] V) (B' : C →L[ℂ] V)
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) (hc : ContinuousAt c t)
    (hSym : IsSelfAdjoint (A t))
    (hNorm : ⟪B t (c t), B t (c t)⟫_ℂ = 1)
    (hEig : ∀ᶠ s in 𝓝 t, ((B s)†) (A s (B s (c s))) =
      (Ev s : ℂ) • ((B s)†) (B s (c s))) :
    HasDerivAt Ev
      ((⟪B t (c t), A' (B t (c t))⟫_ℂ).re +
        2 * (⟪B' (c t), A t (B t (c t)) - (Ev t : ℂ) • B t (c t)⟫_ℂ).re) t := by
  let H (s : ℝ) := (B s)† ∘L (A s ∘L B s)
  let S (s : ℝ) := (B s)† ∘L B s
  let H' := B'† ∘L (A t ∘L B t) + (B t)† ∘L (A' ∘L B t + A t ∘L B')
  let S' := B'† ∘L B t + (B t)† ∘L B'
  have hBd : HasDerivAt (fun s => (B s)†) (B'†) t := by
    change HasDerivAt (pulayAdjointReal ∘ B) (pulayAdjointReal B') t
    exact (ContinuousLinearMap.hasFDerivAt (pulayAdjointReal (C := C) (V := V))).comp_hasDerivAt t hB
  have hHD : HasDerivAt H H' t := pulay_comp_deriv hBd (pulay_comp_deriv hA hB)
  have hSD : HasDerivAt S S' t := pulay_comp_deriv hBd hB
  have hSymH : (H t : C →ₗ[ℂ] C).IsSymmetric := (hSym.adjoint_conj (B t)).isSymmetric
  have hSymS : (S t : C →ₗ[ℂ] C).IsSymmetric := by
    intro x y
    change ⟪((B t)†) (B t x), y⟫_ℂ = ⟪x, ((B t)†) (B t y)⟫_ℂ
    rw [adjoint_inner_left, adjoint_inner_right]
  have hNormS : ⟪c t, S t (c t)⟫_ℂ = 1 := by
    change ⟪c t, ((B t)†) (B t (c t))⟫_ℂ = 1
    rwa [adjoint_inner_right]
  have hD := nm_generalized_hellmann_feynman H S Ev c t H' S'
    hHD hSD hc hSymH hSymS hNormS hEig
  apply hD.congr_deriv
  have hPair :
      ⟪c t, (H' - (Ev t : ℂ) • S') (c t)⟫_ℂ =
        ⟪B t (c t), A' (B t (c t))⟫_ℂ +
        ⟪B' (c t), A t (B t (c t)) - (Ev t : ℂ) • B t (c t)⟫_ℂ +
        ⟪A t (B t (c t)) - (Ev t : ℂ) • B t (c t), B' (c t)⟫_ℂ := by
    have hSymPair : ⟪B t (c t), A t (B' (c t))⟫_ℂ = ⟪A t (B t (c t)), B' (c t)⟫_ℂ :=
      (hSym.isSymmetric (B t (c t)) (B' (c t))).symm
    simp only [H', S', sub_apply, smul_apply, add_apply, comp_apply, inner_sub_right,
      inner_smul_right, inner_add_right, adjoint_inner_right, inner_sub_left, inner_smul_left,
      Complex.conj_ofReal, hSymPair]
    ring
  rw [hPair, Complex.add_re, Complex.add_re]
  have hRealSym (x y : V) : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) x y
  rw [hRealSym (A t (B t (c t)) - (Ev t : ℂ) • B t (c t)) (B' (c t))]
  ring

/-- An exact ambient eigenpair at the reference geometry leaves just the
ambient Hellmann–Feynman expectation in the derivative. -/
theorem nm_moving_basis_deriv_of_zero_residual
    (A : ℝ → V →L[ℂ] V) (B : ℝ → C →L[ℂ] V) (Ev : ℝ → ℝ) (c : ℝ → C)
    (t : ℝ) (A' : V →L[ℂ] V) (B' : C →L[ℂ] V)
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) (hc : ContinuousAt c t)
    (hSym : IsSelfAdjoint (A t))
    (hNorm : ⟪B t (c t), B t (c t)⟫_ℂ = 1)
    (hEig : ∀ᶠ s in 𝓝 t, ((B s)†) (A s (B s (c s))) =
      (Ev s : ℂ) • ((B s)†) (B s (c s)))
    (hResidual : A t (B t (c t)) - (Ev t : ℂ) • B t (c t) = 0) :
    HasDerivAt Ev (⟪B t (c t), A' (B t (c t))⟫_ℂ).re t := by
  simpa only [hResidual, inner_zero_right, Complex.zero_re, mul_zero, add_zero] using
    nm_moving_basis_pulay_deriv A B Ev c t A' B' hA hB hc hSym hNorm hEig

/-- Along an arbitrary strain direction, use the directional derivative of
the synthesis in the residual pairing, with the reference volume factor. -/
theorem nm_moving_basis_pulay_stress
    (A : NMStrain → V →L[ℂ] V) (B : NMStrain → C →L[ℂ] V)
    (Ev : NMStrain → ℝ) (c : NMStrain → C)
    (DA : NMStrain →L[ℝ] V →L[ℂ] V) (DB : NMStrain →L[ℝ] C →L[ℂ] V)
    (hA : HasFDerivAt A DA 0) (hB : HasFDerivAt B DB 0) (hc : ContinuousAt c 0)
    (hSym : IsSelfAdjoint (A 0))
    (hNorm : ⟪B 0 (c 0), B 0 (c 0)⟫_ℂ = 1)
    (hEig : ∀ᶠ ε in 𝓝 0, ((B ε)†) (A ε (B ε (c ε))) =
      (Ev ε : ℂ) • ((B ε)†) (B ε (c ε)))
    (Ω : ℝ) (Δ : NMStrain) :
    nmStress Ω Ev Δ =
      ((⟪B 0 (c 0), DA Δ (B 0 (c 0))⟫_ℂ).re +
        2 * (⟪DB Δ (c 0), A 0 (B 0 (c 0)) - (Ev 0 : ℂ) • B 0 (c 0)⟫_ℂ).re) / Ω := by
  have hLine : HasDerivAt (fun r : ℝ => r • Δ) Δ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const Δ
  have hAD : HasDerivAt (fun r : ℝ => A (r • Δ)) (DA Δ) 0 :=
    hA.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hBD : HasDerivAt (fun r : ℝ => B (r • Δ)) (DB Δ) 0 :=
    hB.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hLineLim : Tendsto (fun r : ℝ => r • Δ) (𝓝 0) (𝓝 0) := by
    simpa using hLine.continuousAt.tendsto
  have hD := nm_moving_basis_pulay_deriv (fun r => A (r • Δ)) (fun r => B (r • Δ))
    (fun r => Ev (r • Δ)) (fun r => c (r • Δ)) 0 (DA Δ) (DB Δ) hAD hBD
    (hc.comp_of_eq hLine.continuousAt (by simp)) (by simpa using hSym) (by simpa using hNorm)
    (hLineLim.eventually hEig)
  simpa only [nmStress, zero_smul] using congrArg (fun r : ℝ => r / Ω) hD.deriv

end Coelestis.SolidElectronic
