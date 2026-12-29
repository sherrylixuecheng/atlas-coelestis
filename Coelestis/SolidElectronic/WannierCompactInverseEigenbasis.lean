import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# BS-15 · Complete eigenbasis for a compact injective inverse

The compact self-adjoint spectral theorem in Mathlib gives a trivial
orthogonal complement for the sum of the eigenspaces. Finite-dimensional
orthonormal bases on the eigenspaces are assembled into a Hilbert basis
indexed by their dependent sum. Injectivity excludes zero as an eigenvalue.
This is the spectral step for obtaining a complete eigenbasis from a compact
symmetric resolvent in the periodic Bloch fiber.

Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Module Module.End
open scoped InnerProduct

/-- An injective compact symmetric operator on a complex Hilbert space
has a complete orthonormal eigenbasis with real nonzero eigenvalues. -/
theorem wannier_compact_injective_symmetric_eigenbasis {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hCompact : IsCompactOperator T) (hSym : T.IsSymmetric)
    (hInjective : Function.Injective T) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (eig : ι → ℝ),
      (∀ i, eig i ≠ 0) ∧ ∀ i, T (b i) = (eig i : ℂ) • b i := by
  classical
  let V (a : ℂ) := eigenspace T.toLinearMap a
  have hVzero : V 0 = ⊥ := by
    change eigenspace T.toLinearMap 0 = ⊥
    rw [eigenspace_zero, LinearMap.ker_eq_bot]
    exact hInjective
  have hFinite (a : ℂ) : FiniteDimensional ℂ (V a) := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [hVzero]
      infer_instance
    · exact ContinuousLinearMap.finite_dimensional_eigenspace hCompact a ha
  let d (a : ℂ) := Module.finrank ℂ (V a)
  let c (a : ℂ) : OrthonormalBasis (Fin (d a)) ℂ (V a) :=
    letI := hFinite a
    stdOrthonormalBasis ℂ (V a)
  let I := Σ a : ℂ, Fin (d a)
  let v (i : I) : E := (c i.1 i.2 : E)
  have hOrthonormal : Orthonormal ℂ v :=
    hSym.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (fun a => (c a).orthonormal)
  let L := Submodule.span ℂ (Set.range v)
  have hIncl (a : ℂ) : V a ≤ L := by
    have hMap : (Submodule.span ℂ (Set.range (c a))).map (V a).subtype ≤ L := by
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨a, j⟩, rfl⟩
    have hSpan : Submodule.span ℂ (Set.range (c a)) = ⊤ := (c a).toBasis.span_eq
    rw [hSpan] at hMap
    intro w hw
    exact hMap (Submodule.mem_map.mpr ⟨⟨w, hw⟩, Submodule.mem_top, rfl⟩)
  have hCover : (⨆ a : ℂ, V a) ≤ L := iSup_le hIncl
  have hOrthogonal : Lᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    calc
      Lᗮ ≤ (⨆ a : ℂ, V a)ᗮ := Submodule.orthogonal_le hCover
      _ = ⊥ := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hCompact hSym
  let b := HilbertBasis.mkOfOrthogonalEqBot hOrthonormal hOrthogonal
  have hb (i : I) : b i = v i :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hOrthonormal hOrthogonal) i
  have hEigen (i : I) : T (v i) = i.1 • v i :=
    mem_eigenspace_iff.mp (c i.1 i.2).property
  have hReal (i : I) : ((i.1.re : ℝ) : ℂ) = i.1 := by
    have hEig : HasEigenvalue T.toLinearMap i.1 :=
      hasEigenvalue_of_hasEigenvector ⟨(c i.1 i.2).property, hOrthonormal.ne_zero i⟩
    exact Complex.conj_eq_iff_re.mp (hSym.conj_eigenvalue_eq_self hEig)
  refine ⟨I, b, fun i => i.1.re, ?_, ?_⟩
  · intro i hi
    change i.1.re = 0 at hi
    have h0 : i.1 = 0 := by rw [← hReal i, hi, Complex.ofReal_zero]
    have hz : T (v i) = 0 := by rw [hEigen, h0, zero_smul]
    exact hOrthonormal.ne_zero i (hInjective (hz.trans (map_zero T).symm))
  · intro i
    rw [hb, hReal]
    exact hEigen i

end Coelestis.SolidElectronic
