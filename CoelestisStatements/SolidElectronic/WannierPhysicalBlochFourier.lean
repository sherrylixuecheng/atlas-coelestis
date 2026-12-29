import CoelestisStatements.SolidElectronic.WannierPhysicalCellLocalization
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# BS-15 · Hilbert-valued Bloch Fourier transform

On a unit Brillouin torus, the inverse Bloch transform has cell coefficients
given by Bochner Fourier integrals with positive lattice phase. The
Hilbert-space construction uses the scalar Fourier basis and an orthonormal
basis of the cell space. It can be composed with spatial cell decomposition.

Reference: Brouder et al., *Exponential Localization of Wannier Functions in
Insulators*, Phys. Rev. Lett. 98 (2007), 046402, Eq. (1) and its inverse Bloch
integral, doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open MeasureTheory

-- Match the normalized measure in Mathlib's torus Fourier basis.
noncomputable local instance physicalBlochFourierMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance physicalBlochFourierProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Complex Set Filter MeasureTheory UnitAddTorus
open scoped Classical InnerProduct Topology

/-- A Bloch section with the character of a single physical cell. -/
noncomputable def wannierBlochCellMode {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (R : d → ℤ) (v : E) :
    Lp E 2 (volume : Measure (UnitAddTorus d)) :=
  ContinuousMap.toLp 2 volume ℂ
    ⟨fun t => mFourier (-R) t • v, (mFourier (-R)).continuous.smul continuous_const⟩

/-- A translate of a continuous Bloch section in periodic gauge. -/
noncomputable def wannierBlochSectionTranslate {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (R : d → ℤ) (v : C(UnitAddTorus d, E)) :
    Lp E 2 (volume : Measure (UnitAddTorus d)) :=
  ContinuousMap.toLp 2 volume ℂ
    ⟨fun t => mFourier (-R) t • v t, (mFourier (-R)).continuous.smul v.continuous⟩

/-- The Hilbert-valued inverse Bloch transform is unitary onto lattice cell
coefficients. The sign `-R` in the Fourier coefficient implements the
physical inverse factor exp(ik·R). Any Hilbert basis may be used. -/
theorem wannier_inverse_bloch_fourier {d E ι : Type*} [Fintype d] [DecidableEq d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis ι ℂ E) :
    ∃ T : Lp E 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ]
        lp (fun _ : d → ℤ => E) 2,
      (∀ F R, T F R = mFourierCoeff F (-R)) ∧
      ∀ R i, T (wannierBlochCellMode R (b i)) = lp.single 2 R (b i) := by
  sorry

/-- A basis-independent unitary with the same Fourier coefficient formula. -/
theorem wannier_inverse_bloch_fourier_unitary {d E : Type*} [Fintype d] [DecidableEq d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    ∃ T : Lp E 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ] lp (fun _ : d → ℤ => E) 2,
      ∀ F R, T F R = mFourierCoeff F (-R) := by
  sorry

/-- In unit-torus coordinates, the inverse character is the positive
angular phase with angular momentum `k = 2π x`. -/
theorem wannier_bloch_positive_character {d : Type*} [Fintype d]
    (R : d → ℤ) (x : d → ℝ) :
    mFourier R (fun j => (x j : UnitAddCircle)) =
      Complex.exp (∑ j, (R j : ℂ) * I * ((2 * Real.pi : ℝ) * x j : ℝ)) := by
  sorry

/-- The reciprocal character implementing translation by `A` shifts
the physical cell sequence by `R ↦ R - A`. -/
theorem wannier_inverse_bloch_fourier_translate {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (v : C(UnitAddTorus d, E)) (A R : d → ℤ) :
    mFourierCoeff (wannierBlochSectionTranslate A v) (-R) =
      mFourierCoeff (wannierBlochSectionTranslate 0 v) (-(R - A)) := by
  sorry

/-- A continuous pointwise orthonormal finite frame has orthonormal lattice
translates. Every square-integrable section in its pointwise span lies in
the closed linear span of the translates. -/
theorem wannier_bloch_frame_translates_complete {d E ι : Type*} [Fintype d] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (v : ι → C(UnitAddTorus d, E))
    (hV : ∀ t, Orthonormal ℂ (fun i => v i t)) :
    let W (p : (d → ℤ) × ι) := wannierBlochSectionTranslate p.1 (v p.2)
    Orthonormal ℂ W ∧
      ∀ F : Lp E 2 (volume : Measure (UnitAddTorus d)),
        (∀ᵐ t ∂(volume : Measure (UnitAddTorus d)),
          F t ∈ Submodule.span ℂ (range (fun i => v i t))) ↔
        F ∈ (Submodule.span ℂ (range W)).topologicalClosure := by
  sorry

/-- The inverse Bloch–Floquet unitary on actual Euclidean (L²). Each
translated half-open cell is identified with its positive-phase Bochner
coefficient in the periodic-position gauge. -/
theorem wannier_physical_inverse_bloch_floquet {d : Type*} [Fintype d] [DecidableEq d] :
    ∃ T : Lp (WannierReferenceCellL2 d) 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ]
        Lp ℂ 2 (volume : Measure (d → ℝ)),
      ∀ F R, wannierPhysicalCellRestriction R (T F) = mFourierCoeff F (-R) := by
  sorry

/-- The physical Wannier translates are orthonormal and complete in the
inverse image of the band under the actual inverse Bloch–Floquet transform.
The cell restriction formula identifies the sign and action of translations. -/
theorem wannier_physical_bloch_frame_translates {d ι : Type*}
    [Fintype d] [DecidableEq d] [Fintype ι]
    (v : ι → C(UnitAddTorus d, WannierReferenceCellL2 d))
    (hV : ∀ t, Orthonormal ℂ (fun i => v i t)) :
    ∃ T : Lp (WannierReferenceCellL2 d) 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ]
        Lp ℂ 2 (volume : Measure (d → ℝ)),
      let w (p : (d → ℤ) × ι) := T (wannierBlochSectionTranslate p.1 (v p.2))
      (∀ F R, wannierPhysicalCellRestriction R (T F) = mFourierCoeff F (-R)) ∧
      Orthonormal ℂ w ∧
      (∀ A i R, wannierPhysicalCellRestriction R (w (A,i)) =
        wannierPhysicalCellRestriction (R - A) (w (0,i))) ∧
      ∀ F : Lp (WannierReferenceCellL2 d) 2 (volume : Measure (UnitAddTorus d)),
        (∀ᵐ t ∂(volume : Measure (UnitAddTorus d)),
          F t ∈ Submodule.span ℂ (range (fun i => v i t))) ↔
        T F ∈ (Submodule.span ℂ (range w)).topologicalClosure := by
  sorry

end Coelestis.SolidElectronic
