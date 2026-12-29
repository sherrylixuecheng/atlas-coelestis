import CoelestisStatements.SolidElectronic.WannierPeriodicFiberSpectrum
import CoelestisStatements.SolidElectronic.WannierFiberGraphIdentification
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Basic.Denumerable

/-!
# BS-15 · Contours chosen from a Fermi spectral gap

The circle through two real endpoints selects exactly the open real
interval between them. A common lower bound and a Fermi threshold in
the resolvent set select the occupied half-line by one fixed circle.

Reference: Brouder et al., Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/physrevlett.98.046402, for the occupied Bloch projectors and
the localization criterion for isolated occupied bands.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Set Metric Filter MeasureTheory
open scoped Classical InnerProduct Topology

namespace Coelestis.SolidElectronic

/-- The real center of the circle through two real spectral endpoints. -/
noncomputable def wannierGapCircleCenter (a b : ℝ) : ℂ := (((a + b) / 2 : ℝ) : ℂ)

/-- The radius corresponding to two ordered spectral endpoints. -/
noncomputable def wannierGapCircleRadius (a b : ℝ) : ℝ := (b - a) / 2

/-- The interior of the circle selects the open interval on the real axis;
the circle itself intersects the real axis only at the endpoints. -/
theorem wannier_gap_circle_real_axis (a b x : ℝ) (hab : a < b) :
    ((x : ℂ) ∈ ball (wannierGapCircleCenter a b) (wannierGapCircleRadius a b) ↔ a < x ∧ x < b) ∧
    ((x : ℂ) ∈ sphere (wannierGapCircleCenter a b) (wannierGapCircleRadius a b) ↔ x = a ∨ x = b) := sorry

/-- A lower spectral bound and a strict Fermi gap select the occupied
eigenvalues using one fixed circle. Fredholm inversion supplies the
graph resolvent at every point of that contour. -/
theorem wannier_fermi_gap_fixed_contour {D E ι K : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : D →L[ℂ] E) (H : K → D →L[ℂ] E)
    (hJ : Function.Injective J)
    (hSym : ∀ x u v, inner ℂ (H x u) (J v) = inner ℂ (J u) (H x v))
    (w : K → ℂ) (B : K → E →L[ℂ] D)
    (hL : ∀ x, B x ∘L (w x • J - H x) = 1) (hR : ∀ x, (w x • J - H x) ∘L B x = 1)
    (hCompact : ∀ x, IsCompactOperator (J ∘L B x))
    (b : K → HilbertBasis ι ℂ E) (u : K → ι → D) (eig : K → ι → ℝ)
    (hLift : ∀ x i, J (u x i) = b x i) (hEig : ∀ x i, H x (u x i) = (eig x i : ℂ) • b x i)
    (L F : ℝ) (hLF : L < F) (hLower : ∀ x i, L ≤ eig x i) (hGap : ∀ x i, eig x i ≠ F) :
    let c := wannierGapCircleCenter (L - 1) F
    let R := wannierGapCircleRadius (L - 1) F
    0 < R ∧
      (∀ (x : K) z, z ∈ sphere c R → WannierGraphInvertible (z • J - H x)) ∧
      ∀ x i, eig x i < F ↔ (eig x i : ℂ) ∈ ball c R := sorry

/-- A compact reference graph resolvent makes every bounded interval of
the lifted eigenbasis finite, counting multiplicity. Thus the occupied
half-line below a finite Fermi energy is finite for a lower-bounded fiber. -/
theorem wannier_fermi_occupied_finite {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (w : ℂ) (B : E →L[ℂ] D)
    (hL : B ∘L (w • J - H) = 1) (hCompact : IsCompactOperator (J ∘L B))
    (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ)
    (hLift : ∀ i, J (u i) = b i) (hEig : ∀ i, H (u i) = (eig i : ℂ) • b i)
    (L F : ℝ) (hLower : ∀ i, L ≤ eig i) : Set.Finite {i | eig i < F} := sorry

/-- Graph invertibility is open in the bounded-operator norm. -/
lemma graph_resolvent_locus_open {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] :
    IsOpen {A : D →L[ℂ] E | WannierGraphInvertible A} := by
  sorry

/-- For a continuous graph family with compact reference inverses, two
continuous thresholds in gaps at the base momentum can be frozen there.
The circle with these fixed endpoints stays in the nearby graph resolvent
sets and selects precisely the eigenvalues between the moving thresholds. -/
theorem wannier_moving_gap_local_fixed_contour {D E ι K : Type*} [TopologicalSpace K]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : D →L[ℂ] E) (H : K → D →L[ℂ] E) (hH : Continuous H)
    (hJ : Function.Injective J)
    (hSym : ∀ x u v, inner ℂ (H x u) (J v) = inner ℂ (J u) (H x v))
    (w : K → ℂ) (B : K → E →L[ℂ] D)
    (hL : ∀ x, B x ∘L (w x • J - H x) = 1) (hR : ∀ x, (w x • J - H x) ∘L B x = 1)
    (hCompact : ∀ x, IsCompactOperator (J ∘L B x))
    (b : K → HilbertBasis ι ℂ E) (u : K → ι → D) (eig : K → ι → ℝ)
    (hLift : ∀ x i, J (u x i) = b x i) (hEig : ∀ x i, H x (u x i) = (eig x i : ℂ) • b x i)
    (α β : K → ℝ) (x₀ : K) (hα : ContinuousAt α x₀) (hβ : ContinuousAt β x₀)
    (hOrder : α x₀ < β x₀) (δ : ℝ) (hδ : 0 < δ)
    (hGap : ∀ i, eig x₀ i ∉ Icc (α x₀ - δ) (α x₀ + δ) ∪ Icc (β x₀ - δ) (β x₀ + δ)) :
    let c := wannierGapCircleCenter (α x₀) (β x₀)
    let R := wannierGapCircleRadius (α x₀) (β x₀)
    0 < R ∧ ∀ᶠ x in 𝓝 x₀,
      (∀ z ∈ sphere c R, WannierGraphInvertible (z • J - H x)) ∧
      ∀ i, (α x < eig x i ∧ eig x i < β x) ↔ (eig x i : ℂ) ∈ ball c R := sorry

/-- On a connected set of real fibers, the fixed Fermi contour gives a
finite cluster with constant multiplicity. One occupied eigenvalue at
one base fiber gives positive multiplicity everywhere. -/
theorem wannier_fermi_gap_constant_occupied_cluster {D E ι K : Type*}
    [TopologicalSpace K] [PreconnectedSpace K]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : D →L[ℂ] E) (H : K → D →L[ℂ] E) (hH : Continuous H)
    (hJ : Function.Injective J)
    (hSym : ∀ x u v, inner ℂ (H x u) (J v) = inner ℂ (J u) (H x v))
    (w : K → ℂ) (B : K → E →L[ℂ] D)
    (hL : ∀ x, B x ∘L (w x • J - H x) = 1) (hR : ∀ x, (w x • J - H x) ∘L B x = 1)
    (hCompact : ∀ x, IsCompactOperator (J ∘L B x))
    (b : K → HilbertBasis ι ℂ E) (u : K → ι → D) (eig : K → ι → ℝ)
    (hLift : ∀ x i, J (u x i) = b x i) (hEig : ∀ x i, H x (u x i) = (eig x i : ℂ) • b x i)
    (L F : ℝ) (hLF : L < F) (hLower : ∀ x i, L ≤ eig x i) (hGap : ∀ x i, eig x i ≠ F)
    (x₀ : K) (hOccupied : ∃ i, eig x₀ i < F) :
    let c := wannierGapCircleCenter (L - 1) F
    let R := wannierGapCircleRadius (L - 1) F
    0 < R ∧ (∀ (x : K) z, z ∈ sphere c R → WannierGraphInvertible (z • J - H x)) ∧
    ∃ (C : K → Finset ι) (r : ℕ), (∀ x i, i ∈ C x ↔ eig x i < F) ∧
      (∀ x i, i ∈ C x ↔ (eig x i : ℂ) ∈ ball c R) ∧ ∀ x, (C x).card = r + 1 := sorry

/-- The quadratic lower bound of the Fourier Schrödinger fiber is the
negative norm of the bounded potential, uniformly in the real momentum. -/
theorem wannier_fourier_fiber_uniform_lower_bound
    (k : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m)
    (V : lp (fun _ : Fin 3 → ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 3 → ℤ => ℂ) 2)
    (f : lp (fun _ : Fin 3 → ℤ => ℂ) 2) :
    let J := wannierPeriodicFreeInclusion k m hm
    let H := 1 - (m : ℂ) • J + V ∘L J
    (-‖V‖ * ‖J f‖^2 ≤ (inner ℂ (J f) (H f)).re) := sorry

/-- Lower-bounded compact-resolvent eigenbases of an infinite
Hilbert space can all be indexed by the same type `ℕ`. -/
theorem wannier_graph_eigenbasis_reindex_nat {D E ι κ : Type*} [Infinite κ]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (w : ℂ) (B : E →L[ℂ] D)
    (hL : B ∘L (w • J - H) = 1) (hCompact : IsCompactOperator (J ∘L B))
    (bInfinite : HilbertBasis κ ℂ E) (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ)
    (hLift : ∀ i, J (u i) = b i) (hEig : ∀ i, H (u i) = (eig i : ℂ) • b i)
    (L : ℝ) (hLower : ∀ i, L ≤ eig i) :
    ∃ (b' : HilbertBasis ℕ ℂ E) (u' : ℕ → D) (eig' : ℕ → ℝ),
      (∀ i, J (u' i) = b' i) ∧ (∀ i, H (u' i) = (eig' i : ℂ) • b' i) ∧
      (∀ i, L ≤ eig' i) ∧ range eig' = range eig := sorry

/-- For the Fourier parametrization of a real Schrödinger fiber,
choose a common reference shift larger than the potential norm. All
fibers have complete signed spectra indexed by the same natural numbers. -/
theorem wannier_fourier_fiber_natural_spectral_data
    (k : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m)
    (V : lp (fun _ : Fin 3 → ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 3 → ℤ => ℂ) 2)
    (hV : V.IsSymmetric) (hmV : ‖V‖ < m) :
    let E := lp (fun _ : Fin 3 → ℤ => ℂ) 2
    let J := wannierPeriodicFreeInclusion k m hm
    let H := 1 - (m : ℂ) • J + V ∘L J
    (∀ u v : E, inner ℂ (H u) (J v) = inner ℂ (J u) (H v)) ∧
    ∃ B : E →L[ℂ] E, B ∘L ((-(m : ℂ)) • J - H) = 1 ∧
      ((-(m : ℂ)) • J - H) ∘L B = 1 ∧ IsCompactOperator (J ∘L B) ∧
      ∃ (b : HilbertBasis ℕ ℂ E) (u : ℕ → E) (eig : ℕ → ℝ),
        (∀ i, J (u i) = b i) ∧ (∀ i, H (u i) = (eig i : ℂ) • b i) ∧
        ∀ i, -‖V‖ ≤ eig i := sorry

/-- For the periodic Schrödinger graph with a fixed Fermi level, the
common contour, its graph resolvent, and the positive constant occupied
rank follow from the spectral inputs. Localization is equivalent to
the vanishing of its three intrinsic occupied fluxes. -/
theorem wannier_periodic_schrodinger_fermi_gap_localization {ι : Type*}
    (μ : MeasureTheory.Measure (Fin 3 → unitInterval)) [MeasureTheory.IsFiniteMeasure μ]
    (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V)
    (L F : ℝ) (hLF : L < F) :
    let core := wannierPeriodicSchrodingerCore μ V hV
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let P := wannierSchrodingerMomentum core
    let H₀ := wannierSchrodingerHamiltonian core
    let H := wannierBlochGraphPolynomial J H₀ P
    let A (x : Fin 3 → ℝ) := H (fun i => (x i : ℂ))
    ∀ (hSym : ∀ (x : Fin 3 → ℝ) (u v : D), inner ℂ (A x u) (J v) = inner ℂ (J u) (A x v))
      (w : (Fin 3 → ℝ) → ℂ) (B : (Fin 3 → ℝ) → Lp ℂ 2 μ →L[ℂ] D)
      (hL : ∀ x, B x ∘L (w x • J - A x) = 1) (hR : ∀ x, (w x • J - A x) ∘L B x = 1)
      (hCompact : ∀ x, IsCompactOperator (J ∘L B x))
      (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ (Lp ℂ 2 μ)) (u : (Fin 3 → ℝ) → ι → D)
      (eig : (Fin 3 → ℝ) → ι → ℝ)
      (hLift : ∀ x i, J (u x i) = b x i)
      (hEig : ∀ x i, A x (u x i) = (eig x i : ℂ) • b x i)
      (hLower : ∀ x i, L ≤ eig x i) (hGap : ∀ x i, eig x i ≠ F)
      (x₀ : Fin 3 → ℝ) (hOccupied : ∃ i, eig x₀ i < F),
    let c := wannierGapCircleCenter (L - 1) F
    let R := wannierGapCircleRadius (L - 1) F
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    let Q (z : Fin 3 → ℂ) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
    let t := {z | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H z)}
    IsOpen t ∧ ∃ (C : (Fin 3 → ℝ) → Finset ι) (r : ℕ),
      (∀ x i, i ∈ C x ↔ eig x i < F) ∧ (∀ x, (C x).card = r + 1) ∧
      (WannierHilbertThreeFaceFluxZero (fun p => Q (wannierGappedMomentum p)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := sorry

/-- A real continuous cell potential gives a symmetric multiplication operator. -/
lemma real_cell_potential_symmetric (V : (Fin 3 → ℝ) → ℝ) (hV : Continuous V) :
    (wannierFourierPhysicalPotential (fun x => (V x : ℂ)) (Complex.continuous_ofReal.comp hV)).IsSymmetric := by
  sorry

/-- Once the physical common graph and its Fourier resolvent
parametrization are identified, spectral symmetry, a compact reference
inverse, an eigenbasis on a common index, and the uniform lower bound
all follow. The Fermi assumptions refer directly to the physical fiber. -/
theorem wannier_real_cell_fermi_gap_localization_of_fourier_graph
    (V : (Fin 3 → ℝ) → ℝ) (hV : Continuous V)
    (T : Lp ℂ 2 wannierFourierCellMeasure ≃ₗᵢ[ℂ] WannierFiberCoefficients)
    (F : ℝ) :
    let μ := wannierFourierCellMeasure
    let V₀ := fun x => (V x : ℂ)
    let hV₀ := Complex.continuous_ofReal.comp hV
    let core := wannierPeriodicSchrodingerCore μ V₀ hV₀
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let H := wannierBlochGraphPolynomial J (wannierSchrodingerHamiltonian core) (wannierSchrodingerMomentum core)
    let A (x : Fin 3 → ℝ) := H (fun i => (x i : ℂ))
    let Vc := T.toContinuousLinearEquiv.conjContinuousAlgEquiv (wannierFourierPhysicalPotential V₀ hV₀)
    let m : ℝ := ‖Vc‖ + 1
    let Jf (k : Fin 3 → ℝ) := wannierPeriodicFreeInclusion k m (by dsimp [m]; positivity)
    let Af (k : Fin 3 → ℝ) := 1 - (m : ℂ) • Jf k + Vc ∘L Jf k
    let L := min (-‖Vc‖) (F - 1)
    ∀ (S : (Fin 3 → ℝ) → D ≃L[ℂ] WannierFiberCoefficients)
      (hJ : ∀ k v, T (J v) = Jf k (S k v))
      (hH : ∀ k v, T (A k v) = Af k (S k v))
      (hGap : ∀ k v, J v ≠ 0 → A k v ≠ (F : ℂ) • J v)
      (x₀ : Fin 3 → ℝ)
      (hOccupied : ∃ (e : ℝ) (v : D), e < F ∧ J v ≠ 0 ∧ A x₀ v = (e : ℂ) • J v),
    let c := wannierGapCircleCenter (L - 1) F
    let R := wannierGapCircleRadius (L - 1) F
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    let Q (z : Fin 3 → ℂ) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
    let t := {z | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H z)}
    IsOpen t ∧ ∃ r : ℕ,
      WannierHilbertThreeFaceFluxZero (fun p => Q (wannierGappedMomentum p)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t := sorry

/-- Three-dimensional Fermi-band localization for the physical periodic
Schrödinger fiber with a real continuous potential. The spectral assumption
is that the fixed Fermi level has no fiber eigenvector and that the occupied
cluster is nonempty at one momentum. -/
theorem wannier_real_periodic_schrodinger_fermi_gap_localization
    (V : (Fin 3 → ℝ) → ℝ) (hV : Continuous V) (F : ℝ) :
    let μ := wannierFourierCellMeasure
    let V₀ := fun x => (V x : ℂ)
    let hV₀ := Complex.continuous_ofReal.comp hV
    let W := wannierFourierPhysicalPotential V₀ hV₀
    let core := wannierPeriodicSchrodingerCore μ V₀ hV₀
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let H := wannierBlochGraphPolynomial J (wannierSchrodingerHamiltonian core) (wannierSchrodingerMomentum core)
    let A (x : Fin 3 → ℝ) := H (fun i => (x i : ℂ))
    ∀ (hGap : ∀ k v, J v ≠ 0 → A k v ≠ (F : ℂ) • J v)
      (x₀ : Fin 3 → ℝ)
      (hOccupied : ∃ (e : ℝ) (v : D), e < F ∧ J v ≠ 0 ∧ A x₀ v = (e : ℂ) • J v),
    let L := min (-‖W‖) (F - 1)
    let c := wannierGapCircleCenter (L - 1) F
    let R := wannierGapCircleRadius (L - 1) F
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    let Q (z : Fin 3 → ℂ) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
    let t := {z | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H z)}
    IsOpen t ∧ ∃ r : ℕ,
      WannierHilbertThreeFaceFluxZero (fun p => Q (wannierGappedMomentum p)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t := sorry

end Coelestis.SolidElectronic
