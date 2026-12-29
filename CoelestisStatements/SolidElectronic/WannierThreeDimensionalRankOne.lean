import CoelestisStatements.SolidElectronic.WannierThreeDimensionalSeam

/-!
# BS-15 · Three zero face fluxes give a rank-one Bloch section in three dimensions

The left face has an angular analytic projector extension. Its zero flux
gives a continuous periodic section by the two-dimensional criterion.
Fourier approximation and projection give a smooth nonzero edge field.
Repeated projections through small horizontal steps transport this field
across the slab. Compactness gives a single step size and a smooth
horizontal cutoff extends the section off the slab. The other two face
fluxes remove the remaining seam winding, giving a normalized continuous
section on the whole three-torus.

The hypotheses describe a real finite-dimensional smooth periodic
projector with one analytic face extension. Three-dimensional analytic
regularization and decay, higher rank, and the continuum Hamiltonian are
outside this theorem. For the three-dimensional matching-matrix method
see Cornean and Monaco, https://arxiv.org/abs/1703.06308.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- Transport a continuous unit seed from the base torus and remove the remaining
seam using the transverse fluxes. -/
theorem wannier_rank_one_three_dimensional_section_from_base {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 Q)
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hIdem : ∀ p, Q p * Q p = Q p)
    (hPerX : ∀ y z, Q (1, y, z) = Q (0, y, z))
    (hPerY : ∀ x z, Function.Periodic (fun y => Q (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => Q (x, y, z)) 1)
    (f : ℝ × ℝ → ι → ℂ) (hfCont : Continuous f)
    (hfX : ∀ y, Function.Periodic (fun x => f (x, y)) 1)
    (hfY : ∀ x, Function.Periodic (fun y => f (x, y)) 1)
    (hfFiber : ∀ p, (∑ i, ‖f p i‖ ^ 2) = 1 ∧ Q (0, p) *ᵥ f p = f p)
    (hFluxY : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0)
    (hFluxZ : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) :
    ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), ι → ℂ),
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
        let w := v ((x : UnitAddCircle), (y : UnitAddCircle), (z : UnitAddCircle))
        (∑ i, conj (w i) * w i) = 1 ∧ Q (x, y, z) *ᵥ w = w := by
  sorry

/-- Three vanishing coordinate-face fluxes give a global continuous unit
section of the rank-one projector in three dimensions. -/
theorem wannier_rank_one_three_dimensional_continuous_section {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 Q)
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hIdem : ∀ p, Q p * Q p = Q p)
    (hPerX : ∀ y z, Q (1, y, z) = Q (0, y, z))
    (hPerY : ∀ x z, Function.Periodic (fun y => Q (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => Q (x, y, z)) 1)
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hAnalytic : ∀ i j, AnalyticOnNhd ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hFace : ∀ p : ℝ × ℝ, Q (0, p) = wannierUnitCylinderProjector P p)
    (hFluxX : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (0, p)) (1, 0) (0, 1) k) = 0)
    (hFluxY : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0)
    (hFluxZ : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) :
    ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), ι → ℂ),
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
        let w := v ((x : UnitAddCircle), (y : UnitAddCircle), (z : UnitAddCircle))
        (∑ i, conj (w i) * w i) = 1 ∧ Q (x, y, z) *ᵥ w = w := by
  sorry

end Coelestis.SolidElectronic
