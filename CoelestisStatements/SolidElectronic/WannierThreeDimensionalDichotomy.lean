import CoelestisStatements.SolidElectronic.WannierThreeDimensionalRankOne

/-!
# BS-15 · Three face fluxes and a continuous line frame on the three-torus

A continuous unit section pulled back to any coordinate torus can be
approximated there by smooth Fourier fields. Orthogonal projection retains
a uniform nonzero lower bound and a smooth normalization supplies a
periodic unit field. The trace-curvature identity and Stokes give zero
flux on that face. Applying this argument to all three coordinate faces
gives the necessary direction of the three-dimensional rank-one criterion.
The sufficient direction uses the finite step slab construction.

The real projector is smooth of order two and periodic in all three
directions. The sufficient direction constructs a real cylinder seed on
the first face and glues it using zero flux there. The result is about
continuous sections of a finite-dimensional complex line and the coordinate trace
fluxes. For the localization dichotomy and the three-dimensional
matching construction see Brouder et al.,
https://doi.org/10.1103/PhysRevLett.98.046402, and Cornean and Monaco,
https://arxiv.org/abs/1703.06308.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- A continuous unit frame on the torus that spans the real projector
on the closed unit momentum cell. -/
def WannierThreeDimensionalUnitSection {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) : Prop :=
  ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), ι → ℂ),
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      let w := v ((x : UnitAddCircle), (y : UnitAddCircle), (z : UnitAddCircle))
      (∑ i, conj (w i) * w i) = 1 ∧ Q (x, y, z) *ᵥ w = w

/-- The trace-curvature flux of a smooth real unit-torus projector
vanishes if it has a continuous unit section on that torus. -/
theorem wannier_real_face_flux_zero_of_unit_section {ι : Type*} [Fintype ι]
    (Q : ℝ × ℝ → Matrix ι ι ℂ) (hSmooth : ∀ i j, ContDiff ℝ 2 (fun p => Q p i j))
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hIdem : ∀ p, Q p * Q p = Q p)
    (hX : ∀ y, Function.Periodic (fun x => Q (x, y)) 1)
    (hY : ∀ x, Function.Periodic (fun y => Q (x, y)) 1)
    (g : C(UnitAddCircle × UnitAddCircle, ι → ℂ))
    (hFrame : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      let v := g ((x : UnitAddCircle), (y : UnitAddCircle))
      (∑ i, conj (v i) * v i) = 1 ∧ Q (x, y) *ᵥ v = v) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature Q (1, 0) (0, 1) k) = 0 := by
  sorry

/-- A smooth orthogonal rank-one projector on the real two-torus has a
continuous periodic unit seed if its trace-curvature flux vanishes. -/
theorem wannier_real_face_unit_seed_of_flux_zero {ι : Type*} [Fintype ι]
    (Q : ℝ × ℝ → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 Q)
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hIdem : ∀ p, Q p * Q p = Q p)
    (hX : ∀ y, Function.Periodic (fun x => Q (x, y)) 1)
    (hY : ∀ x, Function.Periodic (fun y => Q (x, y)) 1)
    (hFlux : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
      wannierProjectorTraceCurvature Q (1, 0) (0, 1) k) = 0) :
    ∃ f : ℝ × ℝ → ι → ℂ, Continuous f ∧
      (∀ y, Function.Periodic (fun x => f (x, y)) 1) ∧
      (∀ x, Function.Periodic (fun y => f (x, y)) 1) ∧
      ∀ p, (∑ i, ‖f p i‖ ^ 2) = 1 ∧ Q p *ᵥ f p = f p := by
  sorry

/-- On a periodic rank-one band over the three-torus, the three
coordinate trace-curvature fluxes vanish exactly when there is a continuous unit frame. -/
theorem wannier_rank_one_three_dimensional_flux_zero_iff_unit_section {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 Q)
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hIdem : ∀ p, Q p * Q p = Q p)
    (hPerX : ∀ y z, Function.Periodic (fun x => Q (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => Q (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => Q (x, y, z)) 1)
    : ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (0, p)) (1, 0) (0, 1) k) = 0 ∧
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) ↔
      WannierThreeDimensionalUnitSection Q := by
  sorry

/-- With a holomorphic extension of the three-dimensional projector, the
three zero face fluxes produce a periodic holomorphic normalized line frame. -/
theorem wannier_rank_one_three_dimensional_holomorphic_frame {ι : Type*} [Fintype ι]
    (Q : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 Q)
    (hRank : ∀ p, (Q p).rank = 1) (hHerm : ∀ p, (Q p).IsHermitian)
    (hIdem : ∀ p, Q p * Q p = Q p)
    (hPerX : ∀ y z, Function.Periodic (fun x => Q (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => Q (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => Q (x, y, z)) 1)
    (P : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 3 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hCompat : ∀ x : Fin 3 → ℝ,
      Q (x 0 / (2 * Real.pi), x 1 / (2 * Real.pi), x 2 / (2 * Real.pi)) = P (fun j => x j))
    (hFlux : ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (0, p)) (1, 0) (0, 1) k) = 0 ∧
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
        (fun p : ℝ × ℝ => Q (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0)) :
    ∃ (V : (Fin 3 → ℂ) → ι → ℂ) (t : Set (Fin 3 → ℂ)),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i, DifferentiableOn ℂ (fun z => V z i) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      ∀ x : Fin 3 → ℝ, (∑ i, ‖V (fun j => x j) i‖ ^ 2) = 1 ∧
        Submodule.span ℂ {V (fun j => x j)} = (P (fun j => x j)).mulVecLin.range := by
  sorry

end Coelestis.SolidElectronic
