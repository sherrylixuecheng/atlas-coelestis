import CoelestisStatements.SolidElectronic.WannierCylinderClutching
import CoelestisStatements.SolidElectronic.WannierJointStripLocalization

/-!
# BS-15 · Two-dimensional rank-one Wannier localization from a zero-flux cylinder

A smooth normalized cylinder section of a rank-one periodic projector is
specified on the unit cell. Its vertical seam is a smooth unit phase.
Zero Berry flux removes the seam and gives a continuous torus seed.
The conversion to angular momenta multiplies each cylinder coordinate by
`2π`. Periodic reduction transfers the projector equation from the closed
cell to all real angular momenta. The seed is uniformly nonvanishing on
the compact torus, so a projected Fourier approximation still spans the
line. The reflected Gram square root supplies a holomorphic normalization,
and the joint strip estimate gives localized Wannier coefficients.

The input is a cylinder section, whose construction from the projector
and whose curvature identification with the continuum Chern class are
separate tasks. There is no restriction to a fixed orbital seed.
For the seam and localization arguments see Cornean, Monaco and Teufel,
§3, https://arxiv.org/abs/1603.06752, and Brouder et al.,
https://doi.org/10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace Coelestis.SolidElectronic

/-- A zero-flux rank-one cylinder gives a normalized Bloch line frame whose
two-dimensional Wannier coefficients share a positive decay rate. -/
theorem wannier_rank_one_localization_of_cylinder_zero_flux {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).rank = 1)
    {B : ℝ} (hB : 0 < B)
    (hUpper : ∀ (x : Fin 2 → ℝ) (v : ι → ℂ), ‖P (fun j => x j) *ᵥ v‖ ≤ B * ‖v‖)
    (u : ι → ℝ × ℝ → ℂ) (g : ℝ → ℂ)
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (hg : ContDiff ℝ 1 g)
    (hUnit : ∀ y, ‖g y‖ = 1)
    (hNorm : ∀ k, ∑ i, conj (u i k) * u i k = 1)
    (hVertical : ∀ i x, u i (x, 1) = u i (x, 0))
    (hSeam : ∀ i y, u i (1, y) = g y * u i (0, y))
    (hFixed : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      P ![((2 * Real.pi * x : ℝ) : ℂ), ((2 * Real.pi * y : ℝ) : ℂ)] *ᵥ
        (fun i => u i (x, y)) = fun i => u i (x, y))
    (hFlux : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), berryConnectionCurl
      (berrySectionConnection u (1, 0)) (berrySectionConnection u (0, 1)) k) = 0) :
    ∃ (V : (Fin 2 → ℂ) → ι → ℂ) (t : Set (Fin 2 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i, DifferentiableOn ℂ (fun z => V z i) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      (∀ x : Fin 2 → ℝ, (∑ i, ‖V (fun j => x j) i‖ ^ 2) = 1 ∧
        Submodule.span ℂ {V (fun j => x j)} = (P (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧
      ∀ (i : ι) (m n : ℤ),
        ‖wannierTwoDimensionalCoeff (fun z w => V ![z, w] i) m n‖ ≤
          M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) := by
  sorry

end Coelestis.SolidElectronic
