import CoelestisStatements.CondensedMatter.TKNNProjectorKuboAssembly
import CoelestisStatements.CondensedMatter.TKNNCompositeChernAssembly
import CoelestisStatements.SolidElectronic.WannierTimeReversalFlux

/-!
# CD-12 · Matrix Kubo response of a composite occupied subspace

Differentiate idempotence and commutation in the fixed orbital coordinates,
then transport those two identities to a unitary energy basis at the evaluation
point. The occupied–empty spectral gap suffices for the interband denominator.
The real part of the Kubo density has the negative of the BS-57 trace-curvature
sign, since `(i z).re = -z.im`. Pointwise energy bases may vary without any
differentiability assumption. Integrating over the square yields the same
signed projector Chern integral, and the composite-frame flux theorem makes
it an integer from periodicity or the explicit unitary edge transition data.
A smooth square frame and energy data are supplied.
-/

set_option autoImplicit false
open MeasureTheory Coelestis.SolidElectronic
open scoped Matrix

namespace Coelestis.CondensedMatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Interband Hall density with the derivatives taken in fixed orbital
coordinates and then expressed in the pointwise energy basis. -/
noncomputable def tknnMatrixHallIntegrand
    (A : ℝ × ℝ → Matrix ι ι ℂ) (k : ℝ × ℝ)
    (W : Matrix ι ι ℂ) (energy : ι → ℝ) (occ : Finset ι) : ℂ :=
  tknnInterbandHallIntegrand energy occ (fun μ =>
    Wᴴ * wannierProjectorDerivative A k (if μ = 0 then (1, 0) else (0, 1)) * W)

/-- Kubo Hall conductance on the positively oriented Brillouin square.
The matrix derivative is taken before changing to the pointwise basis. -/
noncomputable def tknnMatrixHallConductance (e hbar : ℝ) (A W : ℝ × ℝ → Matrix ι ι ℂ)
    (energy : ℝ × ℝ → ι → ℝ) (occ : Finset ι) : ℝ :=
  e ^ 2 / hbar * (1 / (2 * Real.pi) ^ 2) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      (tknnMatrixHallIntegrand A (x, y) (W (x, y)) (energy (x, y)) occ).re

/-- The occupied projector's normalized curvature integral in the TKNN
orientation, opposite to the positive-imaginary trace convention. -/
noncomputable def tknnProjectorChernIntegral (P : ℝ × ℝ → Matrix ι ι ℂ) : ℝ :=
  -(1 / (2 * Real.pi)) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      wannierProjectorTraceCurvature P (1, 0) (0, 1) (x, y)

/-- The Kubo sign convention gives minus the imaginary projector commutator
trace. Both tangent constraints follow from differentiating the matrix families. -/
theorem tknnMatrixHallIntegrand_eq_neg_projectorTraceCurvature
    (A P : ℝ × ℝ → Matrix ι ι ℂ) (k : ℝ × ℝ)
    (W : Matrix ι ι ℂ) (energy : ι → ℝ) (occ : Finset ι)
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) k)
    (hP : ∀ i j, DifferentiableAt ℝ (fun q => P q i j) k)
    (hIdem : ∀ q, P q * P q = P q) (hComm : ∀ q, A q * P q = P q * A q)
    (hUnit : W * Wᴴ = 1)
    (hEnergy : Wᴴ * A k * W = Matrix.diagonal (fun i => (energy i : ℂ)))
    (hOcc : Wᴴ * P k * W = tknnOccupationProjector occ)
    (hGap : ∀ n ∈ occ, ∀ m ∉ occ, energy n ≠ energy m) :
    (tknnMatrixHallIntegrand A k W energy occ).re =
      -wannierProjectorTraceCurvature P (1, 0) (0, 1) k := by
  sorry

/-- The matrix Kubo conductance equals e²/h times the signed projector Chern
integral. This equality precedes any edge matching or integrality argument. -/
theorem tknn_matrixHallConductance_eq_projectorChernIntegral
    (e hbar : ℝ) (A P W : ℝ × ℝ → Matrix ι ι ℂ)
    (energy : ℝ × ℝ → ι → ℝ) (occ : Finset ι)
    (hA : ∀ i j, Differentiable ℝ (fun k => A k i j))
    (hP : ∀ i j, Differentiable ℝ (fun k => P k i j))
    (hIdem : ∀ k, P k * P k = P k) (hComm : ∀ k, A k * P k = P k * A k)
    (hUnit : ∀ k, W k * (W k)ᴴ = 1)
    (hEnergy : ∀ k, (W k)ᴴ * A k * W k = Matrix.diagonal (fun i => (energy k i : ℂ)))
    (hOcc : ∀ k, (W k)ᴴ * P k * W k = tknnOccupationProjector occ)
    (hGap : ∀ k, ∀ n ∈ occ, ∀ m ∉ occ, energy k n ≠ energy k m) :
    tknnMatrixHallConductance e hbar A W energy occ =
      e ^ 2 / (2 * Real.pi * hbar) * tknnProjectorChernIntegral P := by
  sorry

/-- For a supplied smooth orthonormal occupied frame on the momentum square
with unitary opposite-edge transitions, the signed projector Chern integral is
integer and the matrix Kubo conductance is that integer times e²/h. Only the
occupied–empty gap enters the response formula. -/
theorem tknn_matrixHallConductance_integer_of_composite_frame
    {r : Type*} [Fintype r] [DecidableEq r] (e hbar : ℝ)
    (A W : ℝ × ℝ → Matrix ι ι ℂ) (energy : ℝ × ℝ → ι → ℝ) (occ : Finset ι)
    (U : ℝ × ℝ → Matrix ι r ℂ) (Gx Gy : ℝ → Matrix r r ℂ) (α β : ℝ → ℝ)
    (hA : ∀ i j, Differentiable ℝ (fun k => A k i j))
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1)
    (hComm : ∀ k, A k * (U k * (U k)ᴴ) = (U k * (U k)ᴴ) * A k)
    (hUnit : ∀ k, W k * (W k)ᴴ = 1)
    (hEnergy : ∀ k, (W k)ᴴ * A k * W k = Matrix.diagonal (fun i => (energy k i : ℂ)))
    (hOcc : ∀ k, (W k)ᴴ * (U k * (U k)ᴴ) * W k = tknnOccupationProjector occ)
    (hGap : ∀ k, ∀ n ∈ occ, ∀ m ∉ occ, energy k n ≠ energy k m)
    (hGx : ∀ i j, ContDiff ℝ 1 (fun y => Gx y i j))
    (hGy : ∀ i j, ContDiff ℝ 1 (fun x => Gy x i j))
    (hUnitX : ∀ y, (Gx y)ᴴ * Gx y = 1)
    (hUnitY : ∀ x, (Gy x)ᴴ * Gy x = 1)
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hRight : ∀ y, U (2 * Real.pi, y) = U (0, y) * Gx y)
    (hTop : ∀ x, U (x, 2 * Real.pi) = U (x, 0) * Gy x)
    (hDetX : ∀ y, (Gx y).det = Complex.exp ((α y : ℂ) * Complex.I))
    (hDetY : ∀ x, (Gy x).det = Complex.exp ((β x : ℂ) * Complex.I)) :
    ∃ C : ℤ, tknnProjectorChernIntegral (fun q => U q * (U q)ᴴ) = C ∧
      tknnMatrixHallConductance e hbar A W energy occ = e ^ 2 / (2 * Real.pi * hbar) * C := by
  sorry

/-- The composite-band TKNN quantization for a supplied smooth square gauge whose
occupied projector matches across opposite edges. The determinant winding
follows from this periodicity. -/
theorem tknn_matrixHallConductance_integer_of_periodic_projector
    {r : Type*} [Fintype r] [DecidableEq r] (e hbar : ℝ)
    (A W : ℝ × ℝ → Matrix ι ι ℂ) (energy : ℝ × ℝ → ι → ℝ) (occ : Finset ι)
    (U : ℝ × ℝ → Matrix ι r ℂ)
    (hA : ∀ i j, Differentiable ℝ (fun k => A k i j))
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1)
    (hComm : ∀ k, A k * (U k * (U k)ᴴ) = (U k * (U k)ᴴ) * A k)
    (hUnit : ∀ k, W k * (W k)ᴴ = 1)
    (hEnergy : ∀ k, (W k)ᴴ * A k * W k = Matrix.diagonal (fun i => (energy k i : ℂ)))
    (hOcc : ∀ k, (W k)ᴴ * (U k * (U k)ᴴ) * W k = tknnOccupationProjector occ)
    (hGap : ∀ k, ∀ n ∈ occ, ∀ m ∉ occ, energy k n ≠ energy k m)
    (hPeriodicX : ∀ y, U (2 * Real.pi, y) * (U (2 * Real.pi, y))ᴴ =
      U (0, y) * (U (0, y))ᴴ)
    (hPeriodicY : ∀ x, U (x, 2 * Real.pi) * (U (x, 2 * Real.pi))ᴴ =
      U (x, 0) * (U (x, 0))ᴴ) :
    ∃ C : ℤ, tknnProjectorChernIntegral (fun q => U q * (U q)ᴴ) = C ∧
      tknnMatrixHallConductance e hbar A W energy occ = e ^ 2 / (2 * Real.pi * hbar) * C := by
  sorry

end Coelestis.CondensedMatter
