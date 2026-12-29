import CoelestisStatements.GeneralRelativity.NullCutFirstCutArea

/-!
# GR-27 · Geometric area of smooth variable-time null cuts in one chart

The parametrized cut map is `y ↦ F(y, t(y))`. Its derivative includes the derivative
of the cut time. The term along the null generator makes no contribution to
the induced metric when the fixed-time screen columns are orthogonal to that
generator. A regular C² null generator family with prescribed initial screen
orthogonality propagates this condition. The existing first-cut Raychaudhuri
comparison then compares the areas computed from the actual derivatives of
the two cut maps. The cut time is differentiable and nonnegative, the first
screen determinant is positive, and both area densities are integrable.

The theorem uses a common prescribed label measure on one regular chart.
For coordinate Lebesgue measure the densities give parametrized Gram area.
Identifying these integrals with area of the cut images requires control of
parametrization multiplicity. The causal horizon, joining generators, and
chart-independent manifold area are separate geometric steps.
Hawking, *Black Holes in General Relativity*, Commun. Math. Phys. 25 (1972),
152–166, Sect. 2 (pp. 154–157), provides the horizon-area context (doi:10.1007/BF01877517).

Catalogue id: GR-27.
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike
open scoped ContDiff

namespace Coelestis.GeneralRelativity

/-- Label derivatives of the generator family, with its affine time held fixed. -/
noncomputable def generatorScreenJacobian {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) × ℝ → Fin n → ℝ) (p : (ι → ℝ) × ℝ) : Matrix (Fin n) ι ℝ :=
  Matrix.of fun a A => fderiv ℝ F p (Pi.single A 1, 0) a

/-- The pullback metric formed with the actual derivative of a cut map. -/
noncomputable def nullCutGraphMetric {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (cut : (ι → ℝ) → Fin n → ℝ)
    (y : ι → ℝ) : Matrix ι ι ℝ :=
  let J : Matrix (Fin n) ι ℝ := Matrix.of fun a A => fderiv ℝ cut y (Pi.single A 1) a
  Jᵀ * g (cut y) * J

/-- The induced metric of a variable-time cut equals the transported screen
metric. The additional time derivative contributes only along the orthogonal
null direction. -/
theorem null_cut_graph_metric_eq_screen {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) × ℝ → Fin n → ℝ) (t : (ι → ℝ) → ℝ) (y : ι → ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℝ)
    (hF : DifferentiableAt ℝ F (y, t y)) (ht : DifferentiableAt ℝ t y)
    (hFlow : HasDerivAt (fun r => F (y, r)) k (t y))
    (hSymm : (g (F (y, t y)))ᵀ = g (F (y, t y)))
    (hNull : k ⬝ᵥ (g (F (y, t y)) *ᵥ k) = 0)
    (hOrth : ∀ A, k ⬝ᵥ (g (F (y, t y)) *ᵥ (generatorScreenJacobian F (y, t y))ᵀ A) = 0) :
    nullCutGraphMetric g (fun z => F (z, t z)) y =
      (generatorScreenJacobian F (y, t y))ᵀ * g (F (y, t y)) *
        generatorScreenJacobian F (y, t y) := by
  sorry

/-- The area densities of the actual initial and variable-time cut maps obey
the regular single-chart null generator area comparison. -/
theorem null_cut_graph_area_le_of_generator_family {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ} (hgL : IsLorentzianCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0) (hn : 2 < n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    [MeasurableSpace (ι → ℝ)] (μ : Measure (ι → ℝ))
    (F : (ι → ℝ) × ℝ → Fin n → ℝ) (hF : ContDiff ℝ 2 F) (t : (ι → ℝ) → ℝ)
    (ht : Differentiable ℝ t)
    (hLater : ∀ y, 0 ≤ t y)
    (hFU : ∀ y s, 0 ≤ s → F (y, s) ∈ U)
    (hFlow : ∀ y s, 0 ≤ s → HasDerivAt (fun r => F (y, r)) (v (F (y, s))) s)
    (hTangent : ∀ y s, 0 ≤ s → v (F (y, s)) ≠ 0)
    (hRotationFree : ∀ y s, 0 ≤ s → rotation g v (F (y, s)) = 0)
    (hNullEnergy : ∀ y s, 0 ≤ s →
      0 ≤ ∑ a, ∑ b, ricci g a b (F (y, s)) * v (F (y, s)) a * v (F (y, s)) b)
    (hScreenNull : ∀ y A,
      v (F (y, 0)) ⬝ᵥ (g (F (y, 0)) *ᵥ fderiv ℝ F (y, 0) (Pi.single A 1, 0)) = 0)
    (hFirstPositive : ∀ y,
      0 < ((generatorScreenJacobian F (y, 0))ᵀ * g (F (y, 0)) *
        generatorScreenJacobian F (y, 0)).det)
    (hFirstArea : Integrable (fun y => Real.sqrt
      (nullCutGraphMetric g (fun z => F (z, 0)) y).det) μ)
    (hLaterArea : Integrable (fun y => Real.sqrt
      (nullCutGraphMetric g (fun z => F (z, t z)) y).det) μ) :
    (∫ y, Real.sqrt (nullCutGraphMetric g (fun z => F (z, 0)) y).det ∂μ) ≤
      ∫ y, Real.sqrt (nullCutGraphMetric g (fun z => F (z, t z)) y).det ∂μ := by
  sorry

end Coelestis.GeneralRelativity
