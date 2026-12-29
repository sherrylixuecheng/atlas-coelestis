import Coelestis.GeneralRelativity.NullCutFirstCutArea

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
  let E := generatorScreenJacobian F (y, t y)
  let J : Matrix (Fin n) ι ℝ :=
    Matrix.of fun a A => fderiv ℝ (fun z => F (z, t z)) y (Pi.single A 1) a
  let G := g (F (y, t y))
  have hGraph : HasFDerivAt (fun z => (z, t z))
      ((ContinuousLinearMap.id ℝ (ι → ℝ)).prod (fderiv ℝ t y)) y :=
    (hasFDerivAt_id y).prodMk ht.hasFDerivAt
  have hCut : fderiv ℝ (fun z => F (z, t z)) y =
      (fderiv ℝ F (y, t y)).comp
        ((ContinuousLinearMap.id ℝ (ι → ℝ)).prod (fderiv ℝ t y)) :=
    (hF.hasFDerivAt.comp y hGraph).fderiv
  have hTime : fderiv ℝ F (y, t y) (0, 1) = k := by
    have hPath : HasDerivAt (fun r : ℝ => (y, r)) (0, 1) (t y) :=
      (hasDerivAt_const (t y) y).prodMk (hasDerivAt_id (t y))
    exact (hF.hasFDerivAt.comp_hasDerivAt (t y) hPath).unique hFlow
  have hColumn (A : ι) : Jᵀ A = Eᵀ A + (fderiv ℝ t y (Pi.single A 1)) • k := by
    change fderiv ℝ (fun z => F (z, t z)) y (Pi.single A 1) =
      fderiv ℝ F (y, t y) (Pi.single A 1, 0) + (fderiv ℝ t y (Pi.single A 1)) • k
    rw [hCut]
    change fderiv ℝ F (y, t y) (Pi.single A 1, fderiv ℝ t y (Pi.single A 1)) = _
    have hDecomp :
        (Pi.single A 1, fderiv ℝ t y (Pi.single A 1)) =
          (Pi.single A 1, 0) + (fderiv ℝ t y (Pi.single A 1)) •
            ((0, 1) : (ι → ℝ) × ℝ) := by
      apply Prod.ext <;> simp
    rw [hDecomp, map_add, map_smul, hTime]
  have hOrth' (A : ι) : k ⬝ᵥ (G *ᵥ Eᵀ A) = 0 := hOrth A
  have hNull' : k ⬝ᵥ (G *ᵥ k) = 0 := hNull
  have hOpp (A : ι) : Eᵀ A ⬝ᵥ (G *ᵥ k) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Gᵀ = G from hSymm, dotProduct_comm]
    exact hOrth A
  change Jᵀ * G * J = Eᵀ * G * E
  ext A B
  simp only [mul_mul_apply, hColumn, mulVec_add, mulVec_smul, add_dotProduct,
    dotProduct_add, dotProduct_smul, smul_dotProduct, hOpp, hOrth', hNull', smul_zero, add_zero]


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
  have hFdiff := hF.differentiable (by norm_num)
  have hOrth (y : ι → ℝ) (s : ℝ) (hs : 0 ≤ s) (A : ι) :
      v (F (y, s)) ⬝ᵥ (g (F (y, s)) *ᵥ (generatorScreenJacobian F (y, s))ᵀ A) = 0 :=
    screen_null_orthogonal hgL.1 hv hgeo hnull
      (γ := fun r => F (y, r)) (u := fun r => fderiv ℝ F (y, r) (Pi.single A 1, 0))
      (hFU y) (hFlow y)
      (fun _ hr a => screen_transport_of_generator_family hgL.1.isOpen hv F hF hFU hFlow
        y hr a A) (hScreenNull y A) hs
  have hFirstEq : (fun y => Real.sqrt (nullCutGraphMetric g (fun z => F (z, 0)) y).det) =
      fun y => Real.sqrt ((generatorScreenJacobian F (y, 0))ᵀ * g (F (y, 0)) *
        generatorScreenJacobian F (y, 0)).det := by
    funext y
    rw [null_cut_graph_metric_eq_screen F (fun _ => 0) y g (v (F (y, 0)))
      (hFdiff (y, 0)) (differentiableAt_const _) (hFlow y 0 le_rfl)
      (hgL.1.symm _ (hFU y 0 le_rfl)) (hnull _ (hFU y 0 le_rfl)) (hOrth y 0 le_rfl)]
  have hLaterEq : (fun y => Real.sqrt (nullCutGraphMetric g (fun z => F (z, t z)) y).det) =
      fun y => Real.sqrt ((generatorScreenJacobian F (y, t y))ᵀ * g (F (y, t y)) *
        generatorScreenJacobian F (y, t y)).det := by
    funext y
    rw [null_cut_graph_metric_eq_screen F t y g (v (F (y, t y)))
      (hFdiff (y, t y)) (ht y) (hFlow y (t y) (hLater y))
      (hgL.1.symm _ (hFU y (t y) (hLater y))) (hnull _ (hFU y (t y) (hLater y)))
      (hOrth y (t y) (hLater y))]
  rw [hFirstEq] at hFirstArea ⊢
  rw [hLaterEq] at hLaterArea ⊢
  exact null_cut_area_le_of_generator_family_first_cut hgL hv hgeo hnull hn hDim μ F hF
    t hLater hFU hFlow hTangent hRotationFree hNullEnergy hScreenNull hFirstPositive
    hFirstArea hLaterArea

end Coelestis.GeneralRelativity
