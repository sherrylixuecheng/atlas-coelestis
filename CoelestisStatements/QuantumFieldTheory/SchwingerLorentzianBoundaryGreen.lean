import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedDeterminant

/-!
# Finite-time Dirac boundary Green operator and relative determinant

Use the residual and independently prescribed initial coordinates to
solve the forced first-order Dirac equation. Replacing its initial
negative coordinate by the outgoing negative-energy coefficient
changes one boundary datum. After Cauchy inversion this is an
identity plus a rank-one map on the space of source and boundary data.

This is a fixed-bulk, relative boundary determinant for a finite-time
Dirac block. Forman, *Functional determinants and geometry*,
doi:10.1007/BF01391828, studies the general elliptic zeta determinant
reduction to boundary data. The construction here uses a finite-rank
relative map, with no spectral-cut or spacetime determinant assertion.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex MeasureTheory
open scoped Interval Matrix

namespace Coelestis.QuantumFieldTheory

/-- Data for the forced Dirac equation, followed by negative and
positive boundary coordinates. -/
abbrev SchwingerDiracBoundaryData := (C(ℝ, ℂ) × C(ℝ, ℂ)) × (ℂ × ℂ)

/-- The Dirac differential expression after multiplication by the
constant inverse principal coefficient. -/
def IsSchwingerForcedDiracMode (b k M : ℝ) (f g : C(ℝ, ℂ)) (x y : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt x (-I * ((↑(k + b * t) : ℂ) * x t + M * y t) + f t) t ∧
    HasDerivAt y (-I * ((M : ℂ) * x t - ↑(k + b * t) * y t) + g t) t

/-- Coordinates in a normalized negative incoming solution and its
charge-conjugate partner. -/
def schwingerDiracFrameCoordinates (u v x y : ℂ) : ℂ × ℂ :=
  (star u * x + star v * y, -v * x + u * y)

/-- The Cauchy Green solution obtained by integrating the source in the
evolving frame and reconstructing the spinor. -/
noncomputable def schwingerDiracCauchyGreen (u v : ℝ → ℂ)
    (d : SchwingerDiracBoundaryData) (t : ℝ) : ℂ × ℂ :=
  let a := d.2.1 + ∫ s in 0..t, (schwingerDiracFrameCoordinates (u s) (v s) (d.1.1 s) (d.1.2 s)).1
  let c := d.2.2 + ∫ s in 0..t, (schwingerDiracFrameCoordinates (u s) (v s) (d.1.1 s) (d.1.2 s)).2
  (u t * a - star (v t) * c, v t * a + star (u t) * c)

/-- The second boundary functional replaces the initial negative
coordinate by the final negative-energy coefficient. -/
noncomputable def schwingerDiracMixedBoundaryUpdate (p M T : ℝ) (u v : ℝ → ℂ)
    (d : SchwingerDiracBoundaryData) : SchwingerDiracBoundaryData :=
  let U := schwingerDiracCauchyGreen u v d T
  (d.1, (schwingerNegativeBandAmplitude p M U.1 U.2, d.2.2))

/-- The boundary correction changes only this one-dimensional data
space. The finite-rank determinant of the relative operator is its
determinant on that space. -/
noncomputable def schwingerDiracBoundaryRelativeDet (p M T : ℝ) (u v : ℝ → ℂ) : ℂ :=
  Matrix.det (Matrix.diagonal (fun _ : Fin 1 =>
    (schwingerDiracMixedBoundaryUpdate p M T u v (0, (1, 0))).2.1))

/-- Inverse candidate for the relative boundary operator, obtained
by solving for the initial negative coordinate. -/
noncomputable def schwingerDiracBoundaryPullback (p M T : ℝ) (u v : ℝ → ℂ)
    (d : SchwingerDiracBoundaryData) : SchwingerDiracBoundaryData :=
  let α := schwingerNegativeBandAmplitude p M (u T) (v T)
  let β := (schwingerDiracMixedBoundaryUpdate p M T u v (d.1, (0, d.2.2))).2.1
  (d.1, ((d.2.1 - β) / α, d.2.2))

/-- The reference-normalized determinant is the determinant on the
one-dimensional correction space of the composed boundary maps. -/
noncomputable def schwingerDiracBoundaryRatioDet (p p₀ M T : ℝ)
    (u v u₀ v₀ : ℝ → ℂ) : ℂ :=
  Matrix.det (Matrix.diagonal (fun _ : Fin 1 =>
    (schwingerDiracMixedBoundaryUpdate p M T u v
      (schwingerDiracBoundaryPullback p₀ M T u₀ v₀ (0, (1, 0)))).2.1))

/-- Symmetric diagonal value of the mixed Green kernel. The
one-half identity averages the two sides of the Cauchy jump.
The rank-one term enforces the outgoing boundary condition. -/
noncomputable def schwingerDiracGreenCoincidence (u v : ℝ → ℂ) (α β : ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • 1 - Matrix.vecMulVec ![u t, v t]
    ![(α * star (u t) - β * v t) / α, (α * star (v t) + β * u t) / α]

/-- The Cauchy Green map solves the forced differential equation and is
unique for the prescribed initial coordinates. -/
theorem schwinger_dirac_cauchy_green (b k M : ℝ) (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (d : SchwingerDiracBoundaryData) :
    let G := schwingerDiracCauchyGreen u v d
    IsSchwingerForcedDiracMode b k M d.1.1 d.1.2 (fun t => (G t).1) (fun t => (G t).2) ∧
    schwingerDiracFrameCoordinates (u 0) (v 0) (G 0).1 (G 0).2 = d.2 ∧
    ∀ x y : ℝ → ℂ, IsSchwingerForcedDiracMode b k M d.1.1 d.1.2 x y →
      schwingerDiracFrameCoordinates (u 0) (v 0) (x 0) (y 0) = d.2 →
      ∀ t, (x t, y t) = G t := by
  sorry

/-- The relative mixed-versus-Cauchy map is the identity plus a single
complex-linear boundary correction. Its determinant on the correction
space is the outgoing negative-band coefficient of the incoming mode. -/
theorem schwinger_dirac_boundary_relative_rank_one
    (p M T : ℝ) (u v : ℝ → ℂ) (hu : Continuous u) (hv : Continuous v) :
    (∃ ℓ : SchwingerDiracBoundaryData →ₗ[ℂ] ℂ, ∀ d,
      schwingerDiracMixedBoundaryUpdate p M T u v d = d + (0, (ℓ d, 0))) ∧
    schwingerDiracBoundaryRelativeDet p M T u v =
      schwingerNegativeBandAmplitude p M (u T) (v T) := by
  sorry

/-- With nonzero relative determinant, the mixed problem has a unique
solution. Its inverse corrects the Cauchy negative
coordinate by the scalar outgoing boundary residual. -/
theorem schwinger_dirac_mixed_green
    (b k M T : ℝ) (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (hDet : schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T) ≠ 0)
    (d : SchwingerDiracBoundaryData) :
    let p := k + b * T
    let R := schwingerDiracMixedBoundaryUpdate p M T u v
    let α := schwingerNegativeBandAmplitude p M (u T) (v T)
    let d₀ : SchwingerDiracBoundaryData :=
      (d.1, ((d.2.1 - (R (d.1, (0, d.2.2))).2.1) / α, d.2.2))
    let G := schwingerDiracCauchyGreen u v d₀
    IsSchwingerForcedDiracMode b k M d.1.1 d.1.2 (fun t => (G t).1) (fun t => (G t).2) ∧
    (schwingerDiracFrameCoordinates (u 0) (v 0) (G 0).1 (G 0).2).2 = d.2.2 ∧
    schwingerNegativeBandAmplitude p M (G T).1 (G T).2 = d.2.1 ∧
    ∀ x y : ℝ → ℂ, IsSchwingerForcedDiracMode b k M d.1.1 d.1.2 x y →
      (schwingerDiracFrameCoordinates (u 0) (v 0) (x 0) (y 0)).2 = d.2.2 →
      schwingerNegativeBandAmplitude p M (x T) (y T) = d.2.1 →
      ∀ t, (x t, y t) = G t := by
  sorry

/-- The two relative boundary maps are inverse when the outgoing
coefficient of the incoming solution is nonzero. -/
theorem schwinger_dirac_boundary_pullback_inverse (p M T : ℝ) (u v : ℝ → ℂ)
    (hα : schwingerNegativeBandAmplitude p M (u T) (v T) ≠ 0) :
    Function.LeftInverse (schwingerDiracBoundaryPullback p M T u v)
      (schwingerDiracMixedBoundaryUpdate p M T u v) ∧
    Function.RightInverse (schwingerDiracBoundaryPullback p M T u v)
      (schwingerDiracMixedBoundaryUpdate p M T u v) := by
  sorry

/-- Relative boundary determinants divide when the reference operator
is invertible. The two systems use the same source and boundary-data
space. -/
theorem schwinger_dirac_boundary_ratio_det (p p₀ M T : ℝ) (u v u₀ v₀ : ℝ → ℂ)
    (hα₀ : schwingerNegativeBandAmplitude p₀ M (u₀ T) (v₀ T) ≠ 0) :
    schwingerDiracBoundaryRatioDet p p₀ M T u v u₀ v₀ =
      schwingerNegativeBandAmplitude p M (u T) (v T) /
        schwingerNegativeBandAmplitude p₀ M (u₀ T) (v₀ T) := by
  sorry

/-- The zero-field Dirac operator with unchanged spectral endpoint
conditions has a unit-modulus relative boundary determinant. Its
reference inverse therefore exists, and normalization by it preserves
the imaginary part of the switched logarithmic action. -/
theorem schwinger_dirac_boundary_vacuum_normalization (b k M T : ℝ) (hM : 0 < M)
    (u v : ℝ → ℂ) :
    ∃ u₀ v₀ : ℝ → ℂ, IsSchwingerDiracMode 0 k M u₀ v₀ ∧
      (∀ t, Complex.normSq (u₀ t) + Complex.normSq (v₀ t) = 1) ∧
      schwingerPositiveEnergyWeight k M (u₀ 0) (v₀ 0) = 0 ∧
      Function.Bijective (schwingerDiracMixedBoundaryUpdate k M T u₀ v₀) ∧
      ‖schwingerDiracBoundaryRelativeDet k M T u₀ v₀‖ = 1 ∧
      (-I * Complex.log (schwingerDiracBoundaryRatioDet (k + b * T) k M T u v u₀ v₀)).im =
        (-I * Complex.log (schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T))).im := by
  sorry

/-- The outgoing coefficient of a first variation, divided by the
unperturbed coefficient, is the negative Green trace against the
bulk perturbation. For a trace-free perturbation the jump term
drops out. The first variation is given as a solution of the
inhomogeneous equation with zero initial data. -/
theorem schwinger_dirac_fixed_row_green_trace_variation
    (b k M p T : ℝ) (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hTrace : ∀ t, Matrix.trace (Q t) = 0)
    (f g : C(ℝ, ℂ)) (hSource : ∀ t,
      f t = Q t 0 0 * u t + Q t 0 1 * v t ∧
      g t = Q t 1 0 * u t + Q t 1 1 * v t)
    (x y : ℝ → ℂ) (hVariation : IsSchwingerForcedDiracMode b k M f g x y)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hα : schwingerNegativeBandAmplitude p M (u T) (v T) ≠ 0) :
    let α := schwingerNegativeBandAmplitude p M (u T) (v T)
    let β := schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T))
    schwingerNegativeBandAmplitude p M (x T) (y T) / α =
      -(∫ t in 0..T, Matrix.trace (schwingerDiracGreenCoincidence u v α β t * Q t)) := by
  sorry

/-- The physical outgoing row is the fixed-row trace variation
evaluated at the pulse's final kinetic momentum. -/
theorem schwinger_dirac_green_trace_variation
    (b k M T : ℝ) (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hTrace : ∀ t, Matrix.trace (Q t) = 0)
    (f g : C(ℝ, ℂ)) (hSource : ∀ t,
      f t = Q t 0 0 * u t + Q t 0 1 * v t ∧
      g t = Q t 1 0 * u t + Q t 1 1 * v t)
    (x y : ℝ → ℂ) (hVariation : IsSchwingerForcedDiracMode b k M f g x y)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hα : schwingerNegativeBandAmplitude (k + b * T) M (u T) (v T) ≠ 0) :
    let p := k + b * T
    let α := schwingerNegativeBandAmplitude p M (u T) (v T)
    let β := schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T))
    schwingerNegativeBandAmplitude p M (x T) (y T) / α =
      -(∫ t in 0..T, Matrix.trace (schwingerDiracGreenCoincidence u v α β t * Q t)) := by
  sorry

end Coelestis.QuantumFieldTheory
