import Mathlib

/-!
# Region transfer, Bloch vectors and gap opening for the rectangular lattice (CD-03)

Theory: the Kronig-Penney dispersion of CD-03 compares a transfer-matrix discriminant with the
cosine of the Bloch phase; the wave equation and the Bloch vector are not part of that entry.
Setting: real wave numbers in the well and the barrier (energy above the barrier).
Proved: a solution of `y'' = -q² y` is propagated by the region transfer matrix; a real two by
two matrix of determinant one and trace `2 cos θ` has a Bloch vector; at total phase `n π` the
discriminant has modulus above one unless `sin (q_w w) = 0`.
Proof sketch: two constants of motion; the characteristic equation; the addition formula.
Not covered: completeness of the band spectrum, energies below the barrier.
Catalogue id: CD-03. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Matrix

/-- Kronig-Penney discriminant in terms of the two wave numbers and widths. -/
noncomputable def kpDiscriminant (qb qw b w : ℝ) : ℝ :=
  Real.cos (qb * b) * Real.cos (qw * w) -
    (qb / qw + qw / qb) / 2 * Real.sin (qb * b) * Real.sin (qw * w)

/-- A solution of the constant-potential wave equation is carried across a region of width `x`
by the region transfer matrix. -/
theorem region_transfer_of_wave_equation {q : ℝ} (hq : q ≠ 0) {y y' : ℝ → ℝ}
    (hFirst : ∀ x, HasDerivAt y (y' x) x) (hSecond : ∀ x, HasDerivAt y' (-(q ^ 2) * y x) x)
    (x : ℝ) :
    y x = Real.cos (q * x) * y 0 + Real.sin (q * x) / q * y' 0 ∧
      y' x = -(q * Real.sin (q * x)) * y 0 + Real.cos (q * x) * y' 0 := by
  sorry

/-- A real cell matrix with determinant one and trace `2 cos θ` has a nonzero vector that is
multiplied by the Bloch phase. -/
theorem exists_bloch_vector (M : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) (hDet : M.det = 1)
    (hTrace : M.trace = 2 * Real.cos θ) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      M.map (Complex.ofReal : ℝ → ℂ) *ᵥ v = Complex.exp (θ * Complex.I) • v := by
  sorry

/-- Discriminant at total phase `n π`. -/
theorem kpDiscriminant_at_resonance {qb qw b w : ℝ} (n : ℕ)
    (hPhase : qb * b + qw * w = n * Real.pi) :
    kpDiscriminant qb qw b w =
      (-1) ^ n * (1 + ((qb / qw + qw / qb) / 2 - 1) * Real.sin (qw * w) ^ 2) := by
  sorry

/-- For unequal wave numbers every energy with total phase `n π` lies in a gap, unless the well
phase is a multiple of `π`. -/
theorem kp_gap_open_at_resonance {qb qw b w : ℝ} (hqb : 0 < qb) (hqw : 0 < qw) (hne : qb ≠ qw)
    (n : ℕ) (hPhase : qb * b + qw * w = n * Real.pi) (hWell : Real.sin (qw * w) ≠ 0) :
    1 < |kpDiscriminant qb qw b w| := by
  sorry

/-- Not every resonance opens a gap: with `q_w w = π` and `q_b b = 2π` the discriminant is a
band edge from both sides, `|D| = 1`, although the wave numbers differ. -/
theorem kp_closed_gap_counterexample :
    |kpDiscriminant (2 * Real.pi) Real.pi 1 1| = 1 := by
  sorry

end Coelestis.CondensedMatter
