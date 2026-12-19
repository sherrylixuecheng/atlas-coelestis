import Coelestis.Plasma.WoltjerPeriodicModeInverse

/-!
# PL-12 · Periodic vector potential of a transverse Fourier polynomial

On the flat unit three-torus, a finite real Fourier expansion with nonzero
integer frequencies and transverse cosine and sine coefficients has a
periodic Coulomb-gauge potential. Coordinate derivatives of the synthesized
field identify its divergence and curl with finite sums of their symbols.
The construction excludes the constant mode. Infinite Fourier series and
boundary conditions on bounded physical domains remain separate.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Matrix
open scoped BigOperators

/-- Finite real Fourier synthesis, with wavevectors measured in radians. -/
noncomputable def woltjerSynthesis {ι : Type*} [Fintype ι]
    (k : ι → Fin 3 → ℝ) (B : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ n, ((B n).1 i * Real.cos (k n ⬝ᵥ x) + (B n).2 i * Real.sin (k n ⬝ᵥ x))

/-- Partial derivative obtained by moving along the corresponding coordinate line. -/
noncomputable def woltjerPartial (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (j i : Fin 3) : ℝ :=
  deriv (fun t : ℝ => A (x + Pi.single j t) i) 0

/-- Curl of a vector field in the flat Cartesian chart of the torus. -/
noncomputable def woltjerCurl (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ![woltjerPartial A x 1 2 - woltjerPartial A x 2 1,
    woltjerPartial A x 2 0 - woltjerPartial A x 0 2,
    woltjerPartial A x 0 1 - woltjerPartial A x 1 0]

/-- Divergence in the flat Cartesian chart. -/
noncomputable def woltjerDivergence (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, woltjerPartial A x j j

/-- Convert integer lattice frequencies to the wavevectors of the unit torus. -/
noncomputable def woltjerWaveVector (m : Fin 3 → ℤ) (j : Fin 3) : ℝ :=
  (m j : ℝ) * (2 * Real.pi)

private theorem woltjer_partial_synthesis {ι : Type*} [Fintype ι]
    (k : ι → Fin 3 → ℝ) (B : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (j i : Fin 3) :
    woltjerPartial (woltjerSynthesis k B) x j i =
      ∑ n, ((B n).1 i * (-Real.sin (k n ⬝ᵥ x) * k n j) +
        (B n).2 i * (Real.cos (k n ⬝ᵥ x) * k n j)) := by
  unfold woltjerPartial woltjerSynthesis
  apply HasDerivAt.deriv
  refine HasDerivAt.fun_sum (u := Finset.univ) fun n _ => ?_
  have hPhase : HasDerivAt (fun t : ℝ => k n ⬝ᵥ x + k n j * t) (k n j) 0 := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id (0 : ℝ)).const_mul (k n j)).const_add (k n ⬝ᵥ x))
  simpa [dotProduct_add, dotProduct_single] using
    ((hPhase.cos.const_mul ((B n).1 i)).fun_add (hPhase.sin.const_mul ((B n).2 i)))

private theorem woltjer_curl_synthesis {ι : Type*} [Fintype ι]
    (k : ι → Fin 3 → ℝ) (B : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    woltjerCurl (woltjerSynthesis k B) x =
      woltjerSynthesis k (fun n => woltjerModeCurl (k n) (B n)) x := by
  funext i
  fin_cases i <;>
    simp [woltjerCurl, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      woltjer_partial_synthesis, woltjerSynthesis, ← Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intro n hn <;>
    simp [woltjerModeCurl, cross_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem woltjer_divergence_synthesis {ι : Type*} [Fintype ι]
    (k : ι → Fin 3 → ℝ) (B : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hCos : ∀ n, k n ⬝ᵥ (B n).1 = 0) (hSin : ∀ n, k n ⬝ᵥ (B n).2 = 0)
    (x : Fin 3 → ℝ) :
    woltjerDivergence (woltjerSynthesis k B) x = 0 := by
  simp only [woltjerDivergence, woltjer_partial_synthesis]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro n hn
  rw [show (∑ j : Fin 3, ((B n).1 j * (-Real.sin (k n ⬝ᵥ x) * k n j) +
              (B n).2 j * (Real.cos (k n ⬝ᵥ x) * k n j))) =
      -Real.sin (k n ⬝ᵥ x) * (k n ⬝ᵥ (B n).1) +
       Real.cos (k n ⬝ᵥ x) * (k n ⬝ᵥ (B n).2) by
        simp only [dotProduct, Fin.sum_univ_three]
        ring, hCos n, hSin n]
  ring

private theorem woltjer_synthesis_periodic {ι : Type*} [Fintype ι]
    (m : ι → Fin 3 → ℤ) (B : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (j : Fin 3) :
    woltjerSynthesis (fun n => woltjerWaveVector (m n)) B (x + Pi.single j 1) =
      woltjerSynthesis (fun n => woltjerWaveVector (m n)) B x := by
  funext i
  unfold woltjerSynthesis
  apply Finset.sum_congr rfl
  intro n hn
  simp [dotProduct_add, dotProduct_single_one, woltjerWaveVector,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The explicit Fourier-polynomial potential is periodic, has curl B and is divergence-free. -/
theorem woltjer_torus_polynomial_potential {ι : Type*} [Fintype ι]
    (m : ι → Fin 3 → ℤ) (B : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hNonzero : ∀ n, woltjerWaveVector (m n) ⬝ᵥ woltjerWaveVector (m n) ≠ 0)
    (hCos : ∀ n, woltjerWaveVector (m n) ⬝ᵥ (B n).1 = 0)
    (hSin : ∀ n, woltjerWaveVector (m n) ⬝ᵥ (B n).2 = 0) :
    let k := fun n => woltjerWaveVector (m n)
    let A := woltjerSynthesis k (fun n => woltjerModePotential (k n) (B n))
    (∀ x j, A (x + Pi.single j 1) = A x) ∧
      (∀ x, woltjerCurl A x = woltjerSynthesis k B x) ∧
      (∀ x, woltjerDivergence A x = 0) := by
  let k := fun n => woltjerWaveVector (m n)
  have h (n : ι) := woltjer_mode_coulomb_inverse (k n) (B n).1 (B n).2
    (hNonzero n) (hCos n) (hSin n)
  refine ⟨woltjer_synthesis_periodic m _, ?_, ?_⟩
  · intro x
    rw [woltjer_curl_synthesis]
    have hCurl (n : ι) : woltjerModeCurl (k n) (woltjerModePotential (k n) (B n)) = B n := by
      simpa only [Prod.eta] using (h n).1
    exact congrArg (fun coeff => woltjerSynthesis k coeff x) (funext hCurl)
  · exact woltjer_divergence_synthesis k _ (fun n => (h n).2.1) (fun n => (h n).2.2)

end Coelestis.Plasma
