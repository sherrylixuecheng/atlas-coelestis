/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Quantum.UnitaryProcess
public import IndivisibleStochasticMechanics.Stochastic.ApproxDivision

/-!
# Interference as the cross terms of `|Θ|²`

Write the evolution from `0` to `t` as an evolution to `t'` followed by `W = U(t) U(t')†`, so
`U(t) = W U(t')`. The Born rule then gives

  `Γᵢⱼ(t) = |∑ₖ Wᵢₖ U(t')ₖⱼ|² = ∑ₖ |Wᵢₖ|² Γₖⱼ(t') + Iᵢⱼ(t, t')`,

where the **interference term** `I` collects the cross terms `k ≠ l`. Without interference
the process would compose like a Markov chain through `t'`, with the unistochastic matrix
`|W|²`; the interference term is exactly what breaks that. The decomposition is elementary;
it makes concrete, in Barandes' framework (arXiv:2302.10778), how interference and
indivisibility are linked.

## Main results

* `ISM.norm_sq_mul_apply`: `|W Θ|² = |W|² |Θ|² + interference`.
* `ISM.GenStochasticProcess.ofUnitary_Γ_eq_add_interference`: `Γ(t) = |W|² Γ(t') + I`.
* `ISM.GenStochasticProcess.ofUnitary_isDivisionEvent_of_interference_eq_zero`: no
  interference after `t'` makes `t'` a division event.
* `ISM.GenStochasticProcess.ofUnitary_divisionDefect_le_of_interference`: small
  interference bounds the division defect. The interference matrix is the `qCor` of
  Barandes, Hasan and Kagan (arXiv:2512.18105, eq. 20).
* `ISM.Qubit.interference_pi_div_four` (in `Examples/Qubit`): for the qubit,
  `I₀₀(π/2, π/4) = -1/2`.

## References

* J. A. Barandes, *The Stochastic-Quantum Correspondence*, arXiv:2302.10778.
* J. A. Barandes, M. Hasan, D. Kagan, *The CHSH Game, Tsirelson's Bound, and Causal
  Locality*, Phys. Rev. A 114, 022208 (2026), arXiv:2512.18105.
-/

@[expose] public section

open Matrix

namespace ISM

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `‖∑ₖ aₖ‖² = ∑ₖ ‖aₖ‖² + ∑_{k ≠ l} Re(āₖ aₗ)`. -/
theorem norm_sum_sq_eq (a : n → ℂ) :
    ‖∑ k, a k‖ ^ 2 = ∑ k, ‖a k‖ ^ 2 + ∑ k, ∑ l ∈ Finset.univ.erase k, (star (a k) * a l).re := by
  have h : ((‖∑ k, a k‖ ^ 2 : ℝ) : ℂ) = ∑ k, ∑ l, star (a k) * a l := by
    push_cast
    rw [← Complex.conj_mul', ← Complex.star_def, star_sum, Finset.sum_mul_sum]
  have h' : ‖∑ k, a k‖ ^ 2 = (∑ k, ∑ l, star (a k) * a l).re := by
    rw [← h, Complex.ofReal_re]
  rw [h', Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Complex.star_def,
    Complex.conj_mul']
  norm_cast

/-- The **interference term** of `Γ = |W Θ|²`: the cross terms
`∑_{k ≠ l} Re(conj(Wᵢₖ Θₖⱼ) · Wᵢₗ Θₗⱼ)` that the Born rule adds to the "classical"
composition `∑ₖ |Wᵢₖ|² |Θₖⱼ|²`. -/
noncomputable def interference (W Θ : Matrix n n ℂ) (i j : n) : ℝ :=
  ∑ k, ∑ l ∈ Finset.univ.erase k, (star (W i k * Θ k j) * (W i l * Θ l j)).re

/-- `|W Θ|²ᵢⱼ = (|W|² |Θ|²)ᵢⱼ + interference`. -/
theorem norm_sq_mul_apply (W Θ : Matrix n n ℂ) (i j : n) :
    ‖(W * Θ) i j‖ ^ 2 = ∑ k, ‖W i k‖ ^ 2 * ‖Θ k j‖ ^ 2 + interference W Θ i j := by
  rw [Matrix.mul_apply, norm_sum_sq_eq, interference]
  simp [mul_pow]

namespace GenStochasticProcess

/-- **Interference as the obstruction to dividing.** For a unitary process and any two times,
`Γ(t) = Δ Γ(t') + I(t, t')`, where `Δ = |U(t) U(t')†|²` is the unistochastic matrix one would
use if the process were divisible at `t'`, and `I` is the interference term. -/
theorem ofUnitary_Γ_eq_add_interference (U : ℝ → Matrix n n ℂ)
    (hU : ∀ t, U t ∈ unitaryGroup n ℂ) (h0 : U 0 = 1) (t t' : ℝ) (i j : n) :
    (ofUnitary U hU h0).Γ t i j =
      ((Matrix.of fun i k => ‖(U t * (U t')ᴴ) i k‖ ^ 2) * (ofUnitary U hU h0).Γ t') i j +
        interference (U t * (U t')ᴴ) (U t') i j := by
  have hW : U t = U t * (U t')ᴴ * U t' := by
    rw [Matrix.mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp (hU t'), mul_one]
  rw [ofUnitary_Γ_apply, hW, norm_sq_mul_apply, ← hW, Matrix.mul_apply]
  simp

/-- If the interference term vanishes for every `t ≥ t'`, then `t'` is a division event.
Contrapositive: a time that is not a division event shows interference. -/
theorem ofUnitary_isDivisionEvent_of_interference_eq_zero (U : ℝ → Matrix n n ℂ)
    (hU : ∀ t, U t ∈ unitaryGroup n ℂ) (h0 : U 0 = 1) {t' : ℝ} (ht' : 0 ≤ t')
    (hI : ∀ t, t' ≤ t → ∀ i j, interference (U t * (U t')ᴴ) (U t') i j = 0) :
    (ofUnitary U hU h0).IsDivisionEvent t' := by
  refine ⟨ht', fun t => Matrix.of fun i k => ‖(U t * (U t')ᴴ) i k‖ ^ 2, fun t ht => ⟨?_, ?_⟩⟩
  · have hm : U t * (U t')ᴴ ∈ unitaryGroup n ℂ := by
      rw [← star_eq_conjTranspose]; exact Submonoid.mul_mem _ (hU t) (Unitary.star_mem (hU t'))
    exact (isUnistochastic_normSq hm).mem_colStochastic
  · ext i j
    rw [ofUnitary_Γ_eq_add_interference U hU h0 t t' i j, hI t ht i j, add_zero]

/-- **Interference bounds the division defect.** If, for every `t ≥ t'` and every initial
configuration `j`, the interference terms satisfy `∑ᵢ |Iᵢⱼ(t, t')| ≤ 2δ`, then the division
defect of `t'` is at most `δ`. The interference matrix is the `qCor(t ← t' ← t₀)` of
Barandes, Hasan and Kagan (arXiv:2512.18105, eq. 20), so this bounds our division defect by
the size of their discrepancy. -/
theorem ofUnitary_divisionDefect_le_of_interference (U : ℝ → Matrix n n ℂ)
    (hU : ∀ t, U t ∈ unitaryGroup n ℂ) (h0 : U 0 = 1) {t' δ : ℝ} (hδ : 0 ≤ δ)
    (hI : ∀ t, t' ≤ t → ∀ j, ∑ i, |interference (U t * (U t')ᴴ) (U t') i j| ≤ 2 * δ) :
    (ofUnitary U hU h0).divisionDefect t' ≤ δ := by
  refine divisionDefect_le _ hδ fun t ht => ?_
  have hm : U t * (U t')ᴴ ∈ unitaryGroup n ℂ := by
    rw [← star_eq_conjTranspose]; exact Submonoid.mul_mem _ (hU t) (Unitary.star_mem (hU t'))
  refine ((ofUnitary U hU h0).factorDefect_le (isUnistochastic_normSq hm).mem_colStochastic).trans
    (colTV_le hδ fun j => ?_)
  have : ∀ i, |(ofUnitary U hU h0).Γ t i j - ((Matrix.of fun i k => ‖(U t * (U t')ᴴ) i k‖ ^ 2) *
      (ofUnitary U hU h0).Γ t') i j| = |interference (U t * (U t')ᴴ) (U t') i j| := fun i => by
    rw [ofUnitary_Γ_eq_add_interference U hU h0 t t' i j, add_sub_cancel_left]
  simp_rw [this]
  linarith [hI t ht j]

end GenStochasticProcess

end ISM
