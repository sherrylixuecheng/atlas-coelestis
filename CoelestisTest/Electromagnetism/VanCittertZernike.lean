import Coelestis.Electromagnetism.VanCittertZernike

set_option autoImplicit false

/-!
# Tests for the finite van Cittert–Zernike theorem

Non-vacuity: two sources (`ι = Fin 2`) and a two-member ensemble (`Ω = Fin 2`) with amplitude
rows `a 0 = (1, 1)` and `a 1 = (1, −1)`. The cross average `1·1 + 1·(−1)` vanishes and each
self-average is `2 = |Ω| · 1`, so the sources are incoherent with unit intensities.

Known answers:
* the definition, computed directly: a single fixed (coherent) source of amplitude 1 at `θ = 0`
  gives `Γ ≡ 1`;
* the theorem on the witness, sources at `θ = 0, 1`, `κ = 1`: `Γ(x, x) = 2` and
  `Γ(π, 0) = 1 + e^{−iπ} = 0` (a zero of fringe visibility).
-/

namespace Coelestis.Electromagnetism.Test.VanCittertZernike

open Complex ComplexConjugate Coelestis.Electromagnetism

/-- Witness amplitudes: realization `ω`, source `k`. -/
private def aw : Fin 2 → Fin 2 → ℂ := ![![1, 1], ![1, -1]]

/-- Witness source positions `θ = (0, 1)`. -/
private def θw : Fin 2 → ℝ := ![0, 1]

private lemma aw_incoherent (j k : Fin 2) :
    ∑ ω, aw ω j * conj (aw ω k) =
      (Fintype.card (Fin 2) : ℂ) * (if j = k then ((fun _ : Fin 2 => (1 : ℝ)) j : ℂ) else 0) := by
  fin_cases j <;> fin_cases k <;> norm_num [aw, Fin.sum_univ_two]

/-- Known answer of the definitions: one coherent unit source at `θ = 0` has `Γ ≡ 1`. -/
example (x₁ x₂ : ℝ) :
    mutualCoherence (fun (_ : Unit) (_ : Unit) => (1 : ℂ)) 1 (fun _ => 0) x₁ x₂ = 1 := by
  simp [mutualCoherence, farField]

/-- Intensities of the two incoherent witness sources add: `Γ(x, x) = 2`. -/
example (x : ℝ) : mutualCoherence aw 1 θw x x = 2 := by
  rw [mutualCoherence_diag aw (fun _ => 1) 1 θw aw_incoherent x]
  norm_num [Fin.sum_univ_two]

/-- Known answer from the theorem: `Γ(π, 0) = 1 + e^{−iπ} = 0`. -/
example : mutualCoherence aw 1 θw Real.pi 0 = 0 := by
  rw [mutualCoherence_eq_fourier aw (fun _ => 1) 1 θw aw_incoherent Real.pi 0]
  simp [Fin.sum_univ_two, θw, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- Degree-of-coherence bound on the witness: `‖Γ(x₁, x₂)‖ ≤ 2`. -/
example (x₁ x₂ : ℝ) : ‖mutualCoherence aw 1 θw x₁ x₂‖ ≤ 2 := by
  have h := norm_mutualCoherence_le aw (fun _ => 1) 1 θw aw_incoherent (fun _ => zero_le_one)
    x₁ x₂
  norm_num [Fin.sum_univ_two] at h
  exact h

end Coelestis.Electromagnetism.Test.VanCittertZernike
