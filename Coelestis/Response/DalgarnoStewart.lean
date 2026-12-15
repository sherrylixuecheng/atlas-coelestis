import FQChem.StatePrep.PerturbationTheory.RayleighSchrodinger

/-!
# RS-12 · Dalgarno–Stewart interchange

Work in a finite orthonormal eigenbasis of the unperturbed Hamiltonian, at a reference
level separated from all other levels. The two perturbation matrices are Hermitian.
Interchanging them in the first-order response matrix element conjugates the
complex amplitude, so the real contribution to the second-order cross term is invariant.
In the spectral sum, each term has a real denominator, and Hermiticity interchanges
the incoming and outgoing matrix elements under conjugation.
-/

namespace Coelestis.Response

open FQChem.StatePrep.PerturbationTheory

/-- The ordered response amplitude is `⟨k|A|ψ₁ᴮ⟩`, with the first-order state from QM-06. -/
noncomputable def interchangeAmplitude {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (A B : Matrix ι ι ℂ) (k : ι) : ℂ :=
  ∑ i, A k i * firstResponse e B k i

/-- **RS-12.1.** The complex response amplitudes for the two orders are conjugates. -/
theorem dalgarnoStewart_interchange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (A B : Matrix ι ι ℂ) (k : ι)
    (_hSimple : Nondegenerate e k) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    interchangeAmplitude e A B k = (starRingEnd ℂ) (interchangeAmplitude e B A k) := by
  unfold interchangeAmplitude
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = k
  · simp [firstResponse, hi]
  · rw [firstResponse, firstResponse, ite_eq_right hi, ite_eq_right hi, map_mul, map_div₀,
      Complex.conj_ofReal]
    change A k i * (B i k / ↑(e k - e i)) = star (B k i) * (star (A i k) / ↑(e k - e i))
    rw [hB.apply i k, hA.apply k i]
    ring

end Coelestis.Response
