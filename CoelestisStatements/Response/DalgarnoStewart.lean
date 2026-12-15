import FQChem.StatePrep.PerturbationTheory.RayleighSchrodinger

/-!
# RS-12 · Dalgarno–Stewart interchange

In a finite orthonormal eigenbasis, take a nondegenerate reference level and two
Hermitian perturbations. The response to the second perturbation gives an ordered
mixed matrix element with the first. Swapping their roles conjugates this complex
amplitude and preserves its real part. The states here are the formal first-order
responses in intermediate normalization.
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
  sorry

end Coelestis.Response
