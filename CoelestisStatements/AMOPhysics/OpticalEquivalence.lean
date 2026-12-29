import CoelestisStatements.AMOPhysics.CoherentStates
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# AM-13 · Optical equivalence theorem: P-representation and `g⁽²⁾(0) ≥ 1` (statement)

**Theory.** Sudarshan (1963) and Glauber (1963) showed that the state of a light beam can be
written as a weighted mixture of coherent states, `ρ = ∫ P(α) |α⟩⟨α| d²α` (the
Glauber–Sudarshan P-representation), and that expectation values of *normally ordered*
operators are then classical averages over `P`: `⟨a†ᵏ aˡ⟩ = ∫ P(α) α*ᵏ αˡ d²α` (the optical
equivalence theorem). When `P` is a genuine probability distribution the light is "classical"
(a statistical mixture of classical waves). For such light the zero-delay intensity
correlation `g⁽²⁾(0) = ⟨a†² a²⟩ / ⟨a† a⟩² = ⟨|α|⁴⟩_P / ⟨|α|²⟩_P²` is at least `1` by the
Cauchy–Schwarz inequality (no antibunching). A Fock state `|n⟩` with `n ≥ 1` has
`g⁽²⁾(0) = 1 - 1/n < 1`, so it has no non-negative P-function: it is nonclassical light.

**Setting.**
* One bosonic mode, with AM-12's coherent states `|α⟩` (`coherentState`) and their
  photon-number distribution `photonProb α n = |⟨n|α⟩|²`, reused, not redefined.
* A classical state is given by its P-function, a probability measure `P` on the complex plane
  (Borel sets of `ℂ`); point masses give finite mixtures `Σᵢ wᵢ |αᵢ⟩⟨αᵢ|`, `wᵢ ≥ 0`. Its
  photon-number distribution is `pRepProb P n = ∫ |⟨n|α⟩|² dP(α)`, the diagonal `⟨n|ρ|n⟩`.
* The normally ordered moments of the number operator are written as factorial moments of the
  photon-number distribution: `⟨a†ᵏ aᵏ⟩ = Σₙ n(n-1)⋯(n-k+1) pₙ` (`Nat.descFactorial`). The
  operator identity `a†ᵏ aᵏ = n̂(n̂-1)⋯(n̂-k+1)` behind this is standard and is used as the
  definition, not proved here.
* `g2 p = Σ n(n-1) pₙ / (Σ n pₙ)²` for a photon-number distribution `p` (Lean's `∑'` is `0`
  for a non-summable family, so the theorems assume the moments are finite). The Fock state
  `|n⟩` is BosonicLean's basis vector `single (Finsupp.single () n) 1`, and `numberDist ψ`
  is the photon-number distribution `|⟨n|ψ⟩|²` of a pure state.

**Statements.**
* `pRepProb_factorialMoment`: optical equivalence for the normally ordered number moments,
  `Σₙ n(n-1)⋯(n-k+1) pₙ = ∫ |α|^{2k} dP`, whenever the right side is finite.
* `pRepProb_hasSum_one`, `pRepProb_mean`, `pRepProb_secondFactorialMoment`: the cases
  `k = 0, 1, 2` (normalization, `⟨a†a⟩ = ∫|α|² dP`, `⟨a†²a²⟩ = ∫|α|⁴ dP`).
* `g2_pRepProb`: `g⁽²⁾(0) = ∫|α|⁴ dP / (∫|α|² dP)²`.
* `one_le_g2_pRepProb`: classical light that is not the vacuum has `g⁽²⁾(0) ≥ 1`.
* `g2_coherentState`: a coherent state `α ≠ 0` has `g⁽²⁾(0) = 1`.
* `g2_fockState`: the Fock state `|n⟩`, `n ≥ 1`, has `g⁽²⁾(0) = 1 - 1/n`.
* `fockState_no_classical_P`: no probability measure `P` on `ℂ` reproduces the photon-number
  distribution of `|n⟩`, `n ≥ 1`. No integrability is assumed: finiteness of `∫|α|⁴ dP`
  follows from the photon-number distribution.

**Not covered.** Sudarshan's existence theorem (every state has a P-representation as a
generalized function, possibly negative or more singular than a delta function); density
operators other than P-represented ones and normally ordered operators other than the monomials
`a†ᵏ aˡ` (the appended section proves `⟨a†ᵏ aˡ⟩ = Tr(ρ a†ᵏ aˡ) = ∫ ᾱᵏ αˡ dP` for all `k, l`
on the full number-basis matrix of `ρ`; the factorial-moment theorems above use only the diagonal
`⟨n|ρ|n⟩`); in those factorial-moment theorems, the operator identity
`a†ᵏaᵏ = n̂(n̂-1)⋯(n̂-k+1)`, which is used there as a definition; time-delayed `g⁽²⁾(τ)`, first-order
coherence, several modes, detectors, squeezed light and other nonclassicality criteria
(Mandel Q, negativity of the Wigner function). Nonclassicality is shown only for Fock states
`n ≥ 1` and only against non-negative P-functions that are measures; the vacuum `n = 0` is
the coherent state `α = 0` and is classical.

**Proof sketch.** For each `α`, `pₙ(α) = |⟨n|α⟩|²` is Poisson with rate `|α|²` (AM-12), whose
factorial moments are `Σₙ n(n-1)⋯(n-k+1) pₙ(α) = |α|^{2k}` (VR-08's `poisson_factorialMoment`).
Integrating over `P` and exchanging sum and integral (Tonelli, all terms non-negative) gives
the optical equivalence for these moments. With `m = ∫|α|² dP`,
`0 ≤ ∫ (|α|² - m)² dP = ∫|α|⁴ dP - m²`, so `g⁽²⁾(0) ≥ 1`. For `|n⟩`, `pₘ = δₘₙ` gives
`g⁽²⁾(0) = n(n-1)/n² = 1 - 1/n`; if a probability measure `P` produced this distribution,
Tonelli would make `∫|α|⁴ dP = n(n-1)` finite and `∫|α|² dP = n ≠ 0`, so `g⁽²⁾(0) ≥ 1`, a
contradiction.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AMOPhysics/OpticalEquivalence.lean` under the same names. Catalogue
id AM-13. Reused definitions: AM-12's `coherentState` and `photonProb`, BosonicLean's formal Fock
space and basis vectors (VR-03), and Mathlib's Bochner integral and probability measures.
-/

namespace Coelestis.AMOPhysics

open MeasureTheory BosonicLean.Fock BosonicLean.Fock.FormalFock

/-- Photon-number distribution `pₙ = ⟨n|ρ|n⟩ = ∫ P(α) |⟨n|α⟩|² d²α` of the light state
`ρ = ∫ P(α) |α⟩⟨α| d²α` whose Glauber–Sudarshan P-function is the probability measure `P` on the
complex plane. -/
noncomputable def pRepProb (P : Measure ℂ) (n : ℕ) : ℝ :=
  ∫ α, photonProb α n ∂P

/-- Photon-number distribution `|⟨n|ψ⟩|²` of a pure state of one mode. -/
noncomputable def numberDist (ψ : FormalFock Unit ℂ) (n : ℕ) : ℝ :=
  ‖ψ.coeff (Finsupp.single () n)‖ ^ 2

/-- The photon-number (Fock) state `|n⟩` of one mode. -/
noncomputable def fockState (n : ℕ) : FormalFock Unit ℂ :=
  single (Finsupp.single () n) 1

/-- Zero-delay second-order coherence of a photon-number distribution `p`:
`g⁽²⁾(0) = ⟨a†² a²⟩ / ⟨a† a⟩² = Σ n(n-1) pₙ / (Σ n pₙ)²`. -/
noncomputable def g2 (p : ℕ → ℝ) : ℝ :=
  (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * p n) / (∑' n : ℕ, (n : ℝ) * p n) ^ 2

/-- **Optical equivalence theorem, normally ordered number moments.** For classical light with
P-function `P` and finite `∫ |α|^{2k} dP`, `⟨a†ᵏ aᵏ⟩ = Σₙ n(n-1)⋯(n-k+1) pₙ = ∫ |α|^{2k} dP`. -/
theorem pRepProb_factorialMoment (P : Measure ℂ) [IsProbabilityMeasure P] (k : ℕ)
    (hInt : Integrable (fun α : ℂ => (‖α‖ ^ 2) ^ k) P) :
    HasSum (fun n : ℕ => ((n.descFactorial k : ℕ) : ℝ) * pRepProb P n)
      (∫ α, (‖α‖ ^ 2) ^ k ∂P) := by
  sorry

/-- **Normalization.** `Σₙ pₙ = 1`. -/
theorem pRepProb_hasSum_one (P : Measure ℂ) [IsProbabilityMeasure P] :
    HasSum (pRepProb P) 1 := by
  sorry

/-- **Mean photon number.** `⟨a†a⟩ = Σₙ n pₙ = ∫ |α|² dP`. -/
theorem pRepProb_mean (P : Measure ℂ) [IsProbabilityMeasure P]
    (hInt : Integrable (fun α : ℂ => ‖α‖ ^ 2) P) :
    HasSum (fun n : ℕ => (n : ℝ) * pRepProb P n) (∫ α, ‖α‖ ^ 2 ∂P) := by
  sorry

/-- **Second factorial moment.** `⟨a†²a²⟩ = Σₙ n(n-1) pₙ = ∫ |α|⁴ dP`. -/
theorem pRepProb_secondFactorialMoment (P : Measure ℂ) [IsProbabilityMeasure P]
    (hInt : Integrable (fun α : ℂ => ‖α‖ ^ 4) P) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * pRepProb P n) (∫ α, ‖α‖ ^ 4 ∂P) := by
  sorry

/-- **`g⁽²⁾(0)` in terms of the P-function.** If `∫|α|⁴ dP` is finite,
`g⁽²⁾(0) = ∫|α|⁴ dP / (∫|α|² dP)²`. -/
theorem g2_pRepProb (P : Measure ℂ) [IsProbabilityMeasure P]
    (hInt : Integrable (fun α : ℂ => ‖α‖ ^ 4) P) :
    g2 (pRepProb P) = (∫ α, ‖α‖ ^ 4 ∂P) / (∫ α, ‖α‖ ^ 2 ∂P) ^ 2 := by
  sorry

/-- **Classical light is not antibunched: `g⁽²⁾(0) ≥ 1`.** If the P-function is a probability
measure with finite `∫|α|⁴ dP` and the mean photon number `∫|α|² dP` is not zero (the light is
not the vacuum), then `g⁽²⁾(0) ≥ 1` (Cauchy–Schwarz). -/
theorem one_le_g2_pRepProb (P : Measure ℂ) [IsProbabilityMeasure P]
    (hInt : Integrable (fun α : ℂ => ‖α‖ ^ 4) P)
    (hNotVac : ∫ α, ‖α‖ ^ 2 ∂P ≠ 0) :
    1 ≤ g2 (pRepProb P) := by
  sorry

/-- **Coherent light has `g⁽²⁾(0) = 1`.** For `α ≠ 0` the Poisson distribution of `|α⟩` gives
`g⁽²⁾(0) = |α|⁴/|α|⁴ = 1`, the boundary case of the classical bound. -/
theorem g2_coherentState (α : ℂ) (hα : α ≠ 0) : g2 (photonProb α) = 1 := by
  sorry

/-- **A Fock state `|n⟩`, `n ≥ 1`, is antibunched: `g⁽²⁾(0) = 1 - 1/n < 1`.** -/
theorem g2_fockState (n : ℕ) (hn : 1 ≤ n) :
    g2 (numberDist (fockState n)) = 1 - 1 / (n : ℝ) := by
  sorry

/-- **A Fock state `|n⟩` with `n ≥ 1` has no non-negative P-function.** No probability measure
`P` on the complex plane gives the photon-number distribution `pₘ = δₘₙ` of `|n⟩`, i.e. `|n⟩` is
not a statistical mixture of coherent states. -/
theorem fockState_no_classical_P (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ P : Measure ℂ, IsProbabilityMeasure P ∧
      ∀ m : ℕ, pRepProb P m = numberDist (fockState n) m := by
  sorry

-- ==== appended: R-QA09-CP45-AM13 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ### Density-operator form of the optical equivalence theorem (AM-13)

For the P-representable state `ρ = ∫ P(α) |α⟩⟨α| d²α`, `pRepMatrix P m n = ⟨m|ρ|n⟩` is its full
number-basis matrix, off-diagonal elements included, and `normalOrderedElem k l m n` is the matrix
element `⟨m| a†ᵏ aˡ |n⟩` of the normally ordered product built from BosonicLean's ladder operators.
`pRepMatrix_normalMoment` proves `Tr(ρ a†ᵏ aˡ) = Σₙ Σₘ ⟨n|ρ|m⟩⟨m|a†ᵏaˡ|n⟩ = ∫ ᾱᵏ αˡ dP` for every
`k, l` (also `k ≠ l`) whenever `∫ |α|^{k+l} dP` is finite. The proofs are in
`Coelestis/AMOPhysics/OpticalEquivalence.lean`. -/

/-- Number-basis matrix `⟨m|ρ|n⟩ = ∫ ⟨m|α⟩ ⟨α|n⟩ dP(α)` of the density operator
`ρ = ∫ P(α) |α⟩⟨α| d²α` whose Glauber–Sudarshan P-function is the measure `P`. -/
noncomputable def pRepMatrix (P : Measure ℂ) (m n : ℕ) : ℂ :=
  ∫ α, (coherentState α).coeff (Finsupp.single () m) *
    starRingEnd ℂ ((coherentState α).coeff (Finsupp.single () n)) ∂P

/-- Number-basis matrix element `⟨m| a†ᵏ aˡ |n⟩` of the normally ordered product of BosonicLean's
creation and annihilation operators. -/
noncomputable def normalOrderedElem (k l m n : ℕ) : ℂ :=
  ((create () ^ k * annihilate () ^ l : Module.End ℂ (FormalFock Unit ℂ)) (fockState n)).coeff
    (Finsupp.single () m)

/-- **The diagonal of the P-represented density matrix is the photon-number distribution:**
`⟨n|ρ|n⟩ = ∫ |⟨n|α⟩|² dP = pRepProb P n`. -/
theorem pRepMatrix_diag (P : Measure ℂ) (n : ℕ) :
    pRepMatrix P n n = (pRepProb P n : ℂ) := by
  sorry

/-- **Optical equivalence theorem, density-operator form.** For the state
`ρ = ∫ P(α) |α⟩⟨α| d²α` with probability P-function `P` and finite `∫ |α|^{k+l} dP`, every normally
ordered moment is a classical average over `P`:
`⟨a†ᵏ aˡ⟩ = Tr(ρ a†ᵏ aˡ) = Σₙ Σₘ ⟨n|ρ|m⟩ ⟨m|a†ᵏ aˡ|n⟩ = ∫ ᾱᵏ αˡ dP(α)`, the trace series converging
to the integral. -/
theorem pRepMatrix_normalMoment (P : Measure ℂ) [IsProbabilityMeasure P] (k l : ℕ)
    (hInt : Integrable (fun α : ℂ => ‖α‖ ^ (k + l)) P) :
    HasSum (fun n : ℕ => ∑' m : ℕ, pRepMatrix P n m * normalOrderedElem k l m n)
      (∫ α, starRingEnd ℂ α ^ k * α ^ l ∂P) := by
  sorry

end Coelestis.AMOPhysics
