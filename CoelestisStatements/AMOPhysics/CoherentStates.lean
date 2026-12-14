import BosonicLean.Fock.Ladder
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# AM-12 · Coherent states: eigenvectors of `a` with Poissonian photon statistics (statement)

**Theory.** A coherent state of one mode of the radiation field (Glauber 1963) is an
eigenvector of the photon annihilation operator, `a|α⟩ = α|α⟩`, for an arbitrary complex
amplitude `α`. In the photon-number basis it is
`|α⟩ = e^{-|α|²/2} Σₙ αⁿ/√n! |n⟩`, so the probability of finding `n` photons is
`pₙ = |⟨n|α⟩|² = e^{-|α|²} |α|^{2n}/n!`: a Poisson distribution with mean `⟨n⟩ = |α|²` and
variance `⟨(n - ⟨n⟩)²⟩ = |α|²` (the "shot-noise" statistics of an ideal laser).

**Setting.**
* One bosonic mode. States are coefficient families in the number basis `|n⟩`: BosonicLean's
  formal Fock space `FormalFock Unit ℂ` with one mode `()`, the coefficient of `|n⟩` being
  `ψ.coeff (Finsupp.single () n)`. Its annihilation operator `annihilate ()`
  (`a|n⟩ = √n |n-1⟩`, imported for VR-03) is reused, not redefined. A formal Fock state need not
  be square-summable, so the eigenvalue equation is an identity of coefficient families;
  normalization is a separate `HasSum` statement.
* `coherentState α` has coefficients `e^{-|α|²/2} αⁿ/√n!`; `photonProb α n = |⟨n|α⟩|²`.

**Statements.**
* `annihilate_coherentState`: `a|α⟩ = α|α⟩` for every `α : ℂ` (every complex number is an
  eigenvalue of `a`).
* `eigenvector_eq_smul_coherentState`, `annihilate_eigenvector_iff`: the eigenvectors of `a`
  with eigenvalue `α` are exactly the multiples of `|α⟩` (each eigenvalue is non-degenerate),
  with the explicit multiple `e^{|α|²/2} ⟨0|ψ⟩`.
* `photonProb_eq_poisson`, `photonProb_eq_poissonMeasure`: `pₙ = e^{-|α|²}|α|^{2n}/n!`, the
  mass at `n` of Mathlib's Poisson distribution with rate `|α|²`.
* `photonProb_hasSum_one`: `Σₙ pₙ = 1`, i.e. `|α⟩` is normalized (derived, not assumed).
* `photonProb_mean`, `photonProb_variance`: mean and variance of the photon number are `|α|²`.
* `eigenvector_photon_statistics`: any normalized eigenvector of `a` with eigenvalue `α` has the
  same Poisson photon statistics (it equals `|α⟩` up to a phase).

**Not covered.** The displacement operator `D(α) = exp(α a† - α* a)` and `|α⟩ = D(α)|0⟩`;
overcompleteness, the resolution of the identity `π⁻¹ ∫ |α⟩⟨α| d²α = 1` and the
non-orthogonality `|⟨β|α⟩|² = e^{-|α-β|²}`; the Glauber–Sudarshan P-representation and
coherence functions (AM-13); minimum-uncertainty properties of quadratures; several modes;
squeezed states; time evolution under the oscillator Hamiltonian. Expectation values are written
as sums over the number distribution `Σ n pₙ`, not as `⟨α|a†a|α⟩` on a Hilbert space.

**Proof sketch.** `(a|α⟩)ₙ = √(n+1) e^{-|α|²/2} α^{n+1}/√(n+1)! = α (|α⟩)ₙ` using
`√(n+1)! = √(n+1) √n!`. Conversely `a ψ = α ψ` says `√(n+1) c_{n+1} = α cₙ`, so
`cₙ = c₀ αⁿ/√n!` by induction (VR-08's `eigen_coeff`). The Poisson moments are the factorial
moments `Σ n(n-1)…(n-k+1) e^{-S}Sⁿ/n! = S^k` (VR-08's `poisson_factorialMoment`), from the
exponential series. For a normalized eigenvector, `Σ |c₀|² Sⁿ/n! = |c₀|² e^S = 1` forces
`|c₀|² = e^{-S}`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AMOPhysics/CoherentStates.lean` under the same names. Catalogue id
AM-12. Reused definitions: BosonicLean's one-mode annihilation operator
(`BosonicLean.Fock.FormalFock.annihilate`, VR-03) and Mathlib's `ProbabilityTheory.poissonMeasure`.
-/

namespace Coelestis.AMOPhysics

open Complex BosonicLean.Fock BosonicLean.Fock.FormalFock

/-- Glauber's coherent state `|α⟩ = e^{-|α|²/2} Σₙ αⁿ/√n! |n⟩` of one bosonic mode, as a formal
Fock state: the coefficient of the number state `|n⟩` is `e^{-|α|²/2} αⁿ/√n!`. -/
noncomputable def coherentState (α : ℂ) : FormalFock Unit ℂ :=
  ⟨fun m => (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * α ^ m () / (Real.sqrt (m ()).factorial : ℂ)⟩

/-- Photon-number distribution of the coherent state: `pₙ = |⟨n|α⟩|²`. -/
noncomputable def photonProb (α : ℂ) (n : ℕ) : ℝ :=
  ‖(coherentState α).coeff (Finsupp.single () n)‖ ^ 2

/-- **Eigenvector of the annihilation operator.** `a|α⟩ = α|α⟩` for every complex `α`. -/
theorem annihilate_coherentState (α : ℂ) :
    annihilate () (coherentState α) = α • coherentState α := by
  sorry

/-- **Uniqueness.** Every eigenvector of `a` with eigenvalue `α` is the multiple
`e^{|α|²/2} ⟨0|ψ⟩` of the coherent state `|α⟩`. -/
theorem eigenvector_eq_smul_coherentState (α : ℂ) (ψ : FormalFock Unit ℂ)
    (hEig : annihilate () ψ = α • ψ) :
    ψ = ((Real.exp (‖α‖ ^ 2 / 2) : ℂ) * ψ.coeff (Finsupp.single () 0)) • coherentState α := by
  sorry

/-- **The eigenvectors of `a` are exactly the multiples of the coherent states.** -/
theorem annihilate_eigenvector_iff (α : ℂ) (ψ : FormalFock Unit ℂ) :
    annihilate () ψ = α • ψ ↔ ∃ c : ℂ, ψ = c • coherentState α := by
  sorry

/-- **Poissonian photon statistics.** `|⟨n|α⟩|² = e^{-|α|²} |α|^{2n}/n!`. -/
theorem photonProb_eq_poisson (α : ℂ) (n : ℕ) :
    photonProb α n = Real.exp (-‖α‖ ^ 2) * (‖α‖ ^ 2) ^ n / n.factorial := by
  sorry

/-- The photon-number distribution of `|α⟩` is Mathlib's Poisson distribution with rate `|α|²`
(`‖α‖₊ ^ 2`, the same number as a non-negative real). -/
theorem photonProb_eq_poissonMeasure (α : ℂ) (n : ℕ) :
    photonProb α n = (ProbabilityTheory.poissonMeasure (‖α‖₊ ^ 2)).real {n} := by
  sorry

/-- **Normalization.** `Σₙ |⟨n|α⟩|² = 1`. -/
theorem photonProb_hasSum_one (α : ℂ) : HasSum (photonProb α) 1 := by
  sorry

/-- **Mean photon number.** `Σₙ n |⟨n|α⟩|² = |α|²`. -/
theorem photonProb_mean (α : ℂ) :
    HasSum (fun n : ℕ => (n : ℝ) * photonProb α n) (‖α‖ ^ 2) := by
  sorry

/-- **Photon-number variance.** `Σₙ (n - |α|²)² |⟨n|α⟩|² = |α|²`, equal to the mean. -/
theorem photonProb_variance (α : ℂ) :
    HasSum (fun n : ℕ => ((n : ℝ) - ‖α‖ ^ 2) ^ 2 * photonProb α n) (‖α‖ ^ 2) := by
  sorry

/-- **Every normalized eigenvector of `a` has Poisson photon statistics.** If `a ψ = α ψ` and
`Σₙ |⟨n|ψ⟩|² = 1`, then `|⟨n|ψ⟩|² = |⟨n|α⟩|² = e^{-|α|²}|α|^{2n}/n!`. -/
theorem eigenvector_photon_statistics (α : ℂ) (ψ : FormalFock Unit ℂ)
    (hEig : annihilate () ψ = α • ψ)
    (hNorm : HasSum (fun n : ℕ => ‖ψ.coeff (Finsupp.single () n)‖ ^ 2) 1) (n : ℕ) :
    ‖ψ.coeff (Finsupp.single () n)‖ ^ 2 = photonProb α n := by
  sorry

end Coelestis.AMOPhysics
