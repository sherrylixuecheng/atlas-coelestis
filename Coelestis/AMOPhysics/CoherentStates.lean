import BosonicLean.Fock.Ladder
import Coelestis.VibrationRotation.FranckCondon
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# AM-12 · Coherent states: eigenvectors of `a` with Poissonian photon statistics (proof)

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

Proofs of the statements in `CoelestisStatements/AMOPhysics/CoherentStates.lean`, under the same
names. Catalogue id AM-12. Reused: BosonicLean's one-mode annihilation operator
(`BosonicLean.Fock.FormalFock.annihilate`, VR-03), the Poisson lemmas `poisson_hasSum`,
`poisson_factorialMoment` and the recursion lemma `eigen_coeff` of VR-08
(`Coelestis.VibrationRotation`), and Mathlib's `ProbabilityTheory.poissonMeasure`.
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

private lemma single_succ (n : ℕ) :
    Finsupp.single () n + Finsupp.single () 1 = Finsupp.single () (n + 1) :=
  (Finsupp.single_add () n 1).symm

private lemma single_apply_unit (n : ℕ) : (Finsupp.single () n) () = n := Finsupp.single_eq_same

private lemma eq_single (m : Unit →₀ ℕ) : m = Finsupp.single () (m ()) := by ext; simp

private lemma sqrt_factorial_succ (n : ℕ) :
    Real.sqrt ((n + 1).factorial) = Real.sqrt (n + 1) * Real.sqrt n.factorial := by
  rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]; push_cast; ring_nf

private lemma coeff_coherentState (α : ℂ) (n : ℕ) :
    (coherentState α).coeff (Finsupp.single () n) =
      (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * α ^ n / (Real.sqrt n.factorial : ℂ) := by
  simp [coherentState]

/-- **Eigenvector of the annihilation operator.** `a|α⟩ = α|α⟩` for every complex `α`. -/
theorem annihilate_coherentState (α : ℂ) :
    annihilate () (coherentState α) = α • coherentState α := by
  ext m
  rw [eq_single m]
  simp only [coeff_annihilate, coeff_smul, smul_eq_mul, sqrtC, single_apply_unit, single_succ,
    coeff_coherentState]
  set n := m ()
  have hf' : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h1 : (0:ℝ) < Real.sqrt (n + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : (0:ℝ) < Real.sqrt n.factorial := Real.sqrt_pos.mpr hf'
  have h1c : (Real.sqrt (n + 1) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have h2c : (Real.sqrt n.factorial : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  rw [sqrt_factorial_succ]
  push_cast
  rw [pow_succ]
  field_simp
  ring

/-- **Uniqueness.** Every eigenvector of `a` with eigenvalue `α` is the multiple
`e^{|α|²/2} ⟨0|ψ⟩` of the coherent state `|α⟩`. -/
theorem eigenvector_eq_smul_coherentState (α : ℂ) (ψ : FormalFock Unit ℂ)
    (hEig : annihilate () ψ = α • ψ) :
    ψ = ((Real.exp (‖α‖ ^ 2 / 2) : ℂ) * ψ.coeff (Finsupp.single () 0)) • coherentState α := by
  set v : ℕ → ℂ := fun n => ψ.coeff (Finsupp.single () n) with hv
  have hrec : ∀ n : ℕ, (Real.sqrt ((n : ℝ) + 1) : ℂ) * v (n + 1) = α * v n := by
    intro n
    have := congrArg (fun φ : FormalFock Unit ℂ => φ.coeff (Finsupp.single () n)) hEig
    simp only [coeff_annihilate, coeff_smul, smul_eq_mul, sqrtC, single_apply_unit,
      single_succ] at this
    simp only [hv]
    push_cast at this ⊢
    exact this
  ext m
  rw [eq_single m]
  change v (m ()) = _
  rw [coeff_smul, smul_eq_mul, coeff_coherentState, Coelestis.VibrationRotation.eigen_coeff α v
    hrec (m ())]
  have hE : (Real.exp (‖α‖ ^ 2 / 2) : ℂ) * (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) = 1 := by
    have hr : ‖α‖ ^ 2 / 2 + -‖α‖ ^ 2 / 2 = 0 := by ring
    rw [← Complex.ofReal_mul, ← Real.exp_add, hr, Real.exp_zero, Complex.ofReal_one]
  change v 0 * _ / _ = Real.exp (‖α‖ ^ 2 / 2) * v 0 * _
  calc v 0 * α ^ m () / (Real.sqrt (m ()).factorial : ℂ)
      = ((Real.exp (‖α‖ ^ 2 / 2) : ℂ) * (Real.exp (-‖α‖ ^ 2 / 2) : ℂ)) *
          (v 0 * α ^ m () / (Real.sqrt (m ()).factorial : ℂ)) := by rw [hE, one_mul]
    _ = _ := by ring

/-- **The eigenvectors of `a` are exactly the multiples of the coherent states.** -/
theorem annihilate_eigenvector_iff (α : ℂ) (ψ : FormalFock Unit ℂ) :
    annihilate () ψ = α • ψ ↔ ∃ c : ℂ, ψ = c • coherentState α := by
  constructor
  · intro hEig
    exact ⟨_, eigenvector_eq_smul_coherentState α ψ hEig⟩
  · rintro ⟨c, rfl⟩
    rw [map_smul, annihilate_coherentState, smul_comm]

/-- **Poissonian photon statistics.** `|⟨n|α⟩|² = e^{-|α|²} |α|^{2n}/n!`. -/
theorem photonProb_eq_poisson (α : ℂ) (n : ℕ) :
    photonProb α n = Real.exp (-‖α‖ ^ 2) * (‖α‖ ^ 2) ^ n / n.factorial := by
  unfold photonProb
  rw [coeff_coherentState]
  have hf : (0:ℝ) ≤ n.factorial := by positivity
  have hn : ‖(Real.sqrt n.factorial : ℂ)‖ = Real.sqrt n.factorial := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [norm_div, norm_mul, norm_pow, hn, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    div_pow, mul_pow, Real.sq_sqrt hf, ← Real.exp_natCast_mul, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num
  ring_nf

/-- The photon-number distribution of `|α⟩` is Mathlib's Poisson distribution with rate `|α|²`
(`‖α‖₊ ^ 2`, the same number as a non-negative real). -/
theorem photonProb_eq_poissonMeasure (α : ℂ) (n : ℕ) :
    photonProb α n = (ProbabilityTheory.poissonMeasure (‖α‖₊ ^ 2)).real {n} := by
  rw [ProbabilityTheory.poissonMeasure_real_singleton, photonProb_eq_poisson]
  push_cast
  rfl

/-- **Normalization.** `Σₙ |⟨n|α⟩|² = 1`. -/
theorem photonProb_hasSum_one (α : ℂ) : HasSum (photonProb α) 1 := by
  convert Coelestis.VibrationRotation.poisson_hasSum (‖α‖ ^ 2) using 1
  funext n
  exact photonProb_eq_poisson α n

/-- **Mean photon number.** `Σₙ n |⟨n|α⟩|² = |α|²`. -/
theorem photonProb_mean (α : ℂ) :
    HasSum (fun n : ℕ => (n : ℝ) * photonProb α n) (‖α‖ ^ 2) := by
  simpa [photonProb_eq_poisson] using
    Coelestis.VibrationRotation.poisson_factorialMoment (‖α‖ ^ 2) 1

/-- **Photon-number variance.** `Σₙ (n - |α|²)² |⟨n|α⟩|² = |α|²`, equal to the mean. -/
theorem photonProb_variance (α : ℂ) :
    HasSum (fun n : ℕ => ((n : ℝ) - ‖α‖ ^ 2) ^ 2 * photonProb α n) (‖α‖ ^ 2) := by
  set S := ‖α‖ ^ 2
  have h0 := photonProb_hasSum_one α
  have h1 := photonProb_mean α
  have h2 : HasSum (fun n : ℕ => ((n.descFactorial 2 : ℕ) : ℝ) * photonProb α n) (S ^ 2) := by
    simpa [photonProb_eq_poisson] using
      Coelestis.VibrationRotation.poisson_factorialMoment S 2
  have h := ((h2.add (h1.mul_left (1 - 2 * S))).add (h0.mul_left (S ^ 2)))
  convert h using 1
  · funext n
    rcases n with _ | _ | n
    · simp
    · simp; ring
    · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero]
      push_cast
      ring
  · ring

/-- **Every normalized eigenvector of `a` has Poisson photon statistics.** If `a ψ = α ψ` and
`Σₙ |⟨n|ψ⟩|² = 1`, then `|⟨n|ψ⟩|² = |⟨n|α⟩|² = e^{-|α|²}|α|^{2n}/n!`. -/
theorem eigenvector_photon_statistics (α : ℂ) (ψ : FormalFock Unit ℂ)
    (hEig : annihilate () ψ = α • ψ)
    (hNorm : HasSum (fun n : ℕ => ‖ψ.coeff (Finsupp.single () n)‖ ^ 2) 1) (n : ℕ) :
    ‖ψ.coeff (Finsupp.single () n)‖ ^ 2 = photonProb α n := by
  set c : ℂ := (Real.exp (‖α‖ ^ 2 / 2) : ℂ) * ψ.coeff (Finsupp.single () 0)
  have hψ := eigenvector_eq_smul_coherentState α ψ hEig
  have hk : ∀ m : ℕ, ‖ψ.coeff (Finsupp.single () m)‖ ^ 2 = ‖c‖ ^ 2 * photonProb α m := by
    intro m
    conv_lhs => rw [hψ]
    rw [coeff_smul, smul_eq_mul, norm_mul, mul_pow, photonProb]
  have hc : ‖c‖ ^ 2 = 1 := by
    have h := (photonProb_hasSum_one α).mul_left (‖c‖ ^ 2)
    simp_rw [← hk, mul_one] at h
    exact h.unique hNorm
  rw [hk, hc, one_mul]

end Coelestis.AMOPhysics
