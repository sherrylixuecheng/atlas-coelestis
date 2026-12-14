import Coelestis.AMOPhysics.CoherentStates
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# AM-13 · Optical equivalence theorem: P-representation and `g⁽²⁾(0) ≥ 1` (proof)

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
operators and off-diagonal matrix elements: only the photon-number distribution `⟨n|ρ|n⟩` of
`ρ` is represented, so the optical equivalence theorem is proved for the moments
`⟨a†ᵏ aᵏ⟩` only, not for `⟨a†ᵏ aˡ⟩` with `k ≠ l` or for general normally ordered operators;
the operator identity `a†ᵏaᵏ = n̂(n̂-1)⋯(n̂-k+1)`; time-delayed `g⁽²⁾(τ)`, first-order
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

Proofs of the statements in `CoelestisStatements/AMOPhysics/OpticalEquivalence.lean`, under the
same names. Catalogue id AM-13. Reused: AM-12's `coherentState`, `photonProb` and its Poisson
lemmas (`Coelestis.AMOPhysics`), VR-08's `poisson_factorialMoment`
(`Coelestis.VibrationRotation`), BosonicLean's formal Fock space and basis vectors (VR-03), and
Mathlib's Bochner and Lebesgue integrals (`integral`, `lintegral_tsum`).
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

private lemma photonProb_nonneg (α : ℂ) (n : ℕ) : 0 ≤ photonProb α n := by
  unfold photonProb; positivity

private lemma photonProb_le_one (α : ℂ) (n : ℕ) : photonProb α n ≤ 1 :=
  le_hasSum (photonProb_hasSum_one α) n (fun m _ => photonProb_nonneg α m)

private lemma photonProb_continuous (n : ℕ) : Continuous (fun α : ℂ => photonProb α n) := by
  have h : (fun α : ℂ => photonProb α n) =
      fun α => Real.exp (-‖α‖ ^ 2) * (‖α‖ ^ 2) ^ n / n.factorial :=
    funext (photonProb_eq_poisson · n)
  rw [h]; fun_prop

private lemma photonProb_integrable (P : Measure ℂ) [IsFiniteMeasure P] (n : ℕ) :
    Integrable (fun α => photonProb α n) P :=
  (integrable_const (1 : ℝ)).mono' (photonProb_continuous n).aestronglyMeasurable
    (ae_of_all _ fun α => by
      rw [Real.norm_of_nonneg (photonProb_nonneg α n)]; exact photonProb_le_one α n)

private lemma pRepProb_nonneg (P : Measure ℂ) (n : ℕ) : 0 ≤ pRepProb P n :=
  integral_nonneg fun α => photonProb_nonneg α n

private lemma descFactorial_two_cast (n : ℕ) :
    ((n.descFactorial 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | n
  · simp
  · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero]
    push_cast; ring

/-- Tonelli form of the optical equivalence theorem for the factorial moments, with no
integrability assumption (both sides may be `∞`). -/
private lemma lintegral_factorialMoment (P : Measure ℂ) [IsFiniteMeasure P] (k : ℕ) :
    ∑' n : ℕ, ENNReal.ofReal (((n.descFactorial k : ℕ) : ℝ) * pRepProb P n) =
      ∫⁻ α, ENNReal.ofReal ((‖α‖ ^ 2) ^ k) ∂P := by
  have hpt : ∀ α : ℂ, ENNReal.ofReal ((‖α‖ ^ 2) ^ k) =
      ∑' n : ℕ, ENNReal.ofReal (((n.descFactorial k : ℕ) : ℝ) * photonProb α n) := by
    intro α
    have h := Coelestis.VibrationRotation.poisson_factorialMoment (‖α‖ ^ 2) k
    simp_rw [← photonProb_eq_poisson] at h
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (Nat.cast_nonneg _) (photonProb_nonneg α n)) h.summable]
  simp_rw [hpt]
  rw [lintegral_tsum (fun n => ((photonProb_continuous n).const_mul _).measurable.ennreal_ofReal
    |>.aemeasurable)]
  congr 1
  funext n
  unfold pRepProb
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    ((photonProb_integrable P n).const_mul _)
    (ae_of_all _ fun α => mul_nonneg (Nat.cast_nonneg _) (photonProb_nonneg α n))]

/-- **Optical equivalence theorem, normally ordered number moments.** For classical light with
P-function `P` and finite `∫ |α|^{2k} dP`, `⟨a†ᵏ aᵏ⟩ = Σₙ n(n-1)⋯(n-k+1) pₙ = ∫ |α|^{2k} dP`. -/
theorem pRepProb_factorialMoment (P : Measure ℂ) [IsProbabilityMeasure P] (k : ℕ)
    (hInt : Integrable (fun α : ℂ => (‖α‖ ^ 2) ^ k) P) :
    HasSum (fun n : ℕ => ((n.descFactorial k : ℕ) : ℝ) * pRepProb P n)
      (∫ α, (‖α‖ ^ 2) ^ k ∂P) := by
  set f : ℕ → ℝ := fun n => ((n.descFactorial k : ℕ) : ℝ) * pRepProb P n with hf
  have hnn : ∀ n, 0 ≤ f n := fun n => mul_nonneg (Nat.cast_nonneg _) (pRepProb_nonneg P n)
  have hI : 0 ≤ ∫ α, (‖α‖ ^ 2) ^ k ∂P := integral_nonneg fun α => by positivity
  have hL := lintegral_factorialMoment P k
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun α => by positivity)] at hL
  have hs : Summable f := by
    have := ENNReal.summable_toReal (f := fun n => ENNReal.ofReal (f n))
      (by rw [hL]; exact ENNReal.ofReal_ne_top)
    simpa [ENNReal.toReal_ofReal (hnn _)] using this
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs,
    ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) hI] at hL
  rw [← hL]; exact hs.hasSum

/-- **Normalization.** `Σₙ pₙ = 1`. -/
theorem pRepProb_hasSum_one (P : Measure ℂ) [IsProbabilityMeasure P] :
    HasSum (pRepProb P) 1 := by
  have h := pRepProb_factorialMoment P 0 (by simp)
  simpa using h

/-- **Mean photon number.** `⟨a†a⟩ = Σₙ n pₙ = ∫ |α|² dP`. -/
theorem pRepProb_mean (P : Measure ℂ) [IsProbabilityMeasure P]
    (hInt : Integrable (fun α : ℂ => ‖α‖ ^ 2) P) :
    HasSum (fun n : ℕ => (n : ℝ) * pRepProb P n) (∫ α, ‖α‖ ^ 2 ∂P) := by
  simpa using pRepProb_factorialMoment P 1 (by simpa using hInt)

/-- **Second factorial moment.** `⟨a†²a²⟩ = Σₙ n(n-1) pₙ = ∫ |α|⁴ dP`. -/
theorem pRepProb_secondFactorialMoment (P : Measure ℂ) [IsProbabilityMeasure P]
    (hInt : Integrable (fun α : ℂ => ‖α‖ ^ 4) P) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * pRepProb P n) (∫ α, ‖α‖ ^ 4 ∂P) := by
  have hpow : ∀ α : ℂ, (‖α‖ ^ 2) ^ 2 = ‖α‖ ^ 4 := fun α => by ring
  have h := pRepProb_factorialMoment P 2 (by simpa only [hpow] using hInt)
  simp_rw [descFactorial_two_cast, hpow] at h
  exact h

private lemma integrable_sq_of_four (P : Measure ℂ) [IsProbabilityMeasure P]
    (hInt : Integrable (fun α : ℂ => ‖α‖ ^ 4) P) :
    Integrable (fun α : ℂ => ‖α‖ ^ 2) P :=
  ((integrable_const (1 : ℝ)).add hInt).mono' (by fun_prop)
    (ae_of_all _ fun α => by
      rw [Real.norm_of_nonneg (by positivity)]
      show ‖α‖ ^ 2 ≤ 1 + ‖α‖ ^ 4
      nlinarith [sq_nonneg (‖α‖ ^ 2 - 1), sq_nonneg ‖α‖])

/-- **`g⁽²⁾(0)` in terms of the P-function.** If `∫|α|⁴ dP` is finite,
`g⁽²⁾(0) = ∫|α|⁴ dP / (∫|α|² dP)²`. -/
theorem g2_pRepProb (P : Measure ℂ) [IsProbabilityMeasure P]
    (hInt : Integrable (fun α : ℂ => ‖α‖ ^ 4) P) :
    g2 (pRepProb P) = (∫ α, ‖α‖ ^ 4 ∂P) / (∫ α, ‖α‖ ^ 2 ∂P) ^ 2 := by
  unfold g2
  rw [(pRepProb_secondFactorialMoment P hInt).tsum_eq,
    (pRepProb_mean P (integrable_sq_of_four P hInt)).tsum_eq]

/-- **Classical light is not antibunched: `g⁽²⁾(0) ≥ 1`.** If the P-function is a probability
measure with finite `∫|α|⁴ dP` and the mean photon number `∫|α|² dP` is not zero (the light is
not the vacuum), then `g⁽²⁾(0) ≥ 1` (Cauchy–Schwarz). -/
theorem one_le_g2_pRepProb (P : Measure ℂ) [IsProbabilityMeasure P]
    (hInt : Integrable (fun α : ℂ => ‖α‖ ^ 4) P)
    (hNotVac : ∫ α, ‖α‖ ^ 2 ∂P ≠ 0) :
    1 ≤ g2 (pRepProb P) := by
  rw [g2_pRepProb P hInt]
  have h2 := integrable_sq_of_four P hInt
  set m := ∫ α, ‖α‖ ^ 2 ∂P with hm
  have hm0 : 0 < m := lt_of_le_of_ne (integral_nonneg fun α => by positivity) (Ne.symm hNotVac)
  -- `0 ≤ ∫ (|α|² - m)² dP = ∫ |α|⁴ dP - m²`
  have hvar : ∫ α, (‖α‖ ^ 2 - m) ^ 2 ∂P = (∫ α, ‖α‖ ^ 4 ∂P) - m ^ 2 := by
    have hexp : (fun α : ℂ => (‖α‖ ^ 2 - m) ^ 2) =
        fun α => (‖α‖ ^ 4 - (2 * m) * ‖α‖ ^ 2) + m ^ 2 := by funext α; ring
    have e1 : ∫ α, (‖α‖ ^ 4 - (2 * m) * ‖α‖ ^ 2) + m ^ 2 ∂P =
        (∫ α, ‖α‖ ^ 4 - (2 * m) * ‖α‖ ^ 2 ∂P) + ∫ _α, m ^ 2 ∂P :=
      integral_add (hInt.sub (h2.const_mul _)) (integrable_const _)
    have e2 : ∫ α, ‖α‖ ^ 4 - (2 * m) * ‖α‖ ^ 2 ∂P =
        (∫ α, ‖α‖ ^ 4 ∂P) - ∫ α, (2 * m) * ‖α‖ ^ 2 ∂P :=
      integral_sub hInt (h2.const_mul _)
    rw [hexp, e1, e2, integral_const_mul, integral_const, ← hm]
    simp; ring
  have hnn : 0 ≤ ∫ α, (‖α‖ ^ 2 - m) ^ 2 ∂P := integral_nonneg fun α => sq_nonneg _
  rw [one_le_div (by positivity)]
  linarith

/-- **Coherent light has `g⁽²⁾(0) = 1`.** For `α ≠ 0` the Poisson distribution of `|α⟩` gives
`g⁽²⁾(0) = |α|⁴/|α|⁴ = 1`, the boundary case of the classical bound. -/
theorem g2_coherentState (α : ℂ) (hα : α ≠ 0) : g2 (photonProb α) = 1 := by
  have h1 := photonProb_mean α
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * photonProb α n) ((‖α‖ ^ 2) ^ 2) := by
    have := Coelestis.VibrationRotation.poisson_factorialMoment (‖α‖ ^ 2) 2
    simp_rw [← photonProb_eq_poisson, descFactorial_two_cast] at this
    exact this
  unfold g2
  rw [h1.tsum_eq, h2.tsum_eq, div_self]
  have : 0 < ‖α‖ := norm_pos_iff.mpr hα
  positivity

private lemma numberDist_fockState (n m : ℕ) :
    numberDist (fockState n) m = if m = n then 1 else 0 := by
  unfold numberDist fockState
  rw [coeff_single]
  by_cases h : m = n
  · subst h; simp
  · have : Finsupp.single () m ≠ Finsupp.single () n := fun e =>
      h (Finsupp.single_injective () e)
    simp [h, this]

/-- **A Fock state `|n⟩`, `n ≥ 1`, is antibunched: `g⁽²⁾(0) = 1 - 1/n < 1`.** -/
theorem g2_fockState (n : ℕ) (hn : 1 ≤ n) :
    g2 (numberDist (fockState n)) = 1 - 1 / (n : ℝ) := by
  unfold g2
  simp_rw [numberDist_fockState, mul_ite, mul_one, mul_zero]
  rw [tsum_ite_eq, tsum_ite_eq]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

/-- **A Fock state `|n⟩` with `n ≥ 1` has no non-negative P-function.** No probability measure
`P` on the complex plane gives the photon-number distribution `pₘ = δₘₙ` of `|n⟩`, i.e. `|n⟩` is
not a statistical mixture of coherent states. -/
theorem fockState_no_classical_P (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ P : Measure ℂ, IsProbabilityMeasure P ∧
      ∀ m : ℕ, pRepProb P m = numberDist (fockState n) m := by
  rintro ⟨P, hP, hDist⟩
  have hp : pRepProb P = numberDist (fockState n) := funext hDist
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- Tonelli: `∫ |α|⁴ dP = Σ n(n-1) pₙ < ∞`, so `|α|⁴` is integrable.
  have hInt : Integrable (fun α : ℂ => ‖α‖ ^ 4) P := by
    have hL := lintegral_factorialMoment P 2
    rw [hp] at hL
    simp_rw [numberDist_fockState, mul_ite, mul_one, mul_zero] at hL
    rw [tsum_eq_single n (fun m hm => by simp [hm])] at hL
    simp only [ite_true] at hL
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun α => by positivity)]
    have hpow : ∀ α : ℂ, ‖α‖ ^ 4 = (‖α‖ ^ 2) ^ 2 := fun α => by ring
    simp_rw [hpow, ← hL]
    exact ENNReal.ofReal_lt_top
  have hMean := pRepProb_mean P (integrable_sq_of_four P hInt)
  rw [hp] at hMean
  simp_rw [numberDist_fockState, mul_ite, mul_one, mul_zero] at hMean
  have hm : ∫ α, ‖α‖ ^ 2 ∂P = n := by
    rw [← hMean.tsum_eq, tsum_ite_eq]
  have h1 := one_le_g2_pRepProb P hInt (by rw [hm]; exact hnR.ne')
  rw [hp, g2_fockState n hn] at h1
  have : (0 : ℝ) < 1 / n := by positivity
  linarith

end Coelestis.AMOPhysics
