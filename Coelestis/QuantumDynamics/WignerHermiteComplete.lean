import Coelestis.QuantumDynamics.WignerHermite
import Coelestis.AdvancedQuantum.LandauPlanarCompleteness

/-!
# Completeness of the Hermite functions in `L²(ℝ)` (QD-13)

Theory. The normalised Hermite functions `ψ_n(x) = (n! √π)^{-1/2} Heₙ(√2 x) e^{-x²/2}` of
`Coelestis.QuantumDynamics.WignerHermite` form a Hilbert basis of `L²(ℝ)`.

Version (one degree of freedom). Physlib fixes `ℏ` as a physical constant, so "units with
`ħ = m = ω = 1`" means an oscillator whose characteristic length `ξ = √(ℏ/(mω))` equals `1`. For any
such oscillator Physlib's eigenfunctions `(2ⁿ n!)^{-1/2} (√π ξ)^{-1/2} Hₙ(x/ξ) e^{-x²/2ξ²}` (with the
physicists' Hermite polynomials `Hₙ`) coincide with `ψ_n`. Completeness is QA-19's
`oscillator_eigenfunction_complete` (Physlib's completeness theorem with Plancherel discharged),
imported unchanged and transported along this identity.

Results.
* `physHermite_eq_hermite`: `Hₙ(x) = (√2)ⁿ Heₙ(√2 x)`.
* `exists_oscillator_unit_length`: an oscillator with `ξ = 1` exists (`m = ℏ`, `ω = 1`).
* `eigenfunction_eq_hermiteFun`: if `ξ = 1`, Physlib's `n`-th eigenfunction is `hermiteFun n`.
* `hermiteFun_memLp`: `ψ_n ∈ L²(ℝ)`.
* `hermiteFun_hilbertBasis`: there is a Hilbert basis `b` of `L²(ℝ)` with `b n = ψ_n` a.e.

Proof sketch. Both Hermite families satisfy three-term recurrences (`Hₙ₊₂ = 2xHₙ₊₁ - 2(n+1)Hₙ`,
`Heₙ₊₂ = xHeₙ₊₁ - (n+1)Heₙ`), giving the rescaling by two-step induction; the normalisations agree
since `√(2ⁿ n!) = (√2)ⁿ √(n!)`. The Hilbert basis is `HilbertBasis.mk` applied to Physlib's
orthonormality and QA-19's completeness.

Not covered: Hermite functions for general `ħ, m, ω` beyond this rescaling, and expansion of the
oscillator flow in this basis.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory Polynomial QuantumMechanics.OneDimension Constants

/-- **Rescaling of Hermite polynomials.** `Hₙ(x) = (√2)ⁿ Heₙ(√2 x)`. -/
theorem physHermite_eq_hermite (n : ℕ) (x : ℝ) :
    (physHermite n : ℝ → ℝ) x = Real.sqrt 2 ^ n * aeval (Real.sqrt 2 * x) (hermite n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp [physHermite_one, map_ofNat]
    linear_combination (-x) * h2
  | more n ih0 ih1 =>
    have hHe : aeval (Real.sqrt 2 * x) (hermite (n + 2)) =
        Real.sqrt 2 * x * aeval (Real.sqrt 2 * x) (hermite (n + 1)) -
          ((n : ℝ) + 1) * aeval (Real.sqrt 2 * x) (hermite n) := by
      rw [hermite_succ (n + 1), derivative_hermite_succ]
      simp [map_sub, map_mul]
    have hH := physHermite_succ_apply' (n + 1) x
    simp only [Nat.add_sub_cancel] at hH
    rw [hH, ih0, ih1, hHe]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    push_cast
    linear_combination -(Real.sqrt 2 ^ n * x * Real.sqrt 2 *
      aeval (Real.sqrt 2 * x) (hermite (n + 1)) - Real.sqrt 2 ^ n * ((n : ℝ) + 1) *
        aeval (Real.sqrt 2 * x) (hermite n)) * h2

/-- An oscillator with characteristic length `ξ = 1` exists: `m = ℏ`, `ω = 1`. -/
theorem exists_oscillator_unit_length : ∃ Q : HarmonicOscillator, Q.ξ = 1 :=
  ⟨⟨(ℏ : ℝ), 1, one_pos, ℏ_pos⟩, by
    simp [HarmonicOscillator.ξ]⟩

private lemma hermiteC_eval_ofReal (n : ℕ) (r : ℝ) :
    (hermiteC n).eval (r : ℂ) = ((aeval r (hermite n) : ℝ) : ℂ) := by
  have hc : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) :=
    RingHom.ext_int _ _
  rw [hermiteC, eval_map, hc]
  exact (hom_eval₂ (hermite n) (Int.castRingHom ℝ) Complex.ofRealHom r).symm

private lemma prefactor_eq (n : ℕ) :
    1 / Real.sqrt (2 ^ n * n.factorial) * (1 / Real.sqrt (Real.sqrt Real.pi * 1)) *
      Real.sqrt 2 ^ n = hermiteNorm n := by
  have h2 : 0 < Real.sqrt 2 ^ n := pow_pos (Real.sqrt_pos.2 (by norm_num)) n
  have hf : 0 < Real.sqrt (n.factorial : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast n.factorial_pos)
  have hp : 0 < Real.sqrt (Real.sqrt Real.pi) :=
    Real.sqrt_pos.2 (Real.sqrt_pos.2 Real.pi_pos)
  rw [hermiteNorm, mul_one, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    show (2 : ℝ) ^ n = (Real.sqrt 2 ^ n) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)],
    Real.sqrt_sq h2.le]
  field_simp

/-- **Bridge to Physlib.** For an oscillator with characteristic length `ξ = 1`, Physlib's `n`-th
eigenfunction is the normalised Hermite function `hermiteFun n`. -/
theorem eigenfunction_eq_hermiteFun (Q : HarmonicOscillator) (hξ : Q.ξ = 1) (n : ℕ) :
    Q.eigenfunction n = hermiteFun n := by
  funext x
  rw [HarmonicOscillator.eigenfunction, hermiteFun, hξ, div_one, physHermite_eq_hermite,
    hermiteC_eval_ofReal, ← prefactor_eq n]
  push_cast
  ring_nf

/-- The Hermite functions are square integrable. -/
theorem hermiteFun_memLp (n : ℕ) : MemLp (hermiteFun n) 2 volume := by
  obtain ⟨Q, hξ⟩ := exists_oscillator_unit_length
  rw [← eigenfunction_eq_hermiteFun Q hξ]
  exact Q.eigenfunction_memHS n

/-- **Completeness.** The normalised Hermite functions form a Hilbert basis of `L²(ℝ)`. -/
theorem hermiteFun_hilbertBasis :
    ∃ b : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)),
      ∀ n, (b n : ℝ → ℂ) =ᵐ[volume] hermiteFun n := by
  obtain ⟨Q, hξ⟩ := exists_oscillator_unit_length
  refine ⟨HilbertBasis.mk Q.eigenfunction_orthonormal
    (Coelestis.AdvancedQuantum.oscillator_eigenfunction_complete Q).ge, fun n => ?_⟩
  rw [HilbertBasis.coe_mk, ← eigenfunction_eq_hermiteFun Q hξ n]
  exact HilbertSpace.coe_mk_ae _

end Coelestis.QuantumDynamics
