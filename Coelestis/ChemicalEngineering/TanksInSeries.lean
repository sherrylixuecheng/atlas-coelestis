import Coelestis.ChemicalEngineering.Micromixing
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Residence-time distribution of `N` equal CSTRs in series (CE-08 extension)

**Theory.** A tracer pulse enters the first of `N` equal, perfectly mixed tanks in series, each
with residence time `τ/N` (total mean residence time `τ`). With tank outlet concentrations scaled
by `q/m` (flow rate over injected amount), the tank balances are

  `c₁' = −(N/τ) c₁`, `c₁(0) = N/τ`;  `c_{k+1}' = (N/τ)(c_k − c_{k+1})`, `c_{k+1}(0) = 0`,

and they are solved by `c_{k+1}(t) = (N/τ)^{k+1} t^k e^{−Nt/τ}/k!`. The outlet of the last tank
is the Erlang (tanks-in-series) residence-time density

  `E(t) = (N/τ)^N t^{N−1} e^{−Nt/τ}/(N−1)!`,

with `∫₀^∞ E = 1`, mean `∫₀^∞ t E = τ` and variance `∫₀^∞ (t − τ)² E = τ²/N`. For `N = 1` it is
the exponential RTD of CE-08 (hazard `1/τ`).

**Setting and assumptions.** Equal tank volumes, constant volumetric flow and density, no
reaction, ideal (Dirac) pulse represented by the initial condition of tank 1. `N ≥ 1` (`hN`) and
`0 < τ` (`hTau`) for the moments; the ODE identities hold for all real `t`, `τ` and `N`.

**Version.** Equal-tank cascade; time origin at the pulse.

**Not covered.** Uniqueness of the ODE solution, unequal tanks, the fractional `N` fit to
measured variance, and the limit `N → ∞` (plug flow).

**Proof sketch.** Product rule and `(k+1)! = (k+1) k!` for the ODEs; the moments are Gamma
integrals `∫₀^∞ tⁿ e^{−bt} dt = n!/b^{n+1}`; the variance expands into the first three moments.

Catalogue: extension of CE-08 (exponential RTD). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set
open scoped Nat

namespace Coelestis.ChemicalEngineering

/-- Scaled outlet concentration of tank `k + 1` of an `N`-tank cascade with total mean residence
time `τ` after a unit pulse into tank 1: `(N/τ)^{k+1} t^k e^{−(N/τ)t}/k!`. -/
noncomputable def tankOutlet (N : ℕ) (τ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (N / τ) ^ (k + 1) * t ^ k * Real.exp (-(N / τ) * t) / k !

/-- Residence-time density of `N` equal tanks in series: the outlet of the last tank. -/
noncomputable def tanksInSeriesRTD (N : ℕ) (τ : ℝ) (t : ℝ) : ℝ := tankOutlet N τ (N - 1) t

/-- **First tank.** `c₁' = −(N/τ) c₁` with `c₁(0) = N/τ`. -/
theorem tankOutlet_first (N : ℕ) (τ t : ℝ) :
    HasDerivAt (tankOutlet N τ 0) (-(N / τ) * tankOutlet N τ 0 t) t ∧
      tankOutlet N τ 0 0 = N / τ := by
  constructor
  · have h := ((hasDerivAt_id' t).const_mul (-(N / τ))).exp.const_mul ((N / τ) ^ (0 + 1))
    convert h using 1
    · funext s; simp [tankOutlet]
    · simp only [tankOutlet, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
        zero_add, pow_one]
      ring
  · simp [tankOutlet]

/-- **Cascade.** `c_{k+1}' = (N/τ)(c_k − c_{k+1})` with `c_{k+1}(0) = 0`. -/
theorem tankOutlet_succ (N : ℕ) (τ : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (tankOutlet N τ (k + 1))
        ((N / τ) * (tankOutlet N τ k t - tankOutlet N τ (k + 1) t)) t ∧
      tankOutlet N τ (k + 1) 0 = 0 := by
  constructor
  · have hp := ((hasDerivAt_pow (k + 1) t).const_mul ((N / τ) ^ (k + 1 + 1))).mul
      ((hasDerivAt_id' t).const_mul (-(N / τ))).exp
    have h := hp.div_const ((k + 1) ! : ℝ)
    convert h using 1
    · funext s; simp [tankOutlet]
    · simp only [tankOutlet, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.add_sub_cancel]
      have hk : (k ! : ℝ) ≠ 0 := by positivity
      field_simp
      ring
  · simp [tankOutlet]

private lemma integral_pow_mul_exp (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-b * x) = n ! / b ^ (n + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (n : ℝ)) one_pos
    (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith) hb
  simp only [Real.rpow_one, Real.rpow_natCast, div_one] at h
  rw [h, Real.Gamma_nat_eq_factorial, Real.rpow_neg hb.le,
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  field_simp

-- Moments of a tank outlet: `∫₀^∞ t^m c_{k+1} = (k+m)!/k! · (τ/N)^m`.
private lemma tankOutlet_moment {N : ℕ} {τ : ℝ} (hN : 0 < N) (hTau : 0 < τ) (k m : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ m * tankOutlet N τ k t = (k + m) ! / k ! * (τ / N) ^ m := by
  have hb : 0 < (N : ℝ) / τ := div_pos (by exact_mod_cast hN) hTau
  have heq : (fun t => t ^ m * tankOutlet N τ k t) =
      fun t => ((N / τ) ^ (k + 1) / k !) * (t ^ (k + m) * Real.exp (-(N / τ) * t)) := by
    funext t; simp only [tankOutlet]; ring
  rw [heq, integral_const_mul, integral_pow_mul_exp _ hb]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  have e : (τ / N) ^ m = ((N / τ) ^ m)⁻¹ := by rw [← inv_pow, inv_div]
  rw [e, show k + m + 1 = (k + 1) + m by omega, pow_add]
  have hb0 : (N : ℝ) / τ ≠ 0 := hb.ne'
  generalize (N : ℝ) / τ = b at hb0 ⊢
  have h1 : b ^ (k + 1) ≠ 0 := pow_ne_zero _ hb0
  have h2 : b ^ m ≠ 0 := pow_ne_zero _ hb0
  field_simp
  ring

private lemma tankOutlet_moment_integrable {N : ℕ} {τ : ℝ} (hN : 0 < N) (hTau : 0 < τ)
    (k m : ℕ) : IntegrableOn (fun t => t ^ m * tankOutlet N τ k t) (Ioi (0 : ℝ)) := by
  apply Integrable.of_integral_ne_zero
  rw [tankOutlet_moment hN hTau]
  have : (0 : ℝ) < (k + m) ! / k ! * (τ / N) ^ m := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  exact this.ne'

/-- **Erlang RTD moments.** For `N ≥ 1` and `τ > 0` the tanks-in-series density integrates to
one, has mean `τ` and variance `τ²/N`. -/
theorem tanksInSeriesRTD_moments {N : ℕ} {τ : ℝ} (hN : 1 ≤ N) (hTau : 0 < τ) :
    ∫ t in Ioi (0 : ℝ), tanksInSeriesRTD N τ t = 1 ∧
      ∫ t in Ioi (0 : ℝ), t * tanksInSeriesRTD N τ t = τ ∧
      ∫ t in Ioi (0 : ℝ), (t - τ) ^ 2 * tanksInSeriesRTD N τ t = τ ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hN0 : 0 < n + 1 := Nat.succ_pos n
  unfold tanksInSeriesRTD
  simp only [Nat.add_sub_cancel]
  have m0 := tankOutlet_moment hN0 hTau n 0
  have m1 := tankOutlet_moment hN0 hTau n 1
  have m2 := tankOutlet_moment hN0 hTau n 2
  simp only [pow_zero, one_mul, pow_one, add_zero] at m0 m1 m2
  have hk : (n ! : ℝ) ≠ 0 := by positivity
  have hNr : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have f1 : ((n + 1) ! : ℝ) = (n + 1) * n ! := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((n + 2) ! : ℝ) = (n + 2) * (n + 1) * n ! := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [m0]; field_simp
  · rw [m1, f1]; push_cast; field_simp
  · have i0 := tankOutlet_moment_integrable hN0 hTau n 0
    have i1 := tankOutlet_moment_integrable hN0 hTau n 1
    have i2 := tankOutlet_moment_integrable hN0 hTau n 2
    simp only [pow_zero, one_mul, pow_one] at i0 i1 i2
    have hexp : (fun t => (t - τ) ^ 2 * tankOutlet (n + 1) τ n t) =
        fun t => (t ^ 2 * tankOutlet (n + 1) τ n t - (2 * τ) * (t * tankOutlet (n + 1) τ n t)) +
          τ ^ 2 * tankOutlet (n + 1) τ n t := by
      funext t; ring
    have j3 : IntegrableOn (fun t => 2 * τ * (t * tankOutlet (n + 1) τ n t)) (Ioi (0 : ℝ)) :=
      i1.const_mul _
    have j1 : IntegrableOn (fun t => t ^ 2 * tankOutlet (n + 1) τ n t -
        2 * τ * (t * tankOutlet (n + 1) τ n t)) (Ioi (0 : ℝ)) := i2.sub j3
    have j2 : IntegrableOn (fun t => τ ^ 2 * tankOutlet (n + 1) τ n t) (Ioi (0 : ℝ)) :=
      i0.const_mul _
    rw [hexp, integral_add j1 j2, integral_sub i2 j3, integral_const_mul, integral_const_mul,
      m0, m1, m2, f1, f2]
    push_cast
    field_simp
    ring

end Coelestis.ChemicalEngineering
