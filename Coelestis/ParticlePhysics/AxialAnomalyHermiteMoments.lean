import Coelestis.ParticlePhysics.AxialAnomalyTorusLLL
import Coelestis.AdvancedQuantum.LandauPlanarCompleteness

/-!
# Completeness of the shifted Hermite profiles `p_n(x) exp(kx − Kx²/2)` in `L²(ℝ)` (PP-10)

Theory: in the Landau gauge, the Fourier mode with momentum label `k` of a state in a uniform
field is a function of `x` alone, and the lowest Landau level is spanned by the Gaussian profile
`G(x) = exp(kx − Kx²/2)` with `K = eB/ħ > 0`. Repeated application of the raising operator
`−d/dx + Kx − k` produces the higher Landau levels `p_n(x) G(x)`, where the raising polynomials
satisfy `p₀ = 1` and `p_{n+1} = −p_n' + 2(KX − k) p_n`. This file proves the one-dimensional
completeness step used for PP-10: a function in `L²(ℝ)` orthogonal to every `p_n G` vanishes
almost everywhere.

Setting and assumptions: `K > 0` and `k ∈ ℝ` arbitrary; `X ∈ L²(ℝ)` complex valued, with the
orthogonality hypothesis written as the integral `∫ conj(p_n G) X = 0` for every `n`.

Proved here:
* `raisePoly_natDegree`: `p_n` has degree `n` and leading coefficient `(2K)^n` (for `K ≠ 0`).
* `polyGauss_hasDerivAt`: the derivative of `p(x) G(x)`.
* `ae_zero_of_orthogonal_raisePoly`: the completeness statement above.

Proof sketch: the `p_n` have real coefficients and degrees `0, 1, 2, …`, so every complex
polynomial lies in their span, and `∫ q(x) G(x) X(x) dx = 0` for every polynomial `q`. Put
`Z(x) = exp(kx − Kx²/4) X(x)`, which is in `L²` because the prefactor is bounded by
`exp(k²/K)`, and take the oscillator `Q` with `ξ² = 2/K`, so `Z(x) exp(−x²/(2ξ²)) = G(x) X(x)`.
The oscillator eigenfunctions are polynomials times `exp(−x²/(2ξ²))`, so `Z` is orthogonal to all
of them; Physlib's completeness theorem, with the Plancherel hypothesis discharged by
`Coelestis.AdvancedQuantum.real_plancherel_integral`, gives `Z = 0` a.e., hence `X = 0` a.e.

Not covered: the identification with the magnetic Hamiltonian and the torus synthesis, which are
handled in the other PP-10 modules.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory
open scoped InnerProductSpace
open QuantumMechanics.OneDimension Constants

/-- The raising polynomials: `p₀ = 1`, `p_{n+1} = −p_n' + 2(KX − k)p_n`, so that
`(−d/dx + Kx − k)(p_n G) = p_{n+1} G` for `G(x) = exp(kx − Kx²/2)`. -/
noncomputable def raisePoly (K k : ℝ) : ℕ → Polynomial ℂ
  | 0 => 1
  | n + 1 => -Polynomial.derivative (raisePoly K k n) +
      Polynomial.C 2 * (Polynomial.C (K : ℂ) * Polynomial.X - Polynomial.C (k : ℂ)) * raisePoly K k n

private lemma raisePoly_succ_eq (K k : ℝ) (n : ℕ) :
    raisePoly K k (n + 1) = -Polynomial.derivative (raisePoly K k n) +
      (Polynomial.C (2 * (K : ℂ)) * (Polynomial.X * raisePoly K k n) -
        Polynomial.C (2 * (k : ℂ)) * raisePoly K k n) := by
  rw [raisePoly]
  simp only [map_mul]
  ring

private lemma raisePoly_deg_coeff (K k : ℝ) (n : ℕ) :
    (raisePoly K k n).natDegree ≤ n ∧ (raisePoly K k n).coeff n = (2 * K : ℂ) ^ n := by
  induction n with
  | zero => simp [raisePoly]
  | succ n ih =>
    obtain ⟨hdeg, hcoeff⟩ := ih
    rw [raisePoly_succ_eq]
    refine ⟨?_, ?_⟩
    · refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
      · rw [Polynomial.natDegree_neg]
        exact (Polynomial.natDegree_derivative_le _).trans (by omega)
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          refine (Polynomial.natDegree_mul_le (p := Polynomial.X) (q := raisePoly K k n)).trans ?_
          have := Polynomial.natDegree_X_le (R := ℂ)
          omega
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
    · have h1 : (raisePoly K k n).coeff (n + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : (raisePoly K k n).coeff (n + 1 + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_derivative,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, h1, h2, hcoeff]
      ring

theorem raisePoly_natDegree {K : ℝ} (hK : K ≠ 0) (k : ℝ) (n : ℕ) :
    (raisePoly K k n).natDegree = n ∧ (raisePoly K k n).leadingCoeff = (2 * K : ℂ) ^ n := by
  obtain ⟨hdeg, hcoeff⟩ := raisePoly_deg_coeff K k n
  have hne : (raisePoly K k n).coeff n ≠ 0 := by
    rw [hcoeff]
    exact pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hK))
  have hEq : (raisePoly K k n).natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg hne
  refine ⟨hEq, ?_⟩
  rw [Polynomial.leadingCoeff, hEq, hcoeff]

/-- The raising polynomials have real coefficients. -/
theorem raisePoly_map_conj (K k : ℝ) (n : ℕ) :
    (raisePoly K k n).map (starRingEnd ℂ) = raisePoly K k n := by
  induction n with
  | zero => simp [raisePoly]
  | succ n ih =>
    simp only [raisePoly, Polynomial.map_add, Polynomial.map_neg, Polynomial.map_mul,
      Polynomial.map_sub, ← Polynomial.derivative_map, Polynomial.map_C, Polynomial.map_X, ih,
      conj_ofReal, map_ofNat, Polynomial.map_ofNat]

/-- Derivative of a polynomial times the Gaussian profile. -/
theorem polyGauss_hasDerivAt (K k : ℝ) (p : Polynomial ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => p.eval (x : ℂ) * cexp (gaussExponent k K x))
      ((Polynomial.derivative p).eval (x : ℂ) * cexp (gaussExponent k K x) +
        ((k : ℂ) - (K : ℂ) * x) * (p.eval (x : ℂ) * cexp (gaussExponent k K x))) x := by
  have h1 : HasDerivAt (fun y : ℝ => p.eval (y : ℂ)) ((Polynomial.derivative p).eval (x : ℂ)) x :=
    (p.hasDerivAt (x : ℂ)).comp_ofReal
  have h2 := (gaussExponent_hasDerivAt k K x).ofReal_comp.cexp
  convert h1.mul h2 using 1
  push_cast
  ring

/-- Integrability of polynomial moments from integrability of power moments. -/
private lemma poly_integrable {W : ℝ → ℂ}
    (hInt : ∀ r : ℕ, Integrable (fun x : ℝ => (x : ℂ) ^ r * W x)) (q : Polynomial ℂ) :
    Integrable (fun x : ℝ => q.eval (x : ℂ) * W x) := by
  simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine MeasureTheory.integrable_finsetSum _ fun i _ => ?_
  simp_rw [mul_assoc]
  exact (hInt i).const_mul _

/-- If `∫ p_n W = 0` for all raising polynomials, then `∫ q W = 0` for every polynomial `q`. -/
private lemma integral_poly_eq_zero {K : ℝ} (hK : K ≠ 0) (k : ℝ) {W : ℝ → ℂ}
    (hInt : ∀ r : ℕ, Integrable (fun x : ℝ => (x : ℂ) ^ r * W x))
    (hP : ∀ n : ℕ, ∫ x : ℝ, (raisePoly K k n).eval (x : ℂ) * W x = 0) :
    ∀ r : ℕ, ∀ q : Polynomial ℂ, q.natDegree ≤ r → ∫ x : ℝ, q.eval (x : ℂ) * W x = 0 := by
  intro r
  induction r with
  | zero =>
    intro q hq
    rw [Polynomial.eq_C_of_natDegree_le_zero hq]
    have h0 := hP 0
    simp only [raisePoly, Polynomial.eval_one, one_mul] at h0
    simp only [Polynomial.eval_C]
    rw [integral_const_mul, h0, mul_zero]
  | succ r ih =>
    intro q hq
    obtain ⟨hdeg, hcoeff⟩ := raisePoly_deg_coeff K k (r + 1)
    have hc0 : (2 * K : ℂ) ^ (r + 1) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hK))
    set c : ℂ := q.coeff (r + 1) / (2 * K : ℂ) ^ (r + 1) with hc
    set q' : Polynomial ℂ := q - Polynomial.C c * raisePoly K k (r + 1) with hq'
    have hq'deg : q'.natDegree ≤ r := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hq', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases Nat.lt_or_ge (r + 1) N with hlt | hge
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hlt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hlt)]
        ring
      · have hN' : N = r + 1 := by omega
        subst hN'
        rw [hcoeff, hc]
        field_simp
        ring
    have hsplit : q = q' + Polynomial.C c * raisePoly K k (r + 1) := by
      rw [hq']; ring
    have e1 := ih q' hq'deg
    have e2 := hP (r + 1)
    rw [hsplit]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, add_mul]
    rw [integral_add (poly_integrable hInt q') ?_]
    · simp_rw [mul_assoc]
      rw [integral_const_mul, e1, e2, mul_zero, add_zero]
    · simp_rw [mul_assoc]
      exact (poly_integrable hInt _).const_mul c

private lemma conj_eval_ofReal (p : Polynomial ℂ) (x : ℝ) :
    starRingEnd ℂ (p.eval (x : ℂ)) = (p.map (starRingEnd ℂ)).eval (x : ℂ) := by
  rw [Polynomial.eval_map, ← conj_ofReal x, Polynomial.eval₂_hom, conj_ofReal]

/-- If `X ∈ L²(ℝ)` is orthogonal to every `p_n(x) exp(kx − Kx²/2)`, then `X = 0` a.e. -/
theorem ae_zero_of_orthogonal_raisePoly {K : ℝ} (hK : 0 < K) (k : ℝ) {X : ℝ → ℂ}
    (hX : MemLp X 2 volume)
    (hOrth : ∀ n : ℕ, ∫ x : ℝ, starRingEnd ℂ ((raisePoly K k n).eval (x : ℂ) *
      cexp (gaussExponent k K x)) * X x = 0) :
    X =ᵐ[volume] 0 := by
  -- the oscillator with `ξ² = 2 / K`
  have hω : 0 < (ℏ : ℝ) * K / 2 := by have := ℏ_pos; positivity
  let Q : HarmonicOscillator := ⟨1, (ℏ : ℝ) * K / 2, hω, one_pos⟩
  have hξ : Q.ξ ^ 2 = 2 / K := by
    rw [Q.ξ_sq]
    have := ℏ_ne_zero
    simp only [Q]
    field_simp
  let E : ℝ → ℝ := fun x => Real.exp (k * x - K * x ^ 2 / 4)
  let Z : ℝ → ℂ := fun x => (E x : ℂ) * X x
  let W : ℝ → ℂ := fun x => cexp (gaussExponent k K x) * X x
  have hE_cont : Continuous E := by fun_prop
  have hZ : MemLp Z 2 volume := by
    refine hX.of_le_mul (c := Real.exp (k ^ 2 / K)) ?_ ?_
    · exact (continuous_ofReal.comp hE_cont).aestronglyMeasurable.mul hX.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      simp only [Z, E, norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      rw [le_div_iff₀ hK]
      nlinarith [sq_nonneg (K * x / 2 - k)]
  have hZW : ∀ x : ℝ, Z x * ((Real.exp (-x ^ 2 / (2 * Q.ξ ^ 2)) : ℝ) : ℂ) = W x := by
    intro x
    simp only [Z, W, E, hξ]
    rw [mul_comm _ (X x), mul_assoc, ← ofReal_mul, ← Real.exp_add, ofReal_exp, mul_comm]
    congr 3
    simp only [gaussExponent]
    field_simp
    ring
  have hInt : ∀ r : ℕ, Integrable (fun x : ℝ => (x : ℂ) ^ r * W x) := by
    intro r
    have h := Q.mul_power_integrable Z hZ r
    simp_rw [hZW] at h
    exact h
  have hP : ∀ n : ℕ, ∫ x : ℝ, (raisePoly K k n).eval (x : ℂ) * W x = 0 := by
    intro n
    rw [← hOrth n]
    congr 1
    funext x
    rw [map_mul, conj_eval_ofReal, raisePoly_map_conj, ← ofReal_exp, conj_ofReal, ofReal_exp]
    simp only [W]
    ring
  have hPoly : ∀ q : Polynomial ℂ, ∫ x : ℝ, q.eval (x : ℂ) * W x = 0 :=
    fun q => integral_poly_eq_zero hK.ne' k hInt hP q.natDegree q le_rfl
  -- `Z` is orthogonal to every oscillator eigenfunction
  have hZ' : QuantumMechanics.OneDimension.HilbertSpace.MemHS Z := hZ
  have hOrthZ : ∀ n : ℕ, ⟪QuantumMechanics.OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n), QuantumMechanics.OneDimension.HilbertSpace.mk hZ'⟫_ℂ = 0 := by
    intro n
    rw [QuantumMechanics.OneDimension.HilbertSpace.inner_mk_mk]
    let q : Polynomial ℂ := ((Polynomial.physHermite n).map (algebraMap ℤ ℂ)).comp
      (Polynomial.C ((Q.ξ : ℂ)⁻¹) * Polynomial.X)
    have hq : ∀ x : ℝ, ((Polynomial.physHermite n (x / Q.ξ) : ℝ) : ℂ) = q.eval (x : ℂ) := by
      intro x
      simp only [q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_map]
      rw [← Polynomial.aeval_def, ← Complex.coe_algebraMap, ← Polynomial.aeval_algebraMap_apply]
      congr 1
      simp only [Complex.coe_algebraMap]
      push_cast
      ring_nf
    have hpt : ∀ x : ℝ, starRingEnd ℂ (Q.eigenfunction n x) * Z x =
        starRingEnd ℂ (1 / √(2 ^ n * n.factorial) * (1 / √(√Real.pi * Q.ξ)) : ℂ) *
          (q.eval (x : ℂ) * W x) := by
      intro x
      rw [HarmonicOscillator.eigenfunction_eq, ← hZW x, ← hq x]
      simp only [map_mul, conj_ofReal, ofReal_mul]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, hPoly, mul_zero]
  have hZ0 := Q.zero_of_orthogonal_mk Z hZ' hOrthZ
    (fun hInt hL2 => Coelestis.AdvancedQuantum.real_plancherel_integral hInt hL2)
  have hc := QuantumMechanics.OneDimension.HilbertSpace.coe_mk_ae hZ'
  rw [hZ0] at hc
  have hZae : Z =ᵐ[volume] 0 := hc.symm.trans (Lp.coeFn_zero _ _ _)
  filter_upwards [hZae] with x hx
  simp only [Z, Pi.zero_apply, mul_eq_zero, ofReal_eq_zero] at hx
  rcases hx with hx | hx
  · exact absurd hx (Real.exp_pos _).ne'
  · simpa using hx

end Coelestis.ParticlePhysics
