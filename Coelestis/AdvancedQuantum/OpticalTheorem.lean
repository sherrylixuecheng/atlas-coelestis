import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Algebra.Polynomial
import ForMathlib.Analysis.SpecialFunctions.Legendre

/-!
# QA-05 · Optical theorem from partial-wave unitarity (proof)

Proofs of the statements in `CoelestisStatements/AdvancedQuantum/OpticalTheorem.lean`, under the
same names. Catalogue id QA-05.

**Proof sketch.**
* *Legendre polynomials* (reusable section `Legendre`). `P_l(u) = (2^l l!)⁻¹ Dˡ w_l(u)` with
  `w_l = (u² − 1)^l` (`legendrePoly`, equal to `lean_dft`'s `ForMathlib.assocLegendre l 0`).
  `P_l(1) = 1` is `ForMathlib.assocLegendre_zero_one`. Because `w_l` has roots of order `l` at
  `±1`, every derivative `Dⁿ w_l` with `n < l` vanishes there (Mathlib's
  `Polynomial.aeval_iterate_derivative_of_lt`), so `n` integrations by parts give
  `∫₋₁¹ q · Dⁿ w_l = (−1)ⁿ ∫₋₁¹ Dⁿq · w_l` for every polynomial `q` and `n ≤ l`
  (`integral_mul_iterate_derivative_rodrigues`). For `m < l`, `Dˡ P_m = 0` (degree), hence
  orthogonality. For `m = l`, `Dˡ P_l = (2l)!/(2^l l!)` (leading coefficient), and
  `∫₋₁¹ (u² − 1)^l du = (−1)^l 2^{2l+1} (l!)² / (2l+1)!` by the reduction formula
  `(2l + 3) K_{l+1} = −(2l + 2) K_l` (one more integration by parts), which gives `2/(2l+1)`.
* *Cross sections.* The substitution `u = cos θ` turns `∫₀^π g(cos θ) sin θ dθ` into
  `∫₋₁¹ g(u) du`. Writing `|f|² = (Re f)² + (Im f)²`, each part is a real Legendre series, and
  orthogonality gives `∫₋₁¹ (∑ x_l P_l)² = ∑ x_l² · 2/(2l+1)`. Hence
  `σ = 4π ∑ (2l+1) |a_l|²` for any partial-wave coefficients `a_l`. With
  `a_l = e^{iδ_l} sin δ_l / k` this is `(4π/k²) ∑ (2l+1) sin² δ_l`; with
  `a_l = (S_l − 1)/(2ik)` it is `(π/k²) ∑ (2l+1) |1 − S_l|²`. In the forward direction
  `P_l(1) = 1`, `Im a_l = sin² δ_l / k` resp. `(1 − Re S_l)/(2k)`, and
  `|1 − S|² + (1 − |S|²) = 2 (1 − Re S)` closes the optical theorem.
-/

open Polynomial intervalIntegral
open scoped Nat

namespace Coelestis.AdvancedQuantum

/-! ## Legendre polynomials `P_l` (reusable section)

Public results for other entries: `legendreP`, `legendrePoly`, `legendrePoly_eval`,
`legendreP_one`, `continuous_legendreP`, `integral_mul_iterate_derivative_rodrigues`,
`integral_mul_legendrePoly`, `integral_legendreP_mul_legendreP_of_lt`, `integral_legendreP_sq`,
`integral_legendreP_mul_legendreP`, `integral_sq_sub_one_pow`. -/

section Legendre

/-- Legendre polynomial `P_l(u)`, defined as `lean_dft`'s associated Legendre function of order
`m = 0` (Rodrigues' formula `P_l(u) = (2^l l!)⁻¹ dˡ/duˡ (u² − 1)^l`). -/
noncomputable def legendreP (l : ℕ) (u : ℝ) : ℝ := ForMathlib.assocLegendre l 0 u

/-- `P_l` as a real polynomial, by Rodrigues' formula (used in the proofs; `legendreP l u` is its
value at `u`). -/
noncomputable def legendrePoly (l : ℕ) : ℝ[X] :=
  C (((2 : ℝ) ^ l * (l ! : ℝ))⁻¹) * derivative^[l] ((X ^ 2 - 1 : ℝ[X]) ^ l)

theorem legendrePoly_eval (l : ℕ) (u : ℝ) : (legendrePoly l).eval u = legendreP l u := by
  have h := ForMathlib.assocLegendre_eq_polyDeriv l 0 (Nat.zero_le l) u
  simp only [Nat.cast_zero, pow_zero, add_zero] at h
  rw [legendreP, h, legendrePoly, eval_mul, eval_C]
  ring

/-- Normalization `P_l(1) = 1`. -/
theorem legendreP_one (l : ℕ) : legendreP l 1 = 1 := ForMathlib.assocLegendre_zero_one l

theorem continuous_legendreP (l : ℕ) : Continuous (legendreP l) := by
  have : legendreP l = fun u => (legendrePoly l).eval u := funext fun u => (legendrePoly_eval l u).symm
  rw [this]; exact (legendrePoly l).continuous

private lemma rodrigues_eval_one (l n : ℕ) (hn : n < l) :
    (derivative^[n] ((X ^ 2 - 1 : ℝ[X]) ^ l)).eval 1 = 0 := by
  have hp : ((X ^ 2 - 1 : ℝ[X]) ^ l).map (algebraMap ℝ ℝ) = (X - C 1) ^ l * (X + 1) ^ l := by
    simp only [Algebra.algebraMap_self, map_id, map_one, ← mul_pow]
    ring
  have h := aeval_iterate_derivative_of_lt _ l (1 : ℝ) hp hn
  simpa [aeval_def] using h

private lemma rodrigues_eval_neg_one (l n : ℕ) (hn : n < l) :
    (derivative^[n] ((X ^ 2 - 1 : ℝ[X]) ^ l)).eval (-1) = 0 := by
  have hp : ((X ^ 2 - 1 : ℝ[X]) ^ l).map (algebraMap ℝ ℝ) = (X - C (-1)) ^ l * (X - 1) ^ l := by
    simp only [Algebra.algebraMap_self, map_id, map_neg, map_one, ← mul_pow]
    ring
  have h := aeval_iterate_derivative_of_lt _ l (-1 : ℝ) hp hn
  simpa [aeval_def] using h

theorem integral_mul_iterate_derivative_rodrigues (l : ℕ) {n : ℕ} (hn : n ≤ l) (q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, q.eval x * (derivative^[n] ((X ^ 2 - 1 : ℝ[X]) ^ l)).eval x =
      (-1) ^ n * ∫ x in (-1 : ℝ)..1, (derivative^[n] q).eval x * ((X ^ 2 - 1 : ℝ[X]) ^ l).eval x := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    have hnl : n < l := by omega
    set v := derivative^[n] ((X ^ 2 - 1 : ℝ[X]) ^ l) with hv
    rw [Function.iterate_succ_apply', ← hv]
    rw [integral_mul_deriv_eq_deriv_mul (u := fun x => q.eval x) (u' := fun x => (derivative q).eval x)
      (v := fun x => v.eval x) (v' := fun x => (derivative v).eval x)
      (fun x _ => q.hasDerivAt x) (fun x _ => v.hasDerivAt x)
      ((derivative q).continuous.intervalIntegrable _ _)
      ((derivative v).continuous.intervalIntegrable _ _)]
    rw [hv, rodrigues_eval_one l n hnl, rodrigues_eval_neg_one l n hnl, ih (by omega),
      Function.iterate_succ_apply]
    ring

theorem natDegree_legendrePoly_le (l : ℕ) : (legendrePoly l).natDegree ≤ l := by
  have hw : ((X ^ 2 - 1 : ℝ[X]) ^ l).natDegree ≤ 2 * l := by
    have : (X ^ 2 - 1 : ℝ[X]) = X ^ 2 - C 1 := by simp
    rw [this]
    refine (natDegree_pow_le).trans ?_
    rw [natDegree_X_pow_sub_C]; omega
  refine (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative _ _).trans ?_)
  omega

theorem integral_mul_legendrePoly (l : ℕ) (q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, q.eval x * (legendrePoly l).eval x =
      ((2 : ℝ) ^ l * (l ! : ℝ))⁻¹ * (-1) ^ l *
        ∫ x in (-1 : ℝ)..1, (derivative^[l] q).eval x * ((X ^ 2 - 1 : ℝ[X]) ^ l).eval x := by
  simp_rw [legendrePoly, eval_mul, eval_C, mul_left_comm (q.eval _)]
  rw [intervalIntegral.integral_const_mul, integral_mul_iterate_derivative_rodrigues l le_rfl, mul_assoc]

theorem integral_legendreP_mul_legendreP_of_lt {l m : ℕ} (hml : m < l) :
    ∫ u in (-1 : ℝ)..1, legendreP l u * legendreP m u = 0 := by
  simp_rw [← legendrePoly_eval, mul_comm ((legendrePoly l).eval _)]
  rw [integral_mul_legendrePoly,
    iterate_derivative_eq_zero ((natDegree_legendrePoly_le m).trans_lt hml)]
  simp

theorem iterate_derivative_two_mul_rodrigues (l : ℕ) :
    derivative^[2 * l] ((X ^ 2 - 1 : ℝ[X]) ^ l) = C ((2 * l)! : ℝ) := by
  have hX : (X ^ 2 - 1 : ℝ[X]) = X ^ 2 - C 1 := by simp
  have hmon : ((X ^ 2 - 1 : ℝ[X]) ^ l).Monic := by
    rw [hX]; exact (monic_X_pow_sub_C (1 : ℝ) two_ne_zero).pow l
  have hdeg : ((X ^ 2 - 1 : ℝ[X]) ^ l).natDegree = 2 * l := by
    rw [hX, (monic_X_pow_sub_C (1 : ℝ) two_ne_zero).natDegree_pow, natDegree_X_pow_sub_C]
    ring
  rw [eq_C_of_natDegree_le_zero ((natDegree_iterate_derivative _ _).trans (by omega))]
  congr 1
  rw [coeff_iterate_derivative, zero_add, Nat.descFactorial_self, ← hdeg, hmon.coeff_natDegree]
  simp

theorem integral_sq_sub_one_pow (l : ℕ) :
    ∫ x in (-1 : ℝ)..1, (x ^ 2 - 1) ^ l =
      (-1) ^ l * 2 ^ (2 * l + 1) * (l ! : ℝ) ^ 2 / ((2 * l + 1)! : ℝ) := by
  induction l with
  | zero => norm_num
  | succ n ih =>
    have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x ^ 2 - 1) ^ (n + 1))
        (((n : ℝ) + 1) * (x ^ 2 - 1) ^ n * (2 * x)) x := by
      intro x
      have := ((hasDerivAt_pow 2 x).sub_const 1).pow (n + 1)
      convert this using 1
      push_cast; ring
    have hparts := integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
      (u := fun x : ℝ => (x ^ 2 - 1) ^ (n + 1)) (v := fun x : ℝ => x) (v' := fun _ => (1 : ℝ))
      (fun x _ => hu x) (fun x _ => hasDerivAt_id x)
      ((by fun_prop : Continuous fun x : ℝ => ((n : ℝ) + 1) * (x ^ 2 - 1) ^ n * (2 * x)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    have hcongr : (∫ x in (-1 : ℝ)..1, ((n : ℝ) + 1) * (x ^ 2 - 1) ^ n * (2 * x) * x) =
        ∫ x in (-1 : ℝ)..1, (2 * ((n : ℝ) + 1)) * ((x ^ 2 - 1) ^ (n + 1) + (x ^ 2 - 1) ^ n) := by
      congr 1; funext x; ring
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ => (x ^ 2 - 1) ^ (n + 1)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => (x ^ 2 - 1) ^ n).intervalIntegrable _ _)] at hparts
    simp only [mul_one] at hparts
    norm_num at hparts
    set K := ∫ x in (-1 : ℝ)..1, (x ^ 2 - 1) ^ (n + 1)
    set K0 := ∫ x in (-1 : ℝ)..1, (x ^ 2 - 1) ^ n
    have hF : ((2 * n + 1)! : ℝ) ≠ 0 := by positivity
    have ih' : K0 * ((2 * n + 1)! : ℝ) = (-1) ^ n * 2 ^ (2 * n + 1) * (n ! : ℝ) ^ 2 := by
      rw [ih]; field_simp
    have fac1 : ((2 * (n + 1) + 1)! : ℝ) = (2 * n + 3) * (2 * n + 2) * ((2 * n + 1)! : ℝ) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have fac2 : (((n + 1)! : ℕ) : ℝ) = (n + 1) * (n ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [fac1, fac2, eq_div_iff (by positivity)]
    linear_combination (2 * (n : ℝ) + 2) * ((2 * n + 1)! : ℝ) * hparts - (2 * (n : ℝ) + 2) ^ 2 * ih'

theorem integral_legendreP_sq (l : ℕ) :
    ∫ u in (-1 : ℝ)..1, legendreP l u * legendreP l u = 2 / (2 * l + 1) := by
  simp_rw [← legendrePoly_eval]
  rw [integral_mul_legendrePoly]
  have hD : derivative^[l] (legendrePoly l) = C (((2 : ℝ) ^ l * (l ! : ℝ))⁻¹ * ((2 * l)! : ℝ)) := by
    rw [legendrePoly, iterate_derivative_C_mul, ← Function.iterate_add_apply, ← two_mul,
      iterate_derivative_two_mul_rodrigues, ← C_mul]
  simp_rw [hD, eval_C, eval_pow, eval_sub, eval_pow, eval_X, eval_one]
  rw [intervalIntegral.integral_const_mul, integral_sq_sub_one_pow]
  have fac : ((2 * l + 1)! : ℝ) = (2 * l + 1) * ((2 * l)! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hsq : ((-1 : ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; simp
  rw [fac]
  field_simp
  rw [sq, hsq, one_mul]
  ring

/-- **Legendre orthogonality** `∫₋₁¹ P_l P_m du = 2 δ_{lm} / (2l + 1)`. -/
theorem integral_legendreP_mul_legendreP (l m : ℕ) :
    ∫ u in (-1 : ℝ)..1, legendreP l u * legendreP m u =
      if l = m then 2 / (2 * (l : ℝ) + 1) else 0 := by
  rcases lt_trichotomy m l with h | rfl | h
  · rw [integral_legendreP_mul_legendreP_of_lt h]; simp [h.ne']
  · simp [integral_legendreP_sq]
  · simp_rw [mul_comm (legendreP l _)]
    rw [integral_legendreP_mul_legendreP_of_lt h]; simp [h.ne]

end Legendre

open Complex Finset

/-! ## Partial-wave scattering amplitudes and cross sections -/

section PartialWaves

/-- Scattering amplitude truncated at `l ≤ L` with partial-wave coefficients `a_l`:
`f(θ) = ∑_{l ≤ L} (2l + 1) a_l P_l(cos θ)`. -/
noncomputable def partialWaveAmplitude (L : ℕ) (a : ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ l ∈ range (L + 1), (2 * (l : ℂ) + 1) * a l * (legendreP l (Real.cos θ) : ℂ)

/-- Integrated cross section of an amplitude `f(θ)` (azimuthally symmetric scattering):
`σ = ∫ |f|² dΩ = 2π ∫₀^π |f(θ)|² sin θ dθ`. -/
noncomputable def angularCrossSection (f : ℝ → ℂ) : ℝ :=
  2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, ‖f θ‖ ^ 2 * Real.sin θ

/-- Elastic amplitude with real phase shifts `δ_l` (`|S_l| = 1`):
`f(θ) = (1/k) ∑_{l ≤ L} (2l + 1) e^{iδ_l} sin δ_l P_l(cos θ)`. -/
noncomputable def phaseShiftAmplitude (k : ℝ) (L : ℕ) (δ : ℕ → ℝ) (θ : ℝ) : ℂ :=
  partialWaveAmplitude L (fun l => Complex.exp (δ l * I) * Real.sin (δ l) / k) θ

/-- Amplitude from partial-wave S-matrix elements `S_l` (possibly absorptive,
`S_l = η_l e^{2iδ_l}`): `f(θ) = ∑_{l ≤ L} (2l + 1) (S_l − 1)/(2ik) P_l(cos θ)`. -/
noncomputable def sMatrixAmplitude (k : ℝ) (L : ℕ) (S : ℕ → ℂ) (θ : ℝ) : ℂ :=
  partialWaveAmplitude L (fun l => (S l - 1) / (2 * I * k)) θ

/-- Reaction (absorption) cross section from the flux lost in each partial wave:
`σ_inel = (π/k²) ∑_{l ≤ L} (2l + 1) (1 − |S_l|²)`. -/
noncomputable def inelasticCrossSection (k : ℝ) (L : ℕ) (S : ℕ → ℂ) : ℝ :=
  Real.pi / k ^ 2 * ∑ l ∈ range (L + 1), (2 * (l : ℝ) + 1) * (1 - ‖S l‖ ^ 2)

/-- Total cross section `σ_tot = σ_el + σ_inel`, with `σ_el` the integrated elastic cross
section of `sMatrixAmplitude`. -/
noncomputable def totalCrossSection (k : ℝ) (L : ℕ) (S : ℕ → ℂ) : ℝ :=
  angularCrossSection (sMatrixAmplitude k L S) + inelasticCrossSection k L S

theorem phaseShiftAmplitude_eq (k : ℝ) (L : ℕ) (δ : ℕ → ℝ) :
    phaseShiftAmplitude k L δ =
      partialWaveAmplitude L (fun l => Complex.exp (δ l * I) * Real.sin (δ l) / k) := rfl

theorem sMatrixAmplitude_eq (k : ℝ) (L : ℕ) (S : ℕ → ℂ) :
    sMatrixAmplitude k L S = partialWaveAmplitude L (fun l => (S l - 1) / (2 * I * k)) := rfl

theorem phaseShift_coeff_eq (k x : ℝ) :
    Complex.exp (x * I) * (Real.sin x : ℂ) / k = (Complex.exp (2 * x * I) - 1) / (2 * I * k) := by
  rw [← div_div]
  congr 1
  rw [eq_div_iff (by simp [Complex.I_ne_zero])]
  have h2 : Complex.exp (2 * x * I) = Complex.exp (x * I) * Complex.exp (x * I) := by
    rw [← Complex.exp_add]; ring_nf
  have hneg : Complex.exp (-(x : ℂ) * I) * Complex.exp (x * I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [Complex.ofReal_sin, Complex.sin, h2]
  linear_combination -hneg + Complex.exp (x * I) * (Complex.exp (-(x : ℂ) * I) - Complex.exp (x * I)) *
    Complex.I_sq

/-- Parseval for a finite real Legendre series: `∫₋₁¹ (∑ x_l P_l)² = ∑ x_l² · 2/(2l+1)`. -/
theorem integral_sq_sum_legendreP (s : Finset ℕ) (x : ℕ → ℝ) :
    ∫ u in (-1 : ℝ)..1, (∑ l ∈ s, x l * legendreP l u) ^ 2 =
      ∑ l ∈ s, x l ^ 2 * (2 / (2 * (l : ℝ) + 1)) := by
  have hc : ∀ l m, Continuous fun u => x l * legendreP l u * (x m * legendreP m u) := fun l m =>
    (continuous_const.mul (continuous_legendreP l)).mul (continuous_const.mul (continuous_legendreP m))
  simp_rw [sq, Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum
    (fun l _ => (continuous_finsetSum _ fun m _ => hc l m).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [intervalIntegral.integral_finsetSum (fun m _ => (hc l m).intervalIntegrable _ _)]
  simp_rw [mul_mul_mul_comm (x l), intervalIntegral.integral_const_mul,
    integral_legendreP_mul_legendreP, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq s l]
  simp only [hl, ↓reduceIte]

/-- Substitution `u = cos θ`: `∫₀^π g(cos θ) sin θ dθ = ∫₋₁¹ g(u) du`. -/
theorem integral_cos_mul_sin (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ = ∫ u in (-1 : ℝ)..1, g u := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi) (f := Real.cos)
    (f' := fun θ => -Real.sin θ) (fun x _ => Real.hasDerivAt_cos x)
    Real.continuous_sin.neg.continuousOn hg
  simp only [Function.comp, Real.cos_zero, Real.cos_pi, mul_neg,
    intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm (-1) 1] at h
  linarith

theorem norm_two_mul_add_one_mul (l : ℕ) (z : ℂ) :
    ‖(2 * (l : ℂ) + 1) * z‖ = (2 * (l : ℝ) + 1) * ‖z‖ := by
  rw [norm_mul, show (2 * (l : ℂ) + 1) = ((2 * (l : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Cross section of a general partial-wave series: `σ = 4π ∑_{l ≤ L} (2l + 1) |a_l|²`. -/
theorem angularCrossSection_partialWaveAmplitude (L : ℕ) (a : ℕ → ℂ) :
    angularCrossSection (partialWaveAmplitude L a) =
      4 * Real.pi * ∑ l ∈ range (L + 1), (2 * (l : ℝ) + 1) * ‖a l‖ ^ 2 := by
  set c : ℕ → ℂ := fun l => (2 * (l : ℂ) + 1) * a l with hc
  set G : ℝ → ℝ := fun u => (∑ l ∈ range (L + 1), (c l).re * legendreP l u) ^ 2 +
    (∑ l ∈ range (L + 1), (c l).im * legendreP l u) ^ 2 with hG
  have hGc : Continuous G := by
    simp only [hG]
    exact ((continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_legendreP l)).pow 2).add
      ((continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_legendreP l)).pow 2)
  have hpt : ∀ θ, ‖partialWaveAmplitude L a θ‖ ^ 2 = G (Real.cos θ) := by
    intro θ
    rw [Complex.sq_norm, Complex.normSq_apply, partialWaveAmplitude, Complex.re_sum, Complex.im_sum]
    simp only [hG, hc, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
    ring
  have hint : ∫ θ in (0 : ℝ)..Real.pi, ‖partialWaveAmplitude L a θ‖ ^ 2 * Real.sin θ =
      ∫ u in (-1 : ℝ)..1, G u := by
    rw [← integral_cos_mul_sin G hGc]
    simp_rw [hpt]
  have h1 : IntervalIntegrable (fun u => (∑ l ∈ range (L + 1), (c l).re * legendreP l u) ^ 2)
      MeasureTheory.volume (-1) 1 :=
    ((continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_legendreP l)).pow
      2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u => (∑ l ∈ range (L + 1), (c l).im * legendreP l u) ^ 2)
      MeasureTheory.volume (-1) 1 :=
    ((continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_legendreP l)).pow
      2).intervalIntegrable _ _
  rw [angularCrossSection, hint, hG]
  simp only
  rw [intervalIntegral.integral_add h1 h2,
    integral_sq_sum_legendreP, integral_sq_sum_legendreP, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hnorm : (c l).re ^ 2 + (c l).im ^ 2 = (2 * (l : ℝ) + 1) ^ 2 * ‖a l‖ ^ 2 := by
    rw [← mul_pow, ← norm_two_mul_add_one_mul, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hpos : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  rw [← add_mul, hnorm]
  field_simp
  ring

theorem partialWaveAmplitude_zero (L : ℕ) (a : ℕ → ℂ) :
    partialWaveAmplitude L a 0 = ∑ l ∈ range (L + 1), (2 * (l : ℂ) + 1) * a l := by
  simp [partialWaveAmplitude, legendreP_one]

theorem partialWaveAmplitude_zero_im (L : ℕ) (a : ℕ → ℂ) :
    (partialWaveAmplitude L a 0).im = ∑ l ∈ range (L + 1), (2 * (l : ℝ) + 1) * (a l).im := by
  rw [partialWaveAmplitude_zero, Complex.im_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (2 * (l : ℂ) + 1) = ((2 * (l : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]

/-- Elastic cross section from phase shifts: `σ = (4π/k²) ∑_{l ≤ L} (2l + 1) sin² δ_l`. -/
theorem angularCrossSection_phaseShiftAmplitude {k : ℝ} (hk : 0 < k) (L : ℕ) (δ : ℕ → ℝ) :
    angularCrossSection (phaseShiftAmplitude k L δ) =
      4 * Real.pi / k ^ 2 * ∑ l ∈ range (L + 1), (2 * (l : ℝ) + 1) * Real.sin (δ l) ^ 2 := by
  rw [phaseShiftAmplitude_eq, angularCrossSection_partialWaveAmplitude, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk, one_mul, div_pow, sq_abs]
  field_simp

/-- **Optical theorem** (elastic, `|S_l| = 1`): `σ = (4π/k) Im f(0)`. -/
theorem optical_theorem_phaseShift {k : ℝ} (hk : 0 < k) (L : ℕ) (δ : ℕ → ℝ) :
    angularCrossSection (phaseShiftAmplitude k L δ) =
      4 * Real.pi / k * (phaseShiftAmplitude k L δ 0).im := by
  rw [angularCrossSection_phaseShiftAmplitude hk, phaseShiftAmplitude_eq, partialWaveAmplitude_zero_im,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show Complex.exp (δ l * I) * (Real.sin (δ l) : ℂ) / k =
      ((Real.sin (δ l) / k : ℝ) : ℂ) * Complex.exp (δ l * I) by push_cast; ring,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  field_simp

/-- Unitarity link: the phase-shift amplitude is the S-matrix amplitude with
`S_l = e^{2iδ_l}`, since `(e^{2iδ} − 1)/(2ik) = e^{iδ} sin δ / k`. -/
theorem phaseShiftAmplitude_eq_sMatrixAmplitude (k : ℝ) (L : ℕ) (δ : ℕ → ℝ) :
    phaseShiftAmplitude k L δ = sMatrixAmplitude k L (fun l => Complex.exp (2 * δ l * I)) := by
  simp only [phaseShiftAmplitude_eq, sMatrixAmplitude_eq, phaseShift_coeff_eq]

theorem sMatrix_coeff_norm_sq {k : ℝ} (hk : 0 < k) (z : ℂ) :
    ‖(z - 1) / (2 * I * k)‖ ^ 2 = ‖1 - z‖ ^ 2 / (4 * k ^ 2) := by
  rw [norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hk, norm_sub_rev]
  simp only [Complex.norm_ofNat]
  field_simp
  ring

theorem sMatrix_coeff_im {k : ℝ} (hk : 0 < k) (z : ℂ) :
    ((z - 1) / (2 * I * k)).im = (1 - z.re) / (2 * k) := by
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  rw [show (z - 1) / (2 * I * k) = ((1 / (2 * k) : ℝ) : ℂ) * ((z - 1) * -I) by
    push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring, Complex.im_ofReal_mul]
  simp
  ring

/-- Elastic cross section with absorption: `σ_el = (π/k²) ∑_{l ≤ L} (2l + 1) |1 − S_l|²`. -/
theorem angularCrossSection_sMatrixAmplitude {k : ℝ} (hk : 0 < k) (L : ℕ) (S : ℕ → ℂ) :
    angularCrossSection (sMatrixAmplitude k L S) =
      Real.pi / k ^ 2 * ∑ l ∈ range (L + 1), (2 * (l : ℝ) + 1) * ‖1 - S l‖ ^ 2 := by
  rw [sMatrixAmplitude_eq, angularCrossSection_partialWaveAmplitude, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sMatrix_coeff_norm_sq hk]
  field_simp

/-- **Optical theorem with absorption**: `σ_tot = σ_el + σ_inel = (4π/k) Im f(0)`. -/
theorem optical_theorem_sMatrix {k : ℝ} (hk : 0 < k) (L : ℕ) (S : ℕ → ℂ) :
    totalCrossSection k L S = 4 * Real.pi / k * (sMatrixAmplitude k L S 0).im := by
  rw [totalCrossSection, angularCrossSection_sMatrixAmplitude hk, inelasticCrossSection,
    sMatrixAmplitude_eq, partialWaveAmplitude_zero_im, ← mul_add, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sMatrix_coeff_im hk]
  have hn : ‖1 - S l‖ ^ 2 = 1 - 2 * (S l).re + ‖S l‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [hn]
  field_simp
  ring

/-- `σ_inel ≥ 0` when every `|S_l| ≤ 1`. -/
theorem inelasticCrossSection_nonneg (k : ℝ) (L : ℕ) (S : ℕ → ℂ)
    (hS : ∀ l ∈ range (L + 1), ‖S l‖ ≤ 1) : 0 ≤ inelasticCrossSection k L S := by
  refine mul_nonneg (div_nonneg Real.pi_pos.le (sq_nonneg k)) (Finset.sum_nonneg fun l hl => ?_)
  have h1 := hS l hl
  have h0 := norm_nonneg (S l)
  exact mul_nonneg (by positivity) (by nlinarith)

/-- `σ_el ≤ (4π/k) Im f(0)` when every `|S_l| ≤ 1`. -/
theorem angularCrossSection_le_optical {k : ℝ} (hk : 0 < k) (L : ℕ) (S : ℕ → ℂ)
    (hS : ∀ l ∈ range (L + 1), ‖S l‖ ≤ 1) :
    angularCrossSection (sMatrixAmplitude k L S) ≤
      4 * Real.pi / k * (sMatrixAmplitude k L S 0).im := by
  rw [← optical_theorem_sMatrix hk, totalCrossSection]
  linarith [inelasticCrossSection_nonneg k L S hS]

/-- `σ_el ≤ σ_tot` when every `|S_l| ≤ 1`. -/
theorem angularCrossSection_le_totalCrossSection (k : ℝ) (L : ℕ) (S : ℕ → ℂ)
    (hS : ∀ l ∈ range (L + 1), ‖S l‖ ≤ 1) :
    angularCrossSection (sMatrixAmplitude k L S) ≤ totalCrossSection k L S := by
  rw [totalCrossSection]
  linarith [inelasticCrossSection_nonneg k L S hS]

end PartialWaves

end Coelestis.AdvancedQuantum
