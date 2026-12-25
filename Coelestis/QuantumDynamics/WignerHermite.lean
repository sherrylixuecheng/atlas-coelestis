import Coelestis.QuantumDynamics.WignerGaussian
import Coelestis.QuantumDynamics.WignerGaussianPath

/-!
# Hermite functions: oscillator eigenstates, orthonormality and `W_n(0,0) = (-1)ⁿ/π` (QD-13)

Theory. The harmonic oscillator `Ĥ = (p̂² + x̂²)/2` (`ħ = m = ω = 1`) has the Hermite functions
`ψ_n(x) = (n! √π)^{-1/2} Heₙ(√2 x) e^{-x²/2}` as eigenfunctions, `Ĥψ_n = (n + 1/2) ψ_n`, where
`Heₙ` is the probabilists' Hermite polynomial (Mathlib's `Polynomial.hermite`). They are
orthonormal in `L²(ℝ)`, and since `ψ_n` has parity `(-1)ⁿ`, the Wigner function at the
phase-space origin is `W_n(0,0) = (-1)ⁿ/π` (Royer's parity formula).

Version (one degree of freedom, `ħ = 1`). `hermiteC n` is `Heₙ` with complex coefficients and
`hermiteFun n` the normalised Hermite function above; states in `𝓢(ℝ, ℂ)`;
`Ĥ = schrodingerHam 1 1 (x²/2)`; the inner product is `∫ conj φ · ψ`.

Results.
* `derivative_hermite_succ` (ladder identity): `Heₙ₊₁' = (n + 1) Heₙ`.
* `hermite_ode`: `Heₙ'' - X Heₙ' + n Heₙ = 0`.
* `hermite_comp_neg`: `Heₙ(-X) = (-1)ⁿ Heₙ`.
* `exists_schwartz_hermiteFun`: every `ψ_n` is a Schwartz function.
* `schrodingerHam_hermiteFun`: `Ĥψ_n = (n + 1/2) ψ_n`.
* `integral_hermiteFun_mul`: `∫ conj ψ_m ψ_n = δ_{mn}`.
* `wigner_hermiteFun_origin`: `W_n(0,0) = (-1)ⁿ/π`.

Proof sketch. From Mathlib's recurrence `Heₙ₊₁ = X Heₙ - Heₙ'` an induction gives
`Heₙ₊₁' = (n + 1) Heₙ`, hence the Hermite equation and the parity. For `q(x) e^{-x²/2}`,
`Ĥ(q e^{-x²/2}) = (q/2 - q''/2 + x q') e^{-x²/2}`; with `q(x) = Heₙ(√2 x)` the Hermite equation gives
`(n + 1/2) q`. Orthogonality: on `I(q) = ∫ q(u) e^{-u²/2} du` one has `I(q' - Xq) = 0` (the
integral of a derivative of a Schwartz function), so `I(A Heₙ₊₁) = I(A' Heₙ)`, and induction gives
`I(Heₘ Heₙ) = δ_{mn} n! √(2π)`; the substitution `u = √2 x` turns this into orthonormality. At the
origin the Wigner integrand is `(-1)ⁿ |ψ_n(y/2)|²`, whose integral is `2(-1)ⁿ`.

Not covered: the closed form `W_n = (-1)ⁿ π⁻¹ Lₙ(2(x² + p²)) e^{-x²-p²}` for `n ≥ 2` (only `n = 1`,
in `WignerFirstExcited`), completeness of the Hermite functions in `L²`, and Hermite functions of
general mass, frequency and `ħ`.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap ComplexConjugate Polynomial

/-! ### Hermite polynomials -/

/-- **Ladder identity.** `Heₙ₊₁' = (n + 1) Heₙ` for Mathlib's (probabilists') Hermite polynomials. -/
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = C ((n : ℤ) + 1) * hermite n := by
  induction n with
  | zero => simp [hermite_zero]
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih, derivative_C_mul,
      hermite_succ n]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- **The Hermite equation.** `Heₙ'' - X Heₙ' + n Heₙ = 0`. -/
theorem hermite_ode (n : ℕ) :
    derivative (derivative (hermite n)) - X * derivative (hermite n) + C (n : ℤ) * hermite n = 0 := by
  cases n with
  | zero => simp [hermite_zero]
  | succ k =>
    rw [derivative_hermite_succ, derivative_C_mul, hermite_succ k]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

/-- **Parity.** `Heₙ(-X) = (-1)ⁿ Heₙ`. -/
theorem hermite_comp_neg (n : ℕ) : (hermite n).comp (-X) = C ((-1 : ℤ) ^ n) * hermite n := by
  induction n with
  | zero => simp [hermite_zero]
  | succ n ih =>
    have h := derivative_comp (hermite n) (-X)
    rw [ih, derivative_C_mul, derivative_neg, derivative_X] at h
    have h' : (derivative (hermite n)).comp (-X) = -(C ((-1 : ℤ) ^ n) * derivative (hermite n)) := by
      linear_combination h
    rw [hermite_succ, sub_comp, mul_comp, X_comp, ih, h']
    simp only [pow_succ, map_mul, map_neg, map_one]
    ring

/-- Mathlib's Hermite polynomial `Heₙ` with complex coefficients. -/
noncomputable def hermiteC (n : ℕ) : ℂ[X] := (hermite n).map (Int.castRingHom ℂ)

private lemma hermiteC_succ (n : ℕ) :
    hermiteC (n + 1) = X * hermiteC n - derivative (hermiteC n) := by
  simp only [hermiteC, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
    derivative_map]

private lemma hermiteC_zero : hermiteC 0 = 1 := by simp [hermiteC, hermite_zero]

private lemma derivative_hermiteC_succ (n : ℕ) :
    derivative (hermiteC (n + 1)) = C ((n : ℂ) + 1) * hermiteC n := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℂ)) (derivative_hermite_succ n)
  simpa [hermiteC, derivative_map, Polynomial.map_mul] using h

private lemma hermiteC_ode (n : ℕ) (u : ℂ) :
    (derivative (derivative (hermiteC n))).eval u =
      u * (derivative (hermiteC n)).eval u - n * (hermiteC n).eval u := by
  have h := congrArg (fun q : ℤ[X] => (q.map (Int.castRingHom ℂ)).eval u) (hermite_ode n)
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C, eval_add, eval_sub, eval_mul, eval_X, eval_C,
    Polynomial.map_zero, eval_zero] at h
  simp only [eq_intCast, Int.cast_natCast] at h
  simp only [hermiteC, derivative_map]
  linear_combination h

private lemma hermiteC_eval_neg (n : ℕ) (u : ℂ) :
    (hermiteC n).eval (-u) = (-1) ^ n * (hermiteC n).eval u := by
  have h := congrArg (fun q : ℤ[X] => (q.map (Int.castRingHom ℂ)).eval u) (hermite_comp_neg n)
  simp only [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, eval_comp, eval_neg,
    eval_X, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C] at h
  simp only [map_pow, map_neg, map_one] at h
  exact h

private lemma conj_hermiteC_eval (n : ℕ) (r : ℝ) :
    conj ((hermiteC n).eval (r : ℂ)) = (hermiteC n).eval (r : ℂ) := by
  rw [hermiteC, eval_map, Polynomial.hom_eval₂, Complex.conj_ofReal,
    RingHom.ext_int ((starRingEnd ℂ).comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ)]

/-- The normalisation constant `(n! √π)^{-1/2}`. -/
noncomputable def hermiteNorm (n : ℕ) : ℝ := (Real.sqrt (n.factorial * Real.sqrt Real.pi))⁻¹

/-- The normalised Hermite function `ψ_n(x) = (n! √π)^{-1/2} Heₙ(√2 x) e^{-x²/2}`. -/
noncomputable def hermiteFun (n : ℕ) (x : ℝ) : ℂ :=
  (hermiteNorm n : ℂ) * (hermiteC n).eval ((Real.sqrt 2 * x : ℝ) : ℂ) *
    ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)

/-! ### Polynomial times the ground-state Gaussian -/

/-- `q(u) e^{-u²/2}`. -/
private noncomputable def gq (q : ℂ[X]) (u : ℝ) : ℂ :=
  q.eval (u : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2 + 0 * u)

private lemma gq_integrable (q : ℂ[X]) : Integrable (gq q) := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_poly_gaussian q (1 / 2) 0 (by norm_num)
  have hfun : gq q = (φ : ℝ → ℂ) := funext fun y => by rw [hφ, gq]
  rw [hfun]
  exact φ.integrable

private lemma gq_hasDerivAt (q : ℂ[X]) (y : ℝ) :
    HasDerivAt (gq q) (gq (derivative q - X * q) y) y := by
  have hq : HasDerivAt (fun y : ℝ => q.eval (y : ℂ)) ((derivative q).eval (y : ℂ)) y :=
    (q.hasDerivAt (y : ℂ)).comp_ofReal
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (y : ℂ)) y := by
    simpa using (hasDerivAt_pow 2 (y : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := (hasDerivAt_id (y : ℂ)).comp_ofReal
  have he := ((h1.const_mul (-(1 / 2 : ℂ))).add (h2.const_mul 0)).cexp
  refine (hq.mul he).congr_deriv ?_
  simp only [gq, eval_sub, eval_mul, eval_X, Pi.add_apply]
  ring

private lemma gq_eq_smul (q : ℂ[X]) (c : ℂ) (y : ℝ) : gq (C c * q) y = c * gq q y := by
  simp only [gq, eval_mul, eval_C]; ring

/-! ### The oscillator Hamiltonian on `q e^{-x²/2}` -/

private lemma momOpS_one_sq_apply (φ : 𝓢(ℝ, ℂ)) (z : ℝ) :
    (momOpS 1 ^ 2) φ z = -deriv (deriv (φ : ℝ → ℂ)) z := by
  rw [pow_two]
  change momOpS 1 (momOpS 1 φ) z = _
  have hfun : (momOpS 1 φ : ℝ → ℂ) = fun y => -(Complex.I * ((1 : ℝ) : ℂ)) * deriv (φ : ℝ → ℂ) y :=
    funext fun y => momOpS_apply 1 φ y
  rw [momOpS_apply, hfun, deriv_const_mul_field']
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma ham_osc_apply' (φ : 𝓢(ℝ, ℂ)) (z : ℝ) :
    schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) φ z =
      (1 / 2 : ℂ) * (momOpS 1 ^ 2) φ z + (1 / 2 : ℂ) * ((z : ℂ) ^ 2 * φ z) := by
  have hV : Polynomial.aeval posOpS ((C (1 / 2 : ℝ) * X ^ 2).map (algebraMap ℝ ℂ)) =
      (1 / 2 : ℂ) • posOpS ^ 2 := by
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    congr 1
    simp
  have hX2 : (posOpS ^ 2) φ z = (z : ℂ) ^ 2 * φ z := by
    rw [pow_two]
    change posOpS (posOpS φ) z = _
    rw [posOpS_apply, posOpS_apply]; ring
  rw [schrodingerHam, hV, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply, hX2]
  simp only [smul_eq_mul]
  push_cast
  ring

private lemma ham_gq (φ : 𝓢(ℝ, ℂ)) (q : ℂ[X]) (hφ : ∀ y, φ y = gq q y) (z : ℝ) :
    schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) φ z =
      ((1 / 2 : ℂ) * q.eval (z : ℂ) - (1 / 2 : ℂ) * (derivative (derivative q)).eval (z : ℂ) +
        z * (derivative q).eval (z : ℂ)) * Complex.exp (-(1 / 2 : ℂ) * (z : ℂ) ^ 2 + 0 * z) := by
  have hfun : (φ : ℝ → ℂ) = gq q := funext hφ
  have hD : deriv (gq q) = gq (derivative q - X * q) := funext fun y => (gq_hasDerivAt q y).deriv
  rw [ham_osc_apply', momOpS_one_sq_apply, hfun, hD, (gq_hasDerivAt _ z).deriv]
  simp only [gq, derivative_sub, derivative_mul, derivative_X, eval_sub, eval_mul, eval_add,
    eval_X, one_mul]
  ring

/-! ### Hermite functions -/

/-- The polynomial factor of `ψ_n`. -/
private noncomputable def hermQ (n : ℕ) : ℂ[X] :=
  C (hermiteNorm n : ℂ) * (hermiteC n).comp (C (Real.sqrt 2 : ℂ) * X)

private lemma hermiteFun_eq (n : ℕ) (x : ℝ) : hermiteFun n x = gq (hermQ n) x := by
  simp only [hermiteFun, gq, hermQ, eval_mul, eval_C, eval_comp, eval_X, Complex.ofReal_exp]
  push_cast
  congr 2
  ring

/-- **Hermite functions are Schwartz functions.** -/
theorem exists_schwartz_hermiteFun (n : ℕ) : ∃ φ : 𝓢(ℝ, ℂ), ∀ x, φ x = hermiteFun n x := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_poly_gaussian (hermQ n) (1 / 2) 0 (by norm_num)
  exact ⟨φ, fun x => by rw [hφ, hermiteFun_eq, gq]⟩

/-- **Hermite functions are oscillator eigenstates.** `Ĥψ_n = (n + 1/2) ψ_n` for
`Ĥ = (p̂² + x̂²)/2`. -/
theorem schrodingerHam_hermiteFun (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x, φ x = hermiteFun n x) :
    schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) φ = ((n : ℂ) + 1 / 2) • φ := by
  ext z
  rw [ham_gq φ (hermQ n) (fun y => by rw [hφ, hermiteFun_eq]) z, smul_apply, smul_eq_mul, hφ,
    hermiteFun_eq, gq]
  generalize Complex.exp (-(1 / 2 : ℂ) * (z : ℂ) ^ 2 + 0 * z) = E
  simp only [hermQ, derivative_comp, derivative_mul, derivative_X, derivative_C, zero_mul,
    zero_add, mul_one, eval_mul, eval_C, eval_comp, eval_X]
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs : s * s = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have hode := hermiteC_ode n (s * z)
  linear_combination (-(hermiteNorm n : ℂ) * E) * hode +
    (-(1 / 2 : ℂ) * (hermiteNorm n : ℂ) * (derivative (derivative (hermiteC n))).eval (s * z) * E) * hs

/-! ### Orthonormality -/

/-- `I(q) = ∫ q(u) e^{-u²/2} du`. -/
private noncomputable def Ig (q : ℂ[X]) : ℂ := ∫ u : ℝ, gq q u

private lemma Ig_sub (p q : ℂ[X]) : Ig (p - q) = Ig p - Ig q := by
  rw [Ig, Ig, Ig, ← integral_sub (gq_integrable p) (gq_integrable q)]
  congr 1; funext u; simp only [gq, eval_sub]; ring

private lemma Ig_C_mul (c : ℂ) (q : ℂ[X]) : Ig (C c * q) = c * Ig q := by
  rw [Ig, Ig, ← integral_const_mul]
  congr 1; funext u; exact gq_eq_smul q c u

private lemma Ig_deriv (q : ℂ[X]) : Ig (derivative q - X * q) = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable (gq_hasDerivAt q) (gq_integrable _)
    (gq_integrable q)

private lemma Ig_one : Ig 1 = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
  have hfun : gq 1 = fun u : ℝ => ((Real.exp (-(1 / 2) * u ^ 2) : ℝ) : ℂ) := by
    funext u; simp only [gq, eval_one, one_mul, Complex.ofReal_exp]; push_cast; ring_nf
  rw [Ig, hfun]
  change ∫ u : ℝ, ((Real.exp (-(1 / 2) * u ^ 2) : ℝ) : ℂ) = _
  rw [integral_complex_ofReal, integral_gaussian]
  congr 2
  field_simp

private lemma Ig_mul_succ (A : ℂ[X]) (n : ℕ) :
    Ig (A * hermiteC (n + 1)) = Ig (derivative A * hermiteC n) := by
  have h : A * hermiteC (n + 1) = derivative A * hermiteC n -
      (derivative (A * hermiteC n) - X * (A * hermiteC n)) := by
    rw [hermiteC_succ, derivative_mul]; ring
  rw [h, Ig_sub, Ig_deriv, sub_zero]

private lemma Ig_hermite (m n : ℕ) :
    Ig (hermiteC m * hermiteC n) =
      if m = n then ((n.factorial * Real.sqrt (2 * Real.pi) : ℝ) : ℂ) else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [hermiteC_zero, Ig_one]
    | succ k =>
      rw [mul_comm, Ig_mul_succ, hermiteC_zero, derivative_one, zero_mul,
        show (0 : ℂ[X]) = C 0 * 1 by simp, Ig_C_mul, zero_mul]
      simp
  | succ n ih =>
    cases m with
    | zero =>
      rw [Ig_mul_succ, hermiteC_zero, derivative_one, zero_mul,
        show (0 : ℂ[X]) = C 0 * 1 by simp, Ig_C_mul, zero_mul]
      simp
    | succ k =>
      rw [Ig_mul_succ, derivative_hermiteC_succ, mul_assoc, Ig_C_mul, ih]
      by_cases hkn : k = n
      · subst hkn; simp [Nat.factorial_succ]; ring
      · simp [hkn]

private lemma conj_hermiteFun (n : ℕ) (x : ℝ) : conj (hermiteFun n x) = hermiteFun n x := by
  simp only [hermiteFun, map_mul, Complex.conj_ofReal, conj_hermiteC_eval]

/-- **Orthonormality of the Hermite functions.** `∫ conj ψ_m ψ_n = δ_{mn}`. -/
theorem integral_hermiteFun_mul (m n : ℕ) :
    ∫ x : ℝ, conj (hermiteFun m x) * hermiteFun n x = if m = n then 1 else 0 := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpt : ∀ x : ℝ, conj (hermiteFun m x) * hermiteFun n x =
      (fun u : ℝ => ((hermiteNorm m * hermiteNorm n : ℝ) : ℂ) * gq (hermiteC m * hermiteC n) u)
        (Real.sqrt 2 * x) := by
    intro x
    rw [conj_hermiteFun]
    simp only [hermiteFun, gq, eval_mul]
    have hexp : ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) * ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) =
        Complex.exp (-(1 / 2 : ℂ) * (((Real.sqrt 2 * x : ℝ) : ℂ)) ^ 2 +
          0 * ((Real.sqrt 2 * x : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]
      congr 1
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
      push_cast
      linear_combination ((1 / 2 : ℂ) * (x : ℂ) ^ 2) * h2
    rw [← hexp]
    push_cast
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), Measure.integral_comp_mul_left
    (fun u : ℝ => ((hermiteNorm m * hermiteNorm n : ℝ) : ℂ) * gq (hermiteC m * hermiteC n) u),
    integral_const_mul]
  change |(Real.sqrt 2)⁻¹| • (((hermiteNorm m * hermiteNorm n : ℝ) : ℂ) *
    Ig (hermiteC m * hermiteC n)) = _
  rw [Ig_hermite]
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left_of_eq_true _ _ (eq_self m)]
    simp only [Complex.real_smul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, abs_of_pos (inv_pos.mpr hs)]
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    have hN : hermiteNorm m * hermiteNorm m = (m.factorial * Real.sqrt Real.pi)⁻¹ := by
      rw [hermiteNorm, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [hN, Real.sqrt_mul (by norm_num)]
    norm_num
    field_simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hmn), ite_eq_right_of_eq_false _ _ (eq_false hmn)]
    simp

/-! ### The Wigner function at the origin -/

private lemma hermiteFun_neg (n : ℕ) (x : ℝ) : hermiteFun n (-x) = (-1) ^ n * hermiteFun n x := by
  simp only [hermiteFun, neg_sq, mul_neg, Complex.ofReal_neg, hermiteC_eval_neg]
  ring

/-- **Royer's parity formula for Hermite functions.** `W_n(0,0) = (-1)ⁿ/π`. -/
theorem wigner_hermiteFun_origin (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x, φ x = hermiteFun n x) :
    wigner 1 φ 0 0 = (((-1) ^ n / Real.pi : ℝ) : ℂ) := by
  have hpt : ∀ y : ℝ, wignerCorr φ 0 y * Complex.exp (((0 * y / 1 : ℝ) : ℂ) * Complex.I) =
      (-1) ^ n * (fun z : ℝ => conj (hermiteFun n z) * hermiteFun n z) (y / 2) := by
    intro y
    simp only [wignerCorr, hφ, zero_add, zero_sub, hermiteFun_neg, zero_mul, zero_div,
      Complex.ofReal_zero, Complex.exp_zero, mul_one]
    ring
  rw [wigner, integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    Measure.integral_comp_div (fun z : ℝ => conj (hermiteFun n z) * hermiteFun n z),
    integral_hermiteFun_mul, ite_eq_left_of_eq_true _ _ (eq_self n)]
  push_cast
  field_simp
  norm_num

end Coelestis.QuantumDynamics
