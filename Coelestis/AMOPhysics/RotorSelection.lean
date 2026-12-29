import Coelestis.AdvancedQuantum.OpticalTheorem
import QM.AngularMomentum.SphericalHarmonics.Explicit

/-!
# AM-06 · Rotational selection rule `ΔJ = ±1` for a linear rotor (proof)

Proofs of the statements in `CoelestisStatements/AMOPhysics/RotorSelection.lean`, under the same
names. Catalogue id AM-06.

**Proof sketch.**
* *Form of `P_J^M`.* For `k = |M| ≤ J`, lean_dft's `assocLegendre J M x` is a constant times
  `(√(1 − x²))^k · D^{J+k} w_J(x)` with `w_J = (X² − 1)^J` (both signs of `M`, by unfolding the
  definition); for `k > J` it is zero.
* *`J′ + 1 < J`.* On `[−1, 1]`, `(√(1 − x²))^{2k} = (1 − x²)^k`, and lean_dft's
  `rodrigues_poly_identity` turns `(X² − 1)^k D^{J+k} w_J` into `(J+k)!/(J−k)! · D^{J−k} w_J`. So the
  integrand is a constant times `q · D^{J−k} w_J` with `q = X · D^{J′+k} w_{J′}` of degree
  `≤ J′ + 1 − k < J − k`. QA-05's `integral_mul_iterate_derivative_rodrigues` (`J − k` integrations by
  parts, boundary terms vanish) moves all derivatives onto `q`, which they annihilate.
* *`J + 1 < J′`* is the same with the two factors exchanged.
* *`J′ = J`.* `D^n w_J` has parity `(−1)^n` (`w_J` is even), and `√(1 − x²)` is even, so
  `P_J^M(−x) = (−1)^{J+|M|} P_J^M(x)` and `P_J^M(x) x P_J^M(x)` is odd: its integral over `[−1, 1]` is
  zero.
* *Known value.* `x P_J` has degree `J + 1`; QA-05's `integral_mul_legendrePoly` reduces
  `∫ P_{J+1} x P_J` to `(J+1)! a_J ∫ (x² − 1)^{J+1}` over `2^{J+1}(J+1)!` with the leading coefficient
  `a_J = (2J)!/(2^J (J!)²)` of `P_J` (from QA-05's `iterate_derivative_two_mul_rodrigues`) and QA-05's
  `integral_sq_sub_one_pow`; the factorials collapse to `2(J+1)/((2J+1)(2J+3))`.
* *Azimuthal factor.* Mathlib's `integral_exp_mul_complex` and `exp(2πi n) = 1`.
* *Full matrix element.* For `0 ≤ θ ≤ π`, lean_dft's `Ylm_spherical` writes
  `Y_J^M(θ, φ) = N_{JM} P_J^M(cos θ) e^{iMφ}`; the integrand factors into
  `e^{i(M−M′)φ}` times a real function of `θ`, and QA-05's `integral_cos_mul_sin` (`u = cos θ`) turns
  the `θ` integral into the polar integral above. If `|M| > J` (or `|M′| > J′`), `Ylm = 0`
  (`Ylm_of_lt`) and the matrix element vanishes trivially.
* *Transverse components and `M ≠ 0` values (AM-06.8–AM-06.19).* See the section docstrings of the
  appended block: the same Rodrigues, integration-by-parts and parity steps, with
  `(√(1 − x²))^{k+1} · √(1 − x²) · (√(1 − x²))^k = (1 − x²)^{k+1}`, and lean_dft's
  `assocLegendre_neg` for negative orders.
* *Rotor spectrum (AM-06.20–AM-06.24).* lean_dft's `harmonic_L2` (`L² = J(J+1)` on `H_J`),
  `Ylm_mem_harmonic` and `finrank_harmonic`; the line energy is arithmetic, its intensity factor
  AM-06.12.
-/

open Polynomial intervalIntegral
open scoped Nat

namespace Coelestis.AMOPhysics


/-- Rodrigues weight `w_l = (X² − 1)^l`. -/
local notation "W" l => ((X ^ 2 - 1 : ℝ[X]) ^ l)

private lemma assocLegendre_form (J : ℕ) (M : ℤ) (hk : M.natAbs ≤ J) :
    ∃ c : ℝ, ∀ x, ForMathlib.assocLegendre J M x =
      c * Real.sqrt (1 - x ^ 2) ^ M.natAbs * (derivative^[J + M.natAbs] (W J)).eval x := by
  unfold ForMathlib.assocLegendre
  simp only [hk, ite_true]
  split_ifs
  · exact ⟨_, fun x => rfl⟩
  · exact ⟨(-1 : ℝ) ^ M.natAbs * ((Nat.factorial (J - M.natAbs) : ℝ) /
      (Nat.factorial (J + M.natAbs) : ℝ)) * ((-1 : ℝ) ^ M.natAbs / ((2 : ℝ) ^ J * (Nat.factorial J : ℝ))),
      fun x => by ring⟩

private lemma natDegree_W_le (l : ℕ) : (W l).natDegree ≤ 2 * l := by
  have : (X ^ 2 - 1 : ℝ[X]) = X ^ 2 - C 1 := by simp
  rw [this]
  refine (natDegree_pow_le).trans ?_
  rw [natDegree_X_pow_sub_C]; omega

private lemma iterate_derivative_comp_neg_X (p : ℝ[X]) (n : ℕ) :
    derivative^[n] (p.comp (-X)) = (-1) ^ n * (derivative^[n] p).comp (-X) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_comp]
    simp only [derivative_neg, derivative_X]
    rw [show (-1 : ℝ[X]) * p.derivative.comp (-X) = C (-1) * p.derivative.comp (-X) by simp,
      iterate_derivative_C_mul, ih, pow_succ, ← mul_assoc, C_neg, C_1, mul_comm (-1 : ℝ[X])]

private lemma eval_neg_iterate_derivative_W (l n : ℕ) (x : ℝ) :
    (derivative^[n] (W l)).eval (-x) = (-1) ^ n * (derivative^[n] (W l)).eval x := by
  have hW : (W l).comp (-X) = W l := by simp [pow_comp]
  have h := congrArg (fun p => p.eval (-x)) (iterate_derivative_comp_neg_X (W l) n)
  simp only [hW, eval_mul, eval_pow, eval_neg, eval_one, eval_comp, eval_X, neg_neg] at h
  exact h

private lemma assocLegendre_neg_arg (J : ℕ) (M : ℤ) (x : ℝ) :
    ForMathlib.assocLegendre J M (-x) = (-1) ^ (J + M.natAbs) * ForMathlib.assocLegendre J M x := by
  by_cases hk : M.natAbs ≤ J
  · obtain ⟨c, hc⟩ := assocLegendre_form J M hk
    rw [hc, hc, eval_neg_iterate_derivative_W, neg_sq]; ring
  · push Not at hk
    simp [ForMathlib.assocLegendre_of_lt J M hk]

private lemma continuous_assocLegendre (J : ℕ) (M : ℤ) : Continuous (ForMathlib.assocLegendre J M) := by
  by_cases hk : M.natAbs ≤ J
  · obtain ⟨c, hc⟩ := assocLegendre_form J M hk
    rw [funext hc]; fun_prop
  · push Not at hk
    rw [funext (ForMathlib.assocLegendre_of_lt J M hk)]; exact continuous_const

/-- An odd function integrates to zero over `[−1, 1]`. -/
private lemma integral_odd_eq_zero (f : ℝ → ℝ) (hf : ∀ x, f (-x) = -f x) :
    ∫ x in (-1 : ℝ)..1, f x = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1) f
  simp only [neg_neg, hf, intervalIntegral.integral_neg] at h
  linarith

/-- Vanishing for `J' + 1 < J`. -/
private lemma integral_assocLegendre_of_succ_lt {J J' : ℕ} (M : ℤ) (hlt : J' + 1 < J) :
    ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J' M x * x * ForMathlib.assocLegendre J M x = 0 := by
  set k := M.natAbs
  by_cases hk' : k ≤ J'
  swap
  · push Not at hk'
    simp [ForMathlib.assocLegendre_of_lt J' M hk']
  have hk : k ≤ J := by omega
  obtain ⟨c, hc⟩ := assocLegendre_form J M hk
  obtain ⟨c', hc'⟩ := assocLegendre_form J' M hk'
  set r : ℝ := ((J + k)! : ℝ) / ((J - k)! : ℝ)
  have hrod := ForMathlib.rodrigues_poly_identity J k hk
  have hpt : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      ForMathlib.assocLegendre J' M x * x * ForMathlib.assocLegendre J M x =
        (c' * c * (-1) ^ k * r) *
          ((X * derivative^[J' + k] (W J')).eval x * (derivative^[J - k] (W J)).eval x) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hs : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
    have he := congrArg (fun p => p.eval x) hrod
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one] at he
    rw [hc, hc']
    simp only [eval_mul, eval_X]
    have hsq : Real.sqrt (1 - x ^ 2) ^ k * Real.sqrt (1 - x ^ 2) ^ k = (-1) ^ k * (x ^ 2 - 1) ^ k := by
      rw [← mul_pow, ← sq, hs, ← mul_pow]; ring_nf
    calc _ = c' * c * (Real.sqrt (1 - x ^ 2) ^ k * Real.sqrt (1 - x ^ 2) ^ k) *
          (x * (derivative^[J' + k] (W J')).eval x * (derivative^[J + k] (W J)).eval x) := by ring
      _ = _ := by rw [hsq]; linear_combination (c' * c * (-1) ^ k * x *
          (derivative^[J' + k] (W J')).eval x) * he.symm
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
    Coelestis.AdvancedQuantum.integral_mul_iterate_derivative_rodrigues J (Nat.sub_le J k)]
  have hdeg : (X * derivative^[J' + k] (W J')).natDegree < J - k := by
    have h1 := natDegree_mul_le (p := (X : ℝ[X])) (q := derivative^[J' + k] (W J'))
    have h2 := natDegree_iterate_derivative (W J') (J' + k)
    have h3 := natDegree_W_le J'
    rw [natDegree_X] at h1
    omega
  rw [iterate_derivative_eq_zero hdeg]
  simp


open Coelestis.AdvancedQuantum (legendreP legendrePoly legendrePoly_eval)
open QM.AngularMomentum.SphericalHarmonics (Ylm sphRestrict sphPoint)

/-- **AM-06.3 · Polar selection rule for every `M`.** For the associated Legendre functions with
the same order `M`, `∫₋₁¹ P_{J′}^M(x) x P_J^M(x) dx = 0` unless `J′ = J ± 1`. -/
theorem integral_assocLegendre_mul_mul_assocLegendre (J J' : ℕ) (M : ℤ)
    (hup : J' ≠ J + 1) (hdown : J ≠ J' + 1) :
    ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J' M x * x * ForMathlib.assocLegendre J M x = 0 := by
  rcases lt_trichotomy (J' + 1) J with h | h | h
  · exact integral_assocLegendre_of_succ_lt M h
  · exact absurd h.symm hdown
  rcases lt_trichotomy (J + 1) J' with h' | h' | h'
  · have := integral_assocLegendre_of_succ_lt (J := J') (J' := J) M h'
    simpa only [mul_comm, mul_left_comm] using this
  · exact absurd h'.symm hup
  · obtain rfl : J' = J := by omega
    refine integral_odd_eq_zero _ fun x => ?_
    have hs : (-1 : ℝ) ^ (J' + M.natAbs) * (-1) ^ (J' + M.natAbs) = 1 := by rw [← mul_pow]; simp
    rw [assocLegendre_neg_arg]
    linear_combination (-(ForMathlib.assocLegendre J' M x * x * ForMathlib.assocLegendre J' M x)) * hs

/-- **AM-06.1 · `M = 0` polar selection rule.** `∫₋₁¹ P_{J′}(x) x P_J(x) dx = 0` unless
`J′ = J + 1` or `J′ = J − 1`. -/
theorem integral_legendreP_mul_mul_legendreP (J J' : ℕ) (hup : J' ≠ J + 1) (hdown : J ≠ J' + 1) :
    ∫ x in (-1 : ℝ)..1, legendreP J' x * x * legendreP J x = 0 :=
  integral_assocLegendre_mul_mul_assocLegendre J J' 0 hup hdown

private lemma iterate_derivative_of_natDegree_le (p : ℝ[X]) {n : ℕ} (hp : p.natDegree ≤ n) :
    derivative^[n] p = C ((n ! : ℝ) * p.coeff n) := by
  rw [eq_C_of_natDegree_le_zero ((natDegree_iterate_derivative _ _).trans (by omega))]
  congr 1
  rw [coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]

private lemma coeff_legendrePoly_self (J : ℕ) :
    (legendrePoly J).coeff J = ((2 : ℝ) ^ J * (J ! : ℝ))⁻¹ * (((2 * J)! : ℝ) / (J ! : ℝ)) := by
  have h1 := iterate_derivative_of_natDegree_le (n := J) (derivative^[J] (W J))
    ((natDegree_iterate_derivative _ _).trans (by have := natDegree_W_le J; omega))
  rw [← Function.iterate_add_apply, ← two_mul,
    Coelestis.AdvancedQuantum.iterate_derivative_two_mul_rodrigues, C_inj] at h1
  rw [Coelestis.AdvancedQuantum.legendrePoly, coeff_C_mul]
  congr 1
  have hJ : (J ! : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

/-- **AM-06.2 · Known value of the allowed `M = 0` polar integral.**
`∫₋₁¹ P_{J+1}(x) x P_J(x) dx = 2(J+1)/((2J+1)(2J+3))`. -/
theorem integral_legendreP_succ_mul_mul_legendreP (J : ℕ) :
    ∫ x in (-1 : ℝ)..1, legendreP (J + 1) x * x * legendreP J x =
      2 * (J + 1) / ((2 * J + 1) * (2 * J + 3)) := by
  have hpt : ∀ x : ℝ, legendreP (J + 1) x * x * legendreP J x =
      (X * legendrePoly J).eval x * (legendrePoly (J + 1)).eval x := by
    intro x; simp only [eval_mul, eval_X, legendrePoly_eval]; ring
  simp_rw [hpt]
  rw [Coelestis.AdvancedQuantum.integral_mul_legendrePoly,
    iterate_derivative_of_natDegree_le _ ((natDegree_mul_le).trans
      (by have := Coelestis.AdvancedQuantum.natDegree_legendrePoly_le J; rw [natDegree_X]; omega)),
    coeff_X_mul, coeff_legendrePoly_self]
  simp only [eval_C, eval_pow, eval_sub, eval_X, eval_one]
  rw [intervalIntegral.integral_const_mul, Coelestis.AdvancedQuantum.integral_sq_sub_one_pow]
  have f1 : (((J + 1)! : ℕ) : ℝ) = (J + 1) * (J ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((2 * (J + 1) + 1)! : ℝ) = (2 * J + 3) * (2 * J + 2) * (2 * J + 1) * ((2 * J)! : ℝ) := by
    rw [show 2 * (J + 1) + 1 = 2 * J + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast; ring
  rw [f1, f2]
  have hJ : (J ! : ℝ) ≠ 0 := by positivity
  have h2J : ((2 * J)! : ℝ) ≠ 0 := by positivity
  field_simp
  rw [show 2 * (J + 1) + 1 = 2 * J + 3 by ring, pow_succ, pow_succ]
  have h1 : (-1 : ℝ) ^ (J * 2) = 1 := by rw [mul_comm, pow_mul]; simp
  linear_combination (8 * 2 ^ (J * 2) : ℝ) * h1

open Complex in
/-- **AM-06.4 · Azimuthal factor.** `∫₀^{2π} e^{i(M−M′)φ} dφ = 2π δ_{MM′}`. -/
theorem integral_exp_azimuthal (M M' : ℤ) :
    ∫ ϕ in (0 : ℝ)..2 * Real.pi, Complex.exp (I * ((M - M' : ℤ) : ℂ) * ϕ) =
      if M = M' then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · have hc : I * ((M - M' : ℤ) : ℂ) ≠ 0 :=
      mul_ne_zero I_ne_zero (by exact_mod_cast sub_ne_zero.mpr h)
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (I * ((M - M' : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← exp_int_mul_two_pi_mul_I (M - M')]; congr 1; push_cast; ring
    rw [h2]; simp

/-- Rotor eigenfunction `⟨θ, φ | J M⟩ = Y_J^M(θ, φ)`: lean_dft's spherical harmonic `Ylm J M`
(Condon–Shortley phase, `L²(S²)`-normalized) at the unit vector with polar angle `θ` and
azimuth `φ`. -/
noncomputable def rotorState (J : ℕ) (M : ℤ) (θ ϕ : ℝ) : ℂ := sphRestrict (Ylm J M) (sphPoint θ ϕ)

/-- Dipole matrix element `⟨J′M′| cos θ |JM⟩ = ∫₀^{2π} ∫₀^π conj(Y_{J′}^{M′}) cos θ Y_J^M sin θ dθ dφ`
(the `z` component of a unit dipole along the rotor axis). -/
noncomputable def cosMatrixElement (J' : ℕ) (M' : ℤ) (J : ℕ) (M : ℤ) : ℂ :=
  ∫ ϕ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..Real.pi,
    starRingEnd ℂ (rotorState J' M' θ ϕ) * (Real.cos θ : ℂ) * rotorState J M θ ϕ * (Real.sin θ : ℂ)

/-- Normalization constant `N_{lm} = √((2l+1)/(4π) · (l−m)!/(l+m)!)` of `Y_l^m` in lean_dft's
`Ylm_spherical`. -/
noncomputable def ylmNorm (l : ℕ) (m : ℤ) : ℝ :=
  Real.sqrt (((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
    ((Nat.factorial (l - m).toNat : ℝ) / (Nat.factorial (l + m).toNat : ℝ)))

open Complex in
/-- **AM-06.5 · Factorization of the matrix element.** For `|M| ≤ J` and `|M′| ≤ J′`,
`⟨J′M′| cos θ |JM⟩ = N_{J′M′} N_{JM} (∫₋₁¹ P_{J′}^{M′}(x) x P_J^M(x) dx) · ∫₀^{2π} e^{i(M−M′)φ} dφ`. -/
theorem cosMatrixElement_eq (J J' : ℕ) (M M' : ℤ) (hM : |M| ≤ (J : ℤ)) (hM' : |M'| ≤ (J' : ℤ)) :
    cosMatrixElement J' M' J M =
      ((ylmNorm J' M' * ylmNorm J M *
          ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J' M' x * x * ForMathlib.assocLegendre J M x
        : ℝ) : ℂ) *
        ∫ ϕ in (0 : ℝ)..2 * Real.pi, Complex.exp (I * ((M - M' : ℤ) : ℂ) * ϕ) := by
  set g : ℝ → ℝ := fun u => ForMathlib.assocLegendre J' M' u * u * ForMathlib.assocLegendre J M u
  have hg : Continuous g := by
    have := continuous_assocLegendre J' M'; have := continuous_assocLegendre J M
    fun_prop
  have hinner : ∀ ϕ : ℝ, (∫ θ in (0 : ℝ)..Real.pi,
      starRingEnd ℂ (rotorState J' M' θ ϕ) * (Real.cos θ : ℂ) * rotorState J M θ ϕ *
        (Real.sin θ : ℂ)) =
      ((ylmNorm J' M' * ylmNorm J M * ∫ x in (-1 : ℝ)..1, g x : ℝ) : ℂ) *
        Complex.exp (I * ((M - M' : ℤ) : ℂ) * ϕ) := by
    intro ϕ
    have hE : starRingEnd ℂ (Complex.exp (I * (M' : ℂ) * ϕ)) * Complex.exp (I * (M : ℂ) * ϕ) =
        Complex.exp (I * ((M - M' : ℤ) : ℂ) * ϕ) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, conj_I, map_intCast, conj_ofReal]
      push_cast; ring
    have hpt : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        starRingEnd ℂ (rotorState J' M' θ ϕ) * (Real.cos θ : ℂ) * rotorState J M θ ϕ *
          (Real.sin θ : ℂ) =
        Complex.exp (I * ((M - M' : ℤ) : ℂ) * ϕ) *
          ((ylmNorm J' M' * ylmNorm J M * (g (Real.cos θ) * Real.sin θ) : ℝ) : ℂ) := by
      intro θ hθ
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      rw [rotorState, rotorState,
        QM.AngularMomentum.SphericalHarmonics.Ylm_spherical J M hM θ ϕ hθ.1 hθ.2,
        QM.AngularMomentum.SphericalHarmonics.Ylm_spherical J' M' hM' θ ϕ hθ.1 hθ.2, ← hE]
      simp only [map_mul, conj_ofReal, g, ylmNorm]
      push_cast; ring
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      Coelestis.AdvancedQuantum.integral_cos_mul_sin g hg, mul_comm]
  simp_rw [cosMatrixElement, hinner]
  rw [intervalIntegral.integral_const_mul]

/-- **AM-06.6 · Rotational selection rule.** For a linear rotor,
`⟨J′M′| cos θ |JM⟩ = 0` unless `J′ = J ± 1` and `M′ = M`. -/
theorem rotor_selection_rule (J J' : ℕ) (M M' : ℤ)
    (hsel : ¬ ((J' = J + 1 ∨ J = J' + 1) ∧ M' = M)) :
    cosMatrixElement J' M' J M = 0 := by
  by_cases hM : |M| ≤ (J : ℤ)
  swap
  · have h0 : Ylm J M = 0 := QM.AngularMomentum.SphericalHarmonics.Ylm_of_lt J M (by rw [Int.abs_eq_natAbs] at *; omega)
    simp [cosMatrixElement, rotorState, h0]
  by_cases hM' : |M'| ≤ (J' : ℤ)
  swap
  · have h0 : Ylm J' M' = 0 := QM.AngularMomentum.SphericalHarmonics.Ylm_of_lt J' M' (by rw [Int.abs_eq_natAbs] at *; omega)
    simp [cosMatrixElement, rotorState, h0]
  rw [cosMatrixElement_eq J J' M M' hM hM', integral_exp_azimuthal]
  by_cases hMM : M' = M
  · subst hMM
    have hJ : J' ≠ J + 1 ∧ J ≠ J' + 1 := by tauto
    rw [integral_assocLegendre_mul_mul_assocLegendre J J' M' hJ.1 hJ.2]
    simp
  · simp [Ne.symm hMM]


/-- **AM-06.7 · Allowed `M = 0` transition.**
`⟨J+1, 0| cos θ |J, 0⟩ = (J+1)/√((2J+1)(2J+3))`. -/
theorem cosMatrixElement_succ_zero (J : ℕ) :
    cosMatrixElement (J + 1) 0 J 0 =
      (((J + 1) / Real.sqrt ((2 * J + 1) * (2 * J + 3)) : ℝ) : ℂ) := by
  rw [cosMatrixElement_eq J (J + 1) 0 0 (by simp) (by simp; omega), integral_exp_azimuthal]
  simp only [↓reduceIte]
  have h0 : ∀ l : ℕ, ForMathlib.assocLegendre l 0 = legendreP l := fun l => rfl
  rw [h0, h0, integral_legendreP_succ_mul_mul_legendreP]
  have hn : ∀ l : ℕ, ylmNorm l 0 = Real.sqrt (2 * l + 1) / Real.sqrt (4 * Real.pi) := by
    intro l
    rw [ylmNorm, ← Real.sqrt_div' _ (by positivity)]
    congr 1; simp only [sub_zero, add_zero]; rw [div_self (by positivity), mul_one]
  rw [hn, hn]
  have hA : (0 : ℝ) < 2 * J + 1 := by positivity
  have hB : (0 : ℝ) < 2 * J + 3 := by positivity
  have hsA := Real.sq_sqrt hA.le
  have hsB := Real.sq_sqrt hB.le
  have hs4 := Real.sq_sqrt (show (0 : ℝ) ≤ 4 * Real.pi by positivity)
  have hpA := Real.sqrt_pos.mpr hA
  have hpB := Real.sqrt_pos.mpr hB
  have hp4 := Real.sqrt_pos.mpr (show (0 : ℝ) < 4 * Real.pi by positivity)
  rw [Real.sqrt_mul hA.le, show (2 * ((J + 1 : ℕ) : ℝ) + 1) = 2 * J + 3 by push_cast; ring]
  rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul]
  congr 1
  field_simp
  simp only [hsA, hsB, hs4]; ring


-- ==== appended: R-AM06-FL23-EA18 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## AM-06.8–AM-06.12 · `ΔM = ±1` components and the `M ≠ 0` values

Appended 2026-12-25 by Claude Opus 5.5 medium (R-AM06-FL23-EA18). Same Rodrigues and parity
route as AM-06.3. For the transverse components `sin θ e^{±iφ}` the polar integrand is
`P_{J′}^{M′}(x) √(1 − x²) P_J^M(x)` with `|M′| = |M| ± 1`, so the powers of `√(1 − x²)` combine to
`(1 − x²)^{max(|M|, |M′|)}`: `rodrigues_poly_identity` on the factor of larger order, or on the
other factor after splitting off one `(1 − x²)`, followed by integration by parts gives
`J′ ≠ J ± 2, …`, and `J′ = J` is excluded by parity (`|M| + |M′|` odd). For the `M ≠ 0` values of
`cos θ` the integration by parts is carried to the end: with `k = |M|`,
`∫₋₁¹ P_{J+1}^k x P_J^k = 2 (J+k+1)! / ((J−k)! (2J+1)(2J+3))`, and with lean_dft's normalization
`⟨J+1, M| cos θ |J, M⟩ = √(((J+1)² − M²) / ((2J+1)(2J+3)))` for every `|M| ≤ J`.
-/

/-- Transverse dipole matrix element `⟨J′M′| sin θ e^{isφ} |JM⟩`
`= ∫₀^{2π} ∫₀^π conj(Y_{J′}^{M′}) sin θ e^{isφ} Y_J^M sin θ dθ dφ`; for `s = ±1` the factor
`sin θ e^{±iφ}` is the `x ± i y` component of a unit dipole along the rotor axis. -/
noncomputable def sinExpMatrixElement (s : ℤ) (J' : ℕ) (M' : ℤ) (J : ℕ) (M : ℤ) : ℂ :=
  ∫ ϕ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..Real.pi,
    starRingEnd ℂ (rotorState J' M' θ ϕ) *
      ((Real.sin θ : ℂ) * Complex.exp (Complex.I * (s : ℂ) * ϕ)) *
        rotorState J M θ ϕ * (Real.sin θ : ℂ)

private lemma sqrt_pow_mul_sqrt_mul_sqrt_pow {x : ℝ} (hx : x ∈ Set.uIcc (-1 : ℝ) 1) (k : ℕ) :
    Real.sqrt (1 - x ^ 2) ^ (k + 1) * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) ^ k =
      (-1) ^ (k + 1) * (x ^ 2 - 1) ^ (k + 1) := by
  rw [Set.uIcc_of_le (by norm_num)] at hx
  have hs : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  calc _ = (Real.sqrt (1 - x ^ 2) ^ 2) ^ (k + 1) := by ring
    _ = _ := by rw [hs, ← mul_pow]; ring_nf

/-- Vanishing of the transverse polar integral for `|M′| = |M| + 1` and `J′ ≠ J`, `J ± 1`. -/
private lemma integral_assocLegendre_sqrt_of_natAbs_succ {J J' : ℕ} {M M' : ℤ}
    (hk : M'.natAbs = M.natAbs + 1) (hJ : J + 1 < J' ∨ J' + 1 < J) :
    ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J' M' x * Real.sqrt (1 - x ^ 2) *
      ForMathlib.assocLegendre J M x = 0 := by
  set k := M.natAbs
  set k' := M'.natAbs
  by_cases hk' : k' ≤ J'
  swap
  · push Not at hk'
    simp [ForMathlib.assocLegendre_of_lt J' M' hk']
  by_cases hkJ : k ≤ J
  swap
  · push Not at hkJ
    simp [ForMathlib.assocLegendre_of_lt J M hkJ]
  obtain ⟨c, hc⟩ := assocLegendre_form J M hkJ
  obtain ⟨c', hc'⟩ := assocLegendre_form J' M' hk'
  have hpow : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, Real.sqrt (1 - x ^ 2) ^ k' * Real.sqrt (1 - x ^ 2) *
      Real.sqrt (1 - x ^ 2) ^ k = (-1) ^ k' * (x ^ 2 - 1) ^ k' := by
    intro x hx
    rw [hk]
    exact sqrt_pow_mul_sqrt_mul_sqrt_pow hx k
  rcases hJ with hlt | hlt
  · -- `J + 1 < J′`: Rodrigues on the factor of order `k′`.
    set r : ℝ := ((J' + k')! : ℝ) / ((J' - k')! : ℝ)
    have hrod := ForMathlib.rodrigues_poly_identity J' k' hk'
    have hpt : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        ForMathlib.assocLegendre J' M' x * Real.sqrt (1 - x ^ 2) * ForMathlib.assocLegendre J M x =
          (c' * c * (-1) ^ k' * r) *
            ((derivative^[J + k] (W J)).eval x * (derivative^[J' - k'] (W J')).eval x) := by
      intro x hx
      have he := congrArg (fun p => p.eval x) hrod
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one] at he
      rw [hc, hc']
      calc _ = c' * c * (Real.sqrt (1 - x ^ 2) ^ k' * Real.sqrt (1 - x ^ 2) *
            Real.sqrt (1 - x ^ 2) ^ k) * (derivative^[J' + k'] (W J')).eval x *
              (derivative^[J + k] (W J)).eval x := by ring
        _ = _ := by
          rw [hpow x hx]
          linear_combination (c' * c * (-1) ^ k' * (derivative^[J + k] (W J)).eval x) * he.symm
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
      Coelestis.AdvancedQuantum.integral_mul_iterate_derivative_rodrigues J' (Nat.sub_le J' k')]
    have hdeg : (derivative^[J + k] (W J)).natDegree < J' - k' := by
      have h2 := natDegree_iterate_derivative (W J) (J + k)
      have h3 := natDegree_W_le J
      omega
    rw [iterate_derivative_eq_zero hdeg]
    simp
  · -- `J′ + 1 < J`: split off one `(x² − 1)` and use Rodrigues on the factor of order `k`.
    set r : ℝ := ((J + k)! : ℝ) / ((J - k)! : ℝ)
    have hrod := ForMathlib.rodrigues_poly_identity J k hkJ
    have hpt : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        ForMathlib.assocLegendre J' M' x * Real.sqrt (1 - x ^ 2) * ForMathlib.assocLegendre J M x =
          (c' * c * (-1) ^ k' * r) *
            (((W 1) * derivative^[J' + k'] (W J')).eval x * (derivative^[J - k] (W J)).eval x) := by
      intro x hx
      have he := congrArg (fun p => p.eval x) hrod
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one] at he
      rw [hc, hc']
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, pow_one]
      calc _ = c' * c * (Real.sqrt (1 - x ^ 2) ^ k' * Real.sqrt (1 - x ^ 2) *
            Real.sqrt (1 - x ^ 2) ^ k) * (derivative^[J' + k'] (W J')).eval x *
              (derivative^[J + k] (W J)).eval x := by ring
        _ = _ := by
          rw [hpow x hx, hk, pow_succ (x ^ 2 - 1)]
          linear_combination (c' * c * (-1) ^ (k + 1) * (x ^ 2 - 1) *
            (derivative^[J' + (k + 1)] (W J')).eval x) * he.symm
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
      Coelestis.AdvancedQuantum.integral_mul_iterate_derivative_rodrigues J (Nat.sub_le J k)]
    have hdeg : ((W 1) * derivative^[J' + k'] (W J')).natDegree < J - k := by
      have h1 := natDegree_mul_le (p := (W 1)) (q := derivative^[J' + k'] (W J'))
      have h2 := natDegree_iterate_derivative (W J') (J' + k')
      have h3 := natDegree_W_le J'
      have h4 := natDegree_W_le 1
      omega
    rw [iterate_derivative_eq_zero hdeg]
    simp

/-- **AM-06.8 · Polar selection rule for the transverse components.** For orders differing by
one, `M′ = M ± 1`, `∫₋₁¹ P_{J′}^{M′}(x) √(1 − x²) P_J^M(x) dx = 0` unless `J′ = J ± 1`. -/
theorem integral_assocLegendre_mul_sqrt_mul_assocLegendre (J J' : ℕ) (M M' : ℤ)
    (hM : M' = M + 1 ∨ M' = M - 1) (hup : J' ≠ J + 1) (hdown : J ≠ J' + 1) :
    ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J' M' x * Real.sqrt (1 - x ^ 2) *
      ForMathlib.assocLegendre J M x = 0 := by
  have hk : M'.natAbs = M.natAbs + 1 ∨ M.natAbs = M'.natAbs + 1 := by omega
  by_cases hJJ : J' = J
  · subst hJJ
    refine integral_odd_eq_zero _ fun x => ?_
    have hs : (-1 : ℝ) ^ (J' + M'.natAbs) * (-1) ^ (J' + M.natAbs) = -1 := by
      rw [← pow_add]
      rcases hk with hk | hk
      · rw [show J' + M'.natAbs + (J' + M.natAbs) = 2 * (J' + M.natAbs) + 1 by omega, pow_succ,
          pow_mul]
        simp
      · rw [show J' + M'.natAbs + (J' + M.natAbs) = 2 * (J' + M'.natAbs) + 1 by omega, pow_succ,
          pow_mul]
        simp
    rw [assocLegendre_neg_arg, assocLegendre_neg_arg, neg_sq]
    linear_combination (ForMathlib.assocLegendre J' M' x * Real.sqrt (1 - x ^ 2) *
      ForMathlib.assocLegendre J' M x) * hs
  have hJ : J + 1 < J' ∨ J' + 1 < J := by omega
  rcases hk with hk | hk
  · exact integral_assocLegendre_sqrt_of_natAbs_succ hk hJ
  · have h := integral_assocLegendre_sqrt_of_natAbs_succ (J := J') (J' := J) hk hJ.symm
    rw [← h]
    exact intervalIntegral.integral_congr fun x _ => by ring

open Complex in
/-- **AM-06.9 · Factorization of the transverse matrix element.** For `|M| ≤ J` and
`|M′| ≤ J′`, `⟨J′M′| sin θ e^{isφ} |JM⟩ = N_{J′M′} N_{JM} (∫₋₁¹ P_{J′}^{M′}(x) √(1 − x²) P_J^M(x) dx)
· ∫₀^{2π} e^{i(M+s−M′)φ} dφ`. -/
theorem sinExpMatrixElement_eq (s : ℤ) (J J' : ℕ) (M M' : ℤ) (hM : |M| ≤ (J : ℤ))
    (hM' : |M'| ≤ (J' : ℤ)) :
    sinExpMatrixElement s J' M' J M =
      ((ylmNorm J' M' * ylmNorm J M *
          ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J' M' x * Real.sqrt (1 - x ^ 2) *
            ForMathlib.assocLegendre J M x
        : ℝ) : ℂ) *
        ∫ ϕ in (0 : ℝ)..2 * Real.pi, Complex.exp (I * ((M + s - M' : ℤ) : ℂ) * ϕ) := by
  set g : ℝ → ℝ := fun u => ForMathlib.assocLegendre J' M' u * Real.sqrt (1 - u ^ 2) *
    ForMathlib.assocLegendre J M u
  have hg : Continuous g := by
    have := continuous_assocLegendre J' M'; have := continuous_assocLegendre J M
    fun_prop
  have hinner : ∀ ϕ : ℝ, (∫ θ in (0 : ℝ)..Real.pi,
      starRingEnd ℂ (rotorState J' M' θ ϕ) *
        ((Real.sin θ : ℂ) * Complex.exp (I * (s : ℂ) * ϕ)) * rotorState J M θ ϕ *
          (Real.sin θ : ℂ)) =
      ((ylmNorm J' M' * ylmNorm J M * ∫ x in (-1 : ℝ)..1, g x : ℝ) : ℂ) *
        Complex.exp (I * ((M + s - M' : ℤ) : ℂ) * ϕ) := by
    intro ϕ
    have hE : starRingEnd ℂ (Complex.exp (I * (M' : ℂ) * ϕ)) *
        Complex.exp (I * (s : ℂ) * ϕ) * Complex.exp (I * (M : ℂ) * ϕ) =
        Complex.exp (I * ((M + s - M' : ℤ) : ℂ) * ϕ) := by
      rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [map_mul, conj_I, map_intCast, conj_ofReal]
      push_cast; ring
    have hpt : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        starRingEnd ℂ (rotorState J' M' θ ϕ) *
          ((Real.sin θ : ℂ) * Complex.exp (I * (s : ℂ) * ϕ)) * rotorState J M θ ϕ *
            (Real.sin θ : ℂ) =
        Complex.exp (I * ((M + s - M' : ℤ) : ℂ) * ϕ) *
          ((ylmNorm J' M' * ylmNorm J M * (g (Real.cos θ) * Real.sin θ) : ℝ) : ℂ) := by
      intro θ hθ
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hsin : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ :=
        (Real.sin_eq_sqrt_one_sub_cos_sq hθ.1 hθ.2).symm
      rw [rotorState, rotorState,
        QM.AngularMomentum.SphericalHarmonics.Ylm_spherical J M hM θ ϕ hθ.1 hθ.2,
        QM.AngularMomentum.SphericalHarmonics.Ylm_spherical J' M' hM' θ ϕ hθ.1 hθ.2, ← hE]
      simp only [map_mul, conj_ofReal, g, ylmNorm, hsin]
      push_cast; ring
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      Coelestis.AdvancedQuantum.integral_cos_mul_sin g hg, mul_comm]
  simp_rw [sinExpMatrixElement, hinner]
  rw [intervalIntegral.integral_const_mul]

/-- **AM-06.10 · Selection rule for the transverse components.** For `s = ±1`,
`⟨J′M′| sin θ e^{isφ} |JM⟩ = 0` unless `J′ = J ± 1` and `M′ = M + s`. -/
theorem rotor_sin_selection_rule (s : ℤ) (hs : s = 1 ∨ s = -1) (J J' : ℕ) (M M' : ℤ)
    (hsel : ¬ ((J' = J + 1 ∨ J = J' + 1) ∧ M' = M + s)) :
    sinExpMatrixElement s J' M' J M = 0 := by
  by_cases hM : |M| ≤ (J : ℤ)
  swap
  · have h0 : Ylm J M = 0 := QM.AngularMomentum.SphericalHarmonics.Ylm_of_lt J M
      (by rw [Int.abs_eq_natAbs] at *; omega)
    simp [sinExpMatrixElement, rotorState, h0]
  by_cases hM' : |M'| ≤ (J' : ℤ)
  swap
  · have h0 : Ylm J' M' = 0 := QM.AngularMomentum.SphericalHarmonics.Ylm_of_lt J' M'
      (by rw [Int.abs_eq_natAbs] at *; omega)
    simp [sinExpMatrixElement, rotorState, h0]
  rw [sinExpMatrixElement_eq s J J' M M' hM hM', integral_exp_azimuthal]
  by_cases hMM : M + s = M'
  · have hJ : J' ≠ J + 1 ∧ J ≠ J' + 1 := by
      constructor <;> intro h <;> exact hsel ⟨by omega, hMM.symm⟩
    rw [integral_assocLegendre_mul_sqrt_mul_assocLegendre J J' M M' (by omega) hJ.1 hJ.2]
    simp
  · simp [hMM]

private lemma coeff_iterate_derivative_W (J k : ℕ) (hk : k ≤ J) :
    (derivative^[J + k] (W J)).coeff (J - k) = ((2 * J)! : ℝ) / ((J - k)! : ℝ) := by
  have h1 := iterate_derivative_of_natDegree_le (n := J - k) (derivative^[J + k] (W J))
    ((natDegree_iterate_derivative _ _).trans (by have := natDegree_W_le J; omega))
  rw [← Function.iterate_add_apply, show J - k + (J + k) = 2 * J by omega,
    Coelestis.AdvancedQuantum.iterate_derivative_two_mul_rodrigues, C_inj] at h1
  have hf : ((J - k)! : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

/-- **AM-06.11 · Known value of the allowed polar integral for every order.** For `k ≤ J`,
`∫₋₁¹ P_{J+1}^k(x) x P_J^k(x) dx = 2 (J+k+1)! / ((J−k)! (2J+1)(2J+3))`. -/
theorem integral_assocLegendre_succ_mul_mul_assocLegendre (J k : ℕ) (hk : k ≤ J) :
    ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre (J + 1) (k : ℤ) x * x *
        ForMathlib.assocLegendre J (k : ℤ) x =
      2 * ((J + k + 1)! : ℝ) / (((J - k)! : ℝ) * ((2 * J + 1) * (2 * J + 3))) := by
  have hrod := ForMathlib.rodrigues_poly_identity (J + 1) k (by omega)
  have hpt : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      ForMathlib.assocLegendre (J + 1) (k : ℤ) x * x * ForMathlib.assocLegendre J (k : ℤ) x =
        ((-1 : ℝ) ^ k / ((2 : ℝ) ^ (J + 1) * ((J + 1)! : ℝ)) *
            ((-1 : ℝ) ^ k / ((2 : ℝ) ^ J * (J ! : ℝ))) * (-1) ^ k *
            (((J + 1 + k)! : ℝ) / ((J + 1 - k)! : ℝ))) *
          ((X * derivative^[J + k] (W J)).eval x *
            (derivative^[J + 1 - k] (W (J + 1))).eval x) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hs : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
    have he := congrArg (fun p => p.eval x) hrod
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one] at he
    rw [ForMathlib.assocLegendre_eq_polyDeriv (J + 1) k (by omega),
      ForMathlib.assocLegendre_eq_polyDeriv J k hk]
    simp only [eval_mul, eval_X]
    have hsq : Real.sqrt (1 - x ^ 2) ^ k * Real.sqrt (1 - x ^ 2) ^ k =
        (-1) ^ k * (x ^ 2 - 1) ^ k := by
      rw [← mul_pow, ← sq, hs, ← mul_pow]; ring_nf
    calc _ = ((-1 : ℝ) ^ k / ((2 : ℝ) ^ (J + 1) * ((J + 1)! : ℝ)) *
            ((-1 : ℝ) ^ k / ((2 : ℝ) ^ J * (J ! : ℝ)))) *
          (Real.sqrt (1 - x ^ 2) ^ k * Real.sqrt (1 - x ^ 2) ^ k) *
          (x * (derivative^[J + k] (W J)).eval x *
            (derivative^[J + 1 + k] (W (J + 1))).eval x) := by ring
      _ = _ := by
        rw [hsq]
        linear_combination ((-1 : ℝ) ^ k / ((2 : ℝ) ^ (J + 1) * ((J + 1)! : ℝ)) *
            ((-1 : ℝ) ^ k / ((2 : ℝ) ^ J * (J ! : ℝ))) * (-1) ^ k * x *
          (derivative^[J + k] (W J)).eval x) * he.symm
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
    Coelestis.AdvancedQuantum.integral_mul_iterate_derivative_rodrigues (J + 1)
      (Nat.sub_le (J + 1) k)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hq : derivative^[m + 1] (X * derivative^[k + m + k] (W (k + m))) =
      C (((m + 1)! : ℝ) * (((2 * (k + m))! : ℝ) / (m ! : ℝ))) := by
    rw [iterate_derivative_of_natDegree_le _ ((natDegree_mul_le).trans (by
      have h2 := natDegree_iterate_derivative (W (k + m)) (k + m + k)
      have h3 := natDegree_W_le (k + m)
      rw [natDegree_X]; omega)), coeff_X_mul]
    have hc := coeff_iterate_derivative_W (k + m) k hk
    rw [show k + m - k = m by omega] at hc
    rw [hc]
  rw [show k + m + 1 - k = m + 1 by omega, hq]
  simp only [eval_C, eval_pow, eval_sub, eval_X, eval_one]
  rw [intervalIntegral.integral_const_mul, Coelestis.AdvancedQuantum.integral_sq_sub_one_pow,
    show k + m - k = m by omega, show k + m + k + 1 = 2 * k + m + 1 by omega,
    show k + m + 1 + k = 2 * k + m + 1 by omega]
  have f1 : (((k + m + 1)! : ℕ) : ℝ) = ((k + m : ℕ) + 1 : ℝ) * ((k + m)! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((2 * (k + m + 1) + 1)! : ℝ) =
      (2 * (k + m : ℕ) + 3) * (2 * (k + m : ℕ) + 2) * (2 * (k + m : ℕ) + 1) *
        ((2 * (k + m))! : ℝ) := by
    rw [show 2 * (k + m + 1) + 1 = 2 * (k + m) + 1 + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have f3 : (((m + 1)! : ℕ) : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [f1, f2, f3]
  have hJ : ((k + m)! : ℝ) ≠ 0 := by positivity
  have h2J : ((2 * (k + m))! : ℝ) ≠ 0 := by positivity
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  rw [show 2 * (k + m + 1) + 1 = 2 * (k + m) + 3 by ring, pow_succ, pow_succ]
  ring_nf
  rw [mul_comm k 4, mul_comm m 2, pow_mul, pow_mul]
  norm_num

/-- `N_{l,−k} · (−1)^k (l−k)!/(l+k)! = (−1)^k N_{l,k}`: the negative-order factor of
`assocLegendre_neg` is absorbed by the normalization. -/
private lemma ylmNorm_neg_mul (l k : ℕ) (hk : k ≤ l) :
    ylmNorm l (-(k : ℤ)) * ((-1 : ℝ) ^ k * ((Nat.factorial (l - k) : ℝ) /
      (Nat.factorial (l + k) : ℝ))) = (-1) ^ k * ylmNorm l k := by
  have t1 : ((l : ℤ) - -(k : ℤ)).toNat = l + k := by omega
  have t2 : ((l : ℤ) + -(k : ℤ)).toNat = l - k := by omega
  have t3 : ((l : ℤ) - (k : ℤ)).toNat = l - k := by omega
  have t4 : ((l : ℤ) + (k : ℤ)).toNat = l + k := by omega
  rw [ylmNorm, ylmNorm, t1, t2, t3, t4]
  set p : ℝ := (Nat.factorial (l + k) : ℝ)
  set q : ℝ := (Nat.factorial (l - k) : ℝ)
  set B : ℝ := (2 * (l : ℝ) + 1) / (4 * Real.pi)
  have hp : 0 < p := by positivity
  have hq : 0 < q := by positivity
  have hB : 0 ≤ B := by positivity
  have key : Real.sqrt (B * (p / q)) * (q / p) = Real.sqrt (B * (q / p)) := by
    rw [show B * (q / p) = B * (p / q) * (q / p) ^ 2 by field_simp,
      Real.sqrt_mul (show 0 ≤ B * (p / q) by positivity) ((q / p) ^ 2),
      Real.sqrt_sq (show 0 ≤ q / p by positivity)]
  rw [← key]
  ring

/-- The `|M| ≤ J` matrix element `⟨J+1, k| cos θ |J, k⟩` for `k ≥ 0`, before the complex cast. -/
private lemma polar_value_nat (J k : ℕ) (hk : k ≤ J) :
    ylmNorm (J + 1) k * ylmNorm J k *
        (∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre (J + 1) (k : ℤ) x * x *
          ForMathlib.assocLegendre J (k : ℤ) x) * (2 * Real.pi) =
      Real.sqrt ((((J : ℝ) + 1) ^ 2 - (k : ℝ) ^ 2) / ((2 * J + 1) * (2 * J + 3))) := by
  rw [integral_assocLegendre_succ_mul_mul_assocLegendre J k hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have t1 : (((k + m + 1 : ℕ) : ℤ) - (k : ℤ)).toNat = m + 1 := by omega
  have t2 : (((k + m + 1 : ℕ) : ℤ) + (k : ℤ)).toNat = 2 * k + m + 1 := by omega
  have t3 : (((k + m : ℕ) : ℤ) - (k : ℤ)).toNat = m := by omega
  have t4 : (((k + m : ℕ) : ℤ) + (k : ℤ)).toNat = 2 * k + m := by omega
  rw [ylmNorm, ylmNorm, t1, t2, t3, t4, show k + m + k + 1 = 2 * k + m + 1 by omega,
    show k + m - k = m by omega]
  have hπ := Real.pi_pos
  have ha1 : (0 : ℝ) ≤ (2 * ((k + m + 1 : ℕ) : ℝ) + 1) / (4 * Real.pi) *
      ((Nat.factorial (m + 1) : ℝ) / (Nat.factorial (2 * k + m + 1) : ℝ)) := by positivity
  have ha2 : (0 : ℝ) ≤ (2 * ((k + m : ℕ) : ℝ) + 1) / (4 * Real.pi) *
      ((Nat.factorial m : ℝ) / (Nat.factorial (2 * k + m) : ℝ)) := by positivity
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq _ (by positivity)]
  swap
  · apply div_nonneg _ (by positivity)
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hm0 : (0 : ℝ) ≤ m := by positivity
    push_cast
    nlinarith
  have hs1 := Real.mul_self_sqrt ha1
  have hs2 := Real.mul_self_sqrt ha2
  rw [show ∀ a b c d : ℝ, a * b * c * d * (a * b * c * d) = (a * a) * (b * b) * (c * d) ^ 2 from
    fun a b c d => by ring, hs1, hs2]
  have f1 : ((Nat.factorial (m + 1) : ℕ) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((Nat.factorial (2 * k + m + 1) : ℕ) : ℝ) =
      (2 * (k : ℝ) + m + 1) * (Nat.factorial (2 * k + m) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [f1, f2]
  have hm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have h2 : (Nat.factorial (2 * k + m) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **AM-06.12 · Allowed `ΔJ = +1` transition for every `M`.** For `|M| ≤ J`,
`⟨J+1, M| cos θ |J, M⟩ = √(((J+1)² − M²) / ((2J+1)(2J+3)))` (lean_dft's Condon–Shortley phase;
for `M = 0` this is AM-06.7). -/
theorem cosMatrixElement_succ (J : ℕ) (M : ℤ) (hM : |M| ≤ (J : ℤ)) :
    cosMatrixElement (J + 1) M J M =
      ((Real.sqrt ((((J : ℝ) + 1) ^ 2 - (M : ℝ) ^ 2) / ((2 * J + 1) * (2 * J + 3))) : ℝ) : ℂ) := by
  rw [cosMatrixElement_eq J (J + 1) M M hM (by rw [Int.abs_eq_natAbs] at hM ⊢; omega),
    integral_exp_azimuthal]
  simp only [↓reduceIte]
  rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul]
  congr 1
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg M
  · have hk : k ≤ J := by rw [Int.abs_eq_natAbs] at hM; omega
    push_cast
    exact polar_value_nat J k hk
  · have hk : k ≤ J := by rw [Int.abs_eq_natAbs] at hM; omega
    have hneg : (∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre (J + 1) (-(k : ℤ)) x * x *
          ForMathlib.assocLegendre J (-(k : ℤ)) x) =
        ((-1 : ℝ) ^ k * ((Nat.factorial (J + 1 - k) : ℝ) / (Nat.factorial (J + 1 + k) : ℝ))) *
          ((-1 : ℝ) ^ k * ((Nat.factorial (J - k) : ℝ) / (Nat.factorial (J + k) : ℝ))) *
          ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre (J + 1) (k : ℤ) x * x *
            ForMathlib.assocLegendre J (k : ℤ) x := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext x
      rw [ForMathlib.assocLegendre_neg (J + 1) k (by omega), ForMathlib.assocLegendre_neg J k hk]
      ring
    rw [hneg, show ∀ a b c d e f : ℝ, a * b * (c * d * e) * f = (a * c) * (b * d) * e * f from
      fun a b c d e f => by ring, ylmNorm_neg_mul (J + 1) k (by omega), ylmNorm_neg_mul J k hk]
    rw [show ∀ s a b e f : ℝ, s * a * (s * b) * e * f = (s * s) * (a * b * e * f) from
      fun s a b e f => by ring, ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]
    push_cast
    rw [neg_sq]
    exact polar_value_nat J k hk

/-! ### AM-06.13–AM-06.19 · Nonzero transverse elements and the downward `cos θ` element

With `k ≥ 0` the two transverse polar integrals are computed in closed form by the same Rodrigues
and integration-by-parts route as AM-06.11 (AM-06.13, AM-06.14); negative orders reduce to them
by `assocLegendre_neg`, which the normalization absorbs up to a sign `(−1)^{a+b}`. -/

/-- **AM-06.13 · Transverse polar integral, order raised with `J`.** For `k ≤ J`,
`∫₋₁¹ P_{J+1}^{k+1}(x) √(1 − x²) P_J^k(x) dx = −2 (J+k+2)! / ((J−k)! (2J+1)(2J+3))`. -/
theorem integral_assocLegendre_succ_succ_mul_sqrt_mul_assocLegendre (J k : ℕ) (hk : k ≤ J) :
    ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre (J + 1) ((k + 1 : ℕ) : ℤ) x *
        Real.sqrt (1 - x ^ 2) * ForMathlib.assocLegendre J (k : ℤ) x =
      -(2 * ((J + k + 2)! : ℝ) / (((J - k)! : ℝ) * ((2 * J + 1) * (2 * J + 3)))) := by
  have hrod := ForMathlib.rodrigues_poly_identity (J + 1) (k + 1) (by omega)
  have hpt : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      ForMathlib.assocLegendre (J + 1) ((k + 1 : ℕ) : ℤ) x * Real.sqrt (1 - x ^ 2) *
        ForMathlib.assocLegendre J (k : ℤ) x =
        ((-1 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ (J + 1) * ((J + 1)! : ℝ)) *
            ((-1 : ℝ) ^ k / ((2 : ℝ) ^ J * (J ! : ℝ))) * (-1) ^ (k + 1) *
            (((J + 1 + (k + 1))! : ℝ) / ((J + 1 - (k + 1))! : ℝ))) *
          ((derivative^[J + k] (W J)).eval x *
            (derivative^[J + 1 - (k + 1)] (W (J + 1))).eval x) := by
    intro x hx
    have he := congrArg (fun p => p.eval x) hrod
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one] at he
    rw [ForMathlib.assocLegendre_eq_polyDeriv (J + 1) (k + 1) (by omega),
      ForMathlib.assocLegendre_eq_polyDeriv J k hk]
    calc _ = ((-1 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ (J + 1) * ((J + 1)! : ℝ)) *
            ((-1 : ℝ) ^ k / ((2 : ℝ) ^ J * (J ! : ℝ)))) *
          (Real.sqrt (1 - x ^ 2) ^ (k + 1) * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) ^ k) *
          (derivative^[J + 1 + (k + 1)] (W (J + 1))).eval x *
            (derivative^[J + k] (W J)).eval x := by ring
      _ = _ := by
        rw [sqrt_pow_mul_sqrt_mul_sqrt_pow hx k]
        linear_combination ((-1 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ (J + 1) * ((J + 1)! : ℝ)) *
            ((-1 : ℝ) ^ k / ((2 : ℝ) ^ J * (J ! : ℝ))) * (-1) ^ (k + 1) *
          (derivative^[J + k] (W J)).eval x) * he.symm
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
    Coelestis.AdvancedQuantum.integral_mul_iterate_derivative_rodrigues (J + 1)
      (Nat.sub_le (J + 1) (k + 1))]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show k + m + 1 - (k + 1) = m by omega]
  have hq : derivative^[m] (derivative^[k + m + k] (W (k + m))) = C ((2 * (k + m))! : ℝ) := by
    rw [← Function.iterate_add_apply, show m + (k + m + k) = 2 * (k + m) by omega,
      Coelestis.AdvancedQuantum.iterate_derivative_two_mul_rodrigues]
  rw [hq]
  simp only [eval_C, eval_pow, eval_sub, eval_X, eval_one]
  rw [intervalIntegral.integral_const_mul, Coelestis.AdvancedQuantum.integral_sq_sub_one_pow,
    show k + m - k = m by omega, show k + m + 1 + (k + 1) = 2 * k + m + 2 by omega,
    show k + m + k + 2 = 2 * k + m + 2 by omega]
  have f1 : (((k + m + 1)! : ℕ) : ℝ) = ((k + m : ℕ) + 1 : ℝ) * ((k + m)! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((2 * (k + m + 1) + 1)! : ℝ) =
      (2 * (k + m : ℕ) + 3) * (2 * (k + m : ℕ) + 2) * (2 * (k + m : ℕ) + 1) *
        ((2 * (k + m))! : ℝ) := by
    rw [show 2 * (k + m + 1) + 1 = 2 * (k + m) + 1 + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [f1, f2]
  have hJ : ((k + m)! : ℝ) ≠ 0 := by positivity
  have h2J : ((2 * (k + m))! : ℝ) ≠ 0 := by positivity
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  rw [show 2 * (k + m + 1) + 1 = 2 * (k + m) + 3 by ring, pow_succ, pow_succ]
  ring_nf
  rw [mul_comm k 4, mul_comm m 2, pow_mul, pow_mul]
  norm_num

/-- **AM-06.14 · Transverse polar integral, order lowered with `J`.** For `k + 1 ≤ J`,
`∫₋₁¹ P_J^{k+1}(x) √(1 − x²) P_{J+1}^k(x) dx = 2 (J+k+1)! / ((J−k−1)! (2J+1)(2J+3))`. -/
theorem integral_assocLegendre_mul_sqrt_mul_assocLegendre_succ (J k : ℕ) (hk : k + 1 ≤ J) :
    ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J ((k + 1 : ℕ) : ℤ) x * Real.sqrt (1 - x ^ 2) *
        ForMathlib.assocLegendre (J + 1) (k : ℤ) x =
      2 * ((J + k + 1)! : ℝ) / (((J - k - 1)! : ℝ) * ((2 * J + 1) * (2 * J + 3))) := by
  have hrod := ForMathlib.rodrigues_poly_identity (J + 1) k (by omega)
  have hpt : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      ForMathlib.assocLegendre J ((k + 1 : ℕ) : ℤ) x * Real.sqrt (1 - x ^ 2) *
        ForMathlib.assocLegendre (J + 1) (k : ℤ) x =
        ((-1 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ J * (J ! : ℝ)) *
            ((-1 : ℝ) ^ k / ((2 : ℝ) ^ (J + 1) * ((J + 1)! : ℝ))) * (-1) ^ (k + 1) *
            (((J + 1 + k)! : ℝ) / ((J + 1 - k)! : ℝ))) *
          (((W 1) * derivative^[J + (k + 1)] (W J)).eval x *
            (derivative^[J + 1 - k] (W (J + 1))).eval x) := by
    intro x hx
    have he := congrArg (fun p => p.eval x) hrod
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one] at he
    rw [ForMathlib.assocLegendre_eq_polyDeriv J (k + 1) hk,
      ForMathlib.assocLegendre_eq_polyDeriv (J + 1) k (by omega)]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, pow_one]
    calc _ = ((-1 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ J * (J ! : ℝ)) *
            ((-1 : ℝ) ^ k / ((2 : ℝ) ^ (J + 1) * ((J + 1)! : ℝ)))) *
          (Real.sqrt (1 - x ^ 2) ^ (k + 1) * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) ^ k) *
          (derivative^[J + (k + 1)] (W J)).eval x *
            (derivative^[J + 1 + k] (W (J + 1))).eval x := by ring
      _ = _ := by
        rw [sqrt_pow_mul_sqrt_mul_sqrt_pow hx k, pow_succ (x ^ 2 - 1)]
        linear_combination ((-1 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ J * (J ! : ℝ)) *
            ((-1 : ℝ) ^ k / ((2 : ℝ) ^ (J + 1) * ((J + 1)! : ℝ))) * (-1) ^ (k + 1) *
          (x ^ 2 - 1) * (derivative^[J + (k + 1)] (W J)).eval x) * he.symm
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
    Coelestis.AdvancedQuantum.integral_mul_iterate_derivative_rodrigues (J + 1)
      (Nat.sub_le (J + 1) k)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show k + 1 + m + 1 - k = m + 2 by omega]
  have hp : (derivative^[k + 1 + m + (k + 1)] (W (k + 1 + m))).natDegree ≤ m := by
    have h2 := natDegree_iterate_derivative (W (k + 1 + m)) (k + 1 + m + (k + 1))
    have h3 := natDegree_W_le (k + 1 + m)
    omega
  have hq : derivative^[m + 2] ((W 1) * derivative^[k + 1 + m + (k + 1)] (W (k + 1 + m))) =
      C (((m + 2)! : ℝ) * (((2 * (k + 1 + m))! : ℝ) / (m ! : ℝ))) := by
    rw [iterate_derivative_of_natDegree_le _ ((natDegree_mul_le).trans (by
      have h4 := natDegree_W_le 1
      omega))]
    congr 2
    have hW : (W 1) = (X ^ 2 - C 1 : ℝ[X]) := by simp
    have hc := coeff_iterate_derivative_W (k + 1 + m) (k + 1) hk
    rw [show k + 1 + m - (k + 1) = m by omega] at hc
    rw [hW, sub_mul, coeff_sub, coeff_X_pow_mul']
    simp only [show 2 ≤ m + 2 by omega, ↓reduceIte]
    rw [show m + 2 - 2 = m by omega, hc, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (by omega : _ < m + 2)]
    ring
  rw [hq]
  simp only [eval_C, eval_pow, eval_sub, eval_X, eval_one]
  rw [intervalIntegral.integral_const_mul, Coelestis.AdvancedQuantum.integral_sq_sub_one_pow,
    show k + 1 + m - k - 1 = m by omega, show k + 1 + m + 1 + k = 2 * k + m + 2 by omega,
    show k + 1 + m + k + 1 = 2 * k + m + 2 by omega]
  have f1 : (((k + 1 + m + 1)! : ℕ) : ℝ) = ((k + 1 + m : ℕ) + 1 : ℝ) * ((k + 1 + m)! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((2 * (k + 1 + m + 1) + 1)! : ℝ) =
      (2 * (k + 1 + m : ℕ) + 3) * (2 * (k + 1 + m : ℕ) + 2) * (2 * (k + 1 + m : ℕ) + 1) *
        ((2 * (k + 1 + m))! : ℝ) := by
    rw [show 2 * (k + 1 + m + 1) + 1 = 2 * (k + 1 + m) + 1 + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [f1, f2]
  have hJ : ((k + 1 + m)! : ℝ) ≠ 0 := by positivity
  have h2J : ((2 * (k + 1 + m))! : ℝ) ≠ 0 := by positivity
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  have hm2 : ((m + 2)! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  rw [show 2 * (k + 1 + m + 1) + 1 = 2 * (k + 1 + m) + 3 by ring, pow_succ, pow_succ]
  ring_nf
  rw [mul_comm k 4, mul_comm m 2, pow_mul, pow_mul]
  norm_num

/-- Rigid-rotor Hamiltonian `H = L²/(2I) = (ħ²/(2I)) (L_x² + L_y² + L_z²)` on polynomials in
`x, y, z`, with `L_k` lean_dft's dimensionless orbital angular momentum `−i (r × ∇)_k`. -/
noncomputable def rotorHamiltonian (I ħ : ℝ) : Module.End ℂ QM.AngularMomentum.Poly3 :=
  ((ħ ^ 2 / (2 * I) : ℝ) : ℂ) •
    ((QM.AngularMomentum.Lx : Module.End ℂ QM.AngularMomentum.Poly3) * QM.AngularMomentum.Lx +
      (QM.AngularMomentum.Ly : Module.End ℂ QM.AngularMomentum.Poly3) * QM.AngularMomentum.Ly +
      (QM.AngularMomentum.Lz : Module.End ℂ QM.AngularMomentum.Poly3) * QM.AngularMomentum.Lz)

/-- Normalized transverse polar integral `N_{J′M′} N_{JM} ∫₋₁¹ P_{J′}^{M′} √(1 − x²) P_J^M`. -/
private noncomputable def tpol (J' : ℕ) (M' : ℤ) (J : ℕ) (M : ℤ) : ℝ :=
  ylmNorm J' M' * ylmNorm J M *
    ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J' M' x * Real.sqrt (1 - x ^ 2) *
      ForMathlib.assocLegendre J M x

private lemma tpol_swap (J' : ℕ) (M' : ℤ) (J : ℕ) (M : ℤ) : tpol J' M' J M = tpol J M J' M' := by
  unfold tpol
  rw [mul_comm (ylmNorm J' M')]
  congr 1
  exact intervalIntegral.integral_congr fun x _ => by ring

private lemma tpol_neg (J' J a b : ℕ) (ha : a ≤ J') (hb : b ≤ J) :
    tpol J' (-(a : ℤ)) J (-(b : ℤ)) = (-1) ^ (a + b) * tpol J' a J b := by
  have hint : (∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J' (-(a : ℤ)) x *
        Real.sqrt (1 - x ^ 2) * ForMathlib.assocLegendre J (-(b : ℤ)) x) =
      ((-1 : ℝ) ^ a * ((Nat.factorial (J' - a) : ℝ) / (Nat.factorial (J' + a) : ℝ))) *
        ((-1 : ℝ) ^ b * ((Nat.factorial (J - b) : ℝ) / (Nat.factorial (J + b) : ℝ))) *
        ∫ x in (-1 : ℝ)..1, ForMathlib.assocLegendre J' (a : ℤ) x * Real.sqrt (1 - x ^ 2) *
          ForMathlib.assocLegendre J (b : ℤ) x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x
    rw [ForMathlib.assocLegendre_neg J' a ha, ForMathlib.assocLegendre_neg J b hb]
    ring
  unfold tpol
  rw [hint, show ∀ p q c d e : ℝ, p * q * (c * d * e) = (p * c) * (q * d) * e from
    fun p q c d e => by ring, ylmNorm_neg_mul J' a ha, ylmNorm_neg_mul J b hb, pow_add]
  ring

private lemma tpol_up (J k : ℕ) (hk : k ≤ J) :
    tpol (J + 1) ((k : ℤ) + 1) J k * (2 * Real.pi) =
      -Real.sqrt ((((J : ℝ) + k + 1) * ((J : ℝ) + k + 2)) / ((2 * J + 1) * (2 * J + 3))) := by
  unfold tpol
  rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
    integral_assocLegendre_succ_succ_mul_sqrt_mul_assocLegendre J k hk]
  have t1 : (((J + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)).toNat = J - k := by omega
  have t2 : (((J + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)).toNat = J + k + 2 := by omega
  have t3 : ((J : ℤ) - (k : ℤ)).toNat = J - k := by omega
  have t4 : ((J : ℤ) + (k : ℤ)).toNat = J + k := by omega
  rw [ylmNorm, ylmNorm, t1, t2, t3, t4,
    show ∀ a b c d : ℝ, a * b * -c * d = -(a * b * c * d) from fun a b c d => by ring, neg_inj]
  have hπ := Real.pi_pos
  have ha1 : (0 : ℝ) ≤ (2 * ((J + 1 : ℕ) : ℝ) + 1) / (4 * Real.pi) *
      ((Nat.factorial (J - k) : ℝ) / (Nat.factorial (J + k + 2) : ℝ)) := by positivity
  have ha2 : (0 : ℝ) ≤ (2 * (J : ℝ) + 1) / (4 * Real.pi) *
      ((Nat.factorial (J - k) : ℝ) / (Nat.factorial (J + k) : ℝ)) := by positivity
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have hs1 := Real.mul_self_sqrt ha1
  have hs2 := Real.mul_self_sqrt ha2
  rw [show ∀ a b c d : ℝ, a * b * c * d * (a * b * c * d) = (a * a) * (b * b) * (c * d) ^ 2 from
    fun a b c d => by ring, hs1, hs2]
  have f : ((Nat.factorial (J + k + 2) : ℕ) : ℝ) =
      ((J : ℝ) + k + 2) * ((J : ℝ) + k + 1) * (Nat.factorial (J + k) : ℝ) := by
    rw [show J + k + 2 = J + k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [f]
  have h1 : (Nat.factorial (J - k) : ℝ) ≠ 0 := by positivity
  have h2 : (Nat.factorial (J + k) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private lemma tpol_dn (J k : ℕ) (hk : k + 1 ≤ J) :
    tpol J ((k : ℤ) + 1) (J + 1) k * (2 * Real.pi) =
      Real.sqrt ((((J : ℝ) + 1 - k) * ((J : ℝ) - k)) / ((2 * J + 1) * (2 * J + 3))) := by
  unfold tpol
  rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
    integral_assocLegendre_mul_sqrt_mul_assocLegendre_succ J k hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have t1 : (((k + 1 + m : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)).toNat = m := by omega
  have t2 : (((k + 1 + m : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)).toNat = 2 * k + m + 2 := by omega
  have t3 : (((k + 1 + m + 1 : ℕ) : ℤ) - (k : ℤ)).toNat = m + 2 := by omega
  have t4 : (((k + 1 + m + 1 : ℕ) : ℤ) + (k : ℤ)).toNat = 2 * k + m + 2 := by omega
  rw [ylmNorm, ylmNorm, t1, t2, t3, t4, show k + 1 + m + k + 1 = 2 * k + m + 2 by omega,
    show k + 1 + m - k - 1 = m by omega,
    show (((k + 1 + m : ℕ) : ℝ) + 1 - k) * (((k + 1 + m : ℕ) : ℝ) - k) =
      ((m : ℝ) + 2) * ((m : ℝ) + 1) by push_cast; ring]
  have hπ := Real.pi_pos
  have ha1 : (0 : ℝ) ≤ (2 * ((k + 1 + m : ℕ) : ℝ) + 1) / (4 * Real.pi) *
      ((Nat.factorial m : ℝ) / (Nat.factorial (2 * k + m + 2) : ℝ)) := by positivity
  have ha2 : (0 : ℝ) ≤ (2 * ((k + 1 + m + 1 : ℕ) : ℝ) + 1) / (4 * Real.pi) *
      ((Nat.factorial (m + 2) : ℝ) / (Nat.factorial (2 * k + m + 2) : ℝ)) := by positivity
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have hs1 := Real.mul_self_sqrt ha1
  have hs2 := Real.mul_self_sqrt ha2
  rw [show ∀ a b c d : ℝ, a * b * c * d * (a * b * c * d) = (a * a) * (b * b) * (c * d) ^ 2 from
    fun a b c d => by ring, hs1, hs2]
  have f : ((Nat.factorial (m + 2) : ℕ) : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [f]
  have h1 : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have h2 : (Nat.factorial (2 * k + m + 2) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private lemma sinExp_eq_tpol (s : ℤ) (J J' : ℕ) (M M' : ℤ) (hM : |M| ≤ (J : ℤ))
    (hM' : |M'| ≤ (J' : ℤ)) (hs : M + s = M') :
    sinExpMatrixElement s J' M' J M = ((tpol J' M' J M * (2 * Real.pi) : ℝ) : ℂ) := by
  rw [sinExpMatrixElement_eq s J J' M M' hM hM', integral_exp_azimuthal]
  simp only [hs, ↓reduceIte, tpol]
  push_cast
  ring

private lemma neg_one_pow_odd (k : ℕ) : (-1 : ℝ) ^ (k + (k + 1)) = -1 := by
  rw [show k + (k + 1) = 2 * k + 1 by ring, pow_succ, pow_mul]; norm_num

private lemma neg_one_pow_odd' (k : ℕ) : (-1 : ℝ) ^ (k + 1 + k) = -1 := by
  rw [show k + 1 + k = 2 * k + 1 by ring, pow_succ, pow_mul]; norm_num

/-- **AM-06.15 · Allowed `sin θ e^{iφ}` element, `J → J + 1`.** For `|M| ≤ J`,
`⟨J+1, M+1| sin θ e^{iφ} |J, M⟩ = −√((J+M+1)(J+M+2) / ((2J+1)(2J+3)))`. -/
theorem sinExpMatrixElement_succ_plus (J : ℕ) (M : ℤ) (hM : |M| ≤ (J : ℤ)) :
    sinExpMatrixElement 1 (J + 1) (M + 1) J M =
      ((-Real.sqrt ((((J : ℝ) + M + 1) * ((J : ℝ) + M + 2)) / ((2 * J + 1) * (2 * J + 3))) : ℝ)
        : ℂ) := by
  rw [sinExp_eq_tpol 1 J (J + 1) M (M + 1) hM
    (by rw [abs_le] at hM ⊢; push_cast; constructor <;> omega) rfl]
  congr 1
  rw [abs_le] at hM
  rcases le_or_gt 0 M with h0 | h0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = k := ⟨M.toNat, by omega⟩
    rw [tpol_up J k (by omega)]
    push_cast; ring_nf
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = -((k : ℤ) + 1) := ⟨(-M - 1).toNat, by omega⟩
    have h := tpol_neg (J + 1) J k (k + 1) (by omega) (by omega)
    push_cast at h
    rw [show -((k : ℤ) + 1) + 1 = -(k : ℤ) by ring, h, tpol_swap, mul_assoc,
      tpol_dn J k (by omega), neg_one_pow_odd]
    push_cast; ring_nf

/-- **AM-06.16 · Allowed `sin θ e^{iφ}` element, `J + 1 → J`.** For `|M + 1| ≤ J`,
`⟨J, M+1| sin θ e^{iφ} |J+1, M⟩ = √((J+1−M)(J−M) / ((2J+1)(2J+3)))`. -/
theorem sinExpMatrixElement_pred_plus (J : ℕ) (M : ℤ) (hM : |M + 1| ≤ (J : ℤ)) :
    sinExpMatrixElement 1 J (M + 1) (J + 1) M =
      ((Real.sqrt ((((J : ℝ) + 1 - M) * ((J : ℝ) - M)) / ((2 * J + 1) * (2 * J + 3))) : ℝ)
        : ℂ) := by
  rw [sinExp_eq_tpol 1 (J + 1) J M (M + 1)
    (by rw [abs_le] at hM ⊢; push_cast; constructor <;> omega) hM rfl]
  congr 1
  rw [abs_le] at hM
  rcases le_or_gt 0 M with h0 | h0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = k := ⟨M.toNat, by omega⟩
    rw [tpol_dn J k (by omega)]
    push_cast; ring_nf
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = -((k : ℤ) + 1) := ⟨(-M - 1).toNat, by omega⟩
    have h := tpol_neg J (J + 1) k (k + 1) (by omega) (by omega)
    push_cast at h
    rw [show -((k : ℤ) + 1) + 1 = -(k : ℤ) by ring, h, tpol_swap, mul_assoc,
      tpol_up J k (by omega), neg_one_pow_odd]
    push_cast; ring_nf

/-- **AM-06.17 · Allowed `sin θ e^{−iφ}` element, `J → J + 1`.** For `|M| ≤ J`,
`⟨J+1, M−1| sin θ e^{−iφ} |J, M⟩ = √((J−M+1)(J−M+2) / ((2J+1)(2J+3)))`. -/
theorem sinExpMatrixElement_succ_minus (J : ℕ) (M : ℤ) (hM : |M| ≤ (J : ℤ)) :
    sinExpMatrixElement (-1) (J + 1) (M - 1) J M =
      ((Real.sqrt ((((J : ℝ) - M + 1) * ((J : ℝ) - M + 2)) / ((2 * J + 1) * (2 * J + 3))) : ℝ)
        : ℂ) := by
  rw [sinExp_eq_tpol (-1) J (J + 1) M (M - 1) hM
    (by rw [abs_le] at hM ⊢; push_cast; constructor <;> omega) (by ring)]
  congr 1
  rw [abs_le] at hM
  rcases le_or_gt M 0 with h0 | h0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = -(k : ℤ) := ⟨(-M).toNat, by omega⟩
    have h := tpol_neg (J + 1) J (k + 1) k (by omega) (by omega)
    push_cast at h
    rw [show -(k : ℤ) - 1 = -((k : ℤ) + 1) by ring, h, mul_assoc, tpol_up J k (by omega),
      neg_one_pow_odd']
    push_cast; ring_nf
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = (k : ℤ) + 1 := ⟨(M - 1).toNat, by omega⟩
    rw [show (k : ℤ) + 1 - 1 = k by ring, tpol_swap, tpol_dn J k (by omega)]
    push_cast; ring_nf

/-- **AM-06.18 · Allowed `sin θ e^{−iφ}` element, `J + 1 → J`.** For `|M − 1| ≤ J`,
`⟨J, M−1| sin θ e^{−iφ} |J+1, M⟩ = −√((J+M)(J+M+1) / ((2J+1)(2J+3)))`. -/
theorem sinExpMatrixElement_pred_minus (J : ℕ) (M : ℤ) (hM : |M - 1| ≤ (J : ℤ)) :
    sinExpMatrixElement (-1) J (M - 1) (J + 1) M =
      ((-Real.sqrt ((((J : ℝ) + M) * ((J : ℝ) + M + 1)) / ((2 * J + 1) * (2 * J + 3))) : ℝ)
        : ℂ) := by
  rw [sinExp_eq_tpol (-1) (J + 1) J M (M - 1)
    (by rw [abs_le] at hM ⊢; push_cast; constructor <;> omega) hM (by ring)]
  congr 1
  rw [abs_le] at hM
  rcases le_or_gt M 0 with h0 | h0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = -(k : ℤ) := ⟨(-M).toNat, by omega⟩
    have h := tpol_neg J (J + 1) (k + 1) k (by omega) (by omega)
    push_cast at h
    rw [show -(k : ℤ) - 1 = -((k : ℤ) + 1) by ring, h, mul_assoc, tpol_dn J k (by omega),
      neg_one_pow_odd']
    push_cast; ring_nf
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = (k : ℤ) + 1 := ⟨(M - 1).toNat, by omega⟩
    rw [show (k : ℤ) + 1 - 1 = k by ring, tpol_swap, tpol_up J k (by omega)]
    push_cast; ring_nf

/-- **AM-06.19 · Downward `cos θ` element.** For `|M| ≤ J`,
`⟨J, M| cos θ |J+1, M⟩ = √(((J+1)² − M²) / ((2J+1)(2J+3)))`, the same value as AM-06.12. -/
theorem cosMatrixElement_pred (J : ℕ) (M : ℤ) (hM : |M| ≤ (J : ℤ)) :
    cosMatrixElement J M (J + 1) M =
      ((Real.sqrt ((((J : ℝ) + 1) ^ 2 - (M : ℝ) ^ 2) / ((2 * J + 1) * (2 * J + 3))) : ℝ) : ℂ) := by
  have hM1 : |M| ≤ ((J + 1 : ℕ) : ℤ) := by rw [abs_le] at hM ⊢; push_cast; constructor <;> omega
  rw [← cosMatrixElement_succ J M hM, cosMatrixElement_eq (J + 1) J M M hM1 hM,
    cosMatrixElement_eq J (J + 1) M M hM hM1, mul_comm (ylmNorm J M)]
  congr 3
  exact intervalIntegral.integral_congr fun x _ => by ring

/-! ### AM-06.20–AM-06.24 · Rigid-rotor spectrum on the `Y_J^M` basis (VR-05)

The rigid linear rotor has `H = L²/(2I)` with `L = ħ (−i r × ∇)`. Here `L²` is lean_dft's
`L_x² + L_y² + L_z²` acting on complex polynomials in `x, y, z` (`Poly3`), the space that contains
the `Y_J^M` (`Ylm`) and whose restriction to the unit sphere gives `rotorState`. lean_dft's
`harmonic_L2` gives `L² = J(J+1)` on the harmonic polynomials `H_J` of degree `J`, and
`finrank_harmonic` gives `dim H_J = 2J + 1`. -/

/-- **AM-06.20 · Rotor energy on `H_J`.** Every harmonic polynomial of degree `J` is an eigenvector
of `H = L²/(2I)` with eigenvalue `E_J = ħ² J(J+1)/(2I)`. -/
theorem rotorHamiltonian_harmonic (I ħ : ℝ) {J : ℕ} {p : QM.AngularMomentum.Poly3}
    (hp : p ∈ QM.AngularMomentum.harmonic J) :
    rotorHamiltonian I ħ p = ((ħ ^ 2 / (2 * I) * (J * (J + 1)) : ℝ) : ℂ) • p := by
  rw [rotorHamiltonian, LinearMap.smul_apply, QM.AngularMomentum.harmonic_L2 hp, smul_smul]
  congr 1
  push_cast
  ring

/-- **AM-06.21 · Rotor eigenstates.** `H Y_J^M = ħ² J(J+1)/(2I) · Y_J^M` for every `J`, `M`. -/
theorem rotorHamiltonian_Ylm (I ħ : ℝ) (J : ℕ) (M : ℤ) :
    rotorHamiltonian I ħ (Ylm J M) = ((ħ ^ 2 / (2 * I) * (J * (J + 1)) : ℝ) : ℂ) • Ylm J M := by
  exact rotorHamiltonian_harmonic I ħ (QM.AngularMomentum.SphericalHarmonics.Ylm_mem_harmonic J M)

/-- **AM-06.22 · Degeneracy `2J + 1`.** The level `E_J` contains the whole space `H_J` of
degree-`J` harmonic polynomials (spanned by the `Y_J^M`, `|M| ≤ J`), which has dimension `2J + 1`. -/
theorem rotor_level_degeneracy (I ħ : ℝ) (J : ℕ) :
    QM.AngularMomentum.harmonic J ≤
        Module.End.eigenspace (rotorHamiltonian I ħ) ((ħ ^ 2 / (2 * I) * (J * (J + 1)) : ℝ) : ℂ) ∧
      Module.finrank ℂ (QM.AngularMomentum.harmonic J) = 2 * J + 1 := by
  refine ⟨fun p hp => ?_, QM.AngularMomentum.finrank_harmonic J⟩
  rw [Module.End.mem_eigenspace_iff]
  exact rotorHamiltonian_harmonic I ħ hp

/-- **AM-06.23 · Distinct levels.** For `ħ ≠ 0` and `I ≠ 0` the energies `ħ² J(J+1)/(2I)` of
different `J` are different. -/
theorem rotor_energy_injective {I ħ : ℝ} (hI : I ≠ 0) (hħ : ħ ≠ 0) {J J' : ℕ}
    (h : ħ ^ 2 / (2 * I) * (J * (J + 1)) = ħ ^ 2 / (2 * I) * (J' * (J' + 1))) : J = J' := by
  have hc : ħ ^ 2 / (2 * I) ≠ 0 := div_ne_zero (pow_ne_zero 2 hħ) (mul_ne_zero two_ne_zero hI)
  have h' : ((J * (J + 1) : ℕ) : ℝ) = ((J' * (J' + 1) : ℕ) : ℝ) := by
    push_cast; exact mul_left_cancel₀ hc h
  have h'' : J * (J + 1) = J' * (J' + 1) := by exact_mod_cast h'
  rcases lt_trichotomy J J' with hlt | heq | hgt
  · exact absurd h'' (Nat.ne_of_lt (Nat.mul_lt_mul'' hlt (by omega)))
  · exact heq
  · exact absurd h''.symm (Nat.ne_of_lt (Nat.mul_lt_mul'' hgt (by omega)))

/-- **AM-06.24 · Pure rotational absorption line `J → J + 1`.** For `|M| ≤ J`, the dipole element
`⟨J+1, M| cos θ |J, M⟩` is nonzero (AM-06.12) and the photon energy is
`E_{J+1} − E_J = (J+1) ħ²/I`; with the selection rule AM-06.6 these are the only `cos θ` lines. -/
theorem rotor_absorption_line (I ħ : ℝ) (hI : I ≠ 0) (J : ℕ) (M : ℤ) (hM : |M| ≤ (J : ℤ)) :
    cosMatrixElement (J + 1) M J M ≠ 0 ∧
      ħ ^ 2 / (2 * I) * (((J + 1 : ℕ) : ℝ) * ((J + 1 : ℕ) + 1)) -
          ħ ^ 2 / (2 * I) * ((J : ℝ) * (J + 1)) = (J + 1) * ħ ^ 2 / I := by
  refine ⟨?_, by push_cast; field_simp; ring⟩
  rw [cosMatrixElement_succ J M hM, Ne, Complex.ofReal_eq_zero]
  refine (Real.sqrt_pos.mpr (div_pos ?_ (by positivity))).ne'
  have hA : |(M : ℝ)| ≤ (J : ℝ) := by exact_mod_cast hM
  have hM' : (M : ℝ) ^ 2 ≤ (J : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have hJ0 : (0 : ℝ) ≤ J := by positivity
  nlinarith

end Coelestis.AMOPhysics
