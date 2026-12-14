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

end Coelestis.AMOPhysics
