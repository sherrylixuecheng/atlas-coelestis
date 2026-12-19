import Coelestis.ChemicalEngineering.GraetzSturmOrthogonality

/-!
# CE-19 · Enclosing the first radial Graetz mode coefficient

Compare a positive radial mode to two integer polynomials P in r².
Their coefficients start at 10⁹. Round the recurrence
4(j+1)² a_{j+1} = −q(a_j−a_{j−1}) down for the lower test and up
for the upper, then set the last coefficient by P(1)=0. Factor both
P and its signed residual using r and 1−r². A single finite-sum construction
gives the flux and its derivative for both polynomials. At an interior
point where the flux Wronskian derivative vanishes, solve the residual
equation for q and use its sign at each certificate parameter. The result
assumes a positive regular radial mode. Existence and the expansion
needed to identify the downstream Nusselt limit are separate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set
namespace Coelestis.ChemicalEngineering

/-- Construct a polynomial profile from even monomials and differentiate its radial flux. -/
private theorem graetz_even_polynomial (a : List ℝ) :
    ∃ P K D : ℝ → ℝ, Continuous P ∧ Continuous K ∧ K 0 = 0 ∧
      (∀ r ≠ 0, HasDerivAt P (K r / r) r ∧ HasDerivAt K (D r) r) ∧
      (∀ r, P r = 1000000000 + ∑ j ∈ Finset.range a.length, a[j]! * r^(2*j+2)) ∧
      (∀ r, D r = ∑ j ∈ Finset.range a.length, a[j]! * (2*(j : ℝ)+2)^2 * r^(2*j+1)) := by
  let P (r : ℝ) := 1000000000 + ∑ j ∈ Finset.range a.length, a[j]! * r^(2*j+2)
  let K (r : ℝ) := ∑ j ∈ Finset.range a.length, a[j]! * (2*(j : ℝ)+2) * r^(2*j+2)
  let D (r : ℝ) := ∑ j ∈ Finset.range a.length, a[j]! * (2*(j : ℝ)+2)^2 * r^(2*j+1)
  refine ⟨P, K, D, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · unfold P
    fun_prop
  · unfold K
    fun_prop
  · dsimp [K]
    apply Finset.sum_eq_zero
    intro j _
    rw [zero_pow (by omega : 2*j+2 ≠ 0), mul_zero]
  · intro r hr
    have monomial (j : ℕ) (c : ℝ) :
        HasDerivAt (fun x : ℝ => c * x^(2*j+2)) (c * (2*(j : ℝ)+2) * r^(2*j+1)) r := by
      convert (((hasDerivAt_id' r).pow (2*j+2)).const_mul c) using 1
      simp only [show 2*j+2-1 = 2*j+1 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        mul_one]
      ring
    constructor
    · have derivative := HasDerivAt.fun_sum (u := Finset.range a.length)
        (fun j _ => monomial j a[j]!)
      apply ((hasDerivAt_const r (1000000000 : ℝ)).add derivative).congr_deriv
      apply (eq_div_iff hr).2
      rw [zero_add, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, ← pow_succ]
    · apply HasDerivAt.fun_sum
      intro j _
      simpa only [pow_two, mul_assoc] using monomial j (a[j]! * (2*(j : ℝ)+2))

/-- Integer polynomial certificate at 7313/1000. -/
theorem graetz_lower_certificate :
    ∃ P K D : ℝ → ℝ, Continuous P ∧ Continuous K ∧ K 0 = 0 ∧ P 1 = 0 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (K r / r) r ∧ HasDerivAt K (D r) r ∧
        0 < P r ∧ D r + 7313/1000 * graetzRadialWeight r * P r < 0 := by
  obtain ⟨P, K, D, hP, hK, hKaxis, hdiff, hPform, hDform⟩ := graetz_even_polynomial
    [-1828250000, 1292687015, -633983678, 220152230, -62462959,
      14352533, -2866081, 491873, -120933]
  refine ⟨P, K, D, hP, hK, hKaxis, ?_, ?_⟩
  · norm_num [hPform, Finset.sum_range_succ]
  intro r hr
  let u := 1 - r^2
  have haxis := hr.1
  have hu : 0 < u := by
    dsimp [u]
    nlinarith [hr.2]
  obtain ⟨hProfile, hFlux⟩ := hdiff r haxis.ne'
  refine ⟨hProfile, hFlux, ?_, ?_⟩
  · rw [show P r = u * ((171750000 + 828250000*u) + r^4 * (294890352 + 169546663*u)
        + r^8 * (38748175 + 11857392*u) + r^12 * (2124201 + 370940*u)
        + r^16 * 120933) by
        rw [hPform]
        norm_num [Finset.sum_range_succ, u]
        ring]
    positivity
  · rw [show D r + 7313/1000 * graetzRadialWeight r * P r =
        -(r * (10000*r^2 + 17305*r^4 + 57909*r^6 + 4796*r^8 + 125157*r^10
          + 183004*r^12 + 236182*r^14 + 14625574398*r^16
          + r^18*(3597067249 + 884383029*u)) / 1000) by
          rw [hPform, hDform]
          norm_num [Finset.sum_range_succ, graetzRadialWeight, u]
          ring]
    apply neg_neg_of_pos; positivity

/-- Integer polynomial certificate at 7314/1000. -/
theorem graetz_upper_certificate :
    ∃ P K D : ℝ → ℝ, Continuous P ∧ Continuous K ∧ K 0 = 0 ∧ P 1 = 0 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (K r / r) r ∧ HasDerivAt K (D r) r ∧
        0 < P r ∧ 0 < D r + 7314/1000 * graetzRadialWeight r * P r := by
  obtain ⟨P, K, D, hP, hK, hKaxis, hdiff, hPform, hDform⟩ := graetz_even_polynomial
    [-1828500000, 1292978063, -634180293, 220238066, -62492158,
      14360340, -2867852, 492215, -75850, 47469]
  refine ⟨P, K, D, hP, hK, hKaxis, ?_, ?_⟩
  · norm_num [hPform, Finset.sum_range_succ]
  intro r hr
  let u := 1 - r^2
  have haxis := hr.1
  have hu : 0 < u := by
    dsimp [u]
    nlinarith [hr.2]
  obtain ⟨hProfile, hFlux⟩ := hdiff r haxis.ne'
  refine ⟨hProfile, hFlux, ?_, ?_⟩
  · rw [show P r = u * ((171500000 + 828500000*u) + r^4 * (294775833 + 169702230*u)
        + r^8 * (38579514 + 11956322*u)
        + r^12 * (1921096 + 463834*u + 19088*u*(1+r^2) + 47469*r^4*u)) by
        rw [hPform]
        norm_num [Finset.sum_range_succ, u]
        ring]
    positivity
  · rw [show D r + 7314/1000 * graetzRadialWeight r * P r =
        (r * (8000*r^2 + 4782*r^4 + 8216*r^6 + 77726*r^8 + 101664*r^10
          + 178372*r^12 + 43712*r^14 + 130038*r^16 + 14832772590*r^18
          + r^20*(554766900 + 347188266*u)) / 1000) by
          rw [hPform, hDform]
          norm_num [Finset.sum_range_succ, graetzRadialWeight, u]
          ring]
    positivity

/-- The wall and axis conditions give an interior point of zero
Wronskian derivative for each comparison polynomial. -/
theorem graetz_comparison_point (R J P K D : ℝ → ℝ) (q : ℝ)
    (hR : Continuous R) (hJ : Continuous J) (hP : Continuous P) (hK : Continuous K)
    (hj : J 0 = 0) (hk : K 0 = 0) (hr : R 1 = 0) (hp : P 1 = 0)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt R (J r / r) r ∧
      HasDerivAt J (-q * graetzRadialWeight r * R r) r)
    (ht : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (K r / r) r ∧ HasDerivAt K (D r) r) :
    ∃ r ∈ Ioo (0 : ℝ) 1, R r * (D r + q * graetzRadialWeight r * P r) = 0 := by
  let W := fun r => K r * R r - J r * P r
  have hd (r : ℝ) (h : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt W (R r * (D r + q * graetzRadialWeight r * P r)) r := by
    obtain ⟨h₁,h₂⟩ := he r h
    obtain ⟨h₃,h₄⟩ := ht r h
    exact ((h₄.mul h₁).sub (h₂.mul h₃)).congr_deriv (by ring)
  have hWallAxis : W 0 = W 1 := by simp [W, hj, hk, hr, hp]
  exact exists_hasDerivAt_eq_zero zero_lt_one
    ((hK.mul hR).sub (hJ.mul hP)).continuousOn hWallAxis hd

/-- For q = λ₀² of a positive regular radial mode, q/2 rounds to 3.657. -/
theorem graetz_nusselt_enclosure (R J : ℝ → ℝ) (q : ℝ)
    (hR : Continuous R) (hJ : Continuous J) (hj : J 0 = 0) (hr : R 1 = 0)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < R r)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt R (J r / r) r ∧
      HasDerivAt J (-q * graetzRadialWeight r * R r) r) :
    3.6565 < q/2 ∧ q/2 < 3.657 := by
  have compare (P K D : ℝ → ℝ) (hP : Continuous P) (hK : Continuous K)
      (hk : K 0 = 0) (hp : P 1 = 0)
      (ht : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (K r / r) r ∧ HasDerivAt K (D r) r)
      (hpositive : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < P r) :
      ∃ r ∈ Ioo (0 : ℝ) 1, 0 < graetzRadialWeight r * P r ∧
        q = -D r / (graetzRadialWeight r * P r) := by
    obtain ⟨r, hInterior, hzero⟩ :=
      graetz_comparison_point R J P K D q hR hJ hP hK hj hk hr hp he ht
    have hproduct : 0 < graetzRadialWeight r * P r := by
      have hweight : 0 < graetzRadialWeight r := mul_pos hInterior.1 (by nlinarith [hInterior.1, hInterior.2])
      exact mul_pos hweight (hpositive r hInterior)
    refine ⟨r, hInterior, hproduct, (eq_div_iff hproduct.ne').2 ?_⟩
    have hresidual := (mul_eq_zero.mp hzero).resolve_left (hpos r hInterior).ne'
    linarith only [hresidual]
  constructor
  · obtain ⟨P, K, D, hP, hK, hk, hp, ht⟩ := graetz_lower_certificate
    obtain ⟨r, h, hproduct, hq⟩ := compare P K D hP hK hk hp
      (fun r h => ⟨(ht r h).1, (ht r h).2.1⟩) (fun r h => (ht r h).2.2.1)
    have hqLower : (7313 / 1000 : ℝ) < q := by
      rw [hq, lt_div_iff₀ hproduct]
      linarith only [(ht r h).2.2.2]
    linarith
  · obtain ⟨P, K, D, hP, hK, hk, hp, ht⟩ := graetz_upper_certificate
    obtain ⟨r, h, hproduct, hq⟩ := compare P K D hP hK hk hp
      (fun r h => ⟨(ht r h).1, (ht r h).2.1⟩) (fun r h => (ht r h).2.2.1)
    have hqUpper : q < (7314 / 1000 : ℝ) := by
      rw [hq, div_lt_iff₀ hproduct]
      linarith only [(ht r h).2.2.2]
    linarith

end Coelestis.ChemicalEngineering
