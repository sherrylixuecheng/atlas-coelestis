import Coelestis.MaterialsResponse.WeissMolecularField
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Ring.GeomSum

/-!
# MR-21 · Brillouin-function paramagnetism (proof)

Proofs of the statements in `CoelestisStatements/MaterialsResponse/BrillouinParamagnetism.lean`,
under the same names. Catalogue id MR-21.

**Proof sketch.** Put `y = g μ_B B / (k_B T)`. The Boltzmann factor of level `k` is
`exp(y m_k) = e^{−y d/2} q^k` with `q = e^y`, so `⟨m⟩ = S₁/S₀ − d/2` with the geometric sums
`S₀ = Σ_{k ≤ d} q^k` and `S₁ = Σ_{k ≤ d} k q^k`. They satisfy `S₀ (q − 1) = q^{d+1} − 1`
(Mathlib's `geom_sum_mul`) and `(q − 1) S₁ = d q^{d+1} − S₀ + 1` (induction on `d`). With
`coth(a/2) = (e^a + 1)/(e^a − 1)` this rational identity becomes
`⟨m⟩ = ((d + 1)/2) coth((d + 1) y / 2) − ½ coth(y / 2) = J B_J(J y)`, for `y ≠ 0`.
For `J = ½`: `2 coth 2x − coth x = tanh x` from the double-angle formulas.
Curie law: `Z₀(y) = Σ e^{y m_k}` has derivative `Z₁ = Σ m_k e^{y m_k}`, and `Z₁` has derivative
`Z₂ = Σ m_k² e^{y m_k}`; at `y = 0`, `Z₀ = d + 1`, `Z₁ = 0` (the levels are symmetric) and
`Z₂ = d(d + 1)(d + 2)/12`, so `d⟨m⟩/dy |₀ = Z₂/Z₀ = J (J + 1)/3`; the chain rule with
`dy/dB = g μ_B / (k_B T)` gives `C / T`.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open Real Filter

/-- Magnetic quantum number of level `k ∈ {0, …, d}` for `J = d/2`: `m_k = k − d/2`. -/
noncomputable def mLevel (d k : ℕ) : ℝ := (k : ℝ) - d / 2

/-- Zeeman energy `E = −g μ_B m B` of the level with magnetic quantum number `m`. -/
noncomputable def zeemanEnergy (g μB B m : ℝ) : ℝ := -(g * μB * m * B)

/-- Canonical one-ion partition function `Z = Σ_{k=0}^{d} exp(−E_{m_k} / (k_B T))` of the
`d + 1 = 2J + 1` Zeeman levels. -/
noncomputable def partitionFunction (d : ℕ) (g μB kB T B : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), exp (-zeemanEnergy g μB B (mLevel d k) / (kB * T))

/-- Thermal mean moment `⟨μ⟩ = Σ_k g μ_B m_k exp(−E_{m_k} / (k_B T)) / Z` of one ion. -/
noncomputable def meanMoment (d : ℕ) (g μB kB T B : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d + 1),
      g * μB * mLevel d k * exp (-zeemanEnergy g μB B (mLevel d k) / (kB * T))) /
    partitionFunction d g μB kB T B

/-- Magnetization `M = n ⟨μ⟩` of `n` independent ions per unit volume. -/
noncomputable def magnetization (n : ℝ) (d : ℕ) (g μB kB T B : ℝ) : ℝ :=
  n * meanMoment d g μB kB T B

/-- Brillouin function
`B_J(x) = ((2J + 1)/(2J)) coth((2J + 1) x / (2J)) − (1/(2J)) coth(x / (2J))`
(with Mathlib's `coth 0 = 0`, so `B_J(0) = 0`). -/
noncomputable def brillouin (J x : ℝ) : ℝ :=
  (2 * J + 1) / (2 * J) * coth ((2 * J + 1) * x / (2 * J)) - 1 / (2 * J) * coth (x / (2 * J))

/-- Curie constant `C = n g² μ_B² J (J + 1) / (3 k_B)` for `J = d/2`. -/
noncomputable def brillouinCurieConstant (n : ℝ) (d : ℕ) (g μB kB : ℝ) : ℝ :=
  n * g ^ 2 * μB ^ 2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1) / (3 * kB)

/-! ### Auxiliary sums in the reduced field `y = g μ_B B / (k_B T)` -/

/-- `Z₀(y) = Σ_k exp(y m_k)`. -/
private noncomputable def Z0 (d : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), exp (y * mLevel d k)

/-- `Z₁(y) = Σ_k m_k exp(y m_k)`. -/
private noncomputable def Z1 (d : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), mLevel d k * exp (y * mLevel d k)

/-- `Z₂(y) = Σ_k m_k² exp(y m_k)`. -/
private noncomputable def Z2 (d : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), mLevel d k ^ 2 * exp (y * mLevel d k)

/-- Mathlib's real `coth` is `cosh / sinh`. -/
private theorem coth_eq (x : ℝ) : coth x = cosh x / sinh x := by
  rw [← Complex.ofReal_inj, Complex.ofReal_coth, Complex.ofReal_div, Complex.ofReal_cosh,
    Complex.ofReal_sinh, Complex.coth_eq_cosh_div_sinh]

theorem brillouin_zero (J : ℝ) : brillouin J 0 = 0 := by
  simp [brillouin, coth_eq]

private theorem magnetization_eq (n : ℝ) (d : ℕ) (g μB kB T B : ℝ) :
    magnetization n d g μB kB T B =
      n * (g * μB) * (Z1 d (g * μB * B / (kB * T)) / Z0 d (g * μB * B / (kB * T))) := by
  have hb : ∀ k : ℕ, exp (-zeemanEnergy g μB B (mLevel d k) / (kB * T)) =
      exp (g * μB * B / (kB * T) * mLevel d k) := by
    intro k
    congr 1
    unfold zeemanEnergy
    ring
  have hden : partitionFunction d g μB kB T B = Z0 d (g * μB * B / (kB * T)) := by
    unfold partitionFunction Z0
    simp only [hb]
  have hnum : ∑ k ∈ Finset.range (d + 1),
      g * μB * mLevel d k * exp (-zeemanEnergy g μB B (mLevel d k) / (kB * T)) =
        g * μB * Z1 d (g * μB * B / (kB * T)) := by
    unfold Z1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hb]
    ring
  unfold magnetization meanMoment
  rw [hden, hnum]
  ring

/-! ### Closed form of the mean magnetic quantum number -/

private theorem sum_range_cast (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add_one]
    ring

private theorem sum_range_sq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add_one]
    ring

/-- `(q − 1) Σ_{k ≤ n} k q^k = n q^{n+1} − Σ_{k ≤ n} q^k + 1`. -/
private theorem arith_geom (q : ℝ) (n : ℕ) :
    (q - 1) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * q ^ k =
      n * q ^ (n + 1) - ∑ k ∈ Finset.range (n + 1), q ^ k + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    rw [Nat.cast_add_one]
    linear_combination ih

/-- The rational identity behind the Brillouin function. -/
private theorem brillouin_rational {d q Q S0 S1 : ℝ} (hq1 : q - 1 ≠ 0) (hQ1 : Q - 1 ≠ 0)
    (hS0 : S0 ≠ 0) (hG : S0 * (q - 1) = Q - 1) (hA : (q - 1) * S1 = d * Q - S0 + 1) :
    S1 / S0 - d / 2 = (d + 1) / 2 * ((Q + 1) / (Q - 1)) - 1 / 2 * ((q + 1) / (q - 1)) := by
  have hb : (q - 1) * (q - 1)⁻¹ = 1 := mul_inv_cancel₀ hq1
  have ha : (Q - 1) * (Q - 1)⁻¹ = 1 := mul_inv_cancel₀ hQ1
  have hS0' : S0 = (Q - 1) * (q - 1)⁻¹ := by
    linear_combination (q - 1)⁻¹ * hG - S0 * hb
  have hS1 : S1 = (d * Q - S0 + 1) * (q - 1)⁻¹ := by
    linear_combination (q - 1)⁻¹ * hA - S1 * hb
  have hdiv : S1 / S0 = (d * Q - S0 + 1) * (Q - 1)⁻¹ := by
    rw [div_eq_iff hS0]
    linear_combination hS1 - (d * Q - S0 + 1) * (Q - 1)⁻¹ * hS0' -
      (d * Q - S0 + 1) * (q - 1)⁻¹ * ha
  rw [hdiv]
  linear_combination (-(Q - 1)⁻¹) * hS0' - (q - 1)⁻¹ * ha + (d - 1) / 2 * ha + 1 / 2 * hb

/-- `coth(a/2) = (e^a + 1)/(e^a − 1)` for `a ≠ 0`. -/
private theorem coth_half {a : ℝ} (ha : a ≠ 0) : coth (a / 2) = (exp a + 1) / (exp a - 1) := by
  have hw : exp (a / 2) ≠ 0 := (exp_pos _).ne'
  have hw' : exp (a / 2) * (exp (a / 2))⁻¹ = 1 := mul_inv_cancel₀ hw
  have hsq : exp a = exp (a / 2) * exp (a / 2) := by rw [← Real.exp_add, add_halves]
  have hne : exp a - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => ha ((Real.exp_eq_one_iff (x := a)).mp h)
  have hs : sinh (a / 2) = (exp a - 1) * (exp (a / 2))⁻¹ / 2 := by
    rw [Real.sinh_eq, Real.exp_neg, hsq]
    linear_combination (-(exp (a / 2)) / 2) * hw'
  have hc : cosh (a / 2) = (exp a + 1) * (exp (a / 2))⁻¹ / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, hsq]
    linear_combination (-(exp (a / 2)) / 2) * hw'
  have hden : (exp a - 1) * (exp (a / 2))⁻¹ / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hne (inv_ne_zero hw)) two_ne_zero
  rw [coth_eq, hs, hc, div_eq_div_iff hden hne]
  ring

/-- `exp(y m_k) = e^{−y d/2} (e^y)^k`. -/
private theorem boltz_split (d k : ℕ) (y : ℝ) :
    exp (y * mLevel d k) = exp (-(y * d / 2)) * exp y ^ k := by
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  unfold mLevel
  congr 1
  ring

private theorem Z0_eq (d : ℕ) (y : ℝ) :
    Z0 d y = exp (-(y * d / 2)) * ∑ k ∈ Finset.range (d + 1), exp y ^ k := by
  unfold Z0
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => boltz_split d k y

private theorem Z1_eq (d : ℕ) (y : ℝ) :
    Z1 d y = exp (-(y * d / 2)) * ((∑ k ∈ Finset.range (d + 1), (k : ℝ) * exp y ^ k) -
      d / 2 * ∑ k ∈ Finset.range (d + 1), exp y ^ k) := by
  have h : Z1 d y = ∑ k ∈ Finset.range (d + 1),
      (exp (-(y * d / 2)) * ((k : ℝ) * exp y ^ k) - exp (-(y * d / 2)) * (d / 2) * exp y ^ k) := by
    unfold Z1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [boltz_split]
    unfold mLevel
    ring
  rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- `⟨m⟩ = ((d + 1)/2) coth((d + 1) y / 2) − ½ coth(y / 2)` for `y ≠ 0`. -/
private theorem meanLevel_eq (d : ℕ) {y : ℝ} (hy : y ≠ 0) :
    Z1 d y / Z0 d y = ((d : ℝ) + 1) / 2 * coth (((d : ℝ) + 1) * y / 2) - 1 / 2 * coth (y / 2) := by
  have hq1 : exp y - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hy ((Real.exp_eq_one_iff (x := y)).mp h)
  have hQ : exp y ^ (d + 1) = exp (((d : ℝ) + 1) * y) := by
    rw [← Real.exp_natCast_mul, Nat.cast_add_one]
  have hdy : ((d : ℝ) + 1) * y ≠ 0 := mul_ne_zero (by positivity) hy
  have hQ1 : exp y ^ (d + 1) - 1 ≠ 0 := by
    rw [hQ, sub_ne_zero]
    exact fun h => hdy ((Real.exp_eq_one_iff (x := ((d : ℝ) + 1) * y)).mp h)
  have hS0 : (∑ k ∈ Finset.range (d + 1), exp y ^ k) ≠ 0 :=
    (Finset.sum_pos (fun k _ => pow_pos (exp_pos y) k) Finset.nonempty_range_add_one).ne'
  rw [Z1_eq, Z0_eq, mul_div_mul_left _ _ (exp_pos _).ne', sub_div,
    mul_div_cancel_right₀ ((d : ℝ) / 2) hS0, coth_half hdy, coth_half hy, ← hQ]
  exact brillouin_rational hq1 hQ1 hS0 (geom_sum_mul (exp y) (d + 1)) (arith_geom (exp y) d)

private theorem half_mul_brillouin {d : ℝ} (hd : d ≠ 0) (A C : ℝ) :
    d / 2 * ((2 * (d / 2) + 1) / (2 * (d / 2)) * A - 1 / (2 * (d / 2)) * C) =
      (d + 1) / 2 * A - 1 / 2 * C := by
  have h : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
  have h2 : 2 * (d / 2) = d := by ring
  rw [h2]
  linear_combination ((d + 1) * A - C) / 2 * h

theorem magnetization_eq_brillouin {n g μB kB T B : ℝ} {d : ℕ} (hd : 0 < d) (hg : 0 < g)
    (hμB : 0 < μB) (hkB : 0 < kB) (hT : 0 < T) (hB : B ≠ 0) :
    magnetization n d g μB kB T B =
      n * g * μB * ((d : ℝ) / 2) *
        brillouin ((d : ℝ) / 2) (g * μB * ((d : ℝ) / 2) * B / (kB * T)) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hJ2 : (2 : ℝ) * ((d : ℝ) / 2) ≠ 0 := mul_ne_zero two_ne_zero (div_ne_zero hd' two_ne_zero)
  have hy : g * μB * B / (kB * T) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hg.ne' hμB.ne') hB) (mul_pos hkB hT).ne'
  have hx1 : (2 * ((d : ℝ) / 2) + 1) * (g * μB * ((d : ℝ) / 2) * B / (kB * T)) /
      (2 * ((d : ℝ) / 2)) = ((d : ℝ) + 1) * (g * μB * B / (kB * T)) / 2 := by
    rw [div_eq_div_iff hJ2 two_ne_zero]
    ring
  have hx2 : g * μB * ((d : ℝ) / 2) * B / (kB * T) / (2 * ((d : ℝ) / 2)) =
      g * μB * B / (kB * T) / 2 := by
    rw [div_eq_div_iff hJ2 two_ne_zero]
    ring
  rw [magnetization_eq, meanLevel_eq d hy]
  unfold brillouin
  rw [hx1, hx2, ← half_mul_brillouin hd']
  ring

theorem brillouin_half (x : ℝ) : brillouin (1 / 2) x = tanh x := by
  have h1 : (2 * (1 / 2 : ℝ) + 1) * x / (2 * (1 / 2)) = 2 * x := by ring
  have h2 : x / (2 * (1 / 2 : ℝ)) = x := by ring
  have hc : cosh x ≠ 0 := (Real.cosh_pos x).ne'
  unfold brillouin
  rw [h1, h2, coth_eq, coth_eq, Real.cosh_two_mul, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
  rcases eq_or_ne (sinh x) 0 with hs | hs
  · simp [hs]
  · have hs' : sinh x * (sinh x)⁻¹ = 1 := mul_inv_cancel₀ hs
    have hc' : cosh x * (cosh x)⁻¹ = 1 := mul_inv_cancel₀ hc
    linear_combination (cosh x * (sinh x)⁻¹) * hc' + (sinh x * (cosh x)⁻¹) * hs'

/-! ### Zero field and the Curie law -/

private theorem Z0_zero (d : ℕ) : Z0 d 0 = (d : ℝ) + 1 := by
  simp [Z0]

private theorem Z1_zero (d : ℕ) : Z1 d 0 = 0 := by
  unfold Z1 mLevel
  simp only [zero_mul, Real.exp_zero, mul_one]
  rw [Finset.sum_sub_distrib, sum_range_cast, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add_one]
  ring

private theorem Z2_zero (d : ℕ) : Z2 d 0 = (d : ℝ) * (d + 1) * (d + 2) / 12 := by
  unfold Z2 mLevel
  simp only [zero_mul, Real.exp_zero, mul_one]
  have hsq : ∀ k ∈ Finset.range (d + 1),
      ((k : ℝ) - d / 2) ^ 2 = (k : ℝ) ^ 2 - (d : ℝ) * (k : ℝ) + (d : ℝ) ^ 2 / 4 :=
    fun k _ => by ring
  rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_range_cast, sum_range_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add_one]
  ring

theorem magnetization_zero_field (n : ℝ) (d : ℕ) (g μB kB T : ℝ) :
    magnetization n d g μB kB T 0 = 0 := by
  rw [magnetization_eq, mul_zero, zero_div, Z1_zero, zero_div, mul_zero]

theorem magnetization_spin_half {n g μB kB T : ℝ} (hg : 0 < g) (hμB : 0 < μB) (hkB : 0 < kB)
    (hT : 0 < T) (B : ℝ) :
    magnetization n 1 g μB kB T B = n * (g * μB / 2) * tanh (g * μB / 2 * B / (kB * T)) := by
  rcases eq_or_ne B 0 with hB | hB
  · rw [hB, magnetization_zero_field]
    simp
  · rw [magnetization_eq_brillouin Nat.zero_lt_one hg hμB hkB hT hB, Nat.cast_one, brillouin_half,
      show g * μB * (1 / 2) * B / (kB * T) = g * μB / 2 * B / (kB * T) by ring]
    ring

theorem magnetization_spin_half_weiss {n g μB kB T : ℝ} (hg : 0 < g) (hμB : 0 < μB)
    (hkB : 0 < kB) (hT : 0 < T) (B : ℝ) :
    WeissSelfConsistent n (g * μB / 2) kB 0 T B (magnetization n 1 g μB kB T B) := by
  unfold WeissSelfConsistent
  rw [zero_mul, add_zero]
  exact magnetization_spin_half hg hμB hkB hT B

private theorem hasDerivAt_boltz (m y : ℝ) :
    HasDerivAt (fun y => exp (y * m)) (m * exp (y * m)) y :=
  ((hasDerivAt_id' (x := y)).mul_const m).exp.congr_deriv (by ring)

private theorem hasDerivAt_Z0 (d : ℕ) (y : ℝ) : HasDerivAt (Z0 d) (Z1 d y) y := by
  have h : ∀ k ∈ Finset.range (d + 1),
      HasDerivAt (fun y => exp (y * mLevel d k)) (mLevel d k * exp (y * mLevel d k)) y :=
    fun k _ => hasDerivAt_boltz (mLevel d k) y
  exact HasDerivAt.fun_sum h

private theorem hasDerivAt_Z1 (d : ℕ) (y : ℝ) : HasDerivAt (Z1 d) (Z2 d y) y := by
  have h : ∀ k ∈ Finset.range (d + 1),
      HasDerivAt (fun y => mLevel d k * exp (y * mLevel d k))
        (mLevel d k ^ 2 * exp (y * mLevel d k)) y :=
    fun k _ => ((hasDerivAt_boltz (mLevel d k) y).const_mul (mLevel d k)).congr_deriv (by ring)
  exact HasDerivAt.fun_sum h

theorem magnetization_hasDerivAt_zero (n g μB kB T : ℝ) (d : ℕ) :
    HasDerivAt (fun B => magnetization n d g μB kB T B)
      (brillouinCurieConstant n d g μB kB / T) 0 := by
  have hin : HasDerivAt (fun B : ℝ => g * μB * B / (kB * T)) (g * μB / (kB * T)) 0 :=
    (((hasDerivAt_id' (x := (0 : ℝ))).const_mul (g * μB)).div_const (kB * T)).congr_deriv
      (by ring)
  have hratio := (hasDerivAt_Z1 d 0).fun_div (hasDerivAt_Z0 d 0)
    (by rw [Z0_zero]; positivity)
  rw [Z0_zero, Z1_zero, Z2_zero] at hratio
  have hpt : g * μB * 0 / (kB * T) = 0 := by ring
  have hratio' : HasDerivAt (fun y => Z1 d y / Z0 d y) ((d : ℝ) * (d + 2) / 12)
      (g * μB * 0 / (kB * T)) := by
    rw [hpt]
    refine hratio.congr_deriv ?_
    rw [div_eq_iff (by positivity)]
    ring
  have hcomp := (hratio'.comp (0 : ℝ) hin).const_mul (n * (g * μB))
  refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun B => magnetization_eq n d g μB kB T B)
  unfold brillouinCurieConstant
  ring

theorem brillouinCurieConstant_half (n g μB kB : ℝ) :
    brillouinCurieConstant n 1 g μB kB = curieConstant n (g * μB / 2) kB := by
  simp only [brillouinCurieConstant, curieConstant, Nat.cast_one]
  ring

end Coelestis.MaterialsResponse
