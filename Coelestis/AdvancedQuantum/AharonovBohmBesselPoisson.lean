import Coelestis.AdvancedQuantum.AharonovBohmBesselRegular
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# QA-11 · Aharonov–Bohm channels: Poisson's integral and integer flux

The radial equation of the channel of order `ν` is `−r² f'' − r f' + ν² f = k² r² f` on `r > 0`
(`abRadialKinetic`); round 5 (`AharonovBohmBesselRegular`) built its regular solution as the Bessel
series `abBesselSeries ν k r = Σₙ (−1)ⁿ (kr/2)^{2n+ν} / (n! Γ(n+ν+1))` for `ν > 0`.

* **Poisson's integral (DLMF 10.9.4), `ν > −1/2`.**
  `J_ν(kr) = 2 (kr/2)^ν / (√π Γ(ν+½)) ∫₀¹ (1−t²)^{ν−½} cos(krt) dt`.
  Proof: expand `cos(krt)` in its power series and integrate term by term (dominated convergence,
  dominating function `(1−t²)^{ν−½} cosh(kr)`). The even moments
  `∫₀¹ (1−t²)^{a} t^{2n} dt = Γ(n+½)Γ(a+1) / (2Γ(n+a+3/2))` follow from Mathlib's Euler beta
  integral `B(u,v) = Γ(u)Γ(v)/Γ(u+v)` by the substitution `s = t²`, and Legendre's duplication
  formula gives `Γ(n+½) n! = (2n)! 4^{−n} √π`.
* **Order zero (integer flux).** For `ν = 0` a solution bounded on `(0, 1]` has `r f'(r) → 0`
  (indeed `|r f'(r)| ≤ 2k²M r`; otherwise `f' ≥ c/r` near `0` and `f` grows like `c log r`), so
  the Wronskian of two bounded solutions vanishes and they are proportional. With round 4 this
  gives uniqueness up to scale of the regular solution for every order `ν ≥ 0`. The Bessel
  series of order `0` (`J₀`) is a nonzero bounded solution, so for every real flux `α`, integer or
  not, every channel has an explicit regular solution with a nonzero asymptotic standing wave,
  and every regular solution of the channel is its multiple.

Not covered: the value of the phase (the regular solution's standing wave is
`∝ cos(kr − νπ/2 − π/4)`, DLMF 10.17.3); from Poisson's integral it needs the endpoint
asymptotics of `∫₀¹ (1−t)^{a} g(t) e^{ixt} dt` for non-integer `a > −1` (an Erdélyi-type lemma,
resting on `∫₀^∞ s^{a} e^{−is} ds = Γ(a+1) e^{−iπ(a+1)/2}`), which Mathlib does not provide. Also
not covered: the operator domain and the planar amplitude.

Catalogue: QA-11.
-/

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology Nat Interval

namespace Coelestis.AdvancedQuantum

/-! ### Poisson's integral -/

/-- Real Euler beta integral on `(0,1)`. -/
theorem abBeta_real {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun y : ℝ => y ^ (u - 1) * (1 - y) ^ (v - 1)) (Ioo 0 1) ∧
    ∫ y in Ioo (0:ℝ) 1, y ^ (u - 1) * (1 - y) ^ (v - 1) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  have hF : ∀ x ∈ uIcc (0:ℝ) 1, ((x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)) =
      ((x ^ (u - 1) * (1 - x) ^ (v - 1) : ℝ) : ℂ) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (by linarith [hx.2])]
    push_cast; ring_nf
  have hconv := Complex.betaIntegral_convergent (u := u) (v := v) (by simpa using hu)
    (by simpa using hv)
  have hg : IntervalIntegrable (fun y : ℝ => y ^ (u - 1) * (1 - y) ^ (v - 1)) volume 0 1 := by
    have h1 := hconv.norm
    refine (intervalIntegrable_congr fun x hx => ?_).mp h1
    have hx' : x ∈ uIcc (0:ℝ) 1 := uIoc_subset_uIcc hx
    rw [hF x hx', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    rw [uIcc_of_le zero_le_one] at hx'
    exact mul_nonneg (Real.rpow_nonneg hx'.1 _) (Real.rpow_nonneg (by linarith [hx'.2]) _)
  refine ⟨?_, ?_⟩
  · have := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg
    exact this.mono_set Ioo_subset_Ioc_self
  · have hB := Complex.betaIntegral_eq_Gamma_mul_div (u := u) (v := v) (by simpa using hu)
      (by simpa using hv)
    unfold Complex.betaIntegral at hB
    rw [intervalIntegral.integral_congr hF, intervalIntegral.integral_ofReal] at hB
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hG : (Complex.Gamma u * Complex.Gamma v / Complex.Gamma (u + v)) =
        ((Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
      push_cast; rfl
    rw [hG] at hB
    exact_mod_cast hB

/-- Even moments of the Poisson weight: `∫₀¹ (1−t²)^a t^{2n} dt = Γ(n+½)Γ(a+1) / (2Γ(n+a+3/2))`,
with integrability of the weight, for `a > −1`. -/
theorem abPoisson_moment {a : ℝ} (ha : -1 < a) (n : ℕ) :
    IntegrableOn (fun t : ℝ => (1 - t ^ 2) ^ a * t ^ (2 * n)) (Ioo 0 1) ∧
    ∫ t in (0:ℝ)..1, (1 - t ^ 2) ^ a * t ^ (2 * n) =
      Real.Gamma (n + 1 / 2) * Real.Gamma (a + 1) / (2 * Real.Gamma (n + a + 3 / 2)) := by
  have hu : (0:ℝ) < n + 1 / 2 := by positivity
  have hv : (0:ℝ) < a + 1 := by linarith
  obtain ⟨hI, hV⟩ := abBeta_real hu hv
  set g : ℝ → ℝ := fun y => y ^ ((n:ℝ) + 1 / 2 - 1) * (1 - y) ^ (a + 1 - 1) with hgdef
  have himg : (fun t : ℝ => t ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    ext y; constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨hy0, hy1⟩
      refine ⟨Real.sqrt y, ⟨Real.sqrt_pos.mpr hy0, ?_⟩, Real.sq_sqrt hy0.le⟩
      rw [Real.sqrt_lt' one_pos]; simpa using hy1
  have hder : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * x) (Ioo 0 1) x :=
    fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => t ^ 2) (Ioo 0 1) := fun x hx y hy hxy =>
    (sq_eq_sq₀ hx.1.le hy.1.le).mp hxy
  have hpt : ∀ x ∈ Ioo (0:ℝ) 1, |2 * x| • g (x ^ 2) = 2 * ((1 - x ^ 2) ^ a * x ^ (2 * n)) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    simp only [hgdef, smul_eq_mul]
    rw [abs_of_pos (by positivity), show a + 1 - 1 = a by ring,
      show ((n:ℝ) + 1 / 2 - 1) = ((2 * n : ℕ) : ℝ) / 2 - 1 / 2 by push_cast; ring]
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]
    rw [show (((2:ℕ):ℝ) * (((2 * n : ℕ) : ℝ) / 2 - 1 / 2)) = ((2 * n : ℕ) : ℝ) - 1 by
      push_cast; ring]
    rw [Real.rpow_sub_one hx0.ne', Real.rpow_natCast]
    field_simp
  have hint := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hinj g).mp
    (by rw [himg]; exact hI)
  have hint2 : IntegrableOn (fun t : ℝ => 2 * ((1 - t ^ 2) ^ a * t ^ (2 * n))) (Ioo 0 1) :=
    hint.congr_fun hpt measurableSet_Ioo
  refine ⟨IntegrableOn.congr_fun (hint2.const_mul (1 / 2)) (fun t _ => by ring) measurableSet_Ioo,
    ?_⟩
  have hval := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj g
  rw [himg, setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul] at hval
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hV' : ∫ y in Ioo (0:ℝ) 1, g y =
      Real.Gamma (n + 1 / 2) * Real.Gamma (a + 1) / Real.Gamma (n + a + 3 / 2) := by
    rw [hV]; congr 2; ring
  rw [hV'] at hval
  have hpos : 0 < Real.Gamma (n + a + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hI2 : ∫ t in Ioo (0:ℝ) 1, (1 - t ^ 2) ^ a * t ^ (2 * n) =
      Real.Gamma (n + 1 / 2) * Real.Gamma (a + 1) / Real.Gamma (n + a + 3 / 2) / 2 := by linarith
  rw [hI2]; ring

/-- `Γ(n+½) · n! = (2n)! · 4^{-n} · √π` (Legendre duplication). -/
theorem abGamma_half_nat (n : ℕ) :
    Real.Gamma (n + 1 / 2) * (n ! : ℝ) = ((2 * n) ! : ℝ) / 2 ^ (2 * n) * Real.sqrt Real.pi := by
  have h := Real.Gamma_mul_Gamma_add_half ((n:ℝ) + 1 / 2)
  rw [show (n:ℝ) + 1 / 2 + 1 / 2 = (n:ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial,
    show 2 * ((n:ℝ) + 1 / 2) = ((2 * n : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial,
    show (1:ℝ) - (((2 * n : ℕ) : ℝ) + 1) = -(((2 * n : ℕ) : ℝ)) by ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast] at h
  rw [h, div_eq_mul_inv]

/-- **`abBesselSeries_poisson` (proposed).** Poisson's integral (DLMF 10.9.4) for the Bessel series:
for `ν > −1/2`, `k > 0`, `r > 0`,
`J_ν(kr) = 2 (kr/2)^ν / (√π Γ(ν+½)) ∫₀¹ (1−t²)^{ν−½} cos(krt) dt`. -/
theorem abBesselSeries_poisson (ν k r : ℝ) (hν : -(1 / 2) < ν) (hk : 0 < k) (hr : 0 < r) :
    abBesselSeries ν k r = 2 * (k * r / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
      ∫ t in (0:ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (k * r * t) := by
  set x := k * r with hxdef
  have hx : 0 < x := mul_pos hk hr
  have ha : -1 < ν - 1 / 2 := by linarith
  set a := ν - 1 / 2 with hadef
  set w : ℝ → ℝ := fun t => (1 - t ^ 2) ^ a with hwdef
  have hw0 : IntegrableOn w (Ioo 0 1) := by
    simpa [hwdef] using (abPoisson_moment ha 0).1
  have hwI : IntervalIntegrable w volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hw0
  have hwnn : ∀ t ∈ Ι (0:ℝ) 1, 0 ≤ w t := fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    exact Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  -- dominated convergence for the cosine series against the weight
  set c : ℕ → ℝ := fun n => (-1) ^ n * x ^ (2 * n) / ((2 * n) ! : ℝ) with hcdef
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (F := fun n t => c n * (w t * t ^ (2 * n)))
    (f := fun t => w t * Real.cos (x * t))
    (fun n t => x ^ (2 * n) / ((2 * n) ! : ℝ) * w t)
    (fun n => by
      refine (Measurable.const_mul ?_ _).aestronglyMeasurable
      exact (by fun_prop : Measurable fun t : ℝ => (1 - t ^ 2) ^ a * t ^ (2 * n)))
    (fun n => Eventually.of_forall fun t ht => by
      have hw := hwnn t ht
      rw [uIoc_of_le zero_le_one] at ht
      have ht1 : t ^ (2 * n) ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have ht0 : 0 ≤ t ^ (2 * n) := pow_nonneg ht.1.le _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg ht0, hcdef]
      simp only
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg hx.le _), abs_of_pos (by positivity : (0:ℝ) < ((2 * n) ! : ℝ))]
      have : 0 ≤ x ^ (2 * n) / ((2 * n) ! : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left ht1 hw])
    (Eventually.of_forall fun t _ => (Real.hasSum_cosh x).summable.mul_right _)
    (by
      have : (fun t => ∑' n, x ^ (2 * n) / ((2 * n) ! : ℝ) * w t) =
          fun t => Real.cosh x * w t := by
        funext t; rw [tsum_mul_right, (Real.hasSum_cosh x).tsum_eq]
      rw [this]; exact hwI.const_mul _)
    (Eventually.of_forall fun t _ => by
      have h := (Real.hasSum_cos (x * t)).mul_left (w t)
      convert h using 1
      funext n; rw [hcdef]; simp only; rw [mul_pow]; ring)
  -- evaluate each term
  have hterm : ∀ n : ℕ, 2 * (x / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
      ∫ t in (0:ℝ)..1, c n * (w t * t ^ (2 * n)) =
      (-1) ^ n * (x / 2) ^ (2 * (n : ℝ) + ν) / ((n ! : ℝ) * Real.Gamma (n + ν + 1)) := by
    intro n
    rw [intervalIntegral.integral_const_mul]
    have hM := (abPoisson_moment ha n).2
    simp only [hwdef]
    rw [hM, show a + 1 = ν + 1 / 2 by rw [hadef]; ring,
      show (n:ℝ) + a + 3 / 2 = n + ν + 1 by rw [hadef]; ring]
    have hD := abGamma_half_nat n
    have hG1 : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Real.Gamma (n + ν + 1) := Real.Gamma_pos_of_pos (by
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hnf : (0:ℝ) < (n ! : ℝ) := by positivity
    have h2nf : (0:ℝ) < ((2 * n) ! : ℝ) := by positivity
    have hGh : Real.Gamma (n + 1 / 2) = ((2 * n) ! : ℝ) / 2 ^ (2 * n) * Real.sqrt Real.pi /
        (n ! : ℝ) := by
      rw [← hD]; field_simp
    rw [hGh, Real.rpow_add (half_pos hx), show 2 * (n:ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, div_pow, hcdef]
    simp only
    have hG1' : Real.Gamma (ν + 1 / 2) ≠ 0 := hG1.ne'
    have hG2' : Real.Gamma (n + ν + 1) ≠ 0 := hG2.ne'
    generalize Real.Gamma (ν + 1 / 2) = G1 at hG1' ⊢
    generalize Real.Gamma (n + ν + 1) = G2 at hG2' ⊢
    field_simp
  have hfinal := hsum.mul_left (2 * (x / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)))
  simp only [hterm] at hfinal
  unfold abBesselSeries
  rw [← hxdef, hfinal.tsum_eq]

/-- Bound from Poisson's integral (DLMF 10.14.4 on the positive axis): for `ν > −1/2`,
`|J_ν(kr)| ≤ (kr/2)^ν / Γ(ν+1)`. -/
theorem abBesselSeries_abs_le (ν k r : ℝ) (hν : -(1 / 2) < ν) (hk : 0 < k) (hr : 0 < r) :
    |abBesselSeries ν k r| ≤ (k * r / 2) ^ ν / Real.Gamma (ν + 1) := by
  have ha : -1 < ν - 1 / 2 := by linarith
  obtain ⟨hI0, hM0⟩ := abPoisson_moment ha 0
  simp only [mul_zero, pow_zero, mul_one, CharP.cast_eq_zero, zero_add] at hI0 hM0
  have hwI : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (ν - 1 / 2)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hI0
  have hint : |∫ t in (0:ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (k * r * t)| ≤
      ∫ t in (0:ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun t ht => ?_) hwI
    have hw : 0 ≤ (1 - t ^ 2) ^ (ν - 1 / 2) :=
      Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    exact mul_le_of_le_one_right hw (Real.abs_cos_le_one _)
  have hG1 : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hK : 0 < 2 * (k * r / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) := by
    have : 0 < k * r / 2 := by positivity
    positivity
  rw [abBesselSeries_poisson ν k r hν hk hr, abs_mul, abs_of_pos hK]
  calc 2 * (k * r / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
        |∫ t in (0:ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.cos (k * r * t)|
      ≤ 2 * (k * r / 2) ^ ν / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
        ∫ t in (0:ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) := mul_le_mul_of_nonneg_left hint hK.le
    _ = (k * r / 2) ^ ν / Real.Gamma (ν + 1) := by
      rw [hM0, Real.Gamma_one_half_eq, show ν - 1 / 2 + 1 = ν + 1 / 2 by ring,
        show ν - 1 / 2 + 3 / 2 = ν + 1 by ring]
      have hG1' := hG1.ne'
      have hG2' := hG2.ne'
      generalize Real.Gamma (ν + 1 / 2) = G1 at hG1' ⊢
      generalize Real.Gamma (ν + 1) = G2 at hG2' ⊢
      field_simp

/-! ### Order zero (integer flux): boundedness selects the regular solution -/

/-- For order `0`, a solution bounded on `(0, 1]` has `r f'(r) → 0` at the puncture
(otherwise `f' ~ c/r` and `f` grows like `c log r`). Quantitatively `|r f'(r)| ≤ 2 k² M r`. -/
theorem abOrderZero_rDeriv_tendsto (k : ℝ) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic 0 f r = k ^ 2 * r ^ 2 * f r)
    (hBdd : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) :
    Tendsto (fun r => r * deriv f r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hBdd
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 one_pos le_rfl)
  set K := k ^ 2 * M with hKdef
  have hK : 0 ≤ K := by positivity
  have hfD : ∀ r, 0 < r → HasDerivAt f (deriv f r) r := fun r hr => (hDiff r hr).hasDerivAt
  have hFD := fun r (hr : 0 < r) => abRadial_hasDerivAt_F 0 k hDiff2 hRadial hr
  have hrew : ∀ x, 0 < x → ((0:ℝ) ^ 2 - k ^ 2 * x ^ 2) * f x / x = -(k ^ 2 * (x * f x)) :=
    fun x hx => by field_simp; ring
  have hxf : ∀ x, 0 < x → x ≤ 1 → |x * f x| ≤ M := fun x hx hx1 => by
    rw [abs_mul, abs_of_pos hx]
    calc x * |f x| ≤ 1 * M := mul_le_mul hx1 (hM x hx hx1) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hup : MonotoneOn (fun x => x * deriv f x + x * K) (Ioc 0 1) :=
    abMonotoneOn_of_hasDerivAt (convex_Ioc 0 1)
      (φ' := fun x => ((0:ℝ) ^ 2 - k ^ 2 * x ^ 2) * f x / x + K)
      (fun x hx => (hFD x hx.1).add (hasDerivAt_mul_const K)) (fun x hx => by
        rw [interior_Ioc] at hx
        show 0 ≤ ((0:ℝ) ^ 2 - k ^ 2 * x ^ 2) * f x / x + K
        rw [hrew x hx.1, hKdef]
        have h := (abs_le.mp (hxf x hx.1 hx.2.le)).2
        nlinarith [sq_nonneg k])
  have hdn : MonotoneOn (fun x => -(x * deriv f x) + x * K) (Ioc 0 1) :=
    abMonotoneOn_of_hasDerivAt (convex_Ioc 0 1)
      (φ' := fun x => -(((0:ℝ) ^ 2 - k ^ 2 * x ^ 2) * f x / x) + K)
      (fun x hx => (hFD x hx.1).neg.add (hasDerivAt_mul_const K)) (fun x hx => by
        rw [interior_Ioc] at hx
        show 0 ≤ -(((0:ℝ) ^ 2 - k ^ 2 * x ^ 2) * f x / x) + K
        rw [hrew x hx.1, hKdef]
        have h := (abs_le.mp (hxf x hx.1 hx.2.le)).1
        nlinarith [sq_nonneg k])
  have hbound : ∀ r0, 0 < r0 → r0 ≤ 1 → |r0 * deriv f r0| ≤ 2 * K * r0 := by
    intro r0 hr0 hr01
    by_contra hcon
    push Not at hcon
    rcases lt_abs.mp hcon with hpos | hneg
    · -- `r f' ≥ F(r0)/2 > 0` on `(0, r0]`
      have hc : 0 < r0 * deriv f r0 / 2 := by nlinarith [mul_nonneg hK hr0.le]
      refine abLogGrowth_false (B := -M) hr0 hc (fun x hx => hfD x hx.1) ?_ ?_
      · intro x hx
        show r0 * deriv f r0 / 2 / x ≤ deriv f x
        have hm := hdn ⟨hx.1, hx.2.le.trans hr01⟩ ⟨hr0, hr01⟩ hx.2.le
        simp only at hm
        rw [div_le_iff₀ hx.1]
        nlinarith [hx.1, mul_nonneg hx.1.le hK, mul_nonneg hr0.le hK]
      · intro x hx
        show -M ≤ f x
        exact (abs_le.mp (hM x hx.1 (hx.2.trans hr01))).1
    · have hc : 0 < -(r0 * deriv f r0) / 2 := by nlinarith [mul_nonneg hK hr0.le]
      refine abLogGrowth_false (B := -M) hr0 hc (fun x hx => (hfD x hx.1).neg) ?_ ?_
      · intro x hx
        show -(r0 * deriv f r0) / 2 / x ≤ -deriv f x
        have hm := hup ⟨hx.1, hx.2.le.trans hr01⟩ ⟨hr0, hr01⟩ hx.2.le
        simp only at hm
        rw [div_le_iff₀ hx.1]
        nlinarith [hx.1, mul_nonneg hx.1.le hK, mul_nonneg hr0.le hK]
      · intro x hx
        have := (abs_le.mp (hM x hx.1 (hx.2.trans hr01))).2
        show -M ≤ -f x
        linarith
  have hlin : Tendsto (fun r : ℝ => 2 * K * r) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => 2 * K * r) (𝓝 0) (𝓝 (2 * K * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlin
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
  rw [Real.norm_eq_abs]
  exact hbound r hr.1 hr.2

/-- **Wronskian at order zero.** Two solutions of order `0` bounded on `(0, 1]` have vanishing
Wronskian `r (f₁ f₂' − f₁' f₂)` on `r > 0`. -/
theorem abOrderZero_wronskian_zero (k : ℝ) (f₁ f₂ : ℝ → ℝ)
    (hDiff₁ : ∀ r, 0 < r → DifferentiableAt ℝ f₁ r)
    (hDiff2₁ : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f₁) r)
    (hRadial₁ : ∀ r, 0 < r → abRadialKinetic 0 f₁ r = k ^ 2 * r ^ 2 * f₁ r)
    (hBdd₁ : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f₁ r| ≤ C)
    (hDiff₂ : ∀ r, 0 < r → DifferentiableAt ℝ f₂ r)
    (hDiff2₂ : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f₂) r)
    (hRadial₂ : ∀ r, 0 < r → abRadialKinetic 0 f₂ r = k ^ 2 * r ^ 2 * f₂ r)
    (hBdd₂ : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f₂ r| ≤ C) :
    ∀ r, 0 < r → r * (f₁ r * deriv f₂ r - deriv f₁ r * f₂ r) = 0 := by
  have hWD : ∀ r, 0 < r → HasDerivAt
      (fun x => f₁ x * (x * deriv f₂ x) - (x * deriv f₁ x) * f₂ x) 0 r := fun r hr =>
    (((hDiff₁ r hr).hasDerivAt.mul (abRadial_hasDerivAt_F 0 k hDiff2₂ hRadial₂ hr)).sub
      ((abRadial_hasDerivAt_F 0 k hDiff2₁ hRadial₁ hr).mul (hDiff₂ r hr).hasDerivAt)).congr_deriv
      (by field_simp; ring)
  have hup := abMonotoneOn_of_hasDerivAt (convex_Ioi 0) (fun x hx => hWD x hx)
    (fun _ _ => le_rfl)
  have hdn := abMonotoneOn_of_hasDerivAt (convex_Ioi 0) (fun x hx => (hWD x hx).neg)
    (fun _ _ => by simp)
  have hconst : ∀ r t, 0 < r → 0 < t →
      f₁ t * (t * deriv f₂ t) - (t * deriv f₁ t) * f₂ t =
        f₁ r * (r * deriv f₂ r) - (r * deriv f₁ r) * f₂ r := by
    intro r t hr ht
    rcases le_total t r with h | h
    · have a := hup (show t ∈ Ioi (0 : ℝ) from ht) (show r ∈ Ioi (0 : ℝ) from hr) h
      have b := hdn (show t ∈ Ioi (0 : ℝ) from ht) (show r ∈ Ioi (0 : ℝ) from hr) h
      simp only [Pi.neg_apply] at a b
      linarith
    · have a := hup (show r ∈ Ioi (0 : ℝ) from hr) (show t ∈ Ioi (0 : ℝ) from ht) h
      have b := hdn (show r ∈ Ioi (0 : ℝ) from hr) (show t ∈ Ioi (0 : ℝ) from ht) h
      simp only [Pi.neg_apply] at a b
      linarith
  intro r hr
  have m1 := abOrderZero_rDeriv_tendsto k f₁ hDiff₁ hDiff2₁ hRadial₁ hBdd₁
  have m2 := abOrderZero_rDeriv_tendsto k f₂ hDiff₂ hDiff2₂ hRadial₂ hBdd₂
  obtain ⟨M₁, hM₁⟩ := hBdd₁
  obtain ⟨M₂, hM₂⟩ := hBdd₂
  have hlim : Tendsto (fun x => f₁ x * (x * deriv f₂ x) - (x * deriv f₁ x) * f₂ x)
      (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun x => M₁ * |x * deriv f₂ x| + |x * deriv f₁ x| * M₂) (𝓝[>] 0)
        (𝓝 0) := by
      simpa using (m2.abs.const_mul M₁).add (m1.abs.mul_const M₂)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Ioc_mem_nhdsGT one_pos] with x hx
    rw [Real.norm_eq_abs]
    have h1 := hM₁ x hx.1 hx.2
    have h2 := hM₂ x hx.1 hx.2
    calc |f₁ x * (x * deriv f₂ x) - (x * deriv f₁ x) * f₂ x|
        ≤ |f₁ x| * |x * deriv f₂ x| + |x * deriv f₁ x| * |f₂ x| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ M₁ * |x * deriv f₂ x| + |x * deriv f₁ x| * M₂ := by
          gcongr
  have hc : Tendsto (fun x => f₁ x * (x * deriv f₂ x) - (x * deriv f₁ x) * f₂ x)
      (𝓝[>] 0) (𝓝 (f₁ r * (r * deriv f₂ r) - (r * deriv f₁ r) * f₂ r)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht using (hconst r t hr ht).symm)
  have := tendsto_nhds_unique hc hlim
  linear_combination this

/-! ### Every order `ν ≥ 0` -/

section
open Complex

/-- The Bessel series is a regular solution for every order `ν ≥ 0` (round 5's `ab_bessel_series_regular` with
`ν = 0` included: the same proof, `J₀` included). -/
theorem abBesselSeries_regular_of_nonneg (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) :
    (∀ r, 0 < r → Summable (fun n : ℕ => (-1) ^ n * (k * r / 2) ^ (2 * (n : ℝ) + ν) /
        ((n ! : ℝ) * Real.Gamma (n + ν + 1)))) ∧
    (∀ r, 0 < r → DifferentiableAt ℝ (abBesselSeries ν k) r) ∧
    (∀ r, 0 < r → DifferentiableAt ℝ (deriv (abBesselSeries ν k)) r) ∧
    (∀ r, 0 < r → abRadialKinetic ν (abBesselSeries ν k) r =
      k ^ 2 * r ^ 2 * abBesselSeries ν k r) ∧
    (∃ C, ∀ r, 0 < r → r ≤ 1 → |abBesselSeries ν k r| ≤ C) ∧
    (∃ r, 0 < r ∧ abBesselSeries ν k r ≠ 0) := by
  have hEqOn : ∀ r, 0 < r →
      abBesselSeries ν k =ᶠ[𝓝 r] fun s : ℝ => (besselJ ν (k * s)).re := fun r hr => by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact abBesselSeries_eq_re ν k hk hs
  set g : ℝ → ℝ := fun s => (regularizedHGFun 0 {(ν : ℂ) + 1} (-(((k * s : ℝ) : ℂ) / 2) ^ 2)).re
    with hg
  have hFc : Continuous (regularizedHGFun 0 {(ν : ℂ) + 1}) :=
    continuousOn_univ.1 analyticOnNhd_regularizedHGFun_zero.continuousOn
  have hgc : Continuous g := Complex.continuous_re.comp (hFc.comp (by fun_prop))
  refine ⟨fun r hr => (abBesselJ_ofReal_eq_tsum ν (mul_pos hk hr)).1, fun r hr => ?_,
    fun r hr => ?_, fun r hr => ?_, ?_, ?_⟩
  · exact ((abBesselRe_radial ν k hk hr).1.differentiableAt).congr_of_eventuallyEq (hEqOn r hr)
  · exact (abBesselRe_radial ν k hk hr).2.1.congr_of_eventuallyEq (hEqOn r hr).deriv
  · have h := (abBesselRe_radial ν k hk hr).2.2
    unfold abRadialKinetic at h ⊢
    rw [((hEqOn r hr).deriv).deriv_eq, (hEqOn r hr).deriv_eq, abBesselSeries_eq_re ν k hk hr]
    exact h
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hgc.continuousOn (s := Icc (0 : ℝ) 1))
    refine ⟨(k / 2) ^ ν * M, fun r hr hr1 => ?_⟩
    rw [abBesselSeries_eq_re ν k hk hr, abBesselRe_factor ν k hk hr, abs_mul,
      abs_of_nonneg (by positivity)]
    have hM' := hM r ⟨hr.le, hr1⟩
    rw [Real.norm_eq_abs] at hM'
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hM'
    have hkr : k * r / 2 ≤ k / 2 := by linarith [mul_le_of_le_one_right hk.le hr1]
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) hkr hν) hM' (abs_nonneg _)
      (by positivity)
  · have hΓ : Gamma ((ν : ℂ) + 1) = ((Real.Gamma (ν + 1) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal, ofReal_add, ofReal_one]
    have hC : regularizedHGFunCoeff 0 {(ν : ℂ) + 1} 0 = (((Real.Gamma (ν + 1))⁻¹ : ℝ) : ℂ) := by
      simp [regularizedHGFunCoeff, hΓ]
    have h0 : (-(((k * 0 : ℝ) : ℂ) / 2) ^ 2) = 0 := by simp
    have hg0 : 0 < g 0 := by
      rw [hg]
      dsimp only
      rw [h0, regularizedHGFun_zero, hC, ofReal_re]
      exact inv_pos.2 (Real.Gamma_pos_of_pos (by linarith))
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < g s ∧ 0 < s :=
      (((hgc.tendsto 0).eventually (lt_mem_nhds hg0)).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin
    obtain ⟨r, hr1, hr⟩ := hev.exists
    refine ⟨r, hr, ?_⟩
    rw [abBesselSeries_eq_re ν k hk hr, abBesselRe_factor ν k hk hr]
    exact (mul_pos (by positivity) hr1).ne'

end

/-- **QA-11.3 (proposed).** Regular solutions of every order `ν ≥ 0` are unique up to scale:
for `k > 0`, if `f₁`, `f₂` solve the radial equation on `r > 0`, are twice differentiable there,
are bounded on `(0, 1]`, and `f₁` is not identically zero, then `f₂` is a real multiple of `f₁`.
New at `ν = 0`, where the second solution grows like `log r`. -/
theorem ab_nonneg_order_regular_unique (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) (f₁ f₂ : ℝ → ℝ)
    (hDiff₁ : ∀ r, 0 < r → DifferentiableAt ℝ f₁ r)
    (hDiff2₁ : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f₁) r)
    (hRadial₁ : ∀ r, 0 < r → abRadialKinetic ν f₁ r = k ^ 2 * r ^ 2 * f₁ r)
    (hBdd₁ : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f₁ r| ≤ C)
    (hDiff₂ : ∀ r, 0 < r → DifferentiableAt ℝ f₂ r)
    (hDiff2₂ : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f₂) r)
    (hRadial₂ : ∀ r, 0 < r → abRadialKinetic ν f₂ r = k ^ 2 * r ^ 2 * f₂ r)
    (hBdd₂ : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f₂ r| ≤ C)
    (hne : ∃ r, 0 < r ∧ f₁ r ≠ 0) :
    ∃ c : ℝ, ∀ r, 0 < r → f₂ r = c * f₁ r := by
  have hS₁ := abRadial_conj ν k f₁ hDiff₁ hDiff2₁ hRadial₁
  have hS₂ := abRadial_conj ν k f₂ hDiff₂ hDiff2₂ hRadial₂
  have hW : ∀ r, 0 < r → r * (f₁ r * deriv f₂ r - deriv f₁ r * f₂ r) = 0 := by
    rcases hν.lt_or_eq with h | h
    · exact ab_regular_wronskian_zero ν k h f₁ f₂ hDiff₁ hDiff2₁ hRadial₁ hBdd₁
        hDiff₂ hDiff2₂ hRadial₂ hBdd₂
    · subst h
      exact abOrderZero_wronskian_zero k f₁ f₂ hDiff₁ hDiff2₁ hRadial₁ hBdd₁
        hDiff₂ hDiff2₂ hRadial₂ hBdd₂
  obtain ⟨A₁, B₁, K₁, h₁⟩ := abAmp_limits hk hS₁ one_pos
  obtain ⟨A₂, B₂, K₂, h₂⟩ := abAmp_limits hk hS₂ one_pos
  have ta₁ := abTendsto_of_bound (fun x hx => (h₁ x hx).1)
  have tb₁ := abTendsto_of_bound (fun x hx => (h₁ x hx).2)
  have ta₂ := abTendsto_of_bound (fun x hx => (h₂ x hx).1)
  have tb₂ := abTendsto_of_bound (fun x hx => (h₂ x hx).2)
  -- the amplitudes are parallel
  have hpar : A₁ * B₂ - A₂ * B₁ = 0 := by
    have hlim := (ta₁.mul tb₂).sub (ta₂.mul tb₁)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hsc := Real.sin_sq_add_cos_sq (k * x)
    have hw := hW x hx
    have hq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    linear_combination
      (-((Real.sqrt x * f₁ x * (1 / (2 * Real.sqrt x) * f₂ x + Real.sqrt x * deriv f₂ x) -
        (1 / (2 * Real.sqrt x) * f₁ x + Real.sqrt x * deriv f₁ x) * (Real.sqrt x * f₂ x)) / k)) *
        hsc + (-((f₁ x * deriv f₂ x - deriv f₁ x * f₂ x) / k)) * hq + (-1 / k) * hw
  -- `f₁` has a nonzero amplitude
  have hnz : A₁ ≠ 0 ∨ B₁ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr, hfr⟩ := hne
    rw [hcon.1] at ta₁
    rw [hcon.2] at tb₁
    have := abAmp_zero hk hS₁ ta₁ tb₁ r hr
    rcases mul_eq_zero.mp this with h | h
    · exact (Real.sqrt_pos.mpr hr).ne' h
    · exact hfr h
  have hc : ∃ c : ℝ, A₂ - c * A₁ = 0 ∧ B₂ - c * B₁ = 0 := by
    rcases hnz with hA | hB
    · refine ⟨A₂ / A₁, by field_simp; ring, ?_⟩
      field_simp
      linear_combination hpar
    · by_cases hA : A₁ = 0
      · have hA2 : A₂ = 0 := by
          rw [hA, zero_mul, zero_sub, neg_eq_zero] at hpar
          exact (mul_eq_zero.mp hpar).resolve_right hB
        exact ⟨B₂ / B₁, by rw [hA, hA2]; ring, by field_simp; ring⟩
      · refine ⟨A₂ / A₁, by field_simp; ring, ?_⟩
        field_simp
        linear_combination hpar
  obtain ⟨c, hcA, hcB⟩ := hc
  refine ⟨c, fun r hr => ?_⟩
  -- `g₂ − c g₁` has zero amplitudes
  have hSd : ∀ r, 0 < r →
      HasDerivAt (fun x => Real.sqrt x * f₂ x - c * (Real.sqrt x * f₁ x))
        ((1 / (2 * Real.sqrt r) * f₂ r + Real.sqrt r * deriv f₂ r) -
          c * (1 / (2 * Real.sqrt r) * f₁ r + Real.sqrt r * deriv f₁ r)) r ∧
      HasDerivAt (fun x => (1 / (2 * Real.sqrt x) * f₂ x + Real.sqrt x * deriv f₂ x) -
          c * (1 / (2 * Real.sqrt x) * f₁ x + Real.sqrt x * deriv f₁ x))
        (((ν ^ 2 - 1 / 4) * r⁻¹ ^ 2 - k ^ 2) *
          (Real.sqrt r * f₂ r - c * (Real.sqrt r * f₁ r))) r := fun r hr =>
    ⟨(hS₂ r hr).1.sub ((hS₁ r hr).1.const_mul c),
      ((hS₂ r hr).2.sub ((hS₁ r hr).2.const_mul c)).congr_deriv (by ring)⟩
  have ta : Tendsto (fun x => (Real.sqrt x * f₂ x - c * (Real.sqrt x * f₁ x)) * Real.cos (k * x) -
      ((1 / (2 * Real.sqrt x) * f₂ x + Real.sqrt x * deriv f₂ x) -
        c * (1 / (2 * Real.sqrt x) * f₁ x + Real.sqrt x * deriv f₁ x)) *
        Real.sin (k * x) / k) atTop (𝓝 0) := by
    rw [← hcA]
    exact (ta₂.sub (ta₁.const_mul c)).congr fun x => by ring
  have tb : Tendsto (fun x => (Real.sqrt x * f₂ x - c * (Real.sqrt x * f₁ x)) * Real.sin (k * x) +
      ((1 / (2 * Real.sqrt x) * f₂ x + Real.sqrt x * deriv f₂ x) -
        c * (1 / (2 * Real.sqrt x) * f₁ x + Real.sqrt x * deriv f₁ x)) *
        Real.cos (k * x) / k) atTop (𝓝 0) := by
    rw [← hcB]
    exact (tb₂.sub (tb₁.const_mul c)).congr fun x => by ring
  have hz := abAmp_zero hk hSd ta tb r hr
  have hq0 := (Real.sqrt_pos.mpr hr).ne'
  have : Real.sqrt r * (f₂ r - c * f₁ r) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hq0
  · linear_combination h

/-- **QA-11.4 (proposed).** Every real flux `α` (integer or not), every channel `m`, `k > 0`:
the Bessel series of order `|m − α|` has a nonzero asymptotic standing wave
`A cos kr + B sin kr + O(1/r)`, and every regular radial solution of the channel (twice
differentiable on `r > 0`, bounded on `(0, 1]`) is a real multiple of it. This removes the
non-integer-flux hypothesis of `ab_flux_channel_regular_exists`; at integer flux the channel `m = α` has order `0`. -/
theorem ab_channel_regular_exists_every_flux (α : ℝ) (m : ℤ) (k : ℝ) (hk : 0 < k) :
    (∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ r, 1 ≤ r →
        |Real.sqrt r * abBesselSeries |(m : ℝ) - α| k r -
          (A * Real.cos (k * r) + B * Real.sin (k * r))| ≤ C / r) ∧
    ∀ f' : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f' r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f') r) →
      (∀ r, 0 < r → abRadialKinetic |(m : ℝ) - α| f' r = k ^ 2 * r ^ 2 * f' r) →
      (∃ C, ∀ r, 0 < r → r ≤ 1 → |f' r| ≤ C) →
      ∃ c : ℝ, ∀ r, 0 < r → f' r = c * abBesselSeries |(m : ℝ) - α| k r := by
  have hν : 0 ≤ |(m : ℝ) - α| := abs_nonneg _
  obtain ⟨-, hD, hD2, hR, hB, hne⟩ := abBesselSeries_regular_of_nonneg _ k hν hk
  refine ⟨?_, fun f' h1 h2 h3 h4 =>
    ab_nonneg_order_regular_unique _ k hν hk _ f' hD hD2 hR hB h1 h2 h3 h4 hne⟩
  obtain ⟨A, B, C, hb, hz⟩ := ab_radial_asymptotic_amplitude _ k hk _ hD hD2 hR
  refine ⟨A, B, C, ?_, hb⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr, hfr⟩ := hne
  exact hfr (hz hcon.1 hcon.2 r hr)

end Coelestis.AdvancedQuantum
