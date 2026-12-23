import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# AN-10 · Strong acid–strong base titration: the equivalence point is the point of maximum slope

**Theory.** A strong monoprotic acid HA of analytical concentration `C_a` is titrated with a
strong base MOH. Both are fully dissociated, so the only equilibrium is water autoionization
`[H⁺][OH⁻] = K_w`. With `h = [H⁺] = 10^{-pH}` and `C_b` the analytical concentration of added
base, electroneutrality `h + C_b = C_a + K_w/h` gives the titration curve in inverse form

  `C_b(pH) = C_a + K_w/h − h`,   `h = 10^{-pH}`.

Its derivative is the buffer capacity (Van Slyke) `β(pH) = dC_b/dpH = ln 10 · (h + K_w/h) > 0`,
so the curve is strictly increasing and pH is a function of `C_b`. The equivalence point
`C_b = C_a` is reached exactly at `pH_eq = pK_w/2` (`h = √K_w`). There `β` attains its strict
global minimum `2 ln 10 √K_w`, i.e. the slope `dpH/dC_b = 1/β` of the titration curve is
strictly maximal; and `d²C_b/dpH² = (ln 10)² (K_w/h − h)` changes sign from negative to positive
there, so the equivalence point is the inflection point of the curve.

**Setting and assumptions (explicit hypotheses or stated model choices).**
* Ideal dilute solution: concentrations stand for activities on a fixed standard scale.
* `0 < K_w` (hypothesis `hKw`); `0 < C_a` (hypothesis `hCa`, physically an acid is present; the
  algebra does not use it).
* No dilution: the total volume is held fixed while titrant is added, so `C_a` is constant and
  `C_b` is the only variable. At a fixed total volume `V` and titrant concentration `c_T`,
  `C_b = c_T v / V` is proportional to the added titrant volume `v`, so the maximum of
  `dpH/dv = (c_T/V) dpH/dC_b` is at the same point.
* The titration curve `pH(C_b)` is represented by any function `f` with `C_b(f c) = c` for every
  `c`; such an `f` is necessarily the inverse of the strictly increasing bijection `C_b`.
* Negative `C_b` (base deficit, equivalently added strong acid) is allowed by the algebra; the
  maximum-slope statement holds on the whole line and so in particular for `C_b ≥ 0`.

**Version.** Strong acid with strong base, constant volume, exact charge balance including
`[OH⁻]` and `[H⁺]`.

**Not covered.**
* Titrant dilution. If the volume grows as `V_0 + v`, the maximum of `dpH/dv` is no longer exactly
  at `v_eq`: with `D = h − K_w/h`, `dv/dpH ∝ (h + K_w/h)/(c_b + D)²`, whose `h`-derivative at
  `h = √K_w` is `−8 √K_w / c_b³ ≠ 0` (`c_b` the titrant concentration). The small shift between
  inflection and equivalence point is a separate result (Lund 1976).
* Weak acid with strong base. Even without dilution the minimum of
  `β = ln 10 (h + K_w/h + C_a K_a h/(h + K_a)²)` does not in general coincide with the equivalence
  point `C_b = C_a`; only an approximate statement (titration error bound) holds.
* Polyprotic acids, activity corrections, end-point indicators and the titration error.

**Proof sketch.** Write `h = exp(−L p)`, `L = ln 10`, `K_w = exp(ℓ)`. Then `K_w/h − h = exp(ℓ + L p) − exp(−L p)`,
whose sign is that of `ℓ + 2 L p`, i.e. of `p − pH_eq`. The buffer capacity is
`L (a + b)` with `a b = (√K_w)²`, so AM–GM gives the strict minimum at `a = b`. The titration curve
`f` inverts the strictly increasing surjection `C_b`, hence is monotone, surjective and continuous;
the inverse function theorem gives its slope `1/β`.

Statement file: `CoelestisStatements/Analytical/StrongAcidTitration.lean`.
Catalogue id: not yet assigned. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.Analytical

/-- Hydrogen-ion concentration at pH `p`: `h = 10^{-p}`. -/
def titrationHydrogen (p : ℝ) : ℝ := (10 : ℝ) ^ (-p)

/-- Inverse titration curve of a strong acid with a strong base at constant volume: the added
base concentration `C_b = C_a + K_w/h − h` that brings the solution to pH `p`
(electroneutrality `h + C_b = C_a + K_w/h`). -/
def strongTitrationBase (Ca Kw p : ℝ) : ℝ :=
  Ca + Kw / titrationHydrogen p - titrationHydrogen p

/-- Buffer capacity `β = ln 10 · (h + K_w/h)` of the strong acid–strong base mixture at pH `p`. -/
def strongTitrationCapacity (Kw p : ℝ) : ℝ :=
  Real.log 10 * (titrationHydrogen p + Kw / titrationHydrogen p)

/-- pH of the equivalence point, `pK_w/2 = −log₁₀ K_w / 2`. -/
def titrationEquivalencePH (Kw : ℝ) : ℝ := -Real.logb 10 Kw / 2

private lemma hyd_eq (p : ℝ) : titrationHydrogen p = Real.exp (-(Real.log 10 * p)) := by
  unfold titrationHydrogen
  rw [Real.rpow_def_of_pos (by norm_num)]
  congr 1
  ring

private lemma div_hyd (Kw p : ℝ) :
    Kw / titrationHydrogen p = Kw * Real.exp (Real.log 10 * p) := by
  rw [hyd_eq, Real.exp_neg, div_inv_eq_mul]

private lemma log_ten_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)

/-- The curvature `K_w/h − h` as a difference of exponentials. -/
private lemma curv_eq {Kw : ℝ} (hKw : 0 < Kw) (p : ℝ) :
    Kw / titrationHydrogen p - titrationHydrogen p =
      Real.exp (Real.log Kw + Real.log 10 * p) - Real.exp (-(Real.log 10 * p)) := by
  rw [div_hyd, hyd_eq, Real.exp_add, Real.exp_log hKw]

private lemma eqPH_eq (Kw : ℝ) :
    titrationEquivalencePH Kw = -Real.log Kw / (2 * Real.log 10) := by
  rw [titrationEquivalencePH, Real.logb]
  ring

private lemma capacity_eq {Kw : ℝ} (hKw : 0 < Kw) (p : ℝ) :
    strongTitrationCapacity Kw p =
      Real.log 10 * (Real.exp (-(Real.log 10 * p)) + Real.exp (Real.log Kw + Real.log 10 * p)) := by
  rw [strongTitrationCapacity, div_hyd, hyd_eq, Real.exp_add, Real.exp_log hKw]

private lemma capacity_pos {Kw : ℝ} (hKw : 0 < Kw) (p : ℝ) : 0 < strongTitrationCapacity Kw p := by
  rw [capacity_eq hKw]
  exact mul_pos log_ten_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))

/-- **Equivalence point.** The added base equals the acid, `C_b = C_a`, exactly at
`pH = pK_w/2`. -/
theorem strongTitrationBase_eq_iff {Ca Kw : ℝ} (hKw : 0 < Kw) (p : ℝ) :
    strongTitrationBase Ca Kw p = Ca ↔ p = titrationEquivalencePH Kw := by
  have hL := log_ten_pos
  rw [show strongTitrationBase Ca Kw p = Ca + (Kw / titrationHydrogen p - titrationHydrogen p) by
    unfold strongTitrationBase; ring, curv_eq hKw, eqPH_eq]
  constructor
  · intro h
    have hexp : Real.exp (Real.log Kw + Real.log 10 * p) = Real.exp (-(Real.log 10 * p)) := by
      linarith
    rw [Real.exp_eq_exp] at hexp
    rw [eq_div_iff (by positivity)]
    linarith
  · intro h
    have hp : Real.log 10 * p = -Real.log Kw / 2 := by
      rw [h, mul_div_assoc', div_eq_iff (by positivity)]
      ring
    rw [hp]
    ring_nf

/-- **Buffer capacity as slope.** `dC_b/dpH = ln 10 · (h + K_w/h)`. -/
theorem hasDerivAt_strongTitrationBase (Ca Kw p : ℝ) :
    HasDerivAt (strongTitrationBase Ca Kw) (strongTitrationCapacity Kw p) p := by
  have hfun : strongTitrationBase Ca Kw = fun p =>
      Ca + Kw * Real.exp (Real.log 10 * p) - Real.exp (-(Real.log 10 * p)) := by
    funext q
    rw [strongTitrationBase, div_hyd, hyd_eq]
  rw [hfun]
  have h1 : HasDerivAt (fun q => Real.exp (Real.log 10 * q))
      (Real.exp (Real.log 10 * p) * Real.log 10) p := by
    simpa using ((hasDerivAt_id p).const_mul (Real.log 10)).exp
  have h2 : HasDerivAt (fun q => Real.exp (-(Real.log 10 * q)))
      (Real.exp (-(Real.log 10 * p)) * (-Real.log 10)) p := by
    simpa using (((hasDerivAt_id p).const_mul (Real.log 10)).neg).exp
  convert ((h1.const_mul Kw).const_add Ca).sub h2 using 1
  rw [strongTitrationCapacity, div_hyd, hyd_eq]
  ring

/-- **Curvature.** `d²C_b/dpH² = (ln 10)² (K_w/h − h)`. -/
theorem hasDerivAt_strongTitrationCapacity (Kw p : ℝ) :
    HasDerivAt (strongTitrationCapacity Kw)
      (Real.log 10 ^ 2 * (Kw / titrationHydrogen p - titrationHydrogen p)) p := by
  have hfun : strongTitrationCapacity Kw = fun p =>
      Real.log 10 * (Real.exp (-(Real.log 10 * p)) + Kw * Real.exp (Real.log 10 * p)) := by
    funext q
    rw [strongTitrationCapacity, div_hyd, hyd_eq]
  rw [hfun]
  have h1 : HasDerivAt (fun q => Real.exp (Real.log 10 * q))
      (Real.exp (Real.log 10 * p) * Real.log 10) p := by
    simpa using ((hasDerivAt_id p).const_mul (Real.log 10)).exp
  have h2 : HasDerivAt (fun q => Real.exp (-(Real.log 10 * q)))
      (Real.exp (-(Real.log 10 * p)) * (-Real.log 10)) p := by
    simpa using (((hasDerivAt_id p).const_mul (Real.log 10)).neg).exp
  convert (h2.add (h1.const_mul Kw)).const_mul (Real.log 10) using 1
  rw [div_hyd, hyd_eq]
  ring

/-- **Inflection.** The curvature `K_w/h − h` of the titration curve is negative before the
equivalence pH and positive after it. -/
theorem strongTitration_curvature_sign {Kw : ℝ} (hKw : 0 < Kw) (p : ℝ) :
    (Kw / titrationHydrogen p - titrationHydrogen p < 0 ↔ p < titrationEquivalencePH Kw) ∧
      (0 < Kw / titrationHydrogen p - titrationHydrogen p ↔ titrationEquivalencePH Kw < p) := by
  have hL := log_ten_pos
  rw [curv_eq hKw, eqPH_eq]
  refine ⟨?_, ?_⟩
  · rw [sub_neg, Real.exp_lt_exp, lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  · rw [sub_pos, Real.exp_lt_exp, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith

/-- **Minimum buffer capacity.** At the equivalence pH the buffer capacity takes the value
`2 ln 10 √K_w`, and this is its strict global minimum. -/
theorem strongTitrationCapacity_min {Kw : ℝ} (hKw : 0 < Kw) :
    strongTitrationCapacity Kw (titrationEquivalencePH Kw) = 2 * Real.log 10 * Real.sqrt Kw ∧
      ∀ p, p ≠ titrationEquivalencePH Kw →
        strongTitrationCapacity Kw (titrationEquivalencePH Kw) < strongTitrationCapacity Kw p := by
  have hL := log_ten_pos
  set ℓ := Real.log Kw with hℓ
  have hp0 : Real.log 10 * titrationEquivalencePH Kw = -ℓ / 2 := by
    rw [eqPH_eq, mul_div_assoc', div_eq_iff (by positivity)]
    ring
  have hcc : Real.exp (ℓ / 2) * Real.exp (ℓ / 2) = Kw := by
    rw [← Real.exp_add, add_halves, hℓ, Real.exp_log hKw]
  have hsqrt : Real.sqrt Kw = Real.exp (ℓ / 2) := by
    calc Real.sqrt Kw = Real.sqrt (Real.exp (ℓ / 2) * Real.exp (ℓ / 2)) := by rw [hcc]
      _ = Real.exp (ℓ / 2) := Real.sqrt_mul_self (Real.exp_pos _).le
  have hval : strongTitrationCapacity Kw (titrationEquivalencePH Kw) =
      2 * Real.log 10 * Real.exp (ℓ / 2) := by
    rw [capacity_eq hKw, hp0, ← hℓ]
    rw [show -(-ℓ / 2) = ℓ / 2 by ring, show ℓ + -ℓ / 2 = ℓ / 2 by ring]
    ring
  refine ⟨by rw [hval, hsqrt], ?_⟩
  intro p hp
  rw [hval, capacity_eq hKw, ← hℓ]
  set a := Real.exp (-(Real.log 10 * p)) with ha
  set b := Real.exp (ℓ + Real.log 10 * p) with hb
  set c := Real.exp (ℓ / 2) with hc
  have hapos : 0 < a := Real.exp_pos _
  have hab : a * b = c * c := by
    rw [ha, hb, hc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hac : a ≠ c := by
    intro h
    apply hp
    rw [ha, hc, Real.exp_eq_exp] at h
    rw [eqPH_eq, eq_div_iff (by positivity)]
    rw [hℓ] at h
    linarith
  have hsq : 0 < (a - c) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hac)))
  have hlt : 2 * c < a + b := by nlinarith
  nlinarith

/-- **Headline: maximum slope at the equivalence point.** Let `f` be the titration curve
`C_b ↦ pH`, i.e. `C_b(f c) = c` for all `c`. Then `f` passes through the equivalence pH at
`c = C_a`, is differentiable everywhere with slope `1/β(f c)`, and its slope at the equivalence
point `C_a` is strictly larger than at every other added-base concentration. -/
theorem strongTitration_max_slope_at_equivalence {Ca Kw : ℝ} (hCa : 0 < Ca) (hKw : 0 < Kw)
    (f : ℝ → ℝ) (hInv : ∀ c, strongTitrationBase Ca Kw (f c) = c) :
    f Ca = titrationEquivalencePH Kw ∧
      (∀ c, HasDerivAt f (strongTitrationCapacity Kw (f c))⁻¹ c) ∧
      ∀ c, c ≠ Ca →
        (strongTitrationCapacity Kw (f c))⁻¹ < (strongTitrationCapacity Kw (f Ca))⁻¹ := by
  have hL := log_ten_pos
  have hmono : StrictMono (strongTitrationBase Ca Kw) := by
    intro p q hpq
    have hLpq : Real.log 10 * p < Real.log 10 * q := mul_lt_mul_of_pos_left hpq hL
    have e1 : Real.exp (Real.log Kw + Real.log 10 * p) < Real.exp (Real.log Kw + Real.log 10 * q) :=
      Real.exp_lt_exp.2 (by linarith)
    have e2 : Real.exp (-(Real.log 10 * q)) < Real.exp (-(Real.log 10 * p)) :=
      Real.exp_lt_exp.2 (by linarith)
    have hp := curv_eq hKw p
    have hq := curv_eq hKw q
    unfold strongTitrationBase
    linarith
  have hfCa : f Ca = titrationEquivalencePH Kw := (strongTitrationBase_eq_iff hKw (f Ca)).1 (hInv Ca)
  have hleft : ∀ p, f (strongTitrationBase Ca Kw p) = p := fun p => hmono.injective (hInv _)
  have hfmono : Monotone f := by
    intro c₁ c₂ h
    by_contra hle
    have hlt := not_le.mp hle
    have := hmono hlt
    rw [hInv, hInv] at this
    linarith
  have hcont : Continuous f :=
    hfmono.continuous_of_surjective (fun p => ⟨strongTitrationBase Ca Kw p, hleft p⟩)
  refine ⟨hfCa, fun c => ?_, fun c hc => ?_⟩
  · exact HasDerivAt.of_local_left_inverse hcont.continuousAt
      (hasDerivAt_strongTitrationBase Ca Kw (f c)) (capacity_pos hKw _).ne'
      (Filter.Eventually.of_forall hInv)
  · have hne : f c ≠ titrationEquivalencePH Kw := by
      intro h
      apply hc
      rw [← hInv c, h, ← hfCa, hInv]
    rw [inv_lt_inv₀ (capacity_pos hKw _) (capacity_pos hKw _), hfCa]
    exact (strongTitrationCapacity_min hKw).2 _ hne

end Coelestis.Analytical
