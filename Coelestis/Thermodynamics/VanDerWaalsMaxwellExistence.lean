import Coelestis.Thermodynamics.VanDerWaalsCoexistence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Existence of a van der Waals Maxwell pair below the critical temperature (TH-11 extension)

**Theory.** For a van der Waals isotherm `p(v) = RT/(v − b) − a/v²` (`maxwellVdwPressure`) below
the critical temperature, `27 b RT < 8 a` (i.e. `T < T_c = 8a/(27Rb)`, TH-42), there exist a
liquid volume `v_l`, a gas volume `v_g > v_l` and a pressure `p` forming a Maxwell coexistence
pair (`IsVdwMaxwellPair` of `VanDerWaalsCoexistence`): equal pressures and zero signed area.
Together with `vdw_maxwell_pair_unique` and `vdw_no_maxwell_pair_of_supercritical` this gives
existence and uniqueness of the coexistence pair exactly for `0 < T < T_c`.

**Setting and assumptions.** One mole of a classical van der Waals fluid; `0 < a` (`hA`),
`0 < b` (`hB`), `0 < RT` (`hRT`, positive absolute temperature) and the subcritical condition
`27 b RT < 8 a` (`hSub`). No further hypothesis is needed; in particular the case of a negative
lower spinodal pressure at low temperature is covered, because the construction never uses
roots of `p(v) = p` for a prescribed `p`.

**Version and method.** Lekner's parametric solution of the coexistence curve
(J. Lekner, "Parametric solution of the van der Waals liquid–vapor coexistence curve", Am. J. Phys. 50 (1982), doi:10.1119/1.12877), re-derived here; the source is cited for orientation
only and nothing below depends on it. With `x = v_l/b`, `z = v_g/b`, equal pressures read
`b RT x² z² = a (x + z)(x − 1)(z − 1)`, and with that, equal areas become a temperature-free
relation between `x` and `z`. Writing `x − 1 = c e^{−y}`, `z − 1 = c e^{y}` it is solved by
`c(y) = (sinh y cosh y − y)/(y cosh y − sinh y)` for every `y > 0`. The reduced temperature
`τ(y) = b RT/a = (x + z)(x − 1)(z − 1)/(x² z²)` is continuous on `y > 0`, tends to `8/27` as
`y → 0⁺` (l'Hôpital: `c(y) → 2`) and is below `1/(y − 1)` for `y > 1`; the intermediate value
theorem gives `y` with `τ(y) = b RT/a`.

**Not covered.** Monotonicity of `τ` (hence a parametrization of the whole coexistence curve),
the shape of the binodal, and critical exponents.

Catalogue: extension of TH-11 (builds on TH-25 and the TH-11 coexistence module). Written by
Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Thermodynamics

/-- Numerator `sinh y cosh y − y` of Lekner's parameter. -/
private noncomputable def lekF (y : ℝ) : ℝ := Real.sinh y * Real.cosh y - y

/-- Denominator `y cosh y − sinh y` of Lekner's parameter. -/
private noncomputable def lekG (y : ℝ) : ℝ := y * Real.cosh y - Real.sinh y

/-- Lekner's parameter `c(y)`. -/
private noncomputable def lekC (y : ℝ) : ℝ := lekF y / lekG y

/-- Reduced liquid volume `x = v_l/b = 1 + c e^{−y}`. -/
private noncomputable def lekX (y : ℝ) : ℝ := 1 + lekC y * Real.exp (-y)

/-- Reduced gas volume `z = v_g/b = 1 + c e^{y}`. -/
private noncomputable def lekZ (y : ℝ) : ℝ := 1 + lekC y * Real.exp y

/-- Reduced temperature `b RT/a` on the coexistence curve. -/
private noncomputable def lekTau (y : ℝ) : ℝ :=
  (lekX y + lekZ y) * (lekX y - 1) * (lekZ y - 1) / (lekX y ^ 2 * lekZ y ^ 2)

private lemma lekF_hasDerivAt (y : ℝ) : HasDerivAt lekF (2 * Real.sinh y ^ 2) y := by
  have h := ((Real.hasDerivAt_sinh y).mul (Real.hasDerivAt_cosh y)).sub (hasDerivAt_id' y)
  have hsq := Real.cosh_sq_sub_sinh_sq y
  exact h.congr_deriv (by linear_combination hsq)

private lemma lekG_hasDerivAt (y : ℝ) : HasDerivAt lekG (y * Real.sinh y) y := by
  have h := ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
  exact h.congr_deriv (by ring)

private lemma lek_mono {G G' : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hd : ∀ z ∈ Icc x y, HasDerivAt G (G' z) z) (hpos : ∀ z ∈ Ioo x y, 0 < G' z) :
    G x < G y := by
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc x y)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => by
      rw [interior_Icc] at hz
      rw [(hd z (Ioo_subset_Icc_self hz)).deriv]
      exact hpos z hz)
  exact hmono (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy

private lemma lekG_pos {y : ℝ} (hy : 0 < y) : 0 < lekG y := by
  have h := lek_mono (G := lekG) (G' := fun t => t * Real.sinh t) hy
    (fun z _ => lekG_hasDerivAt z)
    (fun z hz => mul_pos hz.1 (Real.sinh_pos_iff.mpr hz.1))
  have e : lekG 0 = 0 := by simp [lekG]
  rw [e] at h
  exact h

private lemma lekF_pos {y : ℝ} (hy : 0 < y) : 0 < lekF y := by
  have h := lek_mono (G := lekF) (G' := fun t => 2 * Real.sinh t ^ 2) hy
    (fun z _ => lekF_hasDerivAt z)
    (fun z hz => mul_pos two_pos (pow_pos (Real.sinh_pos_iff.mpr hz.1) 2))
  have e : lekF 0 = 0 := by simp [lekF]
  rw [e] at h
  exact h

private lemma lekC_pos {y : ℝ} (hy : 0 < y) : 0 < lekC y :=
  div_pos (lekF_pos hy) (lekG_pos hy)

private lemma lekC_mul {y : ℝ} (hy : 0 < y) :
    lekC y * (y * Real.cosh y - Real.sinh y) = Real.sinh y * Real.cosh y - y :=
  div_mul_cancel₀ (lekF y) (lekG_pos hy).ne'

private lemma sinh_div_tendsto : Tendsto (fun t => Real.sinh t / t) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  rw [Real.cosh_zero] at h
  refine h.congr fun t => ?_
  simp only [zero_add, Real.sinh_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]

/-- `c(y) → 2` as `y → 0⁺` (l'Hôpital). -/
private lemma lekC_tendsto : Tendsto lekC (𝓝[>] 0) (𝓝 2) := by
  have hF0 : Tendsto lekF (𝓝[>] 0) (𝓝 0) := by
    have h := (lekF_hasDerivAt 0).continuousAt.tendsto
    have e : lekF 0 = 0 := by simp [lekF]
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hG0 : Tendsto lekG (𝓝[>] 0) (𝓝 0) := by
    have h := (lekG_hasDerivAt 0).continuousAt.tendsto
    have e : lekG 0 = 0 := by simp [lekG]
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun t => 2 * Real.sinh t ^ 2 / (t * Real.sinh t)) (𝓝[>] 0) (𝓝 2) := by
    have h := sinh_div_tendsto.const_mul 2
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hs : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht').ne'
    show 2 * (Real.sinh t / t) = 2 * Real.sinh t ^ 2 / (t * Real.sinh t)
    rw [mul_div_assoc', div_eq_div_iff ht'.ne' (mul_ne_zero ht'.ne' hs)]
    ring
  exact HasDerivAt.lhopital_zero_right_on_Ioo (by norm_num : (0 : ℝ) < 1)
    (fun t _ => lekF_hasDerivAt t) (fun t _ => lekG_hasDerivAt t)
    (fun t ht => mul_ne_zero ht.1.ne' (Real.sinh_pos_iff.mpr ht.1).ne') hF0 hG0 hdiv

/-- `τ(y) → 8/27` as `y → 0⁺`: the coexistence curve ends at the critical point. -/
private lemma lekTau_tendsto : Tendsto lekTau (𝓝[>] 0) (𝓝 (8 / 27)) := by
  have hm : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝 1) :=
    ((show Continuous (fun t : ℝ => Real.exp (-t)) from
      Real.continuous_exp.comp continuous_neg).tendsto' 0 1 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hn : Tendsto Real.exp (𝓝[>] 0) (𝓝 1) :=
    (Real.continuous_exp.tendsto' 0 1 Real.exp_zero).mono_left nhdsWithin_le_nhds
  have hX : Tendsto lekX (𝓝[>] 0) (𝓝 3) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (lekC_tendsto.mul hm)
    rw [show (1 : ℝ) + 2 * 1 = 3 by norm_num] at h
    exact h
  have hZ : Tendsto lekZ (𝓝[>] 0) (𝓝 3) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (lekC_tendsto.mul hn)
    rw [show (1 : ℝ) + 2 * 1 = 3 by norm_num] at h
    exact h
  have h := (((hX.add hZ).mul (hX.sub (tendsto_const_nhds (x := (1 : ℝ))))).mul
    (hZ.sub (tendsto_const_nhds (x := (1 : ℝ))))).div ((hX.pow 2).mul (hZ.pow 2)) (by norm_num)
  rw [show ((3 : ℝ) + 3) * (3 - 1) * (3 - 1) / (3 ^ 2 * 3 ^ 2) = 8 / 27 by norm_num] at h
  exact h

/-- Algebraic core of the low-temperature bound `τ(y) < 1/(y − 1)`. -/
private lemma tau_bound {c m n y S C : ℝ} (hy : 1 < y) (hc : 0 < c) (hm : 0 < m) (hn : 0 < n)
    (hmn : m * n = 1) (hS : 2 * S = n - m) (hSC : S < C) (hC : 0 < C)
    (hcg : c * (y * C - S) = S * C - y) :
    (1 + c * m + (1 + c * n)) * (1 + c * m - 1) * (1 + c * n - 1) /
      ((1 + c * m) ^ 2 * (1 + c * n) ^ 2) < 1 / (y - 1) := by
  have hu : 0 < c * m := mul_pos hc hm
  have hw : 0 < c * n := mul_pos hc hn
  have hD : 0 < (1 + c * m) ^ 2 * (1 + c * n) ^ 2 :=
    mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)
  have h1 : (1 + c * m + (1 + c * n)) * (1 + c * n - 1) ≤
      2 * (1 + c * m) ^ 2 * (1 + c * n) ^ 2 := by
    nlinarith [mul_pos hu hw, mul_pos hw hw, mul_pos hu hu, mul_pos (mul_pos hu hw) hw,
      mul_pos (mul_pos hu hu) hw, mul_pos (mul_pos hu hu) (mul_pos hw hw)]
  have hτ : (1 + c * m + (1 + c * n)) * (1 + c * m - 1) * (1 + c * n - 1) /
      ((1 + c * m) ^ 2 * (1 + c * n) ^ 2) ≤ 2 * (c * m) := by
    rw [div_le_iff₀ hD]
    have := mul_le_mul_of_nonneg_right h1 hu.le
    linarith
  have h3 : c * (y - 1) * C < S * C := by
    nlinarith [mul_pos hc (sub_pos.mpr hSC)]
  have h4 : c * (y - 1) < S := lt_of_mul_lt_mul_right h3 hC.le
  have h5 : 2 * S * m = 1 - m ^ 2 := by linear_combination m * hS + hmn
  have h6 : 2 * (c * m) * (y - 1) < 1 := by
    have h7 : 2 * m * (c * (y - 1)) < 2 * m * S := mul_lt_mul_of_pos_left h4 (by linarith)
    nlinarith [pow_pos hm 2]
  have hy1 : 0 < y - 1 := by linarith
  rw [lt_div_iff₀ hy1]
  have := mul_le_mul_of_nonneg_right hτ hy1.le
  linarith

/-- At low temperature: `τ(y) < 1/(y − 1)` for `y > 1`. -/
private lemma lekTau_lt {y : ℝ} (hy : 1 < y) : lekTau y < 1 / (y - 1) := by
  have hy0 : 0 < y := by linarith
  have hS : 2 * Real.sinh y = Real.exp y - Real.exp (-y) := by
    rw [Real.sinh_eq]; ring
  have hmn : Real.exp (-y) * Real.exp y = 1 := by
    rw [← Real.exp_add]; simp
  exact tau_bound hy (lekC_pos hy0) (Real.exp_pos _) (Real.exp_pos _) hmn hS
    (Real.sinh_lt_cosh y) (Real.cosh_pos y) (lekC_mul hy0)

private lemma lekTau_continuousAt {y : ℝ} (hy : 0 < y) : ContinuousAt lekTau y := by
  have hc : ContinuousAt lekC y :=
    (lekF_hasDerivAt y).continuousAt.div (lekG_hasDerivAt y).continuousAt (lekG_pos hy).ne'
  have hm : ContinuousAt (fun t : ℝ => Real.exp (-t)) y :=
    (Real.continuous_exp.comp continuous_neg).continuousAt
  have hn : ContinuousAt Real.exp y := Real.continuous_exp.continuousAt
  have hX : ContinuousAt lekX y := continuousAt_const.add (hc.mul hm)
  have hZ : ContinuousAt lekZ y := continuousAt_const.add (hc.mul hn)
  have hX1 : 0 < lekX y := by
    have := mul_pos (lekC_pos hy) (Real.exp_pos (-y))
    unfold lekX; linarith
  have hZ1 : 0 < lekZ y := by
    have := mul_pos (lekC_pos hy) (Real.exp_pos y)
    unfold lekZ; linarith
  exact (((hX.add hZ).mul (hX.sub continuousAt_const)).mul (hZ.sub continuousAt_const)).div
    ((hX.pow 2).mul (hZ.pow 2)) (mul_pos (pow_pos hX1 2) (pow_pos hZ1 2)).ne'

/-- Lekner's relation: with `x = 1 + c m`, `z = 1 + c n`, `m n = 1` and the defining equation of
`c`, the equal-area condition holds in polynomial form. -/
private lemma lekner_Q {c m n y x z : ℝ} (hmn : m * n = 1)
    (hc : c * (y * ((n + m) / 2) - (n - m) / 2) = (n - m) / 2 * ((n + m) / 2) - y)
    (hx : x = 1 + c * m) (hz : z = 1 + c * n) :
    2 * y * ((x + z) * (x - 1) * (z - 1)) * (x - 1) =
      (z - x) * x * z * (x - 1) + (z - x) * ((x + z) * (x - 1) * (z - 1)) -
        (z - x) * z ^ 2 * (x - 1) := by
  subst hx
  subst hz
  linear_combination (4 * c ^ 3 * m ^ 2 * n) * hc + (-c ^ 3 * m * (m - n) * (m + n)) * hmn

/-- Equal-area condition in cleared form, from Lekner's relation and equal pressures. -/
private lemma e2_of_Q {a b RT p x z y : ℝ} (hK : (b * x - b) * (b * x) ^ 2 * (x ^ 2 * z ^ 2) ≠ 0)
    (hp : p * ((b * x - b) * (b * x) ^ 2) = RT * (b * x) ^ 2 - a * (b * x - b))
    (hE1 : RT * b * x ^ 2 * z ^ 2 = a * ((x + z) * (x - 1) * (z - 1)))
    (hQ : 2 * y * ((x + z) * (x - 1) * (z - 1)) * (x - 1) =
      (z - x) * x * z * (x - 1) + (z - x) * ((x + z) * (x - 1) * (z - 1)) -
        (z - x) * z ^ 2 * (x - 1)) :
    RT * (2 * y) * b * x * z = a * (z - x) + p * b ^ 2 * x * z * (z - x) := by
  have h : (RT * (2 * y) * b * x * z - (a * (z - x) + p * b ^ 2 * x * z * (z - x))) *
      ((b * x - b) * (b * x) ^ 2 * (x ^ 2 * z ^ 2)) = 0 := by
    linear_combination (-b ^ 2 * x * z * (z - x) * (x ^ 2 * z ^ 2)) * hp +
      (b ^ 3 * x ^ 3 * z * (2 * x * y + x - 2 * y - z)) * hE1 + (a * b ^ 3 * x ^ 3 * z) * hQ
  have := (mul_eq_zero.mp h).resolve_right hK
  linarith

private lemma exist_energy_hasDerivAt {a b RT v : ℝ} (hB : 0 < b) (hbv : b < v) :
    HasDerivAt (maxwellVdwEnergy a b RT) (-maxwellVdwPressure a b RT v) v := by
  have hv0 : v ≠ 0 := (hB.trans hbv).ne'
  have hd := ((Real.hasDerivAt_log (sub_pos.mpr hbv).ne').comp v
    ((hasDerivAt_id v).sub_const b)).const_mul (-RT)
  have hinv := (hasDerivAt_const v a).div (hasDerivAt_id v) hv0
  convert hd.sub hinv using 1
  · rfl
  · simp [maxwellVdwPressure, div_eq_mul_inv]
    ring

/-- A Maxwell pair from reduced volumes satisfying the cleared equal-pressure and equal-area
relations. -/
private lemma pair_of_xz {a b RT x z p L : ℝ} (hB : 0 < b) (hx : 1 < x) (hxz : x < z)
    (hp : p * ((b * x - b) * (b * x) ^ 2) = RT * (b * x) ^ 2 - a * (b * x - b))
    (hE1 : RT * b * x ^ 2 * z ^ 2 = a * ((x + z) * (x - 1) * (z - 1)))
    (hlog : Real.log (b * z - b) - Real.log (b * x - b) = L)
    (hE2 : RT * L * b * x * z = a * (z - x) + p * b ^ 2 * x * z * (z - x)) :
    IsVdwMaxwellPair a b RT (b * x) (b * z) p := by
  have hx0 : 0 < x := by linarith
  have hz0 : 0 < z := by linarith
  have hl : b < b * x := by nlinarith [mul_pos hB (sub_pos.mpr hx)]
  have hlg : b * x < b * z := mul_lt_mul_of_pos_left hxz hB
  have hbx1 : b * x - b ≠ 0 := (sub_pos.mpr hl).ne'
  have hbz1 : b * z - b ≠ 0 := (sub_pos.mpr (hl.trans hlg)).ne'
  have hbx : b * x ≠ 0 := (mul_pos hB hx0).ne'
  have hbz : b * z ≠ 0 := (mul_pos hB hz0).ne'
  have hL : maxwellVdwPressure a b RT (b * x) = p := by
    have e1 : RT / (b * x - b) * (b * x - b) = RT := div_mul_cancel₀ RT hbx1
    have e2 : a / (b * x) ^ 2 * (b * x) ^ 2 = a := div_mul_cancel₀ a (pow_ne_zero 2 hbx)
    have h : (maxwellVdwPressure a b RT (b * x) - p) * ((b * x - b) * (b * x) ^ 2) = 0 := by
      unfold maxwellVdwPressure
      linear_combination (b * x) ^ 2 * e1 - (b * x - b) * e2 - hp
    have := (mul_eq_zero.mp h).resolve_right (mul_ne_zero hbx1 (pow_ne_zero 2 hbx))
    linarith
  have hG : maxwellVdwPressure a b RT (b * z) = p := by
    have e3 : RT / (b * z - b) * (b * z - b) = RT := div_mul_cancel₀ RT hbz1
    have e4 : a / (b * z) ^ 2 * (b * z) ^ 2 = a := div_mul_cancel₀ a (pow_ne_zero 2 hbz)
    have h : (maxwellVdwPressure a b RT (b * z) - p) *
        ((b * z - b) * (b * z) ^ 2 * ((b * x - b) * (b * x) ^ 2)) = 0 := by
      unfold maxwellVdwPressure
      linear_combination ((b * z) ^ 2 * ((b * x - b) * (b * x) ^ 2)) * e3 -
        ((b * z - b) * ((b * x - b) * (b * x) ^ 2)) * e4 -
        ((b * z - b) * (b * z) ^ 2) * hp + (b ^ 4 * (x - z)) * hE1
    have := (mul_eq_zero.mp h).resolve_right
      (mul_ne_zero (mul_ne_zero hbz1 (pow_ne_zero 2 hbz)) (mul_ne_zero hbx1 (pow_ne_zero 2 hbx)))
    linarith
  refine ⟨hl, hlg, hL, hG, ?_⟩
  refine (vdw_equal_area_iff_common_tangent hB hl hlg hL hG).mpr
    ⟨maxwellVdwEnergy a b RT (b * x) + p * (b * x), ?_⟩
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · exact ⟨by ring, (exist_energy_hasDerivAt hB hl).congr_deriv (by rw [hL])⟩
  · refine ⟨?_, (exist_energy_hasDerivAt hB (hl.trans hlg)).congr_deriv (by rw [hG])⟩
    have e5 : a / (b * z) * (b * z) = a := div_mul_cancel₀ a hbz
    have e6 : a / (b * x) * (b * x) = a := div_mul_cancel₀ a hbx
    have hxz0 : b * x * z ≠ 0 := mul_ne_zero hbx hz0.ne'
    have h : (maxwellVdwEnergy a b RT (b * z) -
        (maxwellVdwEnergy a b RT (b * x) + p * (b * x) - p * (b * z))) * (b * x * z) = 0 := by
      unfold maxwellVdwEnergy
      linear_combination (-RT * b * x * z) * hlog - x * e5 + z * e6 - hE2
    have := (mul_eq_zero.mp h).resolve_right hxz0
    linarith

/-- **Existence of a Maxwell coexistence pair below the critical temperature.** For `a, b > 0`,
`RT > 0` and `27 b RT < 8 a` (`T < T_c = 8a/(27Rb)`), there are volumes `v_l < v_g` and a
pressure `p` forming a Maxwell pair on the van der Waals isotherm. -/
theorem vdw_maxwell_pair_exists {a b RT : ℝ} (hA : 0 < a) (hB : 0 < b) (hRT : 0 < RT)
    (hSub : 27 * b * RT < 8 * a) : ∃ vl vg p, IsVdwMaxwellPair a b RT vl vg p := by
  have ht0 : 0 < b * RT / a := div_pos (mul_pos hB hRT) hA
  have ht1 : b * RT / a < 8 / 27 := by
    rw [div_lt_iff₀ hA]
    linarith
  -- A small parameter with `τ > bRT/a` (near the critical point).
  obtain ⟨y₁, hy₁τ, hy₁⟩ :=
    ((lekTau_tendsto.eventually (lt_mem_nhds ht1)).and self_mem_nhdsWithin).exists
  have hy₁0 : 0 < y₁ := hy₁
  -- A large parameter with `τ < bRT/a` (low temperature).
  obtain ⟨y₂, hy₂⟩ : ∃ y₂ : ℝ, y₂ = y₁ + 1 + 1 / (b * RT / a) := ⟨_, rfl⟩
  have hinv : 0 < 1 / (b * RT / a) := one_div_pos.mpr ht0
  have hy₂1 : 1 < y₂ := by rw [hy₂]; linarith
  have hy₁₂ : y₁ ≤ y₂ := by rw [hy₂]; linarith
  have hτ₂ : lekTau y₂ < b * RT / a := by
    have h1 := lekTau_lt hy₂1
    have h2 : 1 / (y₂ - 1) < b * RT / a := by
      rw [one_div_lt (by linarith : (0 : ℝ) < y₂ - 1) ht0, hy₂]
      linarith
    linarith
  have hcont : ContinuousOn lekTau (Icc y₁ y₂) := fun y hy =>
    (lekTau_continuousAt (lt_of_lt_of_le hy₁0 hy.1)).continuousWithinAt
  have hmem : b * RT / a ∈ Icc (lekTau y₂) (lekTau y₁) := ⟨hτ₂.le, hy₁τ.le⟩
  obtain ⟨y, hyI, hyτ⟩ := intermediate_value_Icc' hy₁₂ hcont hmem
  have hy : 0 < y := lt_of_lt_of_le hy₁0 hyI.1
  -- The reduced volumes at this parameter.
  have hc := lekC_pos hy
  have hm := Real.exp_pos (-y)
  have hn := Real.exp_pos y
  have hX : lekX y = 1 + lekC y * Real.exp (-y) := rfl
  have hZ : lekZ y = 1 + lekC y * Real.exp y := rfl
  have hx1 : 1 < lekX y := by
    have := mul_pos hc hm
    rw [hX]; linarith
  have hxz : lekX y < lekZ y := by
    have hmn' : Real.exp (-y) < Real.exp y := Real.exp_lt_exp.mpr (by linarith)
    have := mul_lt_mul_of_pos_left hmn' hc
    rw [hX, hZ]; linarith
  have hz1 : 1 < lekZ y := hx1.trans hxz
  have hD : lekX y ^ 2 * lekZ y ^ 2 ≠ 0 :=
    (mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)).ne'
  -- Equal pressures.
  have hT0 : lekTau y * (lekX y ^ 2 * lekZ y ^ 2) =
      (lekX y + lekZ y) * (lekX y - 1) * (lekZ y - 1) := by
    unfold lekTau
    exact div_mul_cancel₀ _ hD
  rw [hyτ] at hT0
  have ea : b * RT / a * a = b * RT := div_mul_cancel₀ _ hA.ne'
  have hE1 : RT * b * lekX y ^ 2 * lekZ y ^ 2 =
      a * ((lekX y + lekZ y) * (lekX y - 1) * (lekZ y - 1)) := by
    linear_combination a * hT0 - (lekX y ^ 2 * lekZ y ^ 2) * ea
  -- Lekner's relation.
  have hcg : lekC y * (y * ((Real.exp y + Real.exp (-y)) / 2) -
      (Real.exp y - Real.exp (-y)) / 2) =
      (Real.exp y - Real.exp (-y)) / 2 * ((Real.exp y + Real.exp (-y)) / 2) - y := by
    have h := lekC_mul hy
    rw [Real.cosh_eq, Real.sinh_eq] at h
    exact h
  have hmn : Real.exp (-y) * Real.exp y = 1 := by
    rw [← Real.exp_add]; simp
  have hQ := lekner_Q hmn hcg hX hZ
  -- The coexistence pressure.
  have hbx : 0 < b * lekX y - b := by nlinarith [mul_pos hB (sub_pos.mpr hx1)]
  have hK : (b * lekX y - b) * (b * lekX y) ^ 2 ≠ 0 :=
    mul_ne_zero hbx.ne' (pow_ne_zero 2 (mul_pos hB (by linarith)).ne')
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = (RT * (b * lekX y) ^ 2 - a * (b * lekX y - b)) /
      ((b * lekX y - b) * (b * lekX y) ^ 2) := ⟨_, rfl⟩
  have hp : p * ((b * lekX y - b) * (b * lekX y) ^ 2) =
      RT * (b * lekX y) ^ 2 - a * (b * lekX y - b) := by
    rw [hpdef]
    exact div_mul_cancel₀ _ hK
  have hE2 := e2_of_Q (mul_ne_zero hK hD) hp hE1 hQ
  -- The logarithms of the excess volumes differ by `2y`.
  have hbc : b * lekC y ≠ 0 := (mul_pos hB hc).ne'
  have hlog : Real.log (b * lekZ y - b) - Real.log (b * lekX y - b) = 2 * y := by
    have e1 : b * lekZ y - b = b * lekC y * Real.exp y := by rw [hZ]; ring
    have e2 : b * lekX y - b = b * lekC y * Real.exp (-y) := by rw [hX]; ring
    rw [e1, e2, Real.log_mul hbc hn.ne', Real.log_mul hbc hm.ne', Real.log_exp, Real.log_exp]
    ring
  exact ⟨b * lekX y, b * lekZ y, p, pair_of_xz hB hx1 hxz hp hE1 hlog hE2⟩

end Coelestis.Thermodynamics
