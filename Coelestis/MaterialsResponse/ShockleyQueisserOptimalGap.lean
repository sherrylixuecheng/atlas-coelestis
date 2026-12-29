import Coelestis.MaterialsResponse.ShockleyQueisserInteriorGap

/-!
# MR-15 · Optimal band gap of the detailed-balance curve: envelope theorem and first-order condition

Theory: Shockley–Queisser detailed balance (J. Appl. Phys. 32 (1961) 510,
doi 10.1063/1.1736034). For each band gap the cell is operated at its maximum-power voltage; the
resulting optimal-voltage efficiency `η*(E_g)` is the Shockley–Queisser curve. This module
characterizes the optimal band gap on that curve.

Setting and assumptions (each an explicit hypothesis, the same model as
`ShockleyQueisserInteriorGap`):
* radiative limit, step absorptance at the gap `b`, ideal-diode current
  `gain · N(source, b) − emission · N(cell, b) · (e^u − 1)` with `u` in thermal-voltage units,
  `N(T, b) = ∫_{e > b} e² / (e^{e/T} − 1) de` the full Planck photon-number tail (no spectral
  cutoff) and `n(T, b) = b² / (e^{b/T} − 1)` its spectral density at the gap;
* the source (solar) temperature `source`, the cell temperature `cell`, the prefactors `gain`,
  `emission` and the incident power `incident` are free positive parameters;
* `sqOptimalPower b = sup_{u ≥ 0} P(b, u)` is the optimal-voltage power at gap `b`.

Results.
* `sqOptimalPower_hasDerivAt_gap` (envelope theorem): at every positive gap `g` with
  maximum-power voltage `v` (the root of `(1 + v)e^v = 1 + G/D`), `sqOptimalPower g = P(g, v)` and
  `d sqOptimalPower / dg = v · (−gain · n(source, g) + emission · n(cell, g) · (e^v − 1))`, the
  partial gap derivative at fixed voltage. The voltage term drops out because `∂_u P = 0` at `v`.
* `sq_optimal_efficiency_gap_first_order`: at any positive gap maximizing `η* = sqOptimalPower /
  incident`, the derivative of `η*` vanishes and the band-gap balance
  `gain · n(source, g) = emission · n(cell, g) · (e^v − 1)` holds at the optimal voltage.
* `sq_optimal_gap_characterization`: the curve `η*` attains its maximum over all gaps `b ≥ 0`;
  at a maximizer `g` (with its optimal voltage `v`) either `g = 0` and
  `e^v − 1 ≤ gain·source/(emission·cell)`, or `g > 0`, `η*'(g) = 0` and the band-gap balance holds.
* `sq_gap_balance_unique`: for `source ≠ cell` and a fixed positive voltage, the band-gap balance
  has at most one positive solution, so at fixed voltage the gap derivative of the power vanishes
  at most once on `(0, ∞)`.
* `sq_optimal_gap_unique_of_transversal` (round 2): with the gap discriminant
  `ψ(b) = 1 + G(b)/D(b) − (1 + ρ(b))(1 + log(1 + ρ(b)))`, `ρ = gain·n(source, b)/(emission·n(cell, b))`
  (`sqGapDiscriminant`, built from photon tails and densities only), the slope of `η*` at a positive
  gap has the sign of `ψ`. If `ψ` has a negative derivative at each of its positive zeros
  (transversality, an explicit hypothesis), the curve `η*` has exactly one maximizer on `[0, ∞)`.
* `sq_optimal_gap_unique_equal_temperatures`: for `source = cell`, `ψ < 0` on `(0, ∞)`, so
  transversality holds vacuously and zero gap is the unique, strict maximizer.

Uniqueness for the general class. Whether the maximizer is unique for every positive
`(source, cell, gain, emission)` is not decided here. A numerical scan (report, round 2) found
no parameter set with two local maxima of `η*` and no non-transversal zero of `ψ`, so no
counterexample is offered; the general statement stays owed, and transversality is the explicit
extra hypothesis. Uniqueness proof: a positive maximizer is a zero of `ψ` (first-order condition);
transversality makes `ψ` positive to the left of any positive zero (closed-set supremum argument
plus the intermediate value theorem), so two positive zeros are impossible, and a zero-gap maximizer
next to a positive one is ruled out because `η*` is strictly increasing on `(0, g]` and the zero-gap
power is a right limit of fixed-voltage powers.

Proof sketch. Envelope: `P(b, v) − P(g, v) ≤ η*(b) − η*(g) ≤ P(b, u_b) − P(g, u_b)` with `u_b`
the optimal voltage at `b`; `u_b → v` because the stationarity map `(1 + u)e^u` is strictly
increasing and its right-hand side `1 + G(b)/D(b)` is continuous; both difference quotients tend
to the partial derivative. Uniqueness: the balance is
`h(b) = gain(e^{b/cell} − 1) − emission(e^v − 1)(e^{b/source} − 1) = 0`; `h(0) = 0` and `h'`
has at most one zero, so Rolle's theorem rules out two positive zeros.

Not covered: uniqueness of the maximizer of `η*` without the transversality hypothesis (for
`source ≠ cell`); the numerical optimum (about 1.3 eV, about one third) for the solar spectrum; a geometric derivation
of the prefactors; nonradiative recombination.

Catalogue id: MR-15 (proposals MR-15.5–MR-15.8 in `catalog-draft.toml`). Statement and proof
written by Claude Opus 5.5 medium; imports the MR-15 modules without changing them.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

/-- Optimal-voltage detailed-balance power at band gap `b`: `sup_{u ≥ 0} P(b, u)`. -/
noncomputable def sqOptimalPower (source cell gain emission b : ℝ) : ℝ :=
  sSup ((fun u => sqPower source cell gain emission b u) '' Ici 0)

/-- The stationarity map `(1 + x)e^x` is strictly increasing on `[0, ∞)`. -/
private lemma sqStat_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    (1 + x) * Real.exp x < (1 + y) * Real.exp y :=
  mul_lt_mul'' (by linarith) (Real.exp_lt_exp.mpr hxy) (by linarith) (Real.exp_pos _).le

private lemma sqStat_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (1 + x) * Real.exp x ≤ (1 + y) * Real.exp y :=
  mul_le_mul (by linarith) (Real.exp_le_exp.mpr hxy) (Real.exp_pos _).le (by linarith)

/-- A nonnegative root of the voltage stationarity equation maximizes the power at that gap. -/
private lemma sqPower_le_of_stat (source cell gain emission b v : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission) (hb : 0 ≤ b)
    (hv : 0 ≤ v)
    (hStat : (1 + v) * Real.exp v =
      1 + gain * sqPhotonTail source b / (emission * sqPhotonTail cell b)) :
    ∀ u : ℝ, 0 ≤ u → sqPower source cell gain emission b u ≤
      sqPower source cell gain emission b v := by
  have hG : 0 < gain * sqPhotonTail source b := mul_pos hg ((sq_tail_properties hs).2.2 b hb)
  have hD : 0 < emission * sqPhotonTail cell b := mul_pos he ((sq_tail_properties hc).2.2 b hb)
  obtain ⟨w, hw, -, hwStat, -, hwMax⟩ := radiative_diode_optimum _ _ hG hD
  have hwv : w = v := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (sqStat_lt hw.le hlt).ne (hwStat.trans hStat.symm)
    · exact (sqStat_lt hv hlt).ne (hStat.trans hwStat.symm)
  subst hwv
  intro u hu
  rcases eq_or_ne u w with rfl | hne
  · exact le_rfl
  · exact (hwMax u hu hne).le

/-- At a nonnegative gap the optimal-voltage power is the power at the stationary voltage. -/
private lemma sqOptimalPower_eq (source cell gain emission b v : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission) (hb : 0 ≤ b)
    (hv : 0 ≤ v)
    (hStat : (1 + v) * Real.exp v =
      1 + gain * sqPhotonTail source b / (emission * sqPhotonTail cell b)) :
    sqOptimalPower source cell gain emission b = sqPower source cell gain emission b v := by
  have hMax := sqPower_le_of_stat source cell gain emission b v hs hc hg he hb hv hStat
  refine IsGreatest.csSup_eq ⟨⟨v, hv, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hMax u hu

/-- Every nonnegative gap has a positive stationary voltage. -/
private lemma sq_stat_exists (source cell gain emission b : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission) (hb : 0 ≤ b) :
    ∃ v : ℝ, 0 < v ∧ (1 + v) * Real.exp v =
      1 + gain * sqPhotonTail source b / (emission * sqPhotonTail cell b) := by
  have hG : 0 < gain * sqPhotonTail source b := mul_pos hg ((sq_tail_properties hs).2.2 b hb)
  have hD : 0 < emission * sqPhotonTail cell b := mul_pos he ((sq_tail_properties hc).2.2 b hb)
  obtain ⟨w, hw, -, hwStat, -⟩ := radiative_diode_optimum _ _ hG hD
  exact ⟨w, hw, hwStat⟩

/-- A root of the stationarity equation at a nonnegative gap is positive. -/
private lemma sq_stat_pos (source cell gain emission b v : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission) (hb : 0 ≤ b)
    (hv : 0 ≤ v)
    (hStat : (1 + v) * Real.exp v =
      1 + gain * sqPhotonTail source b / (emission * sqPhotonTail cell b)) : 0 < v := by
  have hG : 0 < gain * sqPhotonTail source b := mul_pos hg ((sq_tail_properties hs).2.2 b hb)
  have hD : 0 < emission * sqPhotonTail cell b := mul_pos he ((sq_tail_properties hc).2.2 b hb)
  rcases hv.eq_or_lt with h0 | hpos
  · subst h0
    have hq : 0 < gain * sqPhotonTail source b / (emission * sqPhotonTail cell b) :=
      div_pos hG hD
    rw [Real.exp_zero] at hStat
    linarith
  · exact hpos

/-- **Envelope theorem for the band gap (MR-15).** At a positive gap `g` whose maximum-power
voltage is `v`, the optimal-voltage power equals `P(g, v)` and its gap derivative equals the
fixed-voltage partial derivative `v · (−gain · n(source, g) + emission · n(cell, g) · (e^v − 1))`. -/
theorem sqOptimalPower_hasDerivAt_gap (source cell gain emission g v : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hGap : 0 < g) (hVoltage : 0 ≤ v)
    (hStat : (1 + v) * Real.exp v =
      1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g)) :
    sqOptimalPower source cell gain emission g = sqPower source cell gain emission g v ∧
      HasDerivAt (sqOptimalPower source cell gain emission)
        (v * (-gain * planckPhotonSpectrum source g +
          emission * planckPhotonSpectrum cell g * (Real.exp v - 1))) g := by
  set P := fun b u => sqPower source cell gain emission b u with hPdef
  set F := sqOptimalPower source cell gain emission with hFdef
  set L := v * (-gain * planckPhotonSpectrum source g +
    emission * planckPhotonSpectrum cell g * (Real.exp v - 1)) with hLdef
  set r := fun b : ℝ => 1 + gain * sqPhotonTail source b / (emission * sqPhotonTail cell b)
    with hrdef
  have hFg : F g = P g v :=
    sqOptimalPower_eq source cell gain emission g v hSource hCell hGain hEmission hGap.le
      hVoltage hStat
  refine ⟨hFg, ?_⟩
  -- A stationary voltage at every nonnegative gap.
  have hex : ∀ b : ℝ, ∃ u : ℝ, 0 ≤ b → 0 ≤ u ∧ (1 + u) * Real.exp u = r b := by
    intro b
    by_cases hb : 0 ≤ b
    · obtain ⟨u, hu, hus⟩ := sq_stat_exists source cell gain emission b hSource hCell hGain
        hEmission hb
      exact ⟨u, fun _ => ⟨hu.le, hus⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose U hU using hex
  -- The derivatives of the two photon tails at `g`.
  have hNs := planckPhotonTail_hasDerivAt_twoSided source g hSource hGap
  have hNc := planckPhotonTail_hasDerivAt_twoSided cell g hCell hGap
  -- Continuity of the stationarity right-hand side at `g`.
  have hDg : emission * sqPhotonTail cell g ≠ 0 :=
    (mul_pos hEmission ((sq_tail_properties hCell).2.2 g hGap.le)).ne'
  have hr : Tendsto r (𝓝 g) (𝓝 (r g)) :=
    (continuousAt_const.add ((continuousAt_const.mul hNs.continuousAt).div
      (continuousAt_const.mul hNc.continuousAt) hDg)).tendsto
  have hrg : r g = (1 + v) * Real.exp v := hStat.symm
  have hpos : ∀ᶠ b in 𝓝 g, 0 < b := eventually_gt_nhds hGap
  -- The optimal voltage is continuous at `g`.
  have hUlim : Tendsto U (𝓝 g) (𝓝 v) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hup : ∀ᶠ b in 𝓝 g, r b < (1 + (v + ε)) * Real.exp (v + ε) :=
      hr.eventually (eventually_lt_nhds (by rw [hrg]; exact sqStat_lt hVoltage (by linarith)))
    have hlow : ∀ᶠ b in 𝓝 g, v - ε < 0 ∨ (1 + (v - ε)) * Real.exp (v - ε) < r b := by
      rcases lt_or_ge (v - ε) 0 with h | h
      · exact Eventually.of_forall fun _ => Or.inl h
      · have hev : ∀ᶠ b in 𝓝 g, (1 + (v - ε)) * Real.exp (v - ε) < r b :=
          hr.eventually (eventually_gt_nhds (by rw [hrg]; exact sqStat_lt h (by linarith)))
        exact hev.mono fun _ hb => Or.inr hb
    filter_upwards [hup, hlow, hpos] with b hbup hblow hb
    obtain ⟨hUb, hUs⟩ := hU b hb.le
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · by_contra hcon
      have hcon' := not_lt.mp hcon
      have := sqStat_le (x := v + ε) (y := U b) (by linarith) (by linarith)
      linarith
    · by_contra hcon
      have hcon' := not_lt.mp hcon
      rcases hblow with h | h
      · linarith
      · have := sqStat_le (x := U b) (y := v - ε) hUb (by linarith)
        linarith
  -- Sandwich of the numerators.
  have hLowNum : ∀ b, 0 ≤ b → P b v - P g v ≤ F b - F g := by
    intro b hb
    obtain ⟨hUb, hUs⟩ := hU b hb
    have hFb : F b = P b (U b) :=
      sqOptimalPower_eq source cell gain emission b (U b) hSource hCell hGain hEmission hb hUb hUs
    have := sqPower_le_of_stat source cell gain emission b (U b) hSource hCell hGain hEmission hb
      hUb hUs v hVoltage
    rw [hFb, hFg]
    linarith
  have hUpNum : ∀ b, 0 ≤ b → F b - F g ≤ P b (U b) - P g (U b) := by
    intro b hb
    obtain ⟨hUb, hUs⟩ := hU b hb
    have hFb : F b = P b (U b) :=
      sqOptimalPower_eq source cell gain emission b (U b) hSource hCell hGain hEmission hb hUb hUs
    have := sqPower_le_of_stat source cell gain emission g v hSource hCell hGain hEmission
      hGap.le hVoltage hStat (U b) hUb
    rw [hFb, hFg]
    linarith
  -- Limits of the two difference quotients.
  have hLowLim : Tendsto (fun b => (P b v - P g v) / (b - g)) (𝓝[≠] g) (𝓝 L) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp
      (sqPower_hasDerivAt_gap_twoSided source cell gain emission g v hSource hCell hGap))
    refine h.congr fun b => ?_
    rw [slope_def_field]
  have hUpLim : Tendsto (fun b => (P b (U b) - P g (U b)) / (b - g)) (𝓝[≠] g) (𝓝 L) := by
    have hSs := hasDerivAt_iff_tendsto_slope.mp hNs
    have hSc := hasDerivAt_iff_tendsto_slope.mp hNc
    have hU' : Tendsto U (𝓝[≠] g) (𝓝 v) := hUlim.mono_left nhdsWithin_le_nhds
    have hE : Tendsto (fun b => Real.exp (U b) - 1) (𝓝[≠] g) (𝓝 (Real.exp v - 1)) :=
      ((Real.continuous_exp.tendsto v).comp hU').sub_const 1
    have hlim := hU'.mul ((hSs.const_mul gain).sub
      ((hE.const_mul emission).mul hSc))
    have hL : v * (gain * -planckPhotonSpectrum source g -
        emission * (Real.exp v - 1) * -planckPhotonSpectrum cell g) = L := by
      rw [hLdef]; ring
    rw [hL] at hlim
    refine hlim.congr fun b => ?_
    simp only [hPdef, sqPower, slope_def_field]
    ring
  -- Squeeze the slope of `F`.
  rw [hasDerivAt_iff_tendsto_slope]
  have hposW : ∀ᶠ b in 𝓝[≠] g, 0 < b := hpos.filter_mono nhdsWithin_le_nhds
  have hmin := hLowLim.min hUpLim
  have hmax := hLowLim.max hUpLim
  rw [min_self] at hmin
  rw [max_self] at hmax
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
  · filter_upwards [hposW, self_mem_nhdsWithin] with b hb hne
    rw [slope_def_field]
    have h1 := hLowNum b hb.le
    have h2 := hUpNum b hb.le
    rcases lt_or_gt_of_ne (hne : b ≠ g) with hlt | hgt
    · have hd : b - g ≤ 0 := by linarith
      exact min_le_of_right_le (div_le_div_of_nonpos_of_le hd h2)
    · have hd : 0 ≤ b - g := by linarith
      exact min_le_of_left_le (div_le_div_of_nonneg_right h1 hd)
  · filter_upwards [hposW, self_mem_nhdsWithin] with b hb hne
    rw [slope_def_field]
    have h1 := hLowNum b hb.le
    have h2 := hUpNum b hb.le
    rcases lt_or_gt_of_ne (hne : b ≠ g) with hlt | hgt
    · have hd : b - g ≤ 0 := by linarith
      exact le_max_of_le_left (div_le_div_of_nonpos_of_le hd h1)
    · have hd : 0 ≤ b - g := by linarith
      exact le_max_of_le_right (div_le_div_of_nonneg_right h2 hd)

/-- **First-order condition at an optimal band gap.** If a positive gap `g`, with maximum-power
voltage `v`, maximizes the optimal-voltage efficiency over all gaps `b ≥ 0`, then that
efficiency has derivative zero at `g` and the band-gap balance holds at `v`. -/
theorem sq_optimal_efficiency_gap_first_order (source cell gain emission incident g v : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hIncident : 0 < incident) (hGap : 0 < g) (hVoltage : 0 ≤ v)
    (hStat : (1 + v) * Real.exp v =
      1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g))
    (hMax : ∀ b : ℝ, 0 ≤ b →
      sqOptimalPower source cell gain emission b / incident ≤
        sqOptimalPower source cell gain emission g / incident) :
    HasDerivAt (fun b => sqOptimalPower source cell gain emission b / incident) 0 g ∧
      gain * planckPhotonSpectrum source g =
        emission * planckPhotonSpectrum cell g * (Real.exp v - 1) := by
  obtain ⟨-, hDeriv⟩ := sqOptimalPower_hasDerivAt_gap source cell gain emission g v
    hSource hCell hGain hEmission hGap hVoltage hStat
  have hD := hDeriv.div_const incident
  have hLocal : IsLocalMax (fun b => sqOptimalPower source cell gain emission b / incident) g := by
    filter_upwards [eventually_gt_nhds hGap] with b hb
    exact hMax b hb.le
  have hZero := hLocal.hasDerivAt_eq_zero hD
  have hInner : v * (-gain * planckPhotonSpectrum source g +
      emission * planckPhotonSpectrum cell g * (Real.exp v - 1)) = 0 := by
    rcases div_eq_zero_iff.mp hZero with h | h
    · exact h
    · exact absurd h hIncident.ne'
  have hv := sq_stat_pos source cell gain emission g v hSource hCell hGain hEmission hGap.le
    hVoltage hStat
  have hIn := (mul_eq_zero.mp hInner).resolve_left hv.ne'
  exact ⟨hZero ▸ hD, by linarith⟩

/-- **Characterization of the optimal band gap (MR-15).** For positive temperatures, prefactors
and incident power, the optimal-voltage efficiency `b ↦ sqOptimalPower b / incident` attains its
maximum over all gaps `b ≥ 0`. At a maximizer `g`, with maximum-power voltage `v`, the efficiency
equals the joint optimum `P(g, v)/incident`, and either `g = 0` with
`e^v − 1 ≤ gain·source/(emission·cell)`, or `g > 0`, the efficiency has derivative zero at `g`
(envelope theorem) and the band-gap balance `gain · n(source, g) = emission · n(cell, g) · (e^v − 1)`
holds. -/
theorem sq_optimal_gap_characterization (source cell gain emission incident : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hIncident : 0 < incident) :
    ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧
      (1 + v) * Real.exp v =
        1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g) ∧
      sqOptimalPower source cell gain emission g = sqPower source cell gain emission g v ∧
      (∀ b : ℝ, 0 ≤ b →
        sqOptimalPower source cell gain emission b / incident ≤
          sqOptimalPower source cell gain emission g / incident) ∧
      ((g = 0 ∧ Real.exp v - 1 ≤ gain * source / (emission * cell)) ∨
        (0 < g ∧
          HasDerivAt (fun b => sqOptimalPower source cell gain emission b / incident) 0 g ∧
          gain * planckPhotonSpectrum source g =
            emission * planckPhotonSpectrum cell g * (Real.exp v - 1))) := by
  obtain ⟨g, v, hg0, hv, hStat, -, hGlobal, hBranch⟩ :=
    sq_global_efficiency_maximum_characterization source cell gain emission incident
      hSource hCell hGain hEmission hIncident
  have hFg := sqOptimalPower_eq source cell gain emission g v hSource hCell hGain hEmission hg0
    hv.le hStat
  have hMax : ∀ b : ℝ, 0 ≤ b →
      sqOptimalPower source cell gain emission b / incident ≤
        sqOptimalPower source cell gain emission g / incident := by
    intro b hb
    obtain ⟨u, hu, hus⟩ := sq_stat_exists source cell gain emission b hSource hCell hGain
      hEmission hb
    rw [sqOptimalPower_eq source cell gain emission b u hSource hCell hGain hEmission hb hu.le hus,
      hFg]
    exact hGlobal b u hb hu.le
  refine ⟨g, v, hg0, hv, hStat, hFg, hMax, ?_⟩
  rcases hBranch with h | ⟨hgpos, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨hgpos, sq_optimal_efficiency_gap_first_order source cell gain emission incident
      g v hSource hCell hGain hEmission hIncident hgpos hv.le hStat hMax⟩

/-- The band-gap balance at a positive gap, in exponential form. -/
private lemma sq_balance_iff_exp (source cell gain k b : ℝ) (hs : 0 < source) (hc : 0 < cell)
    (hb : 0 < b) :
    gain * planckPhotonSpectrum source b = k * planckPhotonSpectrum cell b ↔
      gain * (Real.exp (b / cell) - 1) - k * (Real.exp (b / source) - 1) = 0 := by
  have hds : 0 < Real.exp (b / source) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hb hs))
  have hdc : 0 < Real.exp (b / cell) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hb hc))
  have hb2 : 0 < b ^ 2 := by positivity
  unfold planckPhotonSpectrum
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hds.ne' hdc.ne', sub_eq_zero]
  constructor
  · intro h
    have h' : b ^ 2 * (gain * (Real.exp (b / cell) - 1)) =
        b ^ 2 * (k * (Real.exp (b / source) - 1)) := by linarith
    exact mul_left_cancel₀ hb2.ne' h'
  · intro h
    rw [mul_assoc, mul_comm (b ^ 2), ← mul_assoc, h]
    ring

/-- **Uniqueness of the band-gap balance at fixed voltage (MR-15).** For distinct source and
cell temperatures and a fixed positive voltage `v`, at most one positive gap satisfies the
band-gap balance `gain · n(source, b) = emission · n(cell, b) · (e^v − 1)`. -/
theorem sq_gap_balance_unique (source cell gain emission v g₁ g₂ : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hTemperatures : source ≠ cell) (hVoltage : 0 < v) (hGap₁ : 0 < g₁) (hGap₂ : 0 < g₂)
    (hBalance₁ : gain * planckPhotonSpectrum source g₁ =
      emission * planckPhotonSpectrum cell g₁ * (Real.exp v - 1))
    (hBalance₂ : gain * planckPhotonSpectrum source g₂ =
      emission * planckPhotonSpectrum cell g₂ * (Real.exp v - 1)) :
    g₁ = g₂ := by
  set k := emission * (Real.exp v - 1) with hkdef
  have hk : 0 < k := mul_pos hEmission (sub_pos.mpr (Real.one_lt_exp_iff.mpr hVoltage))
  set h : ℝ → ℝ := fun b => gain * (Real.exp (b / cell) - 1) - k * (Real.exp (b / source) - 1)
    with hhdef
  set h' : ℝ → ℝ := fun b => gain / cell * Real.exp (b / cell) -
    k / source * Real.exp (b / source) with hh'def
  have hderiv : ∀ x, HasDerivAt h (h' x) x := by
    intro x
    have hc := (((hasDerivAt_id x).div_const cell).exp.sub_const 1).const_mul gain
    have hs := (((hasDerivAt_id x).div_const source).exp.sub_const 1).const_mul k
    refine (hc.sub hs).congr_deriv ?_
    simp only [hh'def, id]
    ring
  have hcont : Continuous h := by
    simp only [hhdef]; fun_prop
  have hzero : ∀ b, 0 < b → gain * planckPhotonSpectrum source b =
      emission * planckPhotonSpectrum cell b * (Real.exp v - 1) → h b = 0 := by
    intro b hb hbal
    have hbal' : gain * planckPhotonSpectrum source b = k * planckPhotonSpectrum cell b := by
      rw [hbal, hkdef]; ring
    exact (sq_balance_iff_exp source cell gain k b hSource hCell hb).mp hbal'
  have h0 : h 0 = 0 := by simp [hhdef]
  -- `h'` vanishes at most once.
  have hcrit : ∀ c₁ c₂, h' c₁ = 0 → h' c₂ = 0 → c₁ = c₂ := by
    intro c₁ c₂ hc₁ hc₂
    have e₁ : gain / cell * Real.exp (c₁ / cell) = k / source * Real.exp (c₁ / source) := by
      simp only [hh'def] at hc₁; linarith
    have e₂ : gain / cell * Real.exp (c₂ / cell) = k / source * Real.exp (c₂ / source) := by
      simp only [hh'def] at hc₂; linarith
    have hA : 0 < gain / cell := div_pos hGain hCell
    have hB : 0 < k / source := div_pos hk hSource
    have hcross : Real.exp (c₁ / cell + c₂ / source) = Real.exp (c₂ / cell + c₁ / source) := by
      have hm : gain / cell * (k / source) * Real.exp (c₁ / cell + c₂ / source) =
          gain / cell * (k / source) * Real.exp (c₂ / cell + c₁ / source) := by
        rw [Real.exp_add, Real.exp_add]
        calc gain / cell * (k / source) * (Real.exp (c₁ / cell) * Real.exp (c₂ / source))
            = (gain / cell * Real.exp (c₁ / cell)) * (k / source * Real.exp (c₂ / source)) := by
              ring
          _ = (k / source * Real.exp (c₁ / source)) * (gain / cell * Real.exp (c₂ / cell)) := by
              rw [e₁, e₂]
          _ = gain / cell * (k / source) * (Real.exp (c₂ / cell) * Real.exp (c₁ / source)) := by
              ring
      exact mul_left_cancel₀ (mul_pos hA hB).ne' hm
    have hlin := Real.exp_injective hcross
    have hdiff : (c₁ - c₂) * (cell⁻¹ - source⁻¹) = 0 := by
      have : c₁ / cell + c₂ / source - (c₂ / cell + c₁ / source) = 0 := by linarith
      rw [← this]; ring
    have hne : cell⁻¹ - source⁻¹ ≠ 0 := by
      intro hzero
      apply hTemperatures
      have := sub_eq_zero.mp hzero
      exact (inv_inj.mp this).symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)
  -- Two distinct positive zeros of `h` together with `h 0 = 0` would give two critical points.
  have hz₁ := hzero g₁ hGap₁ hBalance₁
  have hz₂ := hzero g₂ hGap₂ hBalance₂
  have key : ∀ a b, 0 < a → a < b → h a = 0 → h b = 0 → False := by
    intro a b ha hab hza hzb
    obtain ⟨c₁, hc₁, hc₁0⟩ := exists_hasDerivAt_eq_zero ha hcont.continuousOn
      (h0.trans hza.symm) (fun x _ => hderiv x)
    obtain ⟨c₂, hc₂, hc₂0⟩ := exists_hasDerivAt_eq_zero hab hcont.continuousOn
      (hza.trans hzb.symm) (fun x _ => hderiv x)
    have := hcrit c₁ c₂ hc₁0 hc₂0
    linarith [hc₁.2, hc₂.1]
  rcases lt_trichotomy g₁ g₂ with hlt | heq | hgt
  · exact (key g₁ g₂ hGap₁ hlt hz₁ hz₂).elim
  · exact heq
  · exact (key g₂ g₁ hGap₂ hgt hz₂ hz₁).elim

/-! ## Uniqueness of the optimal band gap (round 2)

Sign of the curve's slope. With `Q = G/D` the generation-to-dark ratio, `ρ = gain·n(source, b) /
(emission·n(cell, b))` the spectral ratio at the gap and `F(y) = (1 + y)(1 + log(1 + y))`, the
discriminant `ψ = 1 + Q − F(ρ)` equals `F(w) − F(ρ)` with `w = e^v − 1`, `v` the maximum-power
voltage, while the envelope slope is `v · emission · n(cell, b) · (w − ρ)`. As `F` is strictly
increasing, the slope of `η*` has the sign of `ψ`. -/

/-- Spectral ratio `gain · n(source, b) / (emission · n(cell, b))` at the gap. -/
noncomputable def sqSpectralRatio (source cell gain emission b : ℝ) : ℝ :=
  gain * planckPhotonSpectrum source b / (emission * planckPhotonSpectrum cell b)

/-- Gap discriminant `ψ(b) = 1 + G(b)/D(b) − (1 + ρ(b))(1 + log(1 + ρ(b)))`: at a positive gap
the slope of the Shockley–Queisser curve has the sign of `ψ(b)`. Built from the photon tails and
spectral densities only; the maximum-power voltage does not enter. -/
noncomputable def sqGapDiscriminant (source cell gain emission b : ℝ) : ℝ :=
  1 + gain * sqPhotonTail source b / (emission * sqPhotonTail cell b) -
    (1 + sqSpectralRatio source cell gain emission b) *
      (1 + Real.log (1 + sqSpectralRatio source cell gain emission b))

private lemma planckPhotonSpectrum_pos' {T b : ℝ} (hT : 0 < T) (hb : 0 < b) :
    0 < planckPhotonSpectrum T b := by
  unfold planckPhotonSpectrum
  have hd : 0 < Real.exp (b / T) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hb hT))
  positivity

private lemma sqF_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    (1 + x) * (1 + Real.log (1 + x)) < (1 + y) * (1 + Real.log (1 + y)) := by
  have hly : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith)
  have hl : Real.log (1 + x) ≤ Real.log (1 + y) := Real.log_le_log (by linarith) (by linarith)
  have h1 : (1 + x) * (1 + Real.log (1 + x)) ≤ (1 + x) * (1 + Real.log (1 + y)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : (1 + x) * (1 + Real.log (1 + y)) < (1 + y) * (1 + Real.log (1 + y)) :=
    mul_lt_mul_of_pos_right (by linarith) (by linarith)
  linarith

/-- At a positive gap with maximum-power voltage `v`, the discriminant is `F(e^v − 1) − F(ρ)` and the
envelope slope is `v · emission · n(cell, b) · ((e^v − 1) − ρ)`. -/
private lemma sq_discriminant_slope (source cell gain emission b v : ℝ)
    (hc : 0 < cell) (he : 0 < emission) (hb : 0 < b)
    (hStat : (1 + v) * Real.exp v =
      1 + gain * sqPhotonTail source b / (emission * sqPhotonTail cell b)) :
    sqGapDiscriminant source cell gain emission b =
        (1 + (Real.exp v - 1)) * (1 + Real.log (1 + (Real.exp v - 1))) -
          (1 + sqSpectralRatio source cell gain emission b) *
            (1 + Real.log (1 + sqSpectralRatio source cell gain emission b)) ∧
      v * (-gain * planckPhotonSpectrum source b +
          emission * planckPhotonSpectrum cell b * (Real.exp v - 1)) =
        v * (emission * planckPhotonSpectrum cell b) *
          ((Real.exp v - 1) - sqSpectralRatio source cell gain emission b) := by
  have hnc := planckPhotonSpectrum_pos' hc hb
  have hden : 0 < emission * planckPhotonSpectrum cell b := mul_pos he hnc
  refine ⟨?_, ?_⟩
  · have hw : 1 + (Real.exp v - 1) = Real.exp v := by ring
    rw [hw, Real.log_exp, sqGapDiscriminant, ← hStat]
    ring
  · have hne := hnc.ne'
    have hee := he.ne'
    unfold sqSpectralRatio
    field_simp
    ring

/-- The slope of the curve has the sign of the discriminant (positive gap, maximum-power voltage
`v > 0`). -/
private lemma sq_slope_sign (source cell gain emission b v : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission) (hb : 0 < b)
    (hv : 0 < v)
    (hStat : (1 + v) * Real.exp v =
      1 + gain * sqPhotonTail source b / (emission * sqPhotonTail cell b)) :
    (0 < sqGapDiscriminant source cell gain emission b →
        0 < v * (-gain * planckPhotonSpectrum source b +
          emission * planckPhotonSpectrum cell b * (Real.exp v - 1))) ∧
      (sqGapDiscriminant source cell gain emission b < 0 →
        v * (-gain * planckPhotonSpectrum source b +
          emission * planckPhotonSpectrum cell b * (Real.exp v - 1)) < 0) ∧
      (v * (-gain * planckPhotonSpectrum source b +
          emission * planckPhotonSpectrum cell b * (Real.exp v - 1)) = 0 →
        sqGapDiscriminant source cell gain emission b = 0) := by
  obtain ⟨hψ, hD⟩ := sq_discriminant_slope source cell gain emission b v hc he hb hStat
  have hnc := planckPhotonSpectrum_pos' hc hb
  have hns := planckPhotonSpectrum_pos' hs hb
  have hfac : 0 < v * (emission * planckPhotonSpectrum cell b) := mul_pos hv (mul_pos he hnc)
  have hρ : 0 < sqSpectralRatio source cell gain emission b := by
    unfold sqSpectralRatio; exact div_pos (mul_pos hg hns) (mul_pos he hnc)
  have hw : 0 < Real.exp v - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hv)
  set ρ := sqSpectralRatio source cell gain emission b
  set w := Real.exp v - 1
  rw [hψ, hD]
  refine ⟨fun hpos => ?_, fun hneg => ?_, fun hzero => ?_⟩
  · apply mul_pos hfac
    by_contra hle
    rw [not_lt] at hle
    rcases (sub_nonpos.mp hle).lt_or_eq with hlt | heq
    · linarith [sqF_lt hw.le hlt]
    · rw [heq] at hpos; linarith
  · apply mul_neg_of_pos_of_neg hfac
    by_contra hle
    rw [not_lt] at hle
    rcases (sub_nonneg.mp hle).lt_or_eq with hlt | heq
    · linarith [sqF_lt hρ.le hlt]
    · rw [heq] at hneg; linarith
  · have h0 := (mul_eq_zero.mp hzero).resolve_left hfac.ne'
    rw [sub_eq_zero.mp h0]
    ring

/-- The discriminant is continuous at every positive gap. -/
private lemma sqGapDiscriminant_continuousAt (source cell gain emission b : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission) (hb : 0 < b) :
    ContinuousAt (sqGapDiscriminant source cell gain emission) b := by
  have hplanck : ∀ T : ℝ, 0 < T → ContinuousAt (planckPhotonSpectrum T) b := by
    intro T hT
    have hden : Real.exp (b / T) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hb hT))).ne'
    have hnum : ContinuousAt (fun x : ℝ => x ^ 2) b := (continuous_pow 2).continuousAt
    have hexp : ContinuousAt (fun x : ℝ => Real.exp (x / T) - 1) b :=
      ((Real.continuous_exp.comp (continuous_id.div_const T)).sub continuous_const).continuousAt
    exact hnum.div hexp hden
  have hNs := (planckPhotonTail_hasDerivAt_twoSided source b hs hb).continuousAt
  have hNc := (planckPhotonTail_hasDerivAt_twoSided cell b hc hb).continuousAt
  have hDc : emission * sqPhotonTail cell b ≠ 0 :=
    (mul_pos he ((sq_tail_properties hc).2.2 b hb.le)).ne'
  have hnc : emission * planckPhotonSpectrum cell b ≠ 0 :=
    (mul_pos he (planckPhotonSpectrum_pos' hc hb)).ne'
  have hρ : ContinuousAt (sqSpectralRatio source cell gain emission) b := by
    unfold sqSpectralRatio
    exact ((hplanck source hs).const_mul gain).div ((hplanck cell hc).const_mul emission) hnc
  have hρpos : 0 < sqSpectralRatio source cell gain emission b := by
    unfold sqSpectralRatio
    exact div_pos (mul_pos hg (planckPhotonSpectrum_pos' hs hb))
      (mul_pos he (planckPhotonSpectrum_pos' hc hb))
  have h1ρ : ContinuousAt (fun x => 1 + sqSpectralRatio source cell gain emission x) b :=
    continuousAt_const.add hρ
  have hlog : ContinuousAt (fun x => Real.log (1 + sqSpectralRatio source cell gain emission x)) b :=
    h1ρ.log (ne_of_gt (by show (0 : ℝ) < 1 + sqSpectralRatio source cell gain emission b; linarith))
  have hQ : ContinuousAt (fun x => gain * sqPhotonTail source x / (emission * sqPhotonTail cell x)) b :=
    (hNs.const_mul gain).div (hNc.const_mul emission) hDc
  exact (continuousAt_const.add hQ).sub (h1ρ.mul (continuousAt_const.add hlog))

/-- A continuous function on `(0, ∞)` whose derivative is negative at each of its positive zeros is
positive to the left of any positive zero. -/
private lemma pos_left_of_transversal_zero (ψ : ℝ → ℝ)
    (hcont : ∀ x : ℝ, 0 < x → ContinuousAt ψ x)
    (htrans : ∀ x : ℝ, 0 < x → ψ x = 0 → ∃ d : ℝ, d < 0 ∧ HasDerivAt ψ d x)
    (z : ℝ) (hz : 0 < z) (hz0 : ψ z = 0) : ∀ c : ℝ, 0 < c → c < z → 0 < ψ c := by
  intro c hc hcz
  -- `ψ` is positive just left of `z`.
  obtain ⟨d, hd, hderiv⟩ := htrans z hz hz0
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ • (ψ (z + t) - ψ z) < 0 :=
    hderiv.tendsto_slope_zero_left.eventually (gt_mem_nhds hd)
  obtain ⟨t, ht, htI⟩ := (hev.and (Ioo_mem_nhdsLT (by linarith : c - z < 0))).exists
  rw [hz0, sub_zero, smul_eq_mul] at ht
  set a := z + t with ha
  have hca : c < a := by rw [ha]; linarith [htI.1]
  have haz : a < z := by rw [ha]; linarith [htI.2]
  have hψa : 0 < ψ a := by
    have htneg : t < 0 := htI.2
    have := mul_pos_of_neg_of_neg htneg ht
    rwa [← mul_assoc, mul_inv_cancel₀ htneg.ne, one_mul] at this
  by_contra hle
  rw [not_lt] at hle
  have hcontOn : ContinuousOn ψ (Icc c a) := fun x hx =>
    (hcont x (lt_of_lt_of_le hc hx.1)).continuousWithinAt
  set Z := Icc c a ∩ ψ ⁻¹' {0} with hZ
  have hZclosed : IsClosed Z :=
    hcontOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨x₀, hx₀, hx₀0⟩ := intermediate_value_Icc hca.le hcontOn ⟨hle, hψa.le⟩
  have hZne : Z.Nonempty := ⟨x₀, hx₀, hx₀0⟩
  have hZbdd : BddAbove Z := ⟨a, fun x hx => hx.1.2⟩
  set m := sSup Z with hm
  have hmZ : m ∈ Z := hZclosed.csSup_mem hZne hZbdd
  have hm0 : ψ m = 0 := hmZ.2
  have hma : m < a := by
    rcases hmZ.1.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hm0; linarith
  have hmpos : 0 < m := lt_of_lt_of_le hc hmZ.1.1
  obtain ⟨d', hd', hderiv'⟩ := htrans m hmpos hm0
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (ψ (m + t) - ψ m) < 0 :=
    hderiv'.tendsto_slope_zero_right.eventually (gt_mem_nhds hd')
  obtain ⟨s, hs, hsI⟩ := (hev'.and (Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < a - m))).exists
  rw [hm0, sub_zero, smul_eq_mul] at hs
  have hspos : 0 < s := hsI.1
  have hψy : ψ (m + s) < 0 := by
    have := mul_neg_of_pos_of_neg hspos hs
    rwa [← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul] at this
  have hya : m + s ≤ a := by linarith [hsI.2]
  have hcontOn' : ContinuousOn ψ (Icc (m + s) a) :=
    hcontOn.mono (Icc_subset_Icc (by linarith [hmZ.1.1]) le_rfl)
  obtain ⟨x₁, hx₁, hx₁0⟩ := intermediate_value_Icc hya hcontOn' ⟨hψy.le, hψa.le⟩
  have hx₁Z : x₁ ∈ Z := ⟨⟨by linarith [hmZ.1.1, hx₁.1], hx₁.2⟩, hx₁0⟩
  have := le_csSup hZbdd hx₁Z
  linarith [hx₁.1]

/-- At every positive gap the optimal-voltage power has the envelope derivative at its
maximum-power voltage. -/
private lemma sqOptimalPower_slope_exists (source cell gain emission b : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission) (hb : 0 < b) :
    ∃ v : ℝ, 0 < v ∧ (1 + v) * Real.exp v =
        1 + gain * sqPhotonTail source b / (emission * sqPhotonTail cell b) ∧
      HasDerivAt (sqOptimalPower source cell gain emission)
        (v * (-gain * planckPhotonSpectrum source b +
          emission * planckPhotonSpectrum cell b * (Real.exp v - 1))) b := by
  obtain ⟨v, hv, hStat⟩ := sq_stat_exists source cell gain emission b hs hc hg he hb.le
  exact ⟨v, hv, hStat, (sqOptimalPower_hasDerivAt_gap source cell gain emission b v hs hc hg he hb
    hv.le hStat).2⟩

/-- **Uniqueness of the optimal band gap under transversality (MR-15).** Suppose that at every
positive zero of the gap discriminant `ψ` (`sqGapDiscriminant`, built from the photon tails and
spectral densities alone) `ψ` has a negative derivative. Then the Shockley–Queisser curve
`b ↦ sqOptimalPower b / incident` has exactly one maximizer on `[0, ∞)`. -/
theorem sq_optimal_gap_unique_of_transversal (source cell gain emission incident : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hIncident : 0 < incident)
    (hTransversal : ∀ b : ℝ, 0 < b → sqGapDiscriminant source cell gain emission b = 0 →
      ∃ d : ℝ, d < 0 ∧ HasDerivAt (sqGapDiscriminant source cell gain emission) d b) :
    ∃! g : ℝ, 0 ≤ g ∧ ∀ b : ℝ, 0 ≤ b →
      sqOptimalPower source cell gain emission b / incident ≤
        sqOptimalPower source cell gain emission g / incident := by
  set F := sqOptimalPower source cell gain emission with hFdef
  set ψ := sqGapDiscriminant source cell gain emission with hψdef
  obtain ⟨g₀, -, hg₀, -, -, -, hMax₀, -⟩ :=
    sq_optimal_gap_characterization source cell gain emission incident hSource hCell hGain
      hEmission hIncident
  refine ⟨g₀, ⟨hg₀, hMax₀⟩, ?_⟩
  -- Maximizers in unscaled form.
  have unscale : ∀ g : ℝ, (∀ b : ℝ, 0 ≤ b → F b / incident ≤ F g / incident) →
      ∀ b : ℝ, 0 ≤ b → F b ≤ F g := fun g h b hb =>
    (div_le_div_iff_of_pos_right hIncident).mp (h b hb)
  -- A positive maximizer is a zero of `ψ`.
  have crit : ∀ g : ℝ, 0 < g → (∀ b : ℝ, 0 ≤ b → F b / incident ≤ F g / incident) → ψ g = 0 := by
    intro g hg hMax
    obtain ⟨v, hv, hStat, -⟩ :=
      sqOptimalPower_slope_exists source cell gain emission g hSource hCell hGain hEmission hg
    obtain ⟨-, hBal⟩ := sq_optimal_efficiency_gap_first_order source cell gain emission incident
      g v hSource hCell hGain hEmission hIncident hg hv.le hStat hMax
    exact (sq_slope_sign source cell gain emission g v hSource hCell hGain hEmission hg hv
      hStat).2.2 (by linear_combination (-v) * hBal)
  have hleft := pos_left_of_transversal_zero ψ
    (fun x hx => sqGapDiscriminant_continuousAt source cell gain emission x hSource hCell hGain
      hEmission hx) hTransversal
  have key : ∀ m₁ m₂ : ℝ, 0 ≤ m₁ → m₁ < m₂ →
      (∀ b : ℝ, 0 ≤ b → F b / incident ≤ F m₁ / incident) →
      (∀ b : ℝ, 0 ≤ b → F b / incident ≤ F m₂ / incident) → False := by
    intro m₁ m₂ hm₁ hlt hMax₁ hMax₂
    have hm₂ : 0 < m₂ := lt_of_le_of_lt hm₁ hlt
    have hz := crit m₂ hm₂ hMax₂
    rcases hm₁.lt_or_eq with hpos | hzero
    · have := hleft m₂ hm₂ hz m₁ hpos hlt
      rw [crit m₁ hpos hMax₁] at this
      exact lt_irrefl 0 this
    · subst hzero
      -- `F` is strictly increasing on `(0, m₂]`.
      have hcont : ContinuousOn F (Ioc 0 m₂) := fun x hx => by
        obtain ⟨v, -, -, hD⟩ :=
          sqOptimalPower_slope_exists source cell gain emission x hSource hCell hGain hEmission hx.1
        exact hD.continuousAt.continuousWithinAt
      have hmono : StrictMonoOn F (Ioc 0 m₂) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioc 0 m₂) hcont ?_
        intro x hx
        rw [interior_Ioc] at hx
        obtain ⟨v, hv, hStat, hD⟩ :=
          sqOptimalPower_slope_exists source cell gain emission x hSource hCell hGain hEmission hx.1
        have hD' : HasDerivAt F _ x := hD
        rw [hD'.deriv]
        exact (sq_slope_sign source cell gain emission x v hSource hCell hGain hEmission hx.1 hv
          hStat).1 (hleft m₂ hm₂ hz x hx.1 hx.2)
      set h := m₂ / 2 with hh
      have hh0 : 0 < h := by positivity
      have hhm : h < m₂ := by linarith
      have hFh : F h < F m₂ := hmono ⟨hh0, hhm.le⟩ ⟨hm₂, le_rfl⟩ hhm
      -- The zero-gap value is a limit of fixed-voltage powers below `F h`.
      obtain ⟨v₀, hv₀, hStat₀⟩ := sq_stat_exists source cell gain emission 0 hSource hCell hGain
        hEmission le_rfl
      have hF0 : F 0 = sqPower source cell gain emission 0 v₀ :=
        sqOptimalPower_eq source cell gain emission 0 v₀ hSource hCell hGain hEmission le_rfl
          hv₀.le hStat₀
      have hbelow : ∀ b : ℝ, 0 < b → b < h → sqPower source cell gain emission b v₀ ≤ F h := by
        intro b hb hbh
        obtain ⟨u, hu, hStatb⟩ := sq_stat_exists source cell gain emission b hSource hCell hGain
          hEmission hb.le
        have h1 := sqPower_le_of_stat source cell gain emission b u hSource hCell hGain hEmission
          hb.le hu.le hStatb v₀ hv₀.le
        have h2 : F b = sqPower source cell gain emission b u :=
          sqOptimalPower_eq source cell gain emission b u hSource hCell hGain hEmission hb.le hu.le
            hStatb
        have h3 : F b < F h := hmono ⟨hb, by linarith⟩ ⟨hh0, hhm.le⟩ hbh
        linarith
      have hPcont : ContinuousOn (fun b => sqPower source cell gain emission b v₀) (Ici 0) := by
        have cs := (sq_tail_properties hSource).1
        have cc := (sq_tail_properties hCell).1
        show ContinuousOn (fun b => v₀ * (gain * sqPhotonTail source b -
          emission * sqPhotonTail cell b * (Real.exp v₀ - 1))) _
        exact continuousOn_const.mul ((continuousOn_const.mul cs).sub
          ((continuousOn_const.mul cc).mul continuousOn_const))
      have hlim : Tendsto (fun b => sqPower source cell gain emission b v₀) (𝓝[>] 0)
          (𝓝 (sqPower source cell gain emission 0 v₀)) :=
        ((hPcont 0 (Set.mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
      have hle0 : sqPower source cell gain emission 0 v₀ ≤ F h := by
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT hh0] with b hb
        exact hbelow b hb.1 hb.2
      have := unscale 0 hMax₁ m₂ hm₂.le
      linarith
  intro g ⟨hg, hMax⟩
  rcases lt_trichotomy g g₀ with hlt | heq | hgt
  · exact (key g g₀ hg hlt hMax hMax₀).elim
  · exact heq
  · exact (key g₀ g hg₀ hgt hMax₀ hMax).elim

/-- **Equal temperatures: the optimal gap is zero and unique.** When the source and the cell have the
same temperature, `ψ(b) = −(1 + gain/emission) log(1 + gain/emission) < 0` at every positive gap,
so transversality holds vacuously, and every positive gap is strictly worse than zero gap. -/
theorem sq_optimal_gap_unique_equal_temperatures (T gain emission incident : ℝ)
    (hT : 0 < T) (hGain : 0 < gain) (hEmission : 0 < emission) (hIncident : 0 < incident) :
    (∃! g : ℝ, 0 ≤ g ∧ ∀ b : ℝ, 0 ≤ b →
      sqOptimalPower T T gain emission b / incident ≤
        sqOptimalPower T T gain emission g / incident) ∧
      ∀ b : ℝ, 0 < b →
        sqOptimalPower T T gain emission b / incident < sqOptimalPower T T gain emission 0 / incident := by
  have hψ : ∀ b : ℝ, 0 < b → sqGapDiscriminant T T gain emission b < 0 := by
    intro b hb
    have hN := (sq_tail_properties hT).2.2 b hb.le
    have hn := planckPhotonSpectrum_pos' hT hb
    have hr : 0 < gain / emission := div_pos hGain hEmission
    have hQ : gain * sqPhotonTail T b / (emission * sqPhotonTail T b) = gain / emission := by
      rw [div_eq_div_iff (by positivity) hEmission.ne']; ring
    have hρ : sqSpectralRatio T T gain emission b = gain / emission := by
      unfold sqSpectralRatio
      rw [div_eq_div_iff (by positivity) hEmission.ne']; ring
    rw [sqGapDiscriminant, hQ, hρ]
    have hl : 0 < Real.log (1 + gain / emission) := Real.log_pos (by linarith)
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 + gain / emission) hl]
  have hUnique := sq_optimal_gap_unique_of_transversal T T gain emission incident hT hT hGain
    hEmission hIncident (fun b hb h0 => absurd h0 (hψ b hb).ne)
  refine ⟨hUnique, ?_⟩
  obtain ⟨g, ⟨hg, hMax⟩, hOnly⟩ := hUnique
  have hg0 : g = 0 := by
    rcases hg.lt_or_eq with hpos | h
    · exfalso
      obtain ⟨v, hv, hStat, -⟩ :=
        sqOptimalPower_slope_exists T T gain emission g hT hT hGain hEmission hpos
      obtain ⟨-, hBal⟩ := sq_optimal_efficiency_gap_first_order T T gain emission incident
        g v hT hT hGain hEmission hIncident hpos hv.le hStat hMax
      have := (sq_slope_sign T T gain emission g v hT hT hGain hEmission hpos hv hStat).2.2
        (by linear_combination (-v) * hBal)
      exact (hψ g hpos).ne this
    · exact h.symm
  subst hg0
  intro b hb
  rcases (hMax b hb.le).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hbMax : ∀ c : ℝ, 0 ≤ c → sqOptimalPower T T gain emission c / incident ≤
        sqOptimalPower T T gain emission b / incident := fun c hc => (hMax c hc).trans_eq heq.symm
    exact hb.ne' (hOnly b ⟨hb.le, hbMax⟩)

end Coelestis.MaterialsResponse
