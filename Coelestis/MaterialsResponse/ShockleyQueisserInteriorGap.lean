import Coelestis.MaterialsResponse.ShockleyQueisserTwoSidedDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# MR-15 · Interior optimal band gap in the full-Planck detailed-balance model

Theory: Shockley–Queisser detailed balance (J. Appl. Phys. 32 (1961) 510). The efficiency of a
single-junction cell, as a function of band gap with the voltage chosen optimally, attains its
maximum at a strictly positive band gap, where the band-gap balance condition holds.

Setting and assumptions (each an explicit hypothesis):
* radiative limit, step absorptance at the gap `g`, ideal-diode current
  `gain · N(source, g) − emission · N(cell, g) · (e^v − 1)` with `v` in thermal-voltage units and
  `N(T, g) = ∫_{e > g} e² / (e^{e/T} − 1) de` the full Planck photon-number tail
  (no spectral cutoff); efficiency `sqPower … g v / incident`;
* positive source and cell temperatures, positive generation and emission prefactors and
  positive incident power (`hSource`, `hCell`, `hGain`, `hEmission`, `hIncident`);
* a zero-gap condition (`hZeroGapBeaten`, or `hHotSource` in the explicit form): with
  `a = gain·source/(emission·cell)`, `(1 + a)(1 + log(1 + a))` lies below `1 + G₀/D₀`, where
  `G₀/D₀` is the zero-gap generation-to-dark ratio. By the `T³` scaling of the photon number
  (`sqPhotonTail_zero_scaling`) this ratio equals `a · (source/cell)²`. The condition says the
  optimal zero-gap voltage `v₀` obeys `e^{v₀} − 1 > a`, so that opening a small gap raises the
  power. It fails at equal temperatures (see the test file), where the maximum sits at zero gap.

Version: joint maximization of the efficiency over all gaps `b ≥ 0` and voltages `u ≥ 0`
(unbounded ranges). The headline gives a maximizer `(g, v)` with `g > 0`, the voltage
stationarity `(1 + v)e^v = 1 + G(g)/D(g)`, the band-gap balance
`gain · n(source, g) = emission · n(cell, g) · (e^v − 1)` between the spectral densities at the
gap, and positive efficiency. Because the maximum is joint, `g` also maximizes the
optimal-voltage efficiency `b ↦ sup_u η(b, u)`.

Headline for MR-15's chosen version (`sq_global_efficiency_maximum_characterization`) needs no
zero-gap condition: the joint maximum exists, obeys the voltage stationarity, and either sits at
zero gap with `e^v − 1 ≤ a` (non-positive right gap derivative) or at a positive gap obeying the
band-gap balance. The zero-gap condition is the sharp first-order criterion that rules out the
first branch; it is a property of the parameters (it fails at equal temperatures), so it cannot
be derived from positivity alone and stays an explicit hypothesis of the interior-gap corollaries.

Proof sketch: the global maximum exists (`sq_global_power_maximum`). If its gap were zero, the
bounds `T e e^{−e/T} ≤ n(T, e) ≤ T e` and the zero-gap condition make the gap derivative of the
power at fixed `v₀` positive on an interval `(0, cell · log K)`; the mean value theorem then gives
a positive-gap competitor, a contradiction. At the interior maximizer Fermat's theorem with the
two-sided gap derivative gives the balance condition.

Not covered: the numerical optimal gap (about 1.3 eV) and limiting efficiency (about one third)
for the solar spectrum; uniqueness of the maximizer; a derivation of the prefactors `gain`,
`emission` from geometry; nonradiative recombination; a proof that the physical solar parameters
satisfy the zero-gap condition (they do numerically: `a ≈ 4.4·10⁻⁴`, `(source/cell)² = 400`).

Catalogue id: MR-15. Written by Claude Opus 5.5 medium, on the drafts of GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

/-- Rayleigh–Jeans upper bound of the photon-number spectrum. -/
private lemma planckPhotonSpectrum_le_rayleighJeans {T e : ℝ} (hT : 0 < T) (he : 0 < e) :
    planckPhotonSpectrum T e ≤ T * e := by
  have hx : 0 < e / T := div_pos he hT
  have hd : e / T ≤ Real.exp (e / T) - 1 := by linarith [Real.add_one_le_exp (e / T)]
  have hdpos : 0 < Real.exp (e / T) - 1 := hx.trans_le hd
  have hTd : e ≤ T * (Real.exp (e / T) - 1) := by
    have h := mul_le_mul_of_nonneg_left hd hT.le
    rwa [mul_div_cancel₀ e hT.ne'] at h
  unfold planckPhotonSpectrum
  rw [div_le_iff₀ hdpos]
  nlinarith [mul_le_mul_of_nonneg_left hTd he.le]

/-- Lower bound `T e e^{−e/T}` of the photon-number spectrum. -/
private lemma planckPhotonSpectrum_ge_boltzmann {T e : ℝ} (hT : 0 < T) (he : 0 < e) :
    T * e / Real.exp (e / T) ≤ planckPhotonSpectrum T e := by
  have hx : 0 < e / T := div_pos he hT
  have hE : 0 < Real.exp (e / T) := Real.exp_pos _
  have hdpos : 0 < Real.exp (e / T) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hneg : -(e / T) + 1 ≤ Real.exp (-(e / T)) := Real.add_one_le_exp _
  have hprod : Real.exp (-(e / T)) * Real.exp (e / T) = 1 := by
    rw [← Real.exp_add]
    simp
  have hd : Real.exp (e / T) - 1 ≤ e / T * Real.exp (e / T) := by
    have h := mul_le_mul_of_nonneg_right hneg hE.le
    rw [hprod] at h
    nlinarith
  have hTx : T * (e / T) = e := mul_div_cancel₀ e hT.ne'
  unfold planckPhotonSpectrum
  rw [div_le_div_iff₀ hE hdpos]
  calc T * e * (Real.exp (e / T) - 1) ≤ T * e * (e / T * Real.exp (e / T)) :=
        mul_le_mul_of_nonneg_left hd (mul_pos hT he).le
    _ = e * (T * (e / T)) * Real.exp (e / T) := by ring
    _ = e ^ 2 * Real.exp (e / T) := by rw [hTx]; ring

/-- If the voltage satisfies `e^v − 1 > gain·source/(emission·cell)`, opening a small positive
gap raises the fixed-voltage power above its zero-gap value. -/
private lemma sq_positive_gap_beats_endpoint (source cell gain emission v : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission)
    (hw : gain * source / (emission * cell) < Real.exp v - 1) :
    ∃ b : ℝ, 0 < b ∧
      sqPower source cell gain emission 0 v < sqPower source cell gain emission b v := by
  obtain ⟨cs, -, -⟩ := sq_tail_properties hs
  obtain ⟨cc, -, -⟩ := sq_tail_properties hc
  have hec : 0 < emission * cell := mul_pos he hc
  have hgsrc : 0 < gain * source := mul_pos hg hs
  have ha : 0 < gain * source / (emission * cell) := div_pos hgsrc hec
  have hv : 0 < v := by
    have h1 : 1 < Real.exp v := by linarith
    exact Real.one_lt_exp_iff.mp h1
  have hgs : gain * source < emission * cell * (Real.exp v - 1) := by
    have h := mul_lt_mul_of_pos_right hw hec
    rw [div_mul_cancel₀ _ hec.ne'] at h
    linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = emission * cell * (Real.exp v - 1) / (gain * source) :=
    ⟨_, rfl⟩
  have hK : 1 < K := by
    rw [hKdef]
    exact (one_lt_div hgsrc).mpr hgs
  have hKpos : 0 < K := by linarith
  have hb1 : 0 < cell * Real.log K := mul_pos hc (Real.log_pos hK)
  have hwpos : 0 < Real.exp v - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hv)
  -- The fixed-voltage gap derivative is positive on `(0, cell · log K)`.
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) (cell * Real.log K),
      0 < v * (-gain * planckPhotonSpectrum source x +
        emission * planckPhotonSpectrum cell x * (Real.exp v - 1)) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hxl : x / cell < Real.log K := by
      rw [div_lt_iff₀ hc]
      linarith [hx.2]
    have hX : Real.exp (x / cell) < K :=
      calc Real.exp (x / cell) < Real.exp (Real.log K) := Real.exp_lt_exp.mpr hxl
        _ = K := Real.exp_log hKpos
    have hX' : Real.exp (x / cell) * (gain * source) <
        emission * cell * (Real.exp v - 1) := by
      rw [hKdef] at hX
      exact (lt_div_iff₀ hgsrc).mp hX
    have hup := planckPhotonSpectrum_le_rayleighJeans hs hx0
    have hlow := (div_le_iff₀ (Real.exp_pos (x / cell))).mp
      (planckPhotonSpectrum_ge_boltzmann hc hx0)
    have h1 := mul_lt_mul_of_pos_right hX' hx0
    have h2 := mul_le_mul_of_nonneg_left hlow (mul_pos he hwpos).le
    have key : gain * source * x * Real.exp (x / cell) <
        emission * (Real.exp v - 1) * planckPhotonSpectrum cell x * Real.exp (x / cell) := by
      linarith
    have hcomp := lt_of_mul_lt_mul_right key (Real.exp_pos (x / cell)).le
    have hup' := mul_le_mul_of_nonneg_left hup hg.le
    apply mul_pos hv
    linarith
  have hcont : ContinuousOn (fun b => sqPower source cell gain emission b v)
      (Icc 0 (cell * Real.log K)) := by
    have hs' := cs.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (cell * Real.log K) ⊆ Ici 0)
    have hc' := cc.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (cell * Real.log K) ⊆ Ici 0)
    show ContinuousOn (fun b => v * (gain * sqPhotonTail source b -
      emission * sqPhotonTail cell b * (Real.exp v - 1))) _
    exact continuousOn_const.mul ((continuousOn_const.mul hs').sub
      ((continuousOn_const.mul hc').mul continuousOn_const))
  obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun b => sqPower source cell gain emission b v)
    (fun b => v * (-gain * planckPhotonSpectrum source b +
      emission * planckPhotonSpectrum cell b * (Real.exp v - 1)))
    hb1 hcont
    (fun y hy => sqPower_hasDerivAt_gap_twoSided source cell gain emission y v hs hc hy.1)
  have hq := lt_of_lt_of_eq (hderiv x hx) hslope
  have hnum := (div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < cell * Real.log K - 0)).mp hq
  exact ⟨cell * Real.log K, hb1, sub_pos.mp hnum⟩

/-- Under the zero-gap condition, an optimal zero-gap voltage is beaten by a positive gap. -/
private lemma sq_zero_gap_beaten (source cell gain emission v : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission)
    (hZeroGapBeaten :
      (1 + gain * source / (emission * cell)) *
          (1 + Real.log (1 + gain * source / (emission * cell))) <
        1 + gain * sqPhotonTail source 0 / (emission * sqPhotonTail cell 0))
    (hStat0 : (1 + v) * Real.exp v =
      1 + gain * sqPhotonTail source 0 / (emission * sqPhotonTail cell 0)) :
    ∃ b : ℝ, 0 < b ∧
      sqPower source cell gain emission 0 v < sqPower source cell gain emission b v := by
  have hec : 0 < emission * cell := mul_pos he hc
  have hgsrc : 0 < gain * source := mul_pos hg hs
  have ha : 0 < gain * source / (emission * cell) := div_pos hgsrc hec
  have h1a : 1 < 1 + gain * source / (emission * cell) := by linarith
  have hlogpos : 0 < Real.log (1 + gain * source / (emission * cell)) := Real.log_pos h1a
  -- The optimal zero-gap voltage exceeds `log (1 + a)`.
  have hvlog : Real.log (1 + gain * source / (emission * cell)) < v := by
    by_contra hle
    push_neg at hle
    have hexp : Real.exp v ≤ 1 + gain * source / (emission * cell) := by
      calc Real.exp v ≤ Real.exp (Real.log (1 + gain * source / (emission * cell))) :=
            Real.exp_le_exp.mpr hle
        _ = 1 + gain * source / (emission * cell) := Real.exp_log (by linarith)
    have hmono : (1 + v) * Real.exp v ≤
        (1 + Real.log (1 + gain * source / (emission * cell))) *
          (1 + gain * source / (emission * cell)) :=
      mul_le_mul (by linarith) hexp (Real.exp_pos v).le (by linarith)
    linarith
  have hw : gain * source / (emission * cell) < Real.exp v - 1 := by
    have h := Real.exp_lt_exp.mpr hvlog
    rw [Real.exp_log (by linarith)] at h
    linarith
  exact sq_positive_gap_beats_endpoint source cell gain emission v hs hc hg he hw

/-- Photon-number `T³` law: the full Planck photon tail from zero scales as the cube of
the temperature. -/
theorem sqPhotonTail_zero_scaling (T : ℝ) (hT : 0 < T) :
    sqPhotonTail T 0 = T ^ 3 * sqPhotonTail 1 0 := by
  have hpt : ∀ x : ℝ, planckPhotonSpectrum T (T * x) = T ^ 2 * planckPhotonSpectrum 1 x := by
    intro x
    unfold planckPhotonSpectrum
    rw [mul_div_cancel_left₀ x hT.ne', div_one]
    ring
  have hsub := integral_comp_mul_left_Ioi (planckPhotonSpectrum T) 0 hT
  simp only [hpt, mul_zero, smul_eq_mul, integral_const_mul] at hsub
  unfold sqPhotonTail
  calc (∫ e in Ioi 0, planckPhotonSpectrum T e)
      = T * (T⁻¹ * ∫ e in Ioi 0, planckPhotonSpectrum T e) := by
        rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
    _ = T * (T ^ 2 * ∫ e in Ioi 0, planckPhotonSpectrum 1 e) := by rw [← hsub]
    _ = T ^ 3 * ∫ e in Ioi 0, planckPhotonSpectrum 1 e := by ring

/-- **Interior optimal band gap.** Under the zero-gap condition the global maximizer of the
full-Planck detailed-balance efficiency over all gaps and voltages has a strictly positive gap,
at which the voltage stationarity and the band-gap balance conditions hold. -/
theorem sq_global_efficiency_maximum_interior_gap (source cell gain emission incident : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hIncident : 0 < incident)
    (hZeroGapBeaten :
      (1 + gain * source / (emission * cell)) *
          (1 + Real.log (1 + gain * source / (emission * cell))) <
        1 + gain * sqPhotonTail source 0 / (emission * sqPhotonTail cell 0)) :
    ∃ g v : ℝ, 0 < g ∧ 0 < v ∧
      (1 + v) * Real.exp v =
        1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g) ∧
      gain * planckPhotonSpectrum source g =
        emission * planckPhotonSpectrum cell g * (Real.exp v - 1) ∧
      0 < sqPower source cell gain emission g v / incident ∧
      ∀ b u : ℝ, 0 ≤ b → 0 ≤ u →
        sqPower source cell gain emission b u / incident ≤
          sqPower source cell gain emission g v / incident := by
  obtain ⟨g, v, hg0, hv, hStat, hPos, hGlobal⟩ :=
    sq_global_power_maximum source cell gain emission hSource hCell hGain hEmission
  have hgpos : 0 < g := by
    rcases eq_or_lt_of_le hg0 with hzero | hlt
    · subst hzero
      obtain ⟨b, hb, hlt⟩ := sq_zero_gap_beaten source cell gain emission v
        hSource hCell hGain hEmission hZeroGapBeaten hStat
      exact absurd (hGlobal b v hb.le hv.le) (not_le.mpr hlt)
    · exact hlt
  have hLocal : IsLocalMax (fun b : ℝ => sqPower source cell gain emission b v) g := by
    change ∀ᶠ b in 𝓝 g, sqPower source cell gain emission b v ≤
      sqPower source cell gain emission g v
    filter_upwards [eventually_gt_nhds hgpos] with b hb
    exact hGlobal b v hb.le hv.le
  have hCrit := hLocal.hasDerivAt_eq_zero
    (sqPower_hasDerivAt_gap_twoSided source cell gain emission g v hSource hCell hgpos)
  have hInner := (mul_eq_zero.mp hCrit).resolve_left hv.ne'
  exact ⟨g, v, hgpos, hv, hStat, by linarith, div_pos hPos hIncident,
    fun b u hb hu => div_le_div_of_nonneg_right (hGlobal b u hb hu) hIncident.le⟩

/-- **Interior optimal band gap, explicit form.** With `a = gain·source/(emission·cell)`, the
condition `(1 + a)(1 + log(1 + a)) < 1 + a·(source/cell)²` on the temperatures and prefactors
alone puts the global efficiency maximizer at a positive band gap obeying the voltage
stationarity and band-gap balance conditions. -/
theorem sq_global_efficiency_maximum_interior_gap_of_temperatures
    (source cell gain emission incident : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hIncident : 0 < incident)
    (hHotSource :
      (1 + gain * source / (emission * cell)) *
          (1 + Real.log (1 + gain * source / (emission * cell))) <
        1 + gain * source / (emission * cell) * (source / cell) ^ 2) :
    ∃ g v : ℝ, 0 < g ∧ 0 < v ∧
      (1 + v) * Real.exp v =
        1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g) ∧
      gain * planckPhotonSpectrum source g =
        emission * planckPhotonSpectrum cell g * (Real.exp v - 1) ∧
      0 < sqPower source cell gain emission g v / incident ∧
      ∀ b u : ℝ, 0 ≤ b → 0 ≤ u →
        sqPower source cell gain emission b u / incident ≤
          sqPower source cell gain emission g v / incident := by
  have ht : sqPhotonTail 1 0 ≠ 0 := ((sq_tail_properties (T := (1 : ℝ)) one_pos).2.2 0 le_rfl).ne'
  have hsne : source ≠ 0 := hSource.ne'
  have hcne : cell ≠ 0 := hCell.ne'
  have hene : emission ≠ 0 := hEmission.ne'
  have hratio : gain * sqPhotonTail source 0 / (emission * sqPhotonTail cell 0) =
      gain * source / (emission * cell) * (source / cell) ^ 2 := by
    rw [sqPhotonTail_zero_scaling source hSource, sqPhotonTail_zero_scaling cell hCell]
    field_simp
    try ring
  exact sq_global_efficiency_maximum_interior_gap source cell gain emission incident
    hSource hCell hGain hEmission hIncident (by rw [hratio]; exact hHotSource)

/-- **Characterization of the detailed-balance optimum (MR-15).** With no condition beyond
positivity of the temperatures, prefactors and incident power, the full-Planck efficiency attains
a joint maximum over all gaps `b ≥ 0` and voltages `u ≥ 0`. At the maximizer `(g, v)` the voltage
stationarity holds and the efficiency is positive, and exactly one of two first-order conditions
in the gap holds: either the gap is zero and `e^v − 1 ≤ gain·source/(emission·cell)` (the
right-hand gap derivative at zero is not positive), or the gap is positive and the band-gap balance
`gain · n(source, g) = emission · n(cell, g) · (e^v − 1)` holds. -/
theorem sq_global_efficiency_maximum_characterization (source cell gain emission incident : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hIncident : 0 < incident) :
    ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧
      (1 + v) * Real.exp v =
        1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g) ∧
      0 < sqPower source cell gain emission g v / incident ∧
      (∀ b u : ℝ, 0 ≤ b → 0 ≤ u →
        sqPower source cell gain emission b u / incident ≤
          sqPower source cell gain emission g v / incident) ∧
      ((g = 0 ∧ Real.exp v - 1 ≤ gain * source / (emission * cell)) ∨
        (0 < g ∧ gain * planckPhotonSpectrum source g =
          emission * planckPhotonSpectrum cell g * (Real.exp v - 1))) := by
  obtain ⟨g, v, hg0, hv, hStat, hPos, hGlobal⟩ :=
    sq_global_power_maximum source cell gain emission hSource hCell hGain hEmission
  refine ⟨g, v, hg0, hv, hStat, div_pos hPos hIncident,
    fun b u hb hu => div_le_div_of_nonneg_right (hGlobal b u hb hu) hIncident.le, ?_⟩
  rcases eq_or_lt_of_le hg0 with hzero | hgpos
  · left
    subst hzero
    refine ⟨rfl, ?_⟩
    by_contra hw
    obtain ⟨b, hb, hlt⟩ := sq_positive_gap_beats_endpoint source cell gain emission v
      hSource hCell hGain hEmission (not_le.mp hw)
    exact absurd (hGlobal b v hb.le hv.le) (not_le.mpr hlt)
  · right
    have hLocal : IsLocalMax (fun b : ℝ => sqPower source cell gain emission b v) g := by
      change ∀ᶠ b in 𝓝 g, sqPower source cell gain emission b v ≤
        sqPower source cell gain emission g v
      filter_upwards [eventually_gt_nhds hgpos] with b hb
      exact hGlobal b v hb.le hv.le
    have hCrit := hLocal.hasDerivAt_eq_zero
      (sqPower_hasDerivAt_gap_twoSided source cell gain emission g v hSource hCell hgpos)
    have hInner := (mul_eq_zero.mp hCrit).resolve_left hv.ne'
    exact ⟨hgpos, by linarith⟩

end Coelestis.MaterialsResponse
