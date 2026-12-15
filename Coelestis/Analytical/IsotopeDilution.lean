import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# AN-09 · Isotope dilution analysis

**Theory.** Hevesy and Hobbie (1932) determined lead in rocks by adding a known amount of a
lead tracer of different isotopic make-up and measuring the mixture. In the stable-isotope form,
a sample containing an unknown amount `N_x` of an element, whose ratio of spike isotope to
reference isotope is `R_x`, is mixed with a known amount `N_s` of a spike of ratio `R_s ≠ R_x`.
The measured blend ratio `R_b` determines

  `N_x = N_s · (θ_s / θ_x) · (R_s − R_b) / (R_b − R_x)`,

where `θ_x`, `θ_s` are the atom fractions (abundances) of the reference isotope in sample and
spike. In the radiotracer form, a known mass `m_s` of tracer of specific activity `S_s` is
diluted by the unknown mass `m_x`; any portion isolated afterwards has specific activity
`S_b = S_s m_s / (m_x + m_s)`, so `m_x = m_s (S_s / S_b − 1)` without quantitative recovery.
A relative error in `R_b` reaches `N_x` multiplied by the error-magnification factor
`M(R_b) = |R_b (R_s − R_x) / ((R_s − R_b)(R_b − R_x))|`; for `0 < R_x < R_s` it is smallest at
the geometric mean `R_b = √(R_x R_s)`, where it equals `(√R_s + √R_x)/(√R_s − √R_x)`, and it
grows without bound as `R_b` approaches either `R_x` or `R_s`.

**Setting and assumptions.** One element with a chosen spike isotope (numerator) and
reference isotope (denominator); ratios are amount ratios. Sample and spike equilibrate
completely, isotope amounts add on mixing, and the measured ratio is the true ratio of the
blend (no mass bias, no isotopic fractionation, no blank, no isobaric interference). The amounts
`N_x ≥ 0`, `N_s > 0` and abundances `θ_x, θ_s > 0` are inputs, as are the ratios. In the
radiotracer form the tracer is chemically identical to the analyte and is homogeneously
distributed, so a recovered portion of mass `m_r` carries activity in proportion `m_r/(m_x+m_s)`;
decay during the analysis is ignored. The error magnification is the first-order relative
sensitivity `|R_b (dN_x/dR_b) / N_x|` of the solved amount; uncertainty in `R_x`, `R_s`, `N_s`
and correlations are not treated.

**Proof sketch.** Mass balance gives `R_b − R_x = θ_s N_s (R_s − R_x)/D` and
`R_s − R_b = θ_x N_x (R_s − R_x)/D` with `D = θ_x N_x + θ_s N_s`; their quotient is the
dilution equation. The derivative is a quotient rule. For the optimum, with `a = √R_x`,
`b = √R_s`, `M(R) − (b+a)/(b−a) = (b+a)(R − ab)² / ((b−a)(R_s − R)(R − R_x)) ≥ 0`. The
blow-up is a positive bounded factor times `(R − R_x)⁻¹` (or `(R_s − R)⁻¹`), which tends to
`+∞` from the inside of the interval.

**Not covered here.** Mass-bias (K-factor) and blank corrections, double isotope dilution,
multi-isotope (more than two isotopes) spikes with full abundance vectors, isotope pattern
deconvolution, uncertainty in the spike calibration, radioactive decay corrections, and the
substoichiometric variant with equal isolated amounts.

Catalogue id AN-09 (propositions AN-09.1 to AN-09.11).
-/

namespace Coelestis.Analytical

open Real Filter Topology Set

/-- **Blend ratio** of spike isotope to reference isotope after mixing an amount `Nx` of sample
(ratio `Rx`, reference-isotope abundance `θx`) with an amount `Ns` of spike (ratio `Rs`,
abundance `θs`): `(Rx θx Nx + Rs θs Ns) / (θx Nx + θs Ns)`. -/
noncomputable def blendRatio (Rx θx Nx Rs θs Ns : ℝ) : ℝ :=
  (Rx * (θx * Nx) + Rs * (θs * Ns)) / (θx * Nx + θs * Ns)

/-- **Isotope dilution equation**: the sample amount computed from a measured blend ratio `Rb`,
`Ns (θs/θx) (Rs − Rb)/(Rb − Rx)`. (Lean's `x / 0 = 0` gives `0` at `Rb = Rx`.) -/
noncomputable def isotopeDilutionAmount (Rx Rs θx θs Ns Rb : ℝ) : ℝ :=
  Ns * (θs / θx) * ((Rs - Rb) / (Rb - Rx))

/-- **Error-magnification factor** `|Rb (Rs − Rx) / ((Rs − Rb)(Rb − Rx))|`: the relative error
of the computed sample amount per relative error of the measured blend ratio. -/
noncomputable def errorMagnification (Rx Rs Rb : ℝ) : ℝ :=
  |Rb * (Rs - Rx) / ((Rs - Rb) * (Rb - Rx))|

/-- **AN-09.1 · Blend ratio from isotope mass balance.** If isotope amounts add on mixing
(complete equilibration, no loss or fractionation), the blend's spike-isotope amount is
`Rx θx Nx + Rs θs Ns`, its reference-isotope amount is `θx Nx + θs Ns`, and their ratio is
`blendRatio`. -/
theorem blendRatio_mass_balance (Rx θx Nx Rs θs Ns nA nB : ℝ)
    (hSpikeIso : nA = Rx * (θx * Nx) + Rs * (θs * Ns))
    (hRefIso : nB = θx * Nx + θs * Ns) :
    nA / nB = blendRatio Rx θx Nx Rs θs Ns := by
  rw [hSpikeIso, hRefIso, blendRatio]

/-- **AN-09.2 · The blend ratio is a weighted mean** of the sample and spike ratios, weighted by
the reference-isotope amounts each contributes. -/
theorem blendRatio_eq_weighted (Rx θx Nx Rs θs Ns : ℝ) (hDen : θx * Nx + θs * Ns ≠ 0) :
    blendRatio Rx θx Nx Rs θs Ns =
      (θx * Nx / (θx * Nx + θs * Ns)) * Rx + (θs * Ns / (θx * Nx + θs * Ns)) * Rs := by
  rw [blendRatio]; field_simp

/-- **AN-09.3 · The blend ratio lies strictly between** the sample and spike ratios when both
amounts are positive (stated for `Rx < Rs`; the other order follows by symmetry). -/
theorem blendRatio_mem_Ioo (Rx θx Nx Rs θs Ns : ℝ) (hθx : 0 < θx) (hθs : 0 < θs)
    (hNx : 0 < Nx) (hNs : 0 < Ns) (hRxs : Rx < Rs) :
    blendRatio Rx θx Nx Rs θs Ns ∈ Ioo Rx Rs := by
  have hx : 0 < θx * Nx := mul_pos hθx hNx
  have hs : 0 < θs * Ns := mul_pos hθs hNs
  have hD : 0 < θx * Nx + θs * Ns := by linarith
  rw [blendRatio]
  constructor
  · rw [lt_div_iff₀ hD]; nlinarith
  · rw [div_lt_iff₀ hD]; nlinarith

/-- **AN-09.4 · Isotope dilution equation.** For distinct sample and spike ratios, positive
abundances, `Nx ≥ 0` and `Ns > 0`, the blend ratio differs from `Rx` and determines the sample
amount: `Nx = Ns (θs/θx) (Rs − Rb)/(Rb − Rx)` with `Rb = blendRatio …`. -/
theorem isotope_dilution_equation (Rx θx Nx Rs θs Ns : ℝ) (hθx : 0 < θx) (hθs : 0 < θs)
    (hNx : 0 ≤ Nx) (hNs : 0 < Ns) (hRxs : Rx ≠ Rs) :
    blendRatio Rx θx Nx Rs θs Ns ≠ Rx ∧
      Nx = isotopeDilutionAmount Rx Rs θx θs Ns (blendRatio Rx θx Nx Rs θs Ns) := by
  have hx : 0 ≤ θx * Nx := mul_nonneg hθx.le hNx
  have hs : 0 < θs * Ns := mul_pos hθs hNs
  have hD : θx * Nx + θs * Ns ≠ 0 := by positivity
  have hsub : Rs - Rx ≠ 0 := sub_ne_zero.mpr (Ne.symm hRxs)
  have hdiff : blendRatio Rx θx Nx Rs θs Ns - Rx =
      θs * Ns * (Rs - Rx) / (θx * Nx + θs * Ns) := by
    rw [blendRatio]; field_simp; ring
  have hdiff' : Rs - blendRatio Rx θx Nx Rs θs Ns =
      θx * Nx * (Rs - Rx) / (θx * Nx + θs * Ns) := by
    rw [blendRatio]; field_simp; ring
  have hne : blendRatio Rx θx Nx Rs θs Ns - Rx ≠ 0 := by
    rw [hdiff]; exact div_ne_zero (mul_ne_zero hs.ne' hsub) hD
  refine ⟨sub_ne_zero.mp hne, ?_⟩
  rw [isotopeDilutionAmount, hdiff', hdiff]
  field_simp

/-- **AN-09.5 · The blend ratio identifies the sample amount**: different amounts `Nx ≥ 0`
give different blend ratios. -/
theorem blendRatio_injOn (Rx θx Rs θs Ns : ℝ) (hθx : 0 < θx) (hθs : 0 < θs) (hNs : 0 < Ns)
    (hRxs : Rx ≠ Rs) :
    InjOn (fun Nx => blendRatio Rx θx Nx Rs θs Ns) (Ici 0) := by
  intro a ha b hb hab
  rw [(isotope_dilution_equation Rx θx a Rs θs Ns hθx hθs ha hNs hRxs).2,
    (isotope_dilution_equation Rx θx b Rs θs Ns hθx hθs hb hNs hRxs).2]
  simp only at hab
  rw [hab]

/-- **AN-09.6 · Radiotracer isotope dilution (dilution of specific activity).** A tracer of
mass `ms > 0` and specific activity `Ss > 0` (activity `A = Ss ms`) is mixed with an unknown
mass `mx ≥ 0` of the same substance; a homogeneous recovered portion of mass `mr > 0` carries
activity `ar` with `ar (mx + ms) = A mr`. Then `mx = ms (Ss / Sb − 1)`, `Sb = ar / mr`. -/
theorem specific_activity_dilution (mx ms Ss A mr ar : ℝ) (hmx : 0 ≤ mx) (hms : 0 < ms)
    (hSs : 0 < Ss) (hmr : 0 < mr) (hTracer : A = Ss * ms)
    (hHom : ar * (mx + ms) = A * mr) :
    mx = ms * (Ss / (ar / mr) - 1) := by
  have hm : 0 < mx + ms := by linarith
  have har : ar = Ss * ms * mr / (mx + ms) := by
    rw [eq_div_iff hm.ne', hHom, hTracer]
  have har0 : 0 < ar := by rw [har]; positivity
  rw [har]; field_simp; ring

/-- **AN-09.7 · Sensitivity of the computed amount to the blend ratio**:
`dNx/dRb = −Ns (θs/θx)(Rs − Rx)/(Rb − Rx)²` for `Rb ≠ Rx`. -/
theorem isotopeDilutionAmount_hasDerivAt (Rx Rs θx θs Ns Rb : ℝ) (hRb : Rb ≠ Rx) :
    HasDerivAt (fun R => isotopeDilutionAmount Rx Rs θx θs Ns R)
      (-(Ns * (θs / θx) * (Rs - Rx) / (Rb - Rx) ^ 2)) Rb := by
  have hsub : Rb - Rx ≠ 0 := sub_ne_zero.mpr hRb
  have h1 : HasDerivAt (fun R => Rs - R) (-1) Rb := by
    simpa using HasDerivAt.const_sub Rs (hasDerivAt_id Rb)
  have h2 : HasDerivAt (fun R => R - Rx) 1 Rb := by
    simpa using HasDerivAt.sub_const Rx (hasDerivAt_id Rb)
  have h3 := (h1.div h2 hsub).const_mul (Ns * (θs / θx))
  unfold isotopeDilutionAmount
  convert h3 using 1
  field_simp
  ring

/-- **AN-09.8 · Error magnification is the relative sensitivity**:
`|Rb · (dNx/dRb) / Nx| = errorMagnification Rx Rs Rb` for `Rb ∉ {Rx, Rs}` and nonzero
abundances and spike amount. -/
theorem errorMagnification_eq_relative_sensitivity (Rx Rs θx θs Ns Rb : ℝ)
    (hθx : θx ≠ 0) (hθs : θs ≠ 0) (hNs : Ns ≠ 0) (hRbx : Rb ≠ Rx) (hRbs : Rb ≠ Rs) :
    |Rb * deriv (fun R => isotopeDilutionAmount Rx Rs θx θs Ns R) Rb /
        isotopeDilutionAmount Rx Rs θx θs Ns Rb| = errorMagnification Rx Rs Rb := by
  rw [(isotopeDilutionAmount_hasDerivAt Rx Rs θx θs Ns Rb hRbx).deriv, errorMagnification,
    isotopeDilutionAmount]
  have h1 : Rb - Rx ≠ 0 := sub_ne_zero.mpr hRbx
  have h2 : Rs - Rb ≠ 0 := sub_ne_zero.mpr (Ne.symm hRbs)
  rw [show Rb * -(Ns * (θs / θx) * (Rs - Rx) / (Rb - Rx) ^ 2) /
      (Ns * (θs / θx) * ((Rs - Rb) / (Rb - Rx))) =
      -(Rb * (Rs - Rx) / ((Rs - Rb) * (Rb - Rx))) by field_simp, abs_neg]

/-- **AN-09.9 · Error magnification at the geometric mean.** For `0 < Rx < Rs` the error
magnification at the geometric mean `√(Rx Rs)` is `(√Rs + √Rx)/(√Rs − √Rx)`. -/
theorem errorMagnification_geomMean (Rx Rs : ℝ) (hRx : 0 < Rx) (hRxs : Rx < Rs) :
    errorMagnification Rx Rs (√(Rx * Rs)) = (√Rs + √Rx) / (√Rs - √Rx) := by
  have ha := Real.sqrt_pos.mpr hRx
  have hab : √Rx < √Rs := Real.sqrt_lt_sqrt hRx.le hRxs
  have hRs : 0 < Rs := by linarith
  have hsa := Real.sq_sqrt hRx.le
  have hsb := Real.sq_sqrt hRs.le
  rw [Real.sqrt_mul hRx.le, errorMagnification]
  set a := √Rx
  set b := √Rs
  rw [← hsa, ← hsb]
  have hba : 0 < b - a := by linarith
  have e : a * b * (b ^ 2 - a ^ 2) / ((b ^ 2 - a * b) * (a * b - a ^ 2)) = (b + a) / (b - a) := by
    have hb : b ≠ 0 := by positivity
    have ha' : a ≠ 0 := ha.ne'
    have : b - a ≠ 0 := hba.ne'
    field_simp
    ring
  rw [e, abs_of_pos (by positivity)]

/-- **AN-09.10 · Optimum blend ratio.** For `0 < Rx < Rb < Rs` the error
magnification at `Rb` is at least its value at `√(Rx Rs)`, with equality only at
`Rb = √(Rx Rs)`. -/
theorem errorMagnification_ge_geomMean (Rx Rs Rb : ℝ) (hRx : 0 < Rx) (hlo : Rx < Rb)
    (hhi : Rb < Rs) :
    errorMagnification Rx Rs (√(Rx * Rs)) ≤ errorMagnification Rx Rs Rb ∧
      (errorMagnification Rx Rs Rb = errorMagnification Rx Rs (√(Rx * Rs)) ↔
        Rb = √(Rx * Rs)) := by
  have hRxs : Rx < Rs := hlo.trans hhi
  have hRs : 0 < Rs := by linarith
  rw [errorMagnification_geomMean Rx Rs hRx hRxs]
  have ha := Real.sqrt_pos.mpr hRx
  have hab : √Rx < √Rs := Real.sqrt_lt_sqrt hRx.le hRxs
  have hsa := Real.sq_sqrt hRx.le
  have hsb := Real.sq_sqrt hRs.le
  rw [Real.sqrt_mul hRx.le]
  have hRb : 0 < Rb := by linarith
  have hP : 0 < (Rs - Rb) * (Rb - Rx) := mul_pos (by linarith) (by linarith)
  have hM : errorMagnification Rx Rs Rb = Rb * (Rs - Rx) / ((Rs - Rb) * (Rb - Rx)) := by
    rw [errorMagnification, abs_of_pos]
    exact div_pos (mul_pos hRb (by linarith)) hP
  rw [hM]
  set a := √Rx
  set b := √Rs
  have hba : 0 < b - a := by linarith
  -- key identity: M(Rb) - M_min = (b+a)(Rb - ab)^2 / ((b-a)(Rs-Rb)(Rb-Rx))
  have key : Rb * (Rs - Rx) / ((Rs - Rb) * (Rb - Rx)) - (b + a) / (b - a) =
      (b + a) * (Rb - a * b) ^ 2 / ((b - a) * ((Rs - Rb) * (Rb - Rx))) := by
    rw [div_sub_div _ _ hP.ne' hba.ne', ← hsa, ← hsb]
    rw [← hsa, ← hsb] at hP
    congr 1
    · ring
    · ring
  have hden : 0 < (b - a) * ((Rs - Rb) * (Rb - Rx)) := mul_pos hba hP
  constructor
  · have : 0 ≤ (b + a) * (Rb - a * b) ^ 2 / ((b - a) * ((Rs - Rb) * (Rb - Rx))) := by
      positivity
    linarith
  · constructor
    · intro h
      have h0 : (b + a) * (Rb - a * b) ^ 2 / ((b - a) * ((Rs - Rb) * (Rb - Rx))) = 0 := by
        rw [← key, h, sub_self]
      rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · rcases mul_eq_zero.mp h0 with h0 | h0
        · linarith
        · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
          linarith
      · linarith
    · intro h
      have : (b + a) * (Rb - a * b) ^ 2 / ((b - a) * ((Rs - Rb) * (Rb - Rx))) = 0 := by
        rw [h]; simp
      linarith

/-- **AN-09.11 · Error magnification blows up near the pure ratios**: for `0 < Rx < Rs` it tends
to `+∞` as `Rb → Rx⁺` and as `Rb → Rs⁻` (blends dominated by sample or by spike). -/
theorem errorMagnification_tendsto_atTop (Rx Rs : ℝ) (hRx : 0 < Rx) (hRxs : Rx < Rs) :
    Tendsto (errorMagnification Rx Rs) (𝓝[>] Rx) atTop ∧
      Tendsto (errorMagnification Rx Rs) (𝓝[<] Rs) atTop := by
  have hRs : 0 < Rs := by linarith
  constructor
  · -- near Rx from above: M = (R (Rs-Rx)/(Rs-R)) * (R - Rx)⁻¹
    have hc : Tendsto (fun R => R * (Rs - Rx) / (Rs - R)) (𝓝[>] Rx)
        (𝓝 (Rx * (Rs - Rx) / (Rs - Rx))) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      exact ((continuous_id.mul continuous_const).tendsto Rx).div
        ((continuous_const.sub continuous_id).tendsto Rx) (by simp; linarith)
    have hC : 0 < Rx * (Rs - Rx) / (Rs - Rx) := by
      have : 0 < Rs - Rx := by linarith
      positivity
    have hinv : Tendsto (fun R => (R - Rx)⁻¹) (𝓝[>] Rx) atTop := by
      have h0 : Tendsto (fun R => R - Rx) (𝓝[>] Rx) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact ((continuous_id.sub continuous_const).tendsto' Rx 0 (by simp)).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with R hR
          simpa using hR
      exact tendsto_inv_nhdsGT_zero.comp h0
    have hprod := hc.pos_mul_atTop hC hinv
    apply hprod.congr'
    have hmem : Ioo Rx Rs ∈ 𝓝[>] Rx := Ioo_mem_nhdsGT hRxs
    filter_upwards [hmem] with R hR
    have h1 : 0 < R - Rx := by linarith [hR.1]
    have h2 : 0 < Rs - R := by linarith [hR.2]
    rw [errorMagnification, abs_of_pos (by
      have : 0 < R := by linarith [hR.1]
      have : 0 < Rs - Rx := by linarith
      positivity)]
    field_simp
  · have hc : Tendsto (fun R => R * (Rs - Rx) / (R - Rx)) (𝓝[<] Rs)
        (𝓝 (Rs * (Rs - Rx) / (Rs - Rx))) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      exact ((continuous_id.mul continuous_const).tendsto Rs).div
        ((continuous_id.sub continuous_const).tendsto Rs) (by simp; linarith)
    have hC : 0 < Rs * (Rs - Rx) / (Rs - Rx) := by
      have : 0 < Rs - Rx := by linarith
      positivity
    have hinv : Tendsto (fun R => (Rs - R)⁻¹) (𝓝[<] Rs) atTop := by
      have h0 : Tendsto (fun R => Rs - R) (𝓝[<] Rs) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact ((continuous_const.sub continuous_id).tendsto' Rs 0 (by simp)).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with R hR
          simpa using hR
      exact tendsto_inv_nhdsGT_zero.comp h0
    have hprod := hc.pos_mul_atTop hC hinv
    apply hprod.congr'
    have hmem : Ioo Rx Rs ∈ 𝓝[<] Rs := Ioo_mem_nhdsLT hRxs
    filter_upwards [hmem] with R hR
    have h1 : 0 < R - Rx := by linarith [hR.1]
    have h2 : 0 < Rs - R := by linarith [hR.2]
    rw [errorMagnification, abs_of_pos (by
      have : 0 < R := by linarith [hR.1]
      have : 0 < Rs - Rx := by linarith
      positivity)]
    field_simp

end Coelestis.Analytical
