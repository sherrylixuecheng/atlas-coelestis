import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# AN-09 · Isotope dilution analysis (statement)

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

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Analytical/IsotopeDilution.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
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
  sorry

/-- **AN-09.2 · The blend ratio is a weighted mean** of the sample and spike ratios, weighted by
the reference-isotope amounts each contributes. -/
theorem blendRatio_eq_weighted (Rx θx Nx Rs θs Ns : ℝ) (hDen : θx * Nx + θs * Ns ≠ 0) :
    blendRatio Rx θx Nx Rs θs Ns =
      (θx * Nx / (θx * Nx + θs * Ns)) * Rx + (θs * Ns / (θx * Nx + θs * Ns)) * Rs := by
  sorry

/-- **AN-09.3 · The blend ratio lies strictly between** the sample and spike ratios when both
amounts are positive (stated for `Rx < Rs`; the other order follows by symmetry). -/
theorem blendRatio_mem_Ioo (Rx θx Nx Rs θs Ns : ℝ) (hθx : 0 < θx) (hθs : 0 < θs)
    (hNx : 0 < Nx) (hNs : 0 < Ns) (hRxs : Rx < Rs) :
    blendRatio Rx θx Nx Rs θs Ns ∈ Ioo Rx Rs := by
  sorry

/-- **AN-09.4 · Isotope dilution equation.** For distinct sample and spike ratios, positive
abundances, `Nx ≥ 0` and `Ns > 0`, the blend ratio differs from `Rx` and determines the sample
amount: `Nx = Ns (θs/θx) (Rs − Rb)/(Rb − Rx)` with `Rb = blendRatio …`. -/
theorem isotope_dilution_equation (Rx θx Nx Rs θs Ns : ℝ) (hθx : 0 < θx) (hθs : 0 < θs)
    (hNx : 0 ≤ Nx) (hNs : 0 < Ns) (hRxs : Rx ≠ Rs) :
    blendRatio Rx θx Nx Rs θs Ns ≠ Rx ∧
      Nx = isotopeDilutionAmount Rx Rs θx θs Ns (blendRatio Rx θx Nx Rs θs Ns) := by
  sorry

/-- **AN-09.5 · The blend ratio identifies the sample amount**: different amounts `Nx ≥ 0`
give different blend ratios. -/
theorem blendRatio_injOn (Rx θx Rs θs Ns : ℝ) (hθx : 0 < θx) (hθs : 0 < θs) (hNs : 0 < Ns)
    (hRxs : Rx ≠ Rs) :
    InjOn (fun Nx => blendRatio Rx θx Nx Rs θs Ns) (Ici 0) := by
  sorry

/-- **AN-09.6 · Radiotracer isotope dilution (dilution of specific activity).** A tracer of
mass `ms > 0` and specific activity `Ss > 0` (activity `A = Ss ms`) is mixed with an unknown
mass `mx ≥ 0` of the same substance; a homogeneous recovered portion of mass `mr > 0` carries
activity `ar` with `ar (mx + ms) = A mr`. Then `mx = ms (Ss / Sb − 1)`, `Sb = ar / mr`. -/
theorem specific_activity_dilution (mx ms Ss A mr ar : ℝ) (hmx : 0 ≤ mx) (hms : 0 < ms)
    (hSs : 0 < Ss) (hmr : 0 < mr) (hTracer : A = Ss * ms)
    (hHom : ar * (mx + ms) = A * mr) :
    mx = ms * (Ss / (ar / mr) - 1) := by
  sorry

/-- **AN-09.7 · Sensitivity of the computed amount to the blend ratio**:
`dNx/dRb = −Ns (θs/θx)(Rs − Rx)/(Rb − Rx)²` for `Rb ≠ Rx`. -/
theorem isotopeDilutionAmount_hasDerivAt (Rx Rs θx θs Ns Rb : ℝ) (hRb : Rb ≠ Rx) :
    HasDerivAt (fun R => isotopeDilutionAmount Rx Rs θx θs Ns R)
      (-(Ns * (θs / θx) * (Rs - Rx) / (Rb - Rx) ^ 2)) Rb := by
  sorry

/-- **AN-09.8 · Error magnification is the relative sensitivity**:
`|Rb · (dNx/dRb) / Nx| = errorMagnification Rx Rs Rb` for `Rb ∉ {Rx, Rs}` and nonzero
abundances and spike amount. -/
theorem errorMagnification_eq_relative_sensitivity (Rx Rs θx θs Ns Rb : ℝ)
    (hθx : θx ≠ 0) (hθs : θs ≠ 0) (hNs : Ns ≠ 0) (hRbx : Rb ≠ Rx) (hRbs : Rb ≠ Rs) :
    |Rb * deriv (fun R => isotopeDilutionAmount Rx Rs θx θs Ns R) Rb /
        isotopeDilutionAmount Rx Rs θx θs Ns Rb| = errorMagnification Rx Rs Rb := by
  sorry

/-- **AN-09.9 · Error magnification at the geometric mean.** For `0 < Rx < Rs` the error
magnification at the geometric mean `√(Rx Rs)` is `(√Rs + √Rx)/(√Rs − √Rx)`. -/
theorem errorMagnification_geomMean (Rx Rs : ℝ) (hRx : 0 < Rx) (hRxs : Rx < Rs) :
    errorMagnification Rx Rs (√(Rx * Rs)) = (√Rs + √Rx) / (√Rs - √Rx) := by
  sorry

/-- **AN-09.10 · Optimum blend ratio.** For `0 < Rx < Rb < Rs` the error
magnification at `Rb` is at least its value at `√(Rx Rs)`, with equality only at
`Rb = √(Rx Rs)`. -/
theorem errorMagnification_ge_geomMean (Rx Rs Rb : ℝ) (hRx : 0 < Rx) (hlo : Rx < Rb)
    (hhi : Rb < Rs) :
    errorMagnification Rx Rs (√(Rx * Rs)) ≤ errorMagnification Rx Rs Rb ∧
      (errorMagnification Rx Rs Rb = errorMagnification Rx Rs (√(Rx * Rs)) ↔
        Rb = √(Rx * Rs)) := by
  sorry

/-- **AN-09.11 · Error magnification blows up near the pure ratios**: for `0 < Rx < Rs` it tends
to `+∞` as `Rb → Rx⁺` and as `Rb → Rs⁻` (blends dominated by sample or by spike). -/
theorem errorMagnification_tendsto_atTop (Rx Rs : ℝ) (hRx : 0 < Rx) (hRxs : Rx < Rs) :
    Tendsto (errorMagnification Rx Rs) (𝓝[>] Rx) atTop ∧
      Tendsto (errorMagnification Rx Rs) (𝓝[<] Rs) atTop := by
  sorry

end Coelestis.Analytical
