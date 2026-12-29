import CoelestisStatements.Surface.WulffHullTranslate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Basic.Real.Pointwise

/-!
# SF-09 · Wulff inequality for closed C¹ curves

**Theory.** Planar Wulff inequality with a general Wulff shape `W` against curved competitors. Let
`W ⊆ ℝ²` be bounded with `0 ∈ interior W`, with support function `h_W(u) = sup_{p ∈ W} p × u`
evaluated at a vector `u` (`wulffSetSupportVec`; for `u = ℓ (cos ψ, sin ψ)`, `ℓ ≥ 0`, this is
`ℓ · h_W(n(ψ))` with the outward normal `n(ψ) = (sin ψ, −cos ψ)` of round 6,
`wulffSetSupportVec_smul_dir`). A competitor is a closed curve `γ : [0,1] → ℝ²`. Its energy is
`E_W(γ) = ∫₀¹ h_W(γ'(t)) dt = ∫₀¹ h_W(n(t)) |γ'(t)| dt` (`wulffCurveEnergy`) and twice its signed area
is `2A(γ) = ∫₀¹ (x y' − y x') dt` (`wulffCurveArea2`), both with `deriv γ`.

**Result.** `wulff_curve_energy_sq`: `(2A(γ)) · (2|W|) ≤ E_W(γ)²`, i.e. `E_W(γ)² ≥ 4 |W| A(γ)`, `|W|`
the Lebesgue measure of `W`.

**Assumptions.** `W` bounded, `0 ∈ interior W` (compactness, convexity, measurability not used).
`γ` continuous on `[0,1]`, `HasDerivAt γ (γ' t) t` for `t ∈ (0,1)`, `γ'` continuous on `[0,1]`
(C¹ up to the endpoints), `γ 0 = γ 1`. No simplicity, orientation or regularity of the trace is
assumed (signed area); `γ'` may vanish.

**Not covered.** Equality case for curves; rectifiable or Lipschitz (non-C¹) curves; dimension three.

**Proof sketch.** Inscribed polygon with vertices `γ(k/n)`. Edge `k` is `∫_{t_k}^{t_{k+1}} γ'` (FTC),
and `h_W(∫ g) ≤ ∫ h_W(g)` because `p × ∫ g = ∫ p × g ≤ ∫ h_W(g)` for each `p ∈ W`
(`wcv_supp_integral_le`), so the polygon's energy is at most `E_W(γ)` and nonnegative (`0 ∈ W`).
SF-09.12 (`wulff_body_volume_energy_sq`) for the polygon gives `S_n · 2|W| ≤ E_W(γ)²`. The shoelace
sum `S_n = ∑ γ(t_k) × γ(t_{k+1}) = ∑ ∫ γ(t_k) × γ'` differs from `∫ γ × γ'` by at most `2ηM`
(`η` the modulus of uniform continuity of `γ` at mesh `1/n`, `M = max |γ'|`); let `η → 0`.

Catalogue: SF-09 (proposed SF-09.15; helpers unnumbered).

Statement file: proofs are `sorry`; see `Coelestis/Surface/WulffCurve.lean`.
-/

set_option autoImplicit false

open Real

namespace Coelestis.Surface

open Set MeasureTheory Pointwise

/-- Support function of `S` evaluated at a vector: `h_S(u) = sup_{p ∈ S} p × u`. For
`u = ℓ (cos ψ, sin ψ)` with `ℓ ≥ 0` it is `ℓ · h_S(n(ψ))` (`wulffSetSupportVec_smul_dir`). -/
noncomputable def wulffSetSupportVec (S : Set (ℝ × ℝ)) (u : ℝ × ℝ) : ℝ :=
  sSup ((fun p => wulffPolyCross p u) '' S)

/-- Anisotropic energy `∫₀¹ h_S(γ'(t)) dt = ∫₀¹ h_S(n(t)) |γ'(t)| dt` of a parametrized curve. -/
noncomputable def wulffCurveEnergy (S : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, wulffSetSupportVec S (deriv γ t)

/-- Twice the signed area of a parametrized curve: `∫₀¹ (x y' − y x') dt`. -/
noncomputable def wulffCurveArea2 (γ : ℝ → ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, wulffPolyCross (γ t) (deriv γ t)

/-- `h_S(ℓ d(ψ)) = ℓ h_S(n(ψ))` for `ℓ ≥ 0`: the curve energy density is `h_S(n)·|γ'|`. -/
theorem wulffSetSupportVec_smul_dir (S : Set (ℝ × ℝ)) (ℓ ψ : ℝ) (hℓ : 0 ≤ ℓ) :
    wulffSetSupportVec S (ℓ • wulffPolyDir ψ) = ℓ * wulffSetSupport S ψ := by
  sorry

/-- **Wulff inequality for closed C¹ curves (SF-09, proposed SF-09.15).** For bounded `W` with
`0 ∈ interior W` and a closed curve `γ : [0,1] → ℝ²` (continuous on `[0,1]`, with derivative `γ'` on
`(0,1)` extending continuously to `[0,1]`, `γ 0 = γ 1`):
`(2A(γ)) · (2|W|) ≤ E_W(γ)²`, i.e. `E_W(γ)² ≥ 4 · |W| · A(γ)` with `|W|` the Lebesgue measure,
`E_W(γ) = ∫₀¹ h_W(γ')` and `2A(γ) = ∫₀¹ γ × γ'`. -/
theorem wulff_curve_energy_sq (W : Set (ℝ × ℝ)) (hW : Bornology.IsBounded W)
    (h0 : (0 : ℝ × ℝ) ∈ interior W) (γ γ' : ℝ → ℝ × ℝ) (hcont : ContinuousOn γ (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc 0 1))
    (hclosed : γ 0 = γ 1) :
    wulffCurveArea2 γ * (2 * (volume W).toReal) ≤ wulffCurveEnergy W γ ^ 2 := by
  sorry


/-! Proof-only definitions of the proof file, mirrored verbatim (landing 2026-12-28) so that both
trees declare the same definitions. No theorem statement uses them. -/

section ProofOnlyMirror

open Real
open Set MeasureTheory Pointwise

/-- `p × ·` as a continuous linear map. -/
noncomputable def wcvCrossL (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ

/-- Walk entry `(arg u, |u|)` of a vector `u`. -/
noncomputable def wcvEntry (u : ℝ × ℝ) : ℝ × ℝ :=
  (Complex.arg (⟨u.1, u.2⟩ : ℂ), ‖(⟨u.1, u.2⟩ : ℂ)‖)

end ProofOnlyMirror

end Coelestis.Surface
