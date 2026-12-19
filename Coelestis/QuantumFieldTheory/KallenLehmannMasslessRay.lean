import Mathlib

/-!
# QF-20 · Invariant measure on a forward massless ray in 1+1 dimensions

On either open null ray write the momentum as (u,±u), with u > 0.
A boost dilates u by exp(t) or exp(−t); both actions generate all positive
dilations. Taking log u therefore turns a locally finite boost-invariant
measure into translation-invariant Lebesgue measure times one constant.
Pushing back gives the unique invariant measure on the ray up to
normalization. The origin, the field-derived positive spectral measure
and higher-dimensional light cones are separate.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

/-- Boost invariance and local finiteness force the law on an open null ray
to be a multiple of the pushforward of Lebesgue measure by exp. -/
theorem kl_massless_ray_measure (μ : Measure ℝ)
    (hPos : ∀ᵐ u ∂μ, 0 < u)
    (hFinite : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 → μ K < ∞)
    (hBoost : ∀ t : ℝ, μ.map (fun u => Real.exp t * u) = μ) :
    ∃! c : ℝ≥0∞, μ.map Real.log = c • volume ∧ μ = c • volume.map Real.exp := by
  let ν := μ.map Real.log
  have hExp := Real.continuous_exp.measurable
  haveI : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro K hK
    change μ.map Real.log K < ∞
    rw [Measure.map_apply Real.measurable_log hK.measurableSet]
    have hPre : Real.log ⁻¹' K =ᵐ[μ] Real.exp '' K := by
      filter_upwards [hPos] with u hu
      change Real.log u ∈ K ↔ u ∈ Real.exp '' K
      constructor
      · intro huK
        exact ⟨Real.log u, huK, Real.exp_log hu⟩
      · rintro ⟨v, hv, rfl⟩
        simpa only [Real.log_exp] using hv
    rw [measure_congr hPre]
    exact hFinite _ (hK.image Real.continuous_exp) (by rintro _ ⟨v, _, rfl⟩; exact Real.exp_pos v)
  haveI : Measure.IsAddLeftInvariant ν := by
    constructor
    intro t
    have hDil : Measurable (fun u : ℝ => Real.exp t * u) := measurable_const.mul measurable_id
    have hAdd : Measurable (fun v : ℝ => t + v) := measurable_const.add measurable_id
    change (μ.map Real.log).map (fun v : ℝ => t + v) = μ.map Real.log
    calc
      _ = (μ.map (fun u => Real.exp t * u)).map Real.log := by
        rw [Measure.map_map hAdd Real.measurable_log, Measure.map_map Real.measurable_log hDil]
        apply Measure.map_congr
        filter_upwards [hPos] with u hu
        change t + Real.log u = Real.log (Real.exp t * u)
        rw [Real.log_mul (Real.exp_ne_zero t) hu.ne', Real.log_exp]
      _ = _ := by rw [hBoost t]
  let W : Set ℝ := Icc 0 1
  have hW : (volume : Measure ℝ) W = 1 := by norm_num [W, Real.volume_Icc]
  have hEq : ν = (ν W) • (volume : Measure ℝ) := by
    have hh := Measure.isAddLeftInvariant_eq_smul ν (volume : Measure ℝ)
    have hNorm := congrArg (fun ρ : Measure ℝ => ρ W) hh
    change ν W = _ at hNorm
    rw [Measure.smul_apply, hW] at hNorm
    change ν W = (ν.addHaarScalarFactor volume : ℝ≥0∞) * 1 at hNorm
    rw [mul_one] at hNorm
    exact hh.trans (congrArg (fun c : ℝ≥0∞ => c • (volume : Measure ℝ)) hNorm.symm)
  have hBack : ν.map Real.exp = μ := by
    dsimp only [ν]
    rw [Measure.map_map hExp Real.measurable_log]
    calc
      μ.map (Real.exp ∘ Real.log) = μ.map id := by
        apply Measure.map_congr
        filter_upwards [hPos] with u hu
        exact Real.exp_log hu
      _ = μ := Measure.map_id
  refine ⟨ν W, ⟨hEq, ?_⟩, ?_⟩
  · calc
      μ = ν.map Real.exp := hBack.symm
      _ = ((ν W) • (volume : Measure ℝ)).map Real.exp :=
        congrArg (fun ρ : Measure ℝ => ρ.map Real.exp) hEq
      _ = _ := Measure.map_smul _ hExp.aemeasurable
  · intro c hc
    have h := congrArg (fun ρ : Measure ℝ => ρ W) hc.1
    change ν W = (c • (volume : Measure ℝ)) W at h
    rw [Measure.smul_apply, hW] at h
    change ν W = c * 1 at h
    simpa only [mul_one] using h.symm

/-- Null momentum embeddings for the two energy-positive branches.
The sign of the rapidity changes between the branches. -/
theorem kl_massless_ray_boost_coordinates (t u : ℝ) (right : Bool) :
    let p : ℝ × ℝ := (u, if right then u else -u)
    let v := Real.exp (if right then t else -t) * u
    p.1 ^ 2 - p.2 ^ 2 = 0 ∧
      ((Real.exp t * (p.1 + p.2) + Real.exp (-t) * (p.1 - p.2)) / 2,
       (Real.exp t * (p.1 + p.2) - Real.exp (-t) * (p.1 - p.2)) / 2) =
        (v, if right then v else -v) := by
  cases right <;> dsimp <;> constructor
  · ring
  · apply Prod.ext <;> dsimp <;> ring
  · ring
  · apply Prod.ext <;> dsimp <;> ring

end Coelestis.QuantumFieldTheory
