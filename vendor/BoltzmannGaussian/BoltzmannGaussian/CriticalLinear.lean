import BoltzmannGaussian.Subquadratic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Critical first-order Gaussian gaps

This file formalizes the real-variable scale separation used by the critical
first-order enhancement of Paper A.  The Boltzmann characteristic construction,
positive-measure neighborhoods, and loss-frequency estimate remain external inputs.
-/

open Filter Topology

namespace BoltzmannGaussian

/-- A real power strictly below one is negligible after normalization by the
linear power. -/
theorem sublinearRatioTendsto {p : ℝ} (hp : p < 1) :
    Tendsto (fun x : ℝ => x ^ p / x ^ (1 : ℝ)) atTop (𝓝 0) := by
  have hpos : 0 < 1 - p := sub_pos.mpr hp
  refine (tendsto_rpow_neg_atTop hpos).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_sub hx]
  congr 1
  ring

/-- A fixed constant is negligible after linear normalization. -/
theorem constantOverLinearTendsto (c : ℝ) :
    Tendsto (fun x : ℝ => c / x ^ (1 : ℝ)) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (tendsto_rpow_atTop zero_lt_one)

/-- After equal quadratic Gaussian terms cancel, a sublinear loss leaves the
original positive linear coefficient. -/
theorem normalizedCriticalLinearGap {gap loss constant p : ℝ} (hp : p < 1) :
    Tendsto
      (fun x : ℝ =>
        (gap * x ^ (1 : ℝ) - loss * x ^ p - constant) / x ^ (1 : ℝ))
      atTop (𝓝 gap) := by
  have hgap : Tendsto (fun _x : ℝ => gap) atTop (𝓝 gap) := tendsto_const_nhds
  have hloss := (sublinearRatioTendsto hp).const_mul loss
  have hconstant := constantOverLinearTendsto constant
  have h := (hgap.sub hloss).sub hconstant
  simpa using h.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    simp only [Real.rpow_one]
    field_simp [hx0])

/-- On the quadratic equality boundary for Maxwellian powers, the directional
linear gap is the common inverse-temperature coefficient times the bulk-velocity
gap.  The scalar variables `uh`, `uc`, and `e` represent directional components. -/
theorem criticalMaxwellianDirectionalGap
    {α β Th Tc uh uc e lam : ℝ}
    (hhot : α / Th = lam) (hcold : β / Tc = lam) :
    (α / Th * uh - β / Tc * uc) * e = lam * (uh - uc) * e := by
  rw [hhot, hcold]
  ring

/-- Vector version of the critical Maxwellian identity, evaluated by an arbitrary
real linear functional. This covers directional inner-product evaluation without
making the ambient velocity-space structure part of the theorem. -/
theorem criticalMaxwellianLinearFunctionalGap
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ell : E →ₗ[ℝ] ℝ) {α β Th Tc lam : ℝ} {uh uc : E}
    (hhot : α / Th = lam) (hcold : β / Tc = lam) :
    α / Th * ell uh - β / Tc * ell uc = lam * ell (uh - uc) := by
  rw [hhot, hcold, map_sub]
  ring

/-- For a linear loss, the manuscript's small-time condition is exactly
positivity of the residual linear coefficient. -/
theorem criticalLinearLossCoefficientPositive
    {gap lossRate time : ℝ} (h : lossRate * time < gap) :
    0 < gap - lossRate * time := by
  linarith

/-- A logarithmic polynomial prefactor is negligible at the linear scale. -/
theorem logOverLinearTendsto :
    Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  simpa [id] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

/-- The complete critical comparison used in Paper A, including a logarithmic
prefactor, retains the positive linear coefficient when the loss is sublinear. -/
theorem normalizedCriticalLinearGapWithLog
    {gap loss logCoeff constant p : ℝ} (hp : p < 1) :
    Tendsto
      (fun x : ℝ =>
        (gap * x - loss * x ^ p - logCoeff * Real.log x - constant) / x)
      atTop (𝓝 gap) := by
  have hbase := normalizedCriticalLinearGap
    (gap := gap) (loss := loss) (constant := constant) hp
  have hlog := logOverLinearTendsto.const_mul logCoeff
  have h := hbase.sub hlog
  have heq :
      (fun x : ℝ =>
        (gap * x ^ (1 : ℝ) - loss * x ^ p - constant) / x ^ (1 : ℝ) -
          logCoeff * (Real.log x / x)) =ᶠ[atTop]
      (fun x : ℝ =>
        (gap * x - loss * x ^ p - logCoeff * Real.log x - constant) / x) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_one]
    field_simp [hx]
    ring
  simpa using h.congr' heq

/-- At linear loss, the normalized comparison converges to the exact residual
coefficient `gap - lossRate * time`. -/
theorem normalizedCriticalLinearGapAtLinearLoss
    {gap lossRate time logCoeff constant : ℝ} :
    Tendsto
      (fun x : ℝ =>
        (gap * x - lossRate * time * x - logCoeff * Real.log x - constant) / x)
      atTop (𝓝 (gap - lossRate * time)) := by
  have hmain : Tendsto (fun _x : ℝ => gap - lossRate * time) atTop
      (𝓝 (gap - lossRate * time)) := tendsto_const_nhds
  have hlog := logOverLinearTendsto.const_mul logCoeff
  have hconstant := constantOverLinearTendsto constant
  have h := (hmain.sub hlog).sub hconstant
  have heq :
      (fun x : ℝ => gap - lossRate * time - logCoeff * (Real.log x / x) -
        constant / x ^ (1 : ℝ)) =ᶠ[atTop]
      (fun x : ℝ =>
        (gap * x - lossRate * time * x - logCoeff * Real.log x - constant) / x) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_one]
    field_simp [hx]
  simpa using h.congr' heq

/-- A positive normalized critical coefficient is eventually positive. -/
theorem criticalLinearGapEventuallyPositive
    {F : ℝ → ℝ} {gap : ℝ} (hF : Tendsto F atTop (𝓝 gap)) (hgap : 0 < gap) :
    ∀ᶠ x : ℝ in atTop, 0 < F x := by
  exact hF.eventually (Ioi_mem_nhds hgap)

/-- The unnormalized critical comparison diverges to positive infinity for a
sublinear loss once logarithmic and constant prefactors are included. -/
theorem criticalLinearGapTendstoAtTop
    {gap loss logCoeff constant p : ℝ} (hgap : 0 < gap) (hp : p < 1) :
    Tendsto
      (fun x : ℝ => gap * x - loss * x ^ p - logCoeff * Real.log x - constant)
      atTop atTop := by
  have hnorm := normalizedCriticalLinearGapWithLog
    (gap := gap) (loss := loss) (logCoeff := logCoeff) (constant := constant) hp
  have hmul := hnorm.pos_mul_atTop hgap tendsto_id
  have heq :
      (fun x : ℝ =>
        ((gap * x - loss * x ^ p - logCoeff * Real.log x - constant) / x) * id x) =ᶠ[atTop]
      (fun x : ℝ => gap * x - loss * x ^ p - logCoeff * Real.log x - constant) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    simp only [id_eq]
    field_simp [hx]
  exact hmul.congr' heq

/-- At the linear-loss endpoint, the manuscript's positive residual coefficient
condition implies divergence of the full comparison, including logarithmic and
constant prefactors. -/
theorem criticalLinearLossGapTendstoAtTop
    {gap lossRate time logCoeff constant : ℝ}
    (hresidual : 0 < gap - lossRate * time) :
    Tendsto
      (fun x : ℝ =>
        gap * x - lossRate * time * x - logCoeff * Real.log x - constant)
      atTop atTop := by
  have hnorm := normalizedCriticalLinearGapAtLinearLoss
    (gap := gap) (lossRate := lossRate) (time := time)
    (logCoeff := logCoeff) (constant := constant)
  have hmul := hnorm.pos_mul_atTop hresidual tendsto_id
  have heq :
      (fun x : ℝ =>
        ((gap * x - lossRate * time * x - logCoeff * Real.log x - constant) / x) *
          id x) =ᶠ[atTop]
      (fun x : ℝ =>
        gap * x - lossRate * time * x - logCoeff * Real.log x - constant) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    simp only [id_eq]
    field_simp [hx]
  exact hmul.congr' heq

/-- If a coefficient is bounded by every positive relaxation of another one,
then it is bounded by that coefficient itself. This is the order core of the
universal Gaussian-envelope remark. -/
theorem le_of_forall_positiveSlack {target source : ℝ}
    (h : ∀ η : ℝ, 0 < η → target ≤ source + η) : target ≤ source := by
  by_contra hnot
  have hlt : source < target := lt_of_not_ge hnot
  have heta : 0 < (target - source) / 2 := by linarith
  have hbound := h ((target - source) / 2) heta
  linarith

/-- Family form of the universal-envelope order principle. -/
theorem universalEnvelopeFamilyBound {I : Type*} {target : ℝ} {source : I → ℝ}
    (h : ∀ i η, 0 < η → target ≤ source i + η) :
    ∀ i, target ≤ source i := by
  intro i
  exact le_of_forall_positiveSlack (fun η hη => h i η hη)

end BoltzmannGaussian
