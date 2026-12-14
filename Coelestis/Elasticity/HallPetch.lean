import Englib.Materials.GrainSize
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# EA-13 · Hall–Petch relation from dislocation pile-ups (proof)

Proofs of the statements in `CoelestisStatements/Elasticity/HallPetch.lean`, under the same
names. Catalogue id EA-13. The yield stress reuses `Englib.GrainSize.yieldStress`; Englib's
`GrainSize.yieldStress_anti` is only non-strict, so strict decrease is proved here.

**Proof sketch.** Write `x = τa − τ₀` and `A = τ* μ b / κ > 0`. The tip stress is
`n x = κ d x² / (μ b)`, so `n x = τ*` (resp. `< τ*`) is `x² = A / d` (resp. `< A / d`).
The Hall–Petch excess `y = √A / √d > 0` satisfies `y² = A / d`; for `x, y > 0`, comparing `x²`
with `y²` is comparing `x` with `y`. Strict decrease in `d`: `√d` is strictly increasing and
`√A > 0`. The real-power form uses `√t = t^{1/2}` and `1/√d = d^{−1/2}`.
-/

namespace Coelestis.Elasticity

/-- Number of dislocations `n = κ τ d / (μ b)` in a pile-up of a grain of size `d` under the
resolved shear stress `τ` (model input; `κ` geometric constant, `μ` shear modulus, `b` Burgers
vector magnitude). -/
noncomputable def pileUpCount (κ μ b τ d : ℝ) : ℝ := κ * τ * d / (μ * b)

/-- Stress `n τ` at the tip of the pile-up (model input). -/
noncomputable def pileUpTipStress (κ μ b τ d : ℝ) : ℝ := pileUpCount κ μ b τ d * τ

/-- Slip is transmitted at applied stress `τa`: the resolved stress `τ = τa − τ₀` is positive and
the tip stress of the pile-up equals the critical stress `τ*`. -/
def SlipTransmits (κ μ b τ₀ τstar d τa : ℝ) : Prop :=
  0 < τa - τ₀ ∧ pileUpTipStress κ μ b (τa - τ₀) d = τstar

/-- Hall–Petch coefficient `k = (τ* μ b / κ)^{1/2}`. -/
noncomputable def hallPetchCoefficient (κ μ b τstar : ℝ) : ℝ := Real.sqrt (τstar * μ * b / κ)

/-- Hall–Petch yield stress `τ_y = τ₀ + k / √d`, via Englib's `GrainSize.yieldStress`. -/
noncomputable def hallPetchYield (κ μ b τ₀ τstar d : ℝ) : ℝ :=
  Englib.GrainSize.yieldStress τ₀ (hallPetchCoefficient κ μ b τstar) d

/-- The tip stress `n x = κ d x² / (μ b)` compared with `τ*` is `x²` compared with `A / d`,
`A = τ* μ b / κ`: equality form. -/
private theorem tip_eq_iff {κ μ b τstar d x : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hb : 0 < b)
    (hd : 0 < d) :
    pileUpTipStress κ μ b x d = τstar ↔ x ^ 2 = τstar * μ * b / κ / d := by
  unfold pileUpTipStress pileUpCount
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity), eq_div_iff (by positivity),
    eq_div_iff hκ.ne']
  constructor <;> intro h <;> linear_combination h

/-- Strict-inequality form of `tip_eq_iff`. -/
private theorem tip_lt_iff {κ μ b τstar d x : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hb : 0 < b)
    (hd : 0 < d) :
    pileUpTipStress κ μ b x d < τstar ↔ x ^ 2 < τstar * μ * b / κ / d := by
  unfold pileUpTipStress pileUpCount
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity),
    lt_div_iff₀ hκ]
  constructor <;> intro h <;> nlinarith [h]

/-- The Hall–Petch excess `y = √A / √d` is positive and `y² = A / d`. -/
private theorem excess_sq {κ μ b τstar d : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hb : 0 < b)
    (hτstar : 0 < τstar) (hd : 0 < d) :
    0 < hallPetchCoefficient κ μ b τstar / Real.sqrt d ∧
      (hallPetchCoefficient κ μ b τstar / Real.sqrt d) ^ 2 = τstar * μ * b / κ / d := by
  unfold hallPetchCoefficient
  refine ⟨div_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hd), ?_⟩
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd.le]

private theorem yield_sub {κ μ b τ₀ τstar d : ℝ} :
    hallPetchYield κ μ b τ₀ τstar d - τ₀ = hallPetchCoefficient κ μ b τstar / Real.sqrt d := by
  unfold hallPetchYield Englib.GrainSize.yieldStress; ring

/-- **Hall–Petch relation.** Slip is transmitted at applied stress `τa` if and only if
`τa = τ₀ + (τ* μ b / κ)^{1/2} d^{−1/2}`. -/
theorem slipTransmits_iff {κ μ b τ₀ τstar d τa : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hb : 0 < b)
    (hτstar : 0 < τstar) (hd : 0 < d) :
    SlipTransmits κ μ b τ₀ τstar d τa ↔ τa = hallPetchYield κ μ b τ₀ τstar d := by
  obtain ⟨hy, hy2⟩ := excess_sq hκ hμ hb hτstar hd
  have hsub := (yield_sub (κ := κ) (μ := μ) (b := b) (τ₀ := τ₀) (τstar := τstar) (d := d))
  unfold SlipTransmits
  rw [tip_eq_iff hκ hμ hb hd, ← hy2]
  constructor
  · rintro ⟨hx, hsq⟩
    have := (pow_left_inj₀ hx.le hy.le two_ne_zero).1 hsq
    linarith
  · intro h
    refine ⟨by linarith, ?_⟩
    rw [h, hsub]

/-- The Hall–Petch yield stress in real-power form `τ₀ + (τ* μ b / κ)^{1/2} · d^{−1/2}`. -/
theorem hallPetch_rpow {κ μ b τ₀ τstar d : ℝ} (hd : 0 < d) :
    hallPetchYield κ μ b τ₀ τstar d =
      τ₀ + (τstar * μ * b / κ) ^ (1 / 2 : ℝ) * d ^ (-(1 / 2) : ℝ) := by
  unfold hallPetchYield Englib.GrainSize.yieldStress hallPetchCoefficient
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hd.le]

/-- Below the Hall–Petch stress the tip stress is below `τ*`: for `τa > τ₀`,
`n τ < τ*` iff `τa < τ_y`. -/
theorem pileUpTipStress_lt_iff {κ μ b τ₀ τstar d τa : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hb : 0 < b)
    (hτstar : 0 < τstar) (hd : 0 < d) (hτa : τ₀ < τa) :
    pileUpTipStress κ μ b (τa - τ₀) d < τstar ↔ τa < hallPetchYield κ μ b τ₀ τstar d := by
  obtain ⟨hy, hy2⟩ := excess_sq hκ hμ hb hτstar hd
  have hsub := (yield_sub (κ := κ) (μ := μ) (b := b) (τ₀ := τ₀) (τstar := τstar) (d := d))
  rw [tip_lt_iff hκ hμ hb hd, ← hy2, pow_lt_pow_iff_left₀ (by linarith) hy.le two_ne_zero]
  constructor <;> intro h <;> linarith

/-- **Smaller grains, stronger metal.** The Hall–Petch yield stress is strictly decreasing in
the grain size `d > 0`. -/
theorem hallPetchYield_strictAntiOn {κ μ b τ₀ τstar : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hb : 0 < b)
    (hτstar : 0 < τstar) :
    StrictAntiOn (fun d => hallPetchYield κ μ b τ₀ τstar d) (Set.Ioi 0) := by
  intro d hd d' hd' hlt
  have hk : 0 < hallPetchCoefficient κ μ b τstar := Real.sqrt_pos.2 (by positivity)
  have hd0 : (0 : ℝ) < d := hd
  have hsqrt : Real.sqrt d < Real.sqrt d' := Real.sqrt_lt_sqrt hd0.le hlt
  have := div_lt_div_of_pos_left hk (Real.sqrt_pos.2 hd0) hsqrt
  have h1 := (yield_sub (κ := κ) (μ := μ) (b := b) (τ₀ := τ₀) (τstar := τstar) (d := d))
  have h2 := (yield_sub (κ := κ) (μ := μ) (b := b) (τ₀ := τ₀) (τstar := τstar) (d := d'))
  simp only
  linarith

end Coelestis.Elasticity
