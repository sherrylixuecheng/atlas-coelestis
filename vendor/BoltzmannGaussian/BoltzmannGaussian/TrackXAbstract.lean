import BoltzmannGaussian.IntegralGronwall
import BoltzmannGaussian.TailVanishing
import BoltzmannGaussian.WindingCorrection
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Complete abstract closure of Track X

This file formalizes the operator-level conclusions of Track X from explicit
loss/mild/kernel estimates. The actual construction of the mild evolution and
genuine Grad-kernel bounds belongs to the second formalization layer.
-/

open Filter Topology

namespace BoltzmannGaussian

/-- A pointwise homogeneous bound gives the corresponding operator-norm bound. -/
theorem operatorNormBoundFromPointwise
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖T x‖ ≤ C * ‖x‖) : ‖T‖ ≤ C :=
  T.opNorm_le_bound hC h

/-- The post-Duhamel scalar integral inequality yields the Track X operator
upper estimate on a bounded time interval. -/
theorem operatorUpperLocalizationFromMildInequality
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : ℝ → E →L[ℝ] F} {rate K T : ℝ}
    (hT : 0 ≤ T) (hrate : 0 ≤ rate) (hK : 0 ≤ K)
    (hcontinuous : ∀ x, Continuous (fun t => ‖D t x‖))
    (hineq : ∀ x t, t ∈ Set.Icc (0 : ℝ) T →
      ‖D t x‖ ≤ rate * ‖x‖ + K * ∫ s in 0..t, ‖D s x‖) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖D t‖ ≤ rate * Real.exp (K * t) := by
  intro t ht
  apply operatorNormBoundFromPointwise
    (mul_nonneg hrate (Real.exp_pos _).le)
  intro x
  exact upperLocalizationFromMildIntegralInequality hT hrate (norm_nonneg x) hK
    (hcontinuous x) (fun s _hs => norm_nonneg (D s x))
    (fun s hs => hineq x s hs) t ht

/-- Uniform bounded-time operator localization along any parameter filter follows
from a vanishing post-Duhamel rate and the scalar integral inequality. -/
theorem selectedTimeOperatorConvergenceFromMildInequality
    {ι E F : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : ι → ℝ → E →L[ℝ] F} {time rate : ι → ℝ} {K T : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K)
    (htime : ∀ i, time i ∈ Set.Icc (0 : ℝ) T)
    (hrate : Tendsto rate l (𝓝 0))
    (hrateNonneg : ∀ i, 0 ≤ rate i)
    (hcontinuous : ∀ i x, Continuous (fun t => ‖D i t x‖))
    (hineq : ∀ i x t, t ∈ Set.Icc (0 : ℝ) T →
      ‖D i t x‖ ≤ rate i * ‖x‖ + K * ∫ s in 0..t, ‖D i s x‖) :
    Tendsto (fun i => D i (time i)) l (𝓝 0) := by
  let upperRate : ι → ℝ := fun i => rate i * Real.exp (K * T)
  have hupperRate : Tendsto upperRate l (𝓝 0) := by
    simpa [upperRate] using hrate.mul_const (Real.exp (K * T))
  have hupperNonneg : ∀ i, 0 ≤ upperRate i := fun i =>
    mul_nonneg (hrateNonneg i) (Real.exp_pos _).le
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero (fun i => norm_nonneg (D i (time i))) (fun i => ?_) hupperRate
  have hi := operatorUpperLocalizationFromMildInequality hT (hrateNonneg i) hK
    (hcontinuous i) (hineq i) (time i) (htime i)
  calc
    ‖D i (time i)‖ ≤ rate i * Real.exp (K * time i) := hi
    _ ≤ rate i * Real.exp (K * T) := by
      apply mul_le_mul_of_nonneg_left _ (hrateNonneg i)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (htime i).2 hK
    _ = upperRate i := rfl

/-- An operator family converges in operator norm when its norms are squeezed by
a nonnegative scalar rate tending to zero. -/
theorem operatorFamilyTendstoZeroOfNormBound
    {ι E F : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ι → E →L[ℝ] F} {rate : ι → ℝ}
    (hrate : Tendsto rate l (𝓝 0))
    (_hrateNonneg : ∀ i, 0 ≤ rate i)
    (hbound : ∀ i, ‖T i‖ ≤ rate i) :
    Tendsto T l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  exact squeeze_zero (fun i => norm_nonneg (T i)) hbound hrate

/-- Pointwise upper localization with a vanishing homogeneous rate implies
operator-norm localization. -/
theorem operatorFamilyTendstoZeroOfPointwiseRate
    {ι E F : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ι → E →L[ℝ] F} {rate : ι → ℝ}
    (hrate : Tendsto rate l (𝓝 0))
    (hrateNonneg : ∀ i, 0 ≤ rate i)
    (hpoint : ∀ i x, ‖T i x‖ ≤ rate i * ‖x‖) :
    Tendsto T l (𝓝 0) := by
  apply operatorFamilyTendstoZeroOfNormBound hrate hrateNonneg
  intro i
  exact operatorNormBoundFromPointwise (hrateNonneg i) (hpoint i)

/-- Lift the filter-level low/high scalar closure to convergence of vectors in a
normed space. -/
theorem fixedDatumTendstoOfLowHighBound
    {ι E : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ι → ℝ} {D : ι → E} {τ ζ : ℝ → ℝ} {A B C : ℝ}
    (hε : Tendsto ε l (𝓝 0))
    (hτ : Tendsto τ atTop (𝓝 0))
    (hζ : Tendsto ζ atTop (𝓝 0))
    (hbound : ∀ R : ℝ, 0 < R → ∀ i : ι,
      ‖D i‖ ≤ C * (|ε i| * R * A + τ R + ζ R * B)) :
    Tendsto D l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  exact lowHighSplitConvergenceFilter hε hτ hζ
    (fun i => norm_nonneg (D i)) hbound

/-- Fixed-datum convergence on a tail-controlled datum can coexist with failure
of full-space operator-norm convergence witnessed by another unit-ball datum. -/
theorem fixedDatumConvergenceAndOperatorNormFailure
    {ι E F : Type*} {l : Filter ι} [NeBot l]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ι → E →L[ℝ] F} {ε : ι → ℝ} {tailDatum witness : E}
    {τ ζ : ℝ → ℝ} {A B C c : ℝ}
    (hε : Tendsto ε l (𝓝 0))
    (hτ : Tendsto τ atTop (𝓝 0))
    (hζ : Tendsto ζ atTop (𝓝 0))
    (htail : ∀ R : ℝ, 0 < R → ∀ i : ι,
      ‖T i tailDatum‖ ≤ C * (|ε i| * R * A + τ R + ζ R * B))
    (hc : 0 < c) (hwitness : ‖witness‖ ≤ 1)
    (hlower : ∀ᶠ i in l, c ≤ ‖T i witness‖) :
    Tendsto (fun i => T i tailDatum) l (𝓝 0) ∧ ¬ Tendsto T l (𝓝 0) := by
  constructor
  · exact fixedDatumTendstoOfLowHighBound hε hτ hζ htail
  · exact fixedWitnessPrecludesOperatorNormConvergence hc hwitness hlower

/-- A matching linear upper/lower estimate is equivalent to a two-sided bound
on the normalized operator size. -/
theorem normalizedHardMatchingBounds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} {ε c C : ℝ} (hε : 0 < ε)
    (hlower : c * ε ≤ ‖T‖) (hupper : ‖T‖ ≤ C * ε) :
    c ≤ ‖T‖ / ε ∧ ‖T‖ / ε ≤ C := by
  constructor
  · exact (le_div_iff₀ hε).2 (by simpa [mul_comm] using hlower)
  · exact (div_le_iff₀ hε).2 (by simpa [mul_comm] using hupper)

/-- Two corrections tending to zero cannot destroy an eventual positive
transport signal. -/
theorem eventualTwoCorrectionLowerBound
    {ι E : Type*} {l : Filter ι}
    [SeminormedAddCommGroup E]
    {transport correction₁ correction₂ : ι → E} {signal : ℝ}
    (hsignal : 0 < signal)
    (htransport : ∀ᶠ i in l, signal ≤ ‖transport i‖)
    (hcorrection₁ : Tendsto (fun i => ‖correction₁ i‖) l (𝓝 0))
    (hcorrection₂ : Tendsto (fun i => ‖correction₂ i‖) l (𝓝 0)) :
    ∀ᶠ i in l, signal / 2 ≤ ‖transport i + correction₁ i + correction₂ i‖ := by
  have hquarter : 0 < signal / 4 := by positivity
  have hsmall₁ : ∀ᶠ i in l, ‖correction₁ i‖ < signal / 4 :=
    hcorrection₁.eventually (Iio_mem_nhds hquarter)
  have hsmall₂ : ∀ᶠ i in l, ‖correction₂ i‖ < signal / 4 :=
    hcorrection₂.eventually (Iio_mem_nhds hquarter)
  filter_upwards [htransport, hsmall₁, hsmall₂] with i hi hi1 hi2
  exact twoCorrectionLowerBound (le_of_lt hsignal) hi (le_of_lt hi1) (le_of_lt hi2)

/-- Abstract phase separation: a supercritical family with a vanishing upper
rate converges in operator norm, while a critical family with one persistent
unit-ball witness does not. -/
theorem abstractOperatorPhaseSeparation
    {ι κ E F : Type*} {l : Filter ι} {m : Filter κ} [NeBot m]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {supercritical : ι → E →L[ℝ] F} {critical : κ → E →L[ℝ] F}
    {rate : ι → ℝ} {witness : E} {c : ℝ}
    (hrate : Tendsto rate l (𝓝 0))
    (hrateNonneg : ∀ i, 0 ≤ rate i)
    (hupper : ∀ i, ‖supercritical i‖ ≤ rate i)
    (hc : 0 < c) (hwitness : ‖witness‖ ≤ 1)
    (hlower : ∀ᶠ k in m, c ≤ ‖critical k witness‖) :
    Tendsto supercritical l (𝓝 0) ∧ ¬ Tendsto critical m (𝓝 0) := by
  exact ⟨operatorFamilyTendstoZeroOfNormBound hrate hrateNonneg hupper,
    fixedWitnessPrecludesOperatorNormConvergence hc hwitness hlower⟩

/-- Compact-parameter uniformity is inherited when the transport signal has one
common positive lower bound and both corrections vanish uniformly along the
selection filter. -/
theorem compactUniformLowerBoundFromCorrections
    {ι E : Type*} {l : Filter ι}
    [SeminormedAddCommGroup E]
    {transport correction₁ correction₂ : ι → E} {signal : ℝ}
    (hsignal : 0 < signal)
    (htransport : ∀ᶠ i in l, signal ≤ ‖transport i‖)
    (hcorrection₁ : Tendsto (fun i => ‖correction₁ i‖) l (𝓝 0))
    (hcorrection₂ : Tendsto (fun i => ‖correction₂ i‖) l (𝓝 0)) :
    ∃ c > 0, ∀ᶠ i in l,
      c ≤ ‖transport i + correction₁ i + correction₂ i‖ := by
  refine ⟨signal / 2, half_pos hsignal, ?_⟩
  exact eventualTwoCorrectionLowerBound hsignal htransport hcorrection₁ hcorrection₂

end BoltzmannGaussian
