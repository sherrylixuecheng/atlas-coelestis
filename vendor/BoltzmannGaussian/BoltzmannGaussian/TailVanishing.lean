import BoltzmannGaussian.HighOutput
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Tail-vanishing two-stage limits

This file formalizes the real-variable low/high velocity split behind Track X's
fixed-data freezing proposition. The Duhamel identity, tail estimates for the
actual collision operator, and mild evolution remain external analytic inputs.
-/

open Filter Topology

namespace BoltzmannGaussian

/-- Two vanishing tail terms remain vanishing after a fixed linear combination. -/
theorem tailCombinationTendsto
    {τ ζ : ℝ → ℝ} (hτ : Tendsto τ atTop (𝓝 0))
    (hζ : Tendsto ζ atTop (𝓝 0)) (B C : ℝ) :
    Tendsto (fun R => C * (τ R + ζ R * B)) atTop (𝓝 0) := by
  have hzB : Tendsto (fun R => ζ R * B) atTop (𝓝 0) := by
    simpa [mul_comm] using hζ.const_mul B
  simpa using (hτ.add hzB).const_mul C

/-- For a fixed velocity cutoff, the low-velocity transport contribution
vanishes with the transport parameter. -/
theorem fixedRadiusTransportTermTendsto
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (R A C : ℝ) :
    Tendsto (fun n => C * (|ε n| * R * A)) atTop (𝓝 0) := by
  have habs : Tendsto (fun n => |ε n|) atTop (𝓝 0) := by
    simpa using hε.abs
  have h := (habs.const_mul (R * A)).const_mul C
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

/-- If a tail quantity is nonnegative and bounded by a vanishing high-output
modulus times a fixed norm, then the tail quantity vanishes. -/
theorem kernelMapsToVanishingTail
    {τ ζ : ℝ → ℝ} {N : ℝ}
    (hζ : Tendsto ζ atTop (𝓝 0))
    (hτnonneg : ∀ R, 0 ≤ τ R)
    (hτ : ∀ R, τ R ≤ ζ R * N) :
    Tendsto τ atTop (𝓝 0) := by
  apply squeeze_zero hτnonneg hτ
  simpa [mul_comm] using hζ.const_mul N

/-- An eventual positive lower bound along any nontrivial filter rules out
convergence to zero. -/
theorem eventualPositiveLowerBoundPrecludesZeroLimit
    {ι : Type*} {l : Filter ι} [NeBot l] {D : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hlower : ∀ᶠ i in l, c ≤ D i) :
    ¬ Tendsto D l (𝓝 0) := by
  intro hD
  have hsmall : ∀ᶠ i in l, D i < c := hD.eventually (Iio_mem_nhds hc)
  obtain ⟨i, hilow, hismall⟩ := (hlower.and hsmall).exists
  exact (not_lt_of_ge hilow) hismall

/-- A uniform positive lower bound rules out sequential convergence to zero.
This is the scalar logical bridge from Track X's winding lower bounds to failure
of full-space operator-norm convergence. -/
theorem uniformPositiveLowerBoundPrecludesZeroLimit
    {D : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlower : ∀ᶠ n : ℕ in atTop, c ≤ D n) :
    ¬ Tendsto D atTop (𝓝 0) :=
  eventualPositiveLowerBoundPrecludesZeroLimit hc hlower

/-- A fixed witness in the unit ball transfers its output lower bound to the
operator norm. -/
theorem fixedWitnessOperatorLowerBound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} {x : E} {c : ℝ}
    (hx : ‖x‖ ≤ 1) (hlower : c ≤ ‖T x‖) : c ≤ ‖T‖ :=
  hlower.trans (T.unit_le_opNorm x hx)

/-- An eventual fixed-witness lower bound rules out operator-norm convergence
to zero along any nontrivial filter. -/
theorem fixedWitnessPrecludesOperatorNormConvergence
    {ι E F : Type*} {l : Filter ι} [NeBot l]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ι → E →L[ℝ] F} {x : E} {c : ℝ}
    (hc : 0 < c) (hx : ‖x‖ ≤ 1)
    (hlower : ∀ᶠ i in l, c ≤ ‖T i x‖) :
    ¬ Tendsto T l (𝓝 0) := by
  intro hT
  have hop : ∀ᶠ i in l, c ≤ ‖T i‖ :=
    hlower.mono fun i hi => fixedWitnessOperatorLowerBound hx hi
  have hnorm : Tendsto (fun i => ‖T i‖) l (𝓝 0) := by
    simpa using hT.norm
  exact eventualPositiveLowerBoundPrecludesZeroLimit hc hop hnorm

/-- A scalar correction with coefficient below one can be absorbed. -/
theorem absorbSmallCorrection
    {D q κ : ℝ} (hκ : κ < 1) (hbound : D ≤ q + κ * D) :
    D ≤ q / (1 - κ) := by
  apply (le_div_iff₀ (sub_pos.mpr hκ)).2
  nlinarith

/-- Filter-level absorption closure for a vanishing forcing term. -/
theorem absorbedErrorTendstoFilter
    {ι : Type*} {l : Filter ι} {D q : ι → ℝ} {κ : ℝ} (hκ : κ < 1)
    (hq : Tendsto q l (𝓝 0))
    (hDnonneg : ∀ i, 0 ≤ D i)
    (hbound : ∀ i, D i ≤ q i + κ * D i) :
    Tendsto D l (𝓝 0) := by
  apply squeeze_zero hDnonneg (fun i => absorbSmallCorrection hκ (hbound i))
  simpa using hq.div_const (1 - κ)

/-- Sequential specialization of the absorption closure. -/
theorem absorbedErrorTendsto
    {D q : ℕ → ℝ} {κ : ℝ} (hκ : κ < 1)
    (hq : Tendsto q atTop (𝓝 0))
    (hDnonneg : ∀ n, 0 ≤ D n)
    (hbound : ∀ n, D n ≤ q n + κ * D n) :
    Tendsto D atTop (𝓝 0) :=
  absorbedErrorTendstoFilter hκ hq hDnonneg hbound

/-- Filter-level low/high velocity closure: choose the tail cutoff first and
then let the transport parameter vanish. This is the exact quantifier core of
Track X's fixed-data tail-subspace proposition. -/
theorem lowHighSplitConvergenceFilter
    {ι : Type*} {l : Filter ι} {ε D : ι → ℝ} {τ ζ : ℝ → ℝ} {A B C : ℝ}
    (hε : Tendsto ε l (𝓝 0))
    (hτ : Tendsto τ atTop (𝓝 0))
    (hζ : Tendsto ζ atTop (𝓝 0))
    (hDnonneg : ∀ i, 0 ≤ D i)
    (hbound : ∀ R : ℝ, 0 < R → ∀ i : ι,
      D i ≤ C * (|ε i| * R * A + τ R + ζ R * B)) :
    Tendsto D l (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Filter.Eventually.of_forall fun n => lt_of_lt_of_le ha (hDnonneg n)
  · intro b hb
    have htail := tailCombinationTendsto hτ hζ B C
    have htailSmall : ∀ᶠ R : ℝ in atTop, C * (τ R + ζ R * B) < b :=
      htail.eventually (Iio_mem_nhds hb)
    obtain ⟨R, hRpos, hRtail⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and htailSmall).exists
    have habs : Tendsto (fun i => |ε i|) l (𝓝 0) := by simpa using hε.abs
    have hlow : Tendsto (fun i => C * (|ε i| * R * A)) l (𝓝 0) := by
      have h := (habs.const_mul (R * A)).const_mul C
      simpa [mul_assoc, mul_comm, mul_left_comm] using h
    have hconst : Tendsto (fun _i : ι => C * (τ R + ζ R * B)) l
        (𝓝 (C * (τ R + ζ R * B))) := tendsto_const_nhds
    have hsum : Tendsto
        (fun i => C * (|ε i| * R * A) + C * (τ R + ζ R * B))
        l (𝓝 (C * (τ R + ζ R * B))) := by
      simpa using hlow.add hconst
    have hevent : ∀ᶠ i in l,
        C * (|ε i| * R * A) + C * (τ R + ζ R * B) < b :=
      hsum.eventually (Iio_mem_nhds hRtail)
    filter_upwards [hevent] with i hi
    apply lt_of_le_of_lt (hbound R hRpos i)
    calc
      C * (|ε i| * R * A + τ R + ζ R * B) =
          C * (|ε i| * R * A) + C * (τ R + ζ R * B) := by ring
      _ < b := hi

/-- Sequential specialization of the low/high velocity closure. -/
theorem lowHighSplitConvergence
    {ε D : ℕ → ℝ} {τ ζ : ℝ → ℝ} {A B C : ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hτ : Tendsto τ atTop (𝓝 0))
    (hζ : Tendsto ζ atTop (𝓝 0))
    (hDnonneg : ∀ n, 0 ≤ D n)
    (hbound : ∀ R : ℝ, 0 < R → ∀ n : ℕ,
      D n ≤ C * (|ε n| * R * A + τ R + ζ R * B)) :
    Tendsto D atTop (𝓝 0) :=
  lowHighSplitConvergenceFilter hε hτ hζ hDnonneg hbound

end BoltzmannGaussian
