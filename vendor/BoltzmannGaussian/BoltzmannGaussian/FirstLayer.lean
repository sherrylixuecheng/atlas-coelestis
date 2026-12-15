import BoltzmannGaussian.CriticalRadius
import BoltzmannGaussian.DirectionalLattice
import BoltzmannGaussian.Preparation
import BoltzmannGaussian.TrackXAbstract

/-!
# First-layer manuscript closure

This module collects theorem-level closures matching the two manuscripts. The
remaining parameters are precisely the declared first-layer external inputs:
genuine loss/kernel estimates, concrete mild evolutions, and model/data
identification. No final manuscript conclusion is assumed as a hypothesis.
-/

open Filter Topology

namespace BoltzmannGaussian

/-- Paper A local-weight theorem: every candidate positive-time bound in the
small-parameter range is excluded once it yields a strict quadratic witness. -/
theorem paperALocalFailureAbstract
    {CandidateBound : ℝ → Prop} {δ₀ : ℝ}
    (hbridge : ∀ δ, 0 < δ → δ < δ₀ → CandidateBound δ →
      ∃ (r G : ℕ → ℝ) (gap : ℝ) (lowerOrder : ℝ → ℝ),
        Tendsto r atTop atTop ∧ 0 < gap ∧
        Tendsto (fun x => lowerOrder x / x ^ (2 : ℝ)) atTop (𝓝 0) ∧
        (∀ᶠ n : ℕ in atTop,
          Real.exp (gap * r n ^ (2 : ℝ) + lowerOrder (r n)) ≤ G n) ∧
        (∀ᶠ n : ℕ in atTop, G n ≤ 1)) :
    ∀ δ, 0 < δ → δ < δ₀ → ¬ CandidateBound δ := by
  intro δ hδ hδ₀
  exact noUniversalBoundOfStrictQuadraticWitness (hbridge δ hδ hδ₀)

/-- Paper A prepared-tail theorem: one failing parameter below every positive
cutoff yields a sequence of parameters tending to zero, each failing on every
admissible positive time interval. -/
theorem paperAPreparedRatioAbstract
    {τ₀ : ℝ} {CandidateBound : ℝ → ℝ → Prop}
    (hscale : ∀ barδ : ℝ, 0 < barδ →
      ∃ δ : ℝ, 0 < δ ∧ δ < barδ ∧
        ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ¬ CandidateBound δ τ) :
    ∃ δ : ℕ → ℝ,
      Tendsto δ atTop (𝓝 0) ∧
      ∀ n τ, 0 < τ → τ ≤ τ₀ → ¬ CandidateBound (δ n) τ := by
  let Fails : ℝ → Prop := fun δ =>
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ¬ CandidateBound δ τ
  have hsmall : ∀ barδ : ℝ, 0 < barδ →
      ∃ δ : ℝ, 0 < δ ∧ δ < barδ ∧ Fails δ := hscale
  obtain ⟨δ, hδzero, hδfails⟩ := preparedFailureSequenceClosure hsmall
  exact ⟨δ, hδzero, hδfails⟩

/-- Version-specific target claims with a universal remainder quantifier are
refuted when they imply one of the local bounds excluded above. -/
theorem paperATargetUniversalClaimAbstract
    {TargetClaim : Prop} {CandidateBound : ℝ → Prop} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀)
    (htarget : TargetClaim → ∀ δ, 0 < δ → δ < δ₀ → CandidateBound δ)
    (hfailure : ∀ δ, 0 < δ → δ < δ₀ → ¬ CandidateBound δ) :
    ¬ TargetClaim := by
  intro hclaim
  have hδhalf : 0 < δ₀ / 2 := half_pos hδ₀
  exact hfailure (δ₀ / 2) hδhalf (half_lt_self hδ₀) (htarget hclaim _ hδhalf (half_lt_self hδ₀))

/-- Track X critical lower closure: one persistent unit-ball transport signal and
two vanishing corrections force an operator-norm lower bound and preclude
operator-norm convergence. -/
theorem trackXCriticalLowerAbstract
    {ι E F : Type*} {l : Filter ι} [NeBot l]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ι → E →L[ℝ] F} {witness : E}
    {transport correction₁ correction₂ : ι → F} {signal : ℝ}
    (hsignal : 0 < signal) (hwitness : ‖witness‖ ≤ 1)
    (hdecomp : ∀ i, T i witness = transport i + correction₁ i + correction₂ i)
    (htransport : ∀ᶠ i in l, signal ≤ ‖transport i‖)
    (hcorrection₁ : Tendsto (fun i => ‖correction₁ i‖) l (𝓝 0))
    (hcorrection₂ : Tendsto (fun i => ‖correction₂ i‖) l (𝓝 0)) :
    (∀ᶠ i in l, signal / 2 ≤ ‖T i‖) ∧ ¬ Tendsto T l (𝓝 0) := by
  have hlowerVector := eventualTwoCorrectionLowerBound hsignal htransport hcorrection₁ hcorrection₂
  have hlowerWitness : ∀ᶠ i in l, signal / 2 ≤ ‖T i witness‖ := by
    filter_upwards [hlowerVector] with i hi
    simpa [hdecomp i] using hi
  constructor
  · filter_upwards [hlowerWitness] with i hi
    exact fixedWitnessOperatorLowerBound hwitness hi
  · exact fixedWitnessPrecludesOperatorNormConvergence (half_pos hsignal) hwitness hlowerWitness

/-- Track X persistent Maxwell/soft closure for one fixed parameter and time:
an asymptotic transport signal along winding radii survives two vanishing
corrections and produces a positive operator-norm discrepancy. -/
theorem trackXPersistentWindingLowerAbstract
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} {witness : E}
    {transport correction₁ correction₂ : ℕ → F} {signal : ℝ}
    (hsignal : 0 < signal) (hwitness : ‖witness‖ ≤ 1)
    (hdecomp : ∀ m, T witness = transport m + correction₁ m + correction₂ m)
    (htransport : ∀ᶠ m : ℕ in atTop, signal ≤ ‖transport m‖)
    (hcorrection₁ : Tendsto (fun m => ‖correction₁ m‖) atTop (𝓝 0))
    (hcorrection₂ : Tendsto (fun m => ‖correction₂ m‖) atTop (𝓝 0)) :
    signal / 2 ≤ ‖T‖ := by
  have hlower := eventualTwoCorrectionLowerBound hsignal htransport hcorrection₁ hcorrection₂
  obtain ⟨m, hm⟩ := hlower.exists
  have hw : signal / 2 ≤ ‖T witness‖ := by simpa [hdecomp m] using hm
  exact fixedWitnessOperatorLowerBound hwitness hw

/-- Matching hard-sphere closure: a transport term of size `c ε` and corrections
that are `o(ε)` yield the matching operator lower bound. -/
theorem trackXHardMatchingAbstract
    {ι E F : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ι → E →L[ℝ] F} {witness : E} {ε : ι → ℝ}
    {transport correction₁ correction₂ : ι → F} {c : ℝ}
    (hc : 0 < c) (hwitness : ‖witness‖ ≤ 1)
    (hε : ∀ᶠ i in l, 0 < ε i)
    (hdecomp : ∀ i, T i witness = transport i + correction₁ i + correction₂ i)
    (htransport : ∀ᶠ i in l, c * ε i ≤ ‖transport i‖)
    (hcorrection₁ : Tendsto (fun i => ‖correction₁ i‖ / ε i) l (𝓝 0))
    (hcorrection₂ : Tendsto (fun i => ‖correction₂ i‖ / ε i) l (𝓝 0)) :
    ∀ᶠ i in l, (c / 2) * ε i ≤ ‖T i‖ := by
  have hsmall₁ : ∀ᶠ i in l, ‖correction₁ i‖ / ε i < c / 4 :=
    hcorrection₁.eventually (Iio_mem_nhds (by positivity))
  have hsmall₂ : ∀ᶠ i in l, ‖correction₂ i‖ / ε i < c / 4 :=
    hcorrection₂.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hε, htransport, hsmall₁, hsmall₂] with i hεi htrans hs1 hs2
  have hc1 : ‖correction₁ i‖ ≤ (c * ε i) / 4 := by
    have := (div_lt_iff₀ hεi).1 hs1
    linarith
  have hc2 : ‖correction₂ i‖ ≤ (c * ε i) / 4 := by
    have := (div_lt_iff₀ hεi).1 hs2
    linarith
  have hlower : (c * ε i) / 2 ≤
      ‖transport i + correction₁ i + correction₂ i‖ :=
    twoCorrectionLowerBound (mul_nonneg hc.le hεi.le) htrans hc1 hc2
  have hw : (c / 2) * ε i ≤ ‖T i witness‖ := by
    rw [hdecomp i]
    calc
      (c / 2) * ε i = (c * ε i) / 2 := by ring
      _ ≤ ‖transport i + correction₁ i + correction₂ i‖ := hlower
  exact fixedWitnessOperatorLowerBound hwitness hw

/-- Full first-layer Track X distinction: the same operator family can converge
on a supplied tail-controlled datum while failing to converge in operator norm
on the full unit ball. -/
theorem trackXTailSubspaceVersusFullSpaceAbstract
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
    Tendsto (fun i => T i tailDatum) l (𝓝 0) ∧ ¬ Tendsto T l (𝓝 0) :=
  fixedDatumConvergenceAndOperatorNormFailure hε hτ hζ htail hc hwitness hlower

end BoltzmannGaussian
