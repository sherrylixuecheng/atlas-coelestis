import BoltzmannGaussian.PaperARealModel
import BoltzmannGaussian.TorusTransport

/-!
# Characteristic mild representatives for Paper A

This module packages the one remaining local-existence input at the level
actually used by the Gaussian obstruction: a nonnegative phase-space mild
representative with an exact characteristic identity and nonnegative gain.
Transport composition and the passage to the scalar `MildIdentityAt` interface
are proved in Lean.
-/

open MeasureTheory

noncomputable section

namespace BoltzmannGaussian

/-- Backward free characteristic with an explicit transport scale. -/
def characteristicPosition
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (scale t : ℝ) (x v : E) : E :=
  x - (scale * t) • v

@[simp] theorem characteristicPosition_zero
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (scale : ℝ) (x v : E) : characteristicPosition scale 0 x v = x := by
  simp [characteristicPosition]

/-- Exact characteristic composition. -/
theorem characteristicPosition_add
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (scale s t : ℝ) (x v : E) :
    characteristicPosition scale t (characteristicPosition scale s x v) v =
      characteristicPosition scale (s + t) x v := by
  unfold characteristicPosition
  module

/-- Loss integral sampled along the backward characteristic ending at `(x,v)`
at time `t`. -/
noncomputable def characteristicLoss
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (scale : ℝ) (frequency : ℝ → E → E → ℝ)
    (t : ℝ) (x v : E) : ℝ :=
  ∫ s in 0..t, frequency s (characteristicPosition scale (t - s) x v) v

/-- Exact local-existence datum needed by Paper A.  It does not assume a
Gaussian conclusion, Hilbert mapping, or final obstruction. -/
structure CharacteristicMildRepresentative
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  delta : ℝ
  transportScale : ℝ
  lifespan : ℝ
  initial : E → E → ℝ
  solution : ℝ → E → E → ℝ
  frequency : ℝ → E → E → ℝ
  gainContribution : ℝ → E → E → ℝ
  delta_pos : 0 < delta
  lifespan_nonneg : 0 ≤ lifespan
  solution_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) lifespan, ∀ x v, 0 ≤ solution t x v
  gain_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) lifespan, ∀ x v, 0 ≤ gainContribution t x v
  mild_identity : ∀ t ∈ Set.Icc (0 : ℝ) lifespan, ∀ x v,
    solution t x v =
      initial (characteristicPosition transportScale t x v) v *
        Real.exp (-characteristicLoss transportScale frequency t x v / delta) +
      gainContribution t x v

/-- Every phase-space mild identity specializes to the scalar interface already
used by the obstruction proof. -/
theorem CharacteristicMildRepresentative.mildIdentityAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : CharacteristicMildRepresentative E)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) H.lifespan) (x v : E) :
    MildIdentityAt H.delta
      (H.initial (characteristicPosition H.transportScale t x v) v)
      (characteristicLoss H.transportScale H.frequency t x v)
      (H.gainContribution t x v) (H.solution t x v) := by
  exact H.mild_identity t ht x v

/-- Characteristic lower bound for the actual phase-space representative. -/
theorem CharacteristicMildRepresentative.lower
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : CharacteristicMildRepresentative E)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) H.lifespan) (x v : E) :
    H.initial (characteristicPosition H.transportScale t x v) v *
        Real.exp (-characteristicLoss H.transportScale H.frequency t x v / H.delta) ≤
      H.solution t x v := by
  exact mildCharacteristicLower (H.mildIdentityAt ht x v) (H.gain_nonneg t ht x v)

/-- Strict Gaussian obstruction with the actual phase-space representative in
the dependency chain. -/
theorem characteristicMildStrictQuadraticContradiction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : CharacteristicMildRepresentative E)
    {r t : ℕ → ℝ} {x v : ℕ → E} {lossCap : ℕ → ℝ}
    {initialError upperError lowerOrder : ℝ → ℝ} {ah ac : ℝ}
    (hgap : ah < ac)
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop)
    (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) H.lifespan)
    (hlowerOrder : Filter.Tendsto
      (fun y => lowerOrder y / y ^ (2 : ℝ)) Filter.atTop (nhds 0))
    (hlowerOrderEq : ∀ n,
      lowerOrder (r n) = initialError (r n) - upperError (r n) -
        lossCap n / H.delta)
    (hinit : ∀ n,
      Real.exp (-ah * r n ^ (2 : ℝ) + initialError (r n)) ≤
        H.initial (characteristicPosition H.transportScale (t n) (x n) (v n)) (v n))
    (hloss : ∀ n,
      characteristicLoss H.transportScale H.frequency (t n) (x n) (v n) ≤ lossCap n)
    (hupper : ∀ n,
      H.solution (t n) (x n) (v n) ≤
        Real.exp (-ac * r n ^ (2 : ℝ) + upperError (r n))) :
    False := by
  apply mildStrictQuadraticContradiction H.delta_pos hgap hr hlowerOrder
    hlowerOrderEq hinit hloss
  · intro n
    exact H.mildIdentityAt (ht n) (x n) (v n)
  · intro n
    exact H.gain_nonneg (t n) (ht n) (x n) (v n)
  · exact hupper

/-- The representative has the prescribed initial trace. -/
@[simp] theorem CharacteristicMildRepresentative.initial_trace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : CharacteristicMildRepresentative E) (x v : E) :
    H.solution 0 x v = H.initial x v + H.gainContribution 0 x v := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 H.lifespan := ⟨le_rfl, H.lifespan_nonneg⟩
  simpa [characteristicLoss] using H.mild_identity 0 h0 x v

end BoltzmannGaussian
