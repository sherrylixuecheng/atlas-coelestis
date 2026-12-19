import CoelestisStatements.Nonequilibrium.MaxwellDissipationRigidity

/-!
# NE-19 · Homogeneous H-theorem on an open time interval

Start from the weak collision equation, not an entropy balance. Assume
a positive smooth solution with locally dominated entropy derivative,
microscopic reversibility, full support and positive collision rate
almost everywhere. The velocity integral uses Lebesgue measure.
Existence and extension through vacuum are outside this statement.
-/

set_option autoImplicit false
open MeasureTheory BoltzmannGaussian Filter Set Topology
namespace Coelestis.Nonequilibrium

noncomputable def gasH (f : ℝ → Velocity3 → ℝ) (t : ℝ) : ℝ :=
  ∫ v, f t v * Real.log (f t v)

/-- Symmetry laws of the collision measure and weak evolution of the density. -/
structure GasEvolution (μ : Measure GasCollision) (K : GasCollision → ℝ)
    (s : Set ℝ) (f df : ℝ → Velocity3 → ℝ) where
  swap : GasCollision ≃ᵐ GasCollision
  rev : GasCollision ≃ᵐ GasCollision
  swap_pres : MeasurePreserving swap μ μ
  rev_pres : MeasurePreserving rev μ μ
  swap_rate : ∀ p, K (swap p) = K p
  rev_rate : ∀ p, K (rev p) = K p
  positive : ∀ᵐ p ∂μ, 0 < K p
  regular : ∀ t ∈ s, GasRegular (f t)
  swap_left : ∀ p, (swap p).1 = p.2.1
  swap_right : ∀ p, (swap p).2.1 = p.1
  swap_out : ∀ t ∈ s, ∀ p, gasOutgoing (f t) (swap p) = gasOutgoing (f t) p
  rev_in : ∀ t ∈ s, ∀ p, gasIncoming (f t) (rev p) = gasOutgoing (f t) p
  rev_out : ∀ t ∈ s, ∀ p, gasOutgoing (f t) (rev p) = gasIncoming (f t) p
  kinetic : ∀ t ∈ s, ∀ ψ : Velocity3 → ℝ,
    Integrable (fun v => df t v * ψ v) →
    Integrable (fun p => K p * (gasOutgoing (f t) p - gasIncoming (f t) p) * ψ p.1) μ →
    (∫ v, df t v * ψ v) =
      ∫ p, K p * (gasOutgoing (f t) p - gasIncoming (f t) p) * ψ p.1 ∂μ
  time : ∀ t ∈ s, ∀ v, HasDerivAt (fun r => f r v) (df t v) t
  entropy : ∀ t ∈ s, Integrable (fun v => f t v * Real.log (f t v))
  measurable : ∀ t ∈ s, AEStronglyMeasurable (fun v => df t v * (1 + Real.log (f t v))) volume
  domination : ∀ t ∈ s, ∃ U ∈ 𝓝 t, ∃ b : Velocity3 → ℝ, Integrable b ∧
    ∀ᵐ v ∂volume, ∀ r ∈ U, ‖df r v * (1 + Real.log (f r v))‖ ≤ b v
  tagged : ∀ t ∈ s, Integrable (taggedH K (gasIncoming (f t)) (gasOutgoing (f t))
    (fun p => f t p.1)) μ
  diss : ∀ t ∈ s, Integrable (fun p => K p *
    collisionEntropyPair (gasIncoming (f t) p) (gasOutgoing (f t) p)) μ

variable {μ : Measure GasCollision} {K : GasCollision → ℝ} {s : Set ℝ}
  {f df : ℝ → Velocity3 → ℝ}

/-- Differentiate H and apply the collision equation to the frozen log test. -/
theorem gasH_derivative (A : GasEvolution μ K s f df) (hs : IsOpen s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (gasH f) (-collisionEntropyDissipation μ K (gasIncoming (f t))
      (gasOutgoing (f t))) t := by
  sorry

/-- Entropy is nonincreasing and is constant exactly on intervals of
Maxwellian snapshots. No assumption of zero bulk velocity is made. -/
theorem homogeneous_gas_H_theorem [μ.IsOpenPosMeasure]
    (A : GasEvolution μ K s f df) (hs : IsOpen s) (hc : Convex ℝ s) :
    AntitoneOn (gasH f) s ∧
      ((∀ t ∈ s, ∀ u ∈ s, gasH f t = gasH f u) ↔ ∀ t ∈ s, GasMaxwellian (f t)) := by
  sorry

end Coelestis.Nonequilibrium
