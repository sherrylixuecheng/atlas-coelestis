import CoelestisStatements.QuantumFieldTheory.ElitzurRadialInvariantParent

/-!
# QF-29 · Every fixed site acts on the same radial Higgs limit

The common noncompact configuration space retains the original angles at all
integer sites, the dressed link array, and the radial array. A fixed finite
window of angles eventually distinguishes the periodic copies of any
specified site. The uniform finite-volume source estimate then tests
invariance on angle windows with all the other coordinates retained.
The two ordered weak limits produce one law invariant at each integer site.
QF-29.14–15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction

namespace Coelestis.QuantumFieldTheory

/-- The infinite lattice used in the periodic angular lift. -/
abbrev RadialHiggsLatticeSite := Axis → ℤ

/-- All original angles, dressed links, and radial coordinates on a common space. -/
abbrev RadialHiggsAllAnglesSpace (g : GaugeGroup) :=
  (((RadialHiggsLatticeSite → g.image) × (ℕ → g.image)) × (ℕ → ℝ))

/-- The raw angles in the zero-origin lift are attached to actual integer sites. -/
noncomputable def radialHiggsAllAnglesLift {g : GaugeGroup} {l : ℕ+}
    (p : RadialHiggsVolume g l) : RadialHiggsAllAnglesSpace g :=
  ((fun x => angular (p.2 (radialHiggsPeriodicSite l x)), (radialHiggsLift 0 p).1.2.1),
    (radialHiggsLift 0 p).2)

/-- A single infinite lattice rotation changes only the original angle at its site. -/
noncomputable def radialHiggsAllAnglesRotation {g : GaugeGroup} (x : RadialHiggsLatticeSite)
    (a : g.image) (p : RadialHiggsAllAnglesSpace g) : RadialHiggsAllAnglesSpace g :=
  ((fun y => if y = x then a * p.1.1 y else p.1.1 y, p.1.2), p.2)

/-- Restrict the angles to a finite window while retaining all dressed links and radii. -/
def radialHiggsAngleWindow {g : GaugeGroup} (s : Finset RadialHiggsLatticeSite)
    (p : RadialHiggsAllAnglesSpace g) :
    (s → g.image) × ((ℕ → g.image) × (ℕ → ℝ)) :=
  (s.restrict p.1.1, (p.1.2, p.2))

/-- A torus site rotation agrees with the fixed infinite site rotation
in every fixed angle window once the side lengths diverge. -/
theorem radial_higgs_angle_window_eventually_equivariant {g : GaugeGroup}
    (L : ℕ → ℕ+) (hL : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (x : RadialHiggsLatticeSite) (s : Finset RadialHiggsLatticeSite) :
    ∀ᶠ n in atTop, ∀ (a : g.image) (p : RadialHiggsVolume g (L n)),
      radialHiggsAngleWindow s
        (radialHiggsAllAnglesLift (higgsLocalTransform (radialHiggsPeriodicSite (L n) x) a p)) =
      radialHiggsAngleWindow s (radialHiggsAllAnglesRotation x a (radialHiggsAllAnglesLift p)) := by
  sorry

/-- On the all-angle periodic lift, every ordered zero-source accumulation
law of the same thermodynamic selections preserves every fixed site rotation. -/
theorem radial_higgs_periodic_all_sites_invariant {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g),
      (∀ j n, (laws j n : Measure (RadialHiggsAllAnglesSpace g)) =
        (radialHiggsGibbs (l := L n) ν τ (β n) (h j) (κ n) (lam n)).map radialHiggsAllAnglesLift) ∧
      let Acc := fun j (ω : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (L (φ n) : ℕ)) atTop atTop ∧
          Tendsto (laws j ∘ φ) atTop (𝓝 ω)
      (∀ j, ∃ ω, Acc j ω) ∧
      ∀ (ω : ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (_hω : ∀ j, Acc j (ω j)),
        (∃ (ω₀ : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (ψ : ℕ → ℕ),
          StrictMono ψ ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) ∧
        ∀ (ω₀ : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (ψ : ℕ → ℕ), StrictMono ψ →
          Tendsto (ω ∘ ψ) atTop (𝓝 ω₀) →
          ∀ (x : RadialHiggsLatticeSite) (b : g.image),
            MeasurePreserving (radialHiggsAllAnglesRotation x b)
              (ω₀ : Measure (RadialHiggsAllAnglesSpace g)) (ω₀ : Measure (RadialHiggsAllAnglesSpace g)) := by
  sorry

end Coelestis.QuantumFieldTheory
