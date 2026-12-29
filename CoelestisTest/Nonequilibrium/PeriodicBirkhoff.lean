import Coelestis.Nonequilibrium.PeriodicBirkhoff

namespace Coelestis.Nonequilibrium.Test

open Filter
open scoped Topology

/-- The two-cycle exchanging zero and one has orbit average one half. -/
example : Tendsto (fun n => birkhoffAverage ℝ Bool.not
    (fun x => if x then 1 else 0) n false) atTop (𝓝 ((1 : ℝ) / 2)) := by
  have h := periodic_birkhoff_average Bool.not (fun x => if x then 1 else 0)
    false 2 (by decide) (by decide)
  have hAvg : birkhoffAverage ℝ Bool.not (fun x => if x then 1 else 0) 2 false =
      (1 : ℝ) / 2 := by
    norm_num [birkhoffAverage, birkhoffSum_succ_apply, birkhoffSum_one_apply]
  rwa [hAvg] at h

-- ==== appended: R-LEDGER-F (Claude Opus 5.5 medium, 2026-12-25) ====

open MeasureTheory

/-- NE-36.2 non-vacuity and known answer: for the identity map (`T = refl`) on `Bool` with the
counting measure, every hypothesis holds, the invariant σ-algebra is the whole σ-algebra, and the
theorem gives the expected limit `g ω` almost everywhere. -/
example (g : Bool → ℝ) :
    ∀ᵐ ω ∂(Measure.count : Measure Bool),
      Tendsto (fun n => birkhoffAverage ℝ (MeasurableEquiv.refl Bool) g n ω) atTop (𝓝 (g ω)) := by
  have hg : Integrable g (Measure.count : Measure Bool) := Integrable.of_finite
  have h := birkhoff_ergodic_invertible (μ := (Measure.count : Measure Bool))
    (MeasurableEquiv.refl Bool) (MeasurePreserving.id _) hg
  have hinv : MeasurableSpace.invariants (⇑(MeasurableEquiv.refl Bool)) =
      (inferInstance : MeasurableSpace Bool) :=
    MeasurableSpace.invariants_id
  rw [hinv, condExp_of_stronglyMeasurable le_rfl StronglyMeasurable.of_discrete hg] at h
  exact h

/-- NE-36.2 known answer for the averages: under the identity map the Birkhoff average of `g` at
`ω` is `g ω` for every `n ≥ 1`. -/
example (g : Bool → ℝ) (ω : Bool) (n : ℕ) (hn : 0 < n) :
    birkhoffAverage ℝ (MeasurableEquiv.refl Bool) g n ω = g ω := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hid : ⇑(MeasurableEquiv.refl Bool) = id := rfl
  simp only [birkhoffAverage, birkhoffSum, hid, Function.iterate_id, id_eq, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, smul_eq_mul]
  field_simp

end Coelestis.Nonequilibrium.Test
