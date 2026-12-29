import Coelestis.Nonequilibrium.BoltzmannCollisionEntropy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count

namespace Coelestis.Nonequilibrium.Test

open MeasureTheory

/-- With a single collision of weight one and products two and one, dissipation is log(2)/4. -/
example :
    collisionEntropyDissipation (Measure.dirac (0 : ℝ)) (fun _ => 1) (fun _ => 2)
      (fun _ => 1) = Real.log 2 / 4 := by
  norm_num [collisionEntropyDissipation, collisionEntropyPair, integral_const]

/-- Positive unequal products satisfy the hypotheses and give strict local dissipation. -/
example : 0 < collisionEntropyPair 2 1 := by
  apply lt_of_le_of_ne (collisionEntropyPair_nonneg (by norm_num) (by norm_num))
  intro h
  have := (collisionEntropyPair_eq_zero_iff (by norm_num) (by norm_num)).mp h.symm
  norm_num at this


-- ==== appended: R-POOL-4 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- Collision space of two velocity labels before and two after a collision. -/
abbrev Coll := Bool × Bool × Bool × Bool

/-- Partner exchange `(v, w, v', w') ↦ (w, v, w', v')`. -/
def partnerSwap (x : Coll) : Coll := (x.2.1, x.1, x.2.2.2, x.2.2.1)

/-- Pre/post exchange `(v, w, v', w') ↦ (v', w', v, w)`. -/
def prePostSwap (x : Coll) : Coll := (x.2.2.1, x.2.2.2, x.1, x.2.1)

theorem measurePreserving_count_of_involutive (T : Coll → Coll) (hT : ∀ x, T (T x) = x) :
    MeasurePreserving T (Measure.count : Measure Coll) Measure.count := by
  refine ⟨measurable_of_finite T, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (measurable_of_finite T) hs]
  have himg : T ⁻¹' s = T '' s := by
    ext x; constructor
    · intro hx; exact ⟨T x, hx, hT x⟩
    · rintro ⟨y, hy, rfl⟩; simpa [Set.mem_preimage, hT y] using hy
  rw [himg, Measure.count_injective_image (Function.LeftInverse.injective hT)]

-- Non-vacuity of NE-34.6: the two swaps on `Bool⁴` with counting measure, unit kernel and
-- the positive distribution `f true = 2`, `f false = 1` satisfy every hypothesis.
example : ∫ x, (1 : ℝ) * (prePairProduct (fun b : Bool => if b then (2 : ℝ) else 1)
      (fun x : Coll => x.1) (fun x => x.2.1) (prePostSwap x) -
      prePairProduct (fun b : Bool => if b then (2 : ℝ) else 1) (fun x : Coll => x.1)
        (fun x => x.2.1) x) * Real.log ((fun b : Bool => if b then (2 : ℝ) else 1) x.1)
      ∂Measure.count =
    -collisionEntropyDissipation Measure.count (fun _ => 1)
      (prePairProduct (fun b : Bool => if b then (2 : ℝ) else 1) (fun x : Coll => x.1)
        (fun x => x.2.1))
      (fun x => prePairProduct (fun b : Bool => if b then (2 : ℝ) else 1) (fun x : Coll => x.1)
        (fun x => x.2.1) (prePostSwap x)) :=
  collision_logMoment_eq_neg_dissipation Measure.count (fun _ => 1) _ _ _ partnerSwap prePostSwap
    (fun b => by cases b <;> norm_num)
    (measurePreserving_count_of_involutive _ fun _ => rfl)
    (measurePreserving_count_of_involutive _ fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (Integrable.of_finite)

-- Known answer: the collision `(true, false) → (true, true)` alone has unit weight on the
-- pair products `2 · 1 = 2` and `2 · 2 = 4`, so its local dissipation is `(2 − 4)(log 2 − log 4)`
-- `= 2 log 2`.
example : collisionEntropyPair (2 * 1) (2 * 2) = 2 * Real.log 2 := by
  rw [collisionEntropyPair, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  ring

end Coelestis.Nonequilibrium.Test
