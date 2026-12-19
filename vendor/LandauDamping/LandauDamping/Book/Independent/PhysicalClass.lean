import LandauDamping.Book.Independent.Core

/-!
# The physical uniqueness class, in the independent vocabulary

This file gives the `H^K_L` class used in `cleanLD.tex`'s uniqueness sentence without importing
the project's physical or limit layers.  In particular, time continuity is stated in the actual
finite family of derivative `L²` seminorms.  The theorem below derives continuity of the displayed
scalar norm by the reverse triangle inequality; no converse is claimed.
-/

namespace LandauDamping.IndepMV

open MeasureTheory Filter
open scoped ENNReal Topology

variable {d : ℕ}

/-- Lebesgue measure on one `2π` position box, times velocity Lebesgue measure. -/
noncomputable def physicalMeasure (d : ℕ) :
    Measure ((Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict (Set.univ.pi fun _ : Fin d => Set.Ioc (0 : ℝ) (2 * Real.pi))).prod volume

/-- The physical velocity moment `v^α u`, viewed on the product space. -/
noncomputable def physicalMoment (alpha : Fin d → ℕ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    ((Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) → ℂ :=
  fun p => ((velMonomial alpha p.2 : ℝ) : ℂ) * u p.1 p.2

/-- Membership in the source's physical `H^K_L` class: all derivatives through order `K` of
all velocity moments through order `L` belong to `L²` on the physical cylinder. -/
def MemPhysicalHkEll (K L : ℕ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)
      (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) => u p.1 p.2) ∧
    ∀ alpha ∈ multiIdx d L, ∀ j ≤ K,
      MemLp (iteratedFDeriv ℝ j (physicalMoment alpha u)) 2 (physicalMeasure d)

/-- The displayed finite `H^K_L` size.  Its `toReal`s are non-junk for members of
`MemPhysicalHkEll`. -/
noncomputable def physicalHkEllNorm (K L : ℕ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  ∑ alpha ∈ multiIdx d L, ∑ j ∈ Finset.range (K + 1),
    (eLpNorm (iteratedFDeriv ℝ j (physicalMoment alpha u)) 2 (physicalMeasure d)).toReal

/-- The actual finite family of `L²` derivative differences between two physical states. -/
noncomputable def physicalHkEllDistance (K L : ℕ)
    (u w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  ∑ alpha ∈ multiIdx d L, ∑ j ∈ Finset.range (K + 1),
    (eLpNorm
      (iteratedFDeriv ℝ j (physicalMoment alpha u) -
        iteratedFDeriv ℝ j (physicalMoment alpha w))
      2 (physicalMeasure d)).toReal

/-- Function-space continuity on a time set: every state belongs to the physical class and its
finite collection of physical derivative `L²` differences tends to zero. -/
def ContinuousPhysicalHkEllOn (K L : ℕ)
    (F : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, MemPhysicalHkEll K L (F t)) ∧
    ∀ t ∈ I,
      Tendsto (fun tau => physicalHkEllDistance K L (F tau) (F t))
        (nhdsWithin t I) (nhds 0)

private theorem abs_eLpNorm_toReal_sub_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {mu : Measure X} {f g : X → E} (hf : MemLp f 2 mu)
    (hg : MemLp g 2 mu) :
    |(eLpNorm f 2 mu).toReal - (eLpNorm g 2 mu).toReal| ≤
      (eLpNorm (f - g) 2 mu).toReal := by
  rw [← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  calc
    |‖hf.toLp f‖ - ‖hg.toLp g‖| ≤ ‖hf.toLp f - hg.toLp g‖ := abs_norm_sub_norm_le _ _
    _ = dist (hf.toLp f) (hg.toLp g) := (dist_eq_norm _ _).symm
    _ = (eLpNorm (f - g) 2 mu).toReal := by rw [Lp.dist_edist, Lp.edist_toLp_toLp]

/-- The displayed norm difference is controlled by the actual finite family of derivative `L²`
differences. -/
theorem physicalHkEllNorm_reverse_triangle {K L : ℕ}
    {u w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemPhysicalHkEll K L u) (hw : MemPhysicalHkEll K L w) :
    |physicalHkEllNorm K L u - physicalHkEllNorm K L w| ≤
      physicalHkEllDistance K L u w := by
  classical
  rw [physicalHkEllNorm, physicalHkEllNorm, ← Finset.sum_sub_distrib]
  calc
    |∑ alpha ∈ multiIdx d L,
        ((∑ j ∈ Finset.range (K + 1),
            (eLpNorm (iteratedFDeriv ℝ j (physicalMoment alpha u)) 2
              (physicalMeasure d)).toReal) -
          ∑ j ∈ Finset.range (K + 1),
            (eLpNorm (iteratedFDeriv ℝ j (physicalMoment alpha w)) 2
              (physicalMeasure d)).toReal)|
        ≤ ∑ alpha ∈ multiIdx d L,
          |(∑ j ∈ Finset.range (K + 1),
              (eLpNorm (iteratedFDeriv ℝ j (physicalMoment alpha u)) 2
                (physicalMeasure d)).toReal) -
            ∑ j ∈ Finset.range (K + 1),
              (eLpNorm (iteratedFDeriv ℝ j (physicalMoment alpha w)) 2
                (physicalMeasure d)).toReal| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ alpha ∈ multiIdx d L, ∑ j ∈ Finset.range (K + 1),
          (eLpNorm
            (iteratedFDeriv ℝ j (physicalMoment alpha u) -
              iteratedFDeriv ℝ j (physicalMoment alpha w))
            2 (physicalMeasure d)).toReal := by
      gcongr with alpha halpha
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ j ∈ Finset.range (K + 1),
            ((eLpNorm (iteratedFDeriv ℝ j (physicalMoment alpha u)) 2
                (physicalMeasure d)).toReal -
              (eLpNorm (iteratedFDeriv ℝ j (physicalMoment alpha w)) 2
                (physicalMeasure d)).toReal)|
            ≤ ∑ j ∈ Finset.range (K + 1),
                |(eLpNorm (iteratedFDeriv ℝ j (physicalMoment alpha u)) 2
                    (physicalMeasure d)).toReal -
                  (eLpNorm (iteratedFDeriv ℝ j (physicalMoment alpha w)) 2
                    (physicalMeasure d)).toReal| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          gcongr with j hj
          exact abs_eLpNorm_toReal_sub_le
            (hu.2 alpha halpha j (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
            (hw.2 alpha halpha j (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
    _ = physicalHkEllDistance K L u w := rfl

/-- The old scalar-norm continuity clause follows from the independent function-space
continuity package. -/
theorem ContinuousPhysicalHkEllOn.norm_continuous {K L : ℕ}
    {F : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ} {I : Set ℝ}
    (h : ContinuousPhysicalHkEllOn K L F I) :
    ContinuousOn (fun t => physicalHkEllNorm K L (F t)) I := by
  intro t ht
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (h.2 t ht)
  filter_upwards [self_mem_nhdsWithin] with tau htau
  simpa [Real.dist_eq] using
    physicalHkEllNorm_reverse_triangle (h.1 tau htau) (h.1 t ht)

/-- A trajectory in the source uniqueness space, separated from the Vlasov equation and its
density/field witnesses so it can be reused by both constructed solutions and competitors. -/
structure PhysicalHkEllTrajectory (K L : ℕ) (I : Set ℝ) where
  toFun : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ
  mem_class : ∀ t ∈ I, MemPhysicalHkEll K L (toFun t)
  continuous_class : ContinuousPhysicalHkEllOn K L toFun I
  periodic : ∀ t, Periodic2Pi (toFun t)
  real_valued : ∀ t x v, (toFun t x v).im = 0
  integrable_velocity : ∀ t ∈ I, ∀ x, Integrable (toFun t x) volume

end LandauDamping.IndepMV
