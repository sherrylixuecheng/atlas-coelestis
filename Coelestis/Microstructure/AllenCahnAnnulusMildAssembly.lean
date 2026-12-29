import Coelestis.Microstructure.AllenCahnAnnulusL2Source
import Coelestis.Microstructure.AllenCahnIntervalOddIsometry
import Coelestis.Microstructure.AllenCahnIntervalTrace
import PDE.Analysis.Fourier.SineSeries.IntervalRestriction

/-!
# MK-14 · Mild solution with the actual clipped annular source

Restrict the circle state to the positive normalized interval and take
its real part. Apply the actual clipped radial source on interval
equivalence classes, then extend it oddly back to the circle. The
restriction is bounded and the odd extension is an isometry. This gives
a concrete globally Lipschitz force on Fourier `L²` and a short-time
solution of the causal integral equation, with a continuous
correction that is zero at the boundaries and initially zero.

The conclusion is about the mild clipped equation. Classical
differentiability, removing clipping by the classical maximum
principle, and a solution family on a common positive time interval
are further inputs to the radial sharp-interface comparison.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Coelestis.Microstructure

/-- Bounded restriction of Fourier states to their real positive half. -/
noncomputable def allenCahnRealPositiveRestriction :
    AllenCahnIntervalL2 →L[ℝ] AllenCahnRealIntervalL2 :=
  (Complex.reCLM.compLpL 2 (volume.restrict (Ioc (0 : ℝ) 1))).comp circleIntervalRestriction

set_option maxHeartbeats 1000000 in
private theorem real_positive_restriction_odd (v : AllenCahnRealIntervalL2) :
    allenCahnRealPositiveRestriction (allenCahnOddExtend v) = v := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let hqMem : MemLp (fun x => (v x : ℂ)) 2 μ := (Lp.memLp v).ofReal
  let q : Lp ℂ 2 μ := hqMem.toLp (fun x => (v x : ℂ))
  change (Complex.reCLM.compLpL 2 μ) (circleIntervalRestriction (oddIntervalL2 v (Lp.memLp v))) = v
  rw [circleIntervalRestriction_oddIntervalL2 (Lp.memLp v)]
  change (Complex.reCLM.compLpL 2 μ) q = v
  have hRe : (Complex.reCLM.compLpL 2 μ) q =ᵐ[μ] fun x => (q x).re := Complex.reCLM.coeFn_compLpL q
  have hq : q =ᵐ[μ] fun x => (v x : ℂ) := hqMem.coeFn_toLp
  apply Lp.ext
  refine hRe.trans (hq.mono fun x hx => ?_)
  change (q x).re = v x
  exact (congrArg Complex.re hx).trans (Complex.ofReal_re _)

set_option maxHeartbeats 1500000 in
/-- The actual clipped radial source gives a short-time mild correction
with jointly continuous zero Dirichlet and initial traces. -/
theorem allenCahn_annulus_actual_mild_solution (ε m M a b T : ℝ) (f : ℝ → ℝ)
    (ha : 0 < a) (hab : a < b) (hM : 0 ≤ M) (hε : 0 < ε) (hT : 0 < T)
    (hf : Continuous f) (hfFirst : Continuous (deriv f)) (hfSecond : Continuous (deriv (deriv f)))
    (hShort : T *
      (((|m * (2 - m)| / (4 * a ^ 2) + max 1 (3 * M ^ 2 - 1) / ε ^ 2).toNNReal *
        ‖allenCahnRealPositiveRestriction‖₊ : ℝ≥0) : ℝ) < 1) :
    ∃ (N : AllenCahnIntervalL2 → AllenCahnIntervalL2)
      (v : C(Icc (0 : ℝ) T, AllenCahnIntervalL2))
      (V : C(Icc (0 : ℝ) T × AddCircle (2 : ℝ), ℂ)),
      (∀ q, allenCahnRealPositiveRestriction (N q) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun y => allenCahnAnnulusClippedSource ε m M f (a + (b - a) * y)
          (allenCahnRealPositiveRestriction q y)) ∧
      (∀ t, allenCahnIntervalOddReal (v t)) ∧
      (∀ t, v t = allenCahnIntervalDuhamel (b - a) (fun s => N (v (projIcc 0 T hT.le s))) t) ∧
      (∀ t x, (V (t, x)).im = 0) ∧
      (∀ t, V (t, ((0 : ℝ) : AddCircle (2 : ℝ))) = 0 ∧
        V (t, ((1 : ℝ) : AddCircle (2 : ℝ))) = 0) ∧
      (∀ x, V (⟨0, ⟨le_rfl, hT.le⟩⟩, x) = 0) ∧
      ∀ t, ContinuousMap.toLp 2 haarAddCircle ℂ
        (V.comp ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩) = v t := by
  let L := (|m * (2 - m)| / (4 * a ^ 2) + max 1 (3 * M ^ 2 - 1) / ε ^ 2).toNNReal
  let R := allenCahnRealPositiveRestriction
  obtain ⟨F, ⟨hF, hFAE⟩, _⟩ :=
    allenCahn_annulus_realL2_source_exists_unique ε m M a b f ha hab.le hM hε hf hfFirst hfSecond
  let N : AllenCahnIntervalL2 → AllenCahnIntervalL2 := fun q => allenCahnOddExtend (F (R q))
  have hLip : LipschitzWith (L * ‖R‖₊) N := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    change dist (allenCahnOddExtend (F (R v))) (allenCahnOddExtend (F (R w))) ≤
      ((L * ‖R‖₊ : ℝ≥0) : ℝ) * dist v w
    rw [allenCahn_odd_interval_isometry.dist_eq]
    calc
      _ ≤ (L : ℝ) * dist (R v) (R w) := hF.dist_le_mul _ _
      _ ≤ (L : ℝ) * (‖R‖₊ : ℝ) * dist v w := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (R.lipschitzWith.dist_le_mul v w) L.coe_nonneg
      _ = _ := rfl
  have hOdd (q : AllenCahnIntervalL2) : allenCahnIntervalOddReal (N q) :=
    allenCahn_odd_interval_sector (F (R q))
  obtain ⟨v, ⟨hvOdd, hv⟩, _⟩ := allenCahn_interval_mild_exists_unique (b - a) T hT.le
    N (L * ‖R‖₊) hLip hShort (fun q _ => hOdd q)
  let g := fun s : ℝ => N (v (projIcc 0 T hT.le s))
  have hg : Continuous g := hLip.continuous.comp (v.continuous.comp continuous_projIcc)
  obtain ⟨V, hVReal, hVBoundary, hVInitial, hVL2⟩ := allenCahn_interval_duhamel_continuous_trace
    (b - a) T (sub_pos.mpr hab) hT.le g hg
    (fun s _ k => (hOdd (v (projIcc 0 T hT.le s)) k).1)
    (fun s _ k => (hOdd (v (projIcc 0 T hT.le s)) k).2)
  refine ⟨N, v, V, ?_, hvOdd, hv, hVReal, hVBoundary, hVInitial, ?_⟩
  · intro q
    change R (allenCahnOddExtend (F (R q))) =ᵐ[_] _
    rw [real_positive_restriction_odd]
    exact hFAE (R q)
  · intro t
    exact (hVL2 t).trans (hv t).symm

end Coelestis.Microstructure
