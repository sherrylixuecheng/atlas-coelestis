import Coelestis.Microstructure.AllenCahnAnnulusCircleSource
import Coelestis.Microstructure.AllenCahnIntervalGlobalMild

/-!
# MK-14 · Actual clipped annular mild solution on a common interval

On a positive-radius fixed annulus, the globally Lipschitz clipped
source acts on the real odd Fourier sector of the Dirichlet heat
operator. The factorial Picard estimate yields a unique mild path for
that source on any finite nonnegative time interval. Its continuous
representative has zero initial and lateral traces.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle
open scoped NNReal ENNReal Topology

namespace Coelestis.Microstructure

/-- The constructed clipped source gives a unique real odd mild
path with continuous Dirichlet traces on every finite time interval. -/
theorem allenCahn_annulus_actual_mild_solution_global (ε m M a b T : ℝ) (f : ℝ → ℝ)
    (ha : 0 < a) (hab : a < b) (hM : 0 ≤ M) (hε : 0 < ε) (hT : 0 ≤ T)
    (hf : Continuous f) (hfFirst : Continuous (deriv f)) (hfSecond : Continuous (deriv (deriv f))) :
    let L := (|m * (2 - m)| / (4 * a ^ 2) + max 1 (3 * M ^ 2 - 1) / ε ^ 2).toNNReal *
      ‖allenCahnRealPositiveRestriction‖₊
    ∃ (N : AllenCahnIntervalL2 → AllenCahnIntervalL2)
      (v : C(Icc (0 : ℝ) T, AllenCahnIntervalL2))
      (V : C(Icc (0 : ℝ) T × AddCircle (2 : ℝ), ℂ)),
      LipschitzWith L N ∧
      (∀ q, allenCahnRealPositiveRestriction (N q) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun y => allenCahnAnnulusClippedSource ε m M f (a + (b - a) * y)
          (allenCahnRealPositiveRestriction q y)) ∧
      (∀ t, allenCahnIntervalOddReal (v t)) ∧
      (∀ t, v t = allenCahnIntervalDuhamel (b - a) (fun s => N (v (projIcc 0 T hT s))) t) ∧
      (∀ t x, (V (t, x)).im = 0) ∧
      (∀ t, V (t, ((0 : ℝ) : AddCircle (2 : ℝ))) = 0 ∧
        V (t, ((1 : ℝ) : AddCircle (2 : ℝ))) = 0) ∧
      (∀ x, V (⟨0, ⟨le_rfl, hT⟩⟩, x) = 0) ∧
      (∀ t, ContinuousMap.toLp 2 haarAddCircle ℂ
        (V.comp ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩) = v t) ∧
      ∀ w : C(Icc (0 : ℝ) T, AllenCahnIntervalL2),
        (∀ t, w t = allenCahnIntervalDuhamel (b - a) (fun s => N (w (projIcc 0 T hT s))) t) →
          w = v := by
  let L := (|m * (2 - m)| / (4 * a ^ 2) + max 1 (3 * M ^ 2 - 1) / ε ^ 2).toNNReal *
    ‖allenCahnRealPositiveRestriction‖₊
  obtain ⟨N, hLip, hOdd, hSource, _⟩ := allenCahn_annulus_circle_source ε m M a b f
    ha hab.le hM hε hf hfFirst hfSecond
  obtain ⟨v, ⟨hvOdd, hv⟩, hUnique⟩ := allenCahn_interval_mild_exists_unique_global (b - a) T hT
    N L hLip (fun q _ => hOdd q)
  let g := fun s : ℝ => N (v (projIcc 0 T hT s))
  have hg : Continuous g := hLip.continuous.comp (v.continuous.comp continuous_projIcc)
  obtain ⟨V, hVReal, hVBoundary, hVInitial, hVL2⟩ := allenCahn_interval_duhamel_continuous_trace
    (b - a) T (sub_pos.mpr hab) hT g hg
    (fun s _ k => (hOdd (v (projIcc 0 T hT s)) k).1)
    (fun s _ k => (hOdd (v (projIcc 0 T hT s)) k).2)
  refine ⟨N, v, V, hLip, hSource, hvOdd, hv, hVReal, hVBoundary, hVInitial,
    (fun t => (hVL2 t).trans (hv t).symm), ?_⟩
  intro w hw
  refine hUnique w ⟨?_, hw⟩
  intro t
  let g' := fun s : ℝ => N (w (projIcc 0 T hT s))
  have hg' : Continuous g' := hLip.continuous.comp (w.continuous.comp continuous_projIcc)
  rw [hw t]
  exact allenCahn_interval_duhamel_odd_real (b - a) t t.property.1 g' hg'
    (fun s _ k => (hOdd (w (projIcc 0 T hT s)) k).1)
    (fun s _ k => (hOdd (w (projIcc 0 T hT s)) k).2)

end Coelestis.Microstructure
