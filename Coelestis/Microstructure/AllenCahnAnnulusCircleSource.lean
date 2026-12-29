import Coelestis.Microstructure.AllenCahnAnnulusMildAssembly
import Coelestis.Microstructure.AllenCahnIntervalTemporalHolder
import Batteries.Tactic.OpenPrivate

/-!
# MK-14 · The actual annular force on Fourier states

Compose positive real restriction, the clipped radial interval source,
and isometric odd extension. This constructs the source on Fourier
`L²` with explicit Lipschitz constant, real odd outputs, and the
physical pointwise source after restriction almost everywhere. For a
mild trajectory driven by this source, the causal heat estimate
transfers temporal exponent one half to its forcing history.

The temporal bound does not assume classical derivatives of the mild
trajectory. It is the forcing input for the frozen-source spatial
regularity argument.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Coelestis.Microstructure

open private real_positive_restriction_odd from Coelestis.Microstructure.AllenCahnAnnulusMildAssembly

set_option maxHeartbeats 1400000 in
/-- The actual clipped annular source on Fourier states preserves the real
odd sector, agrees with the restricted pointwise equation almost everywhere,
and has a half-Hölder history along a mild solution. -/
theorem allenCahn_annulus_circle_source (ε m M a b : ℝ) (f : ℝ → ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hM : 0 ≤ M) (hε : 0 < ε)
    (hf : Continuous f) (hfFirst : Continuous (deriv f)) (hfSecond : Continuous (deriv (deriv f))) :
    let L := (|m * (2 - m)| / (4 * a ^ 2) + max 1 (3 * M ^ 2 - 1) / ε ^ 2).toNNReal *
      ‖allenCahnRealPositiveRestriction‖₊
    ∃ N : AllenCahnIntervalL2 → AllenCahnIntervalL2,
      LipschitzWith L N ∧ (∀ q, allenCahnIntervalOddReal (N q)) ∧
      (∀ q, allenCahnRealPositiveRestriction (N q) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun y => allenCahnAnnulusClippedSource ε m M f (a + (b - a) * y)
          (allenCahnRealPositiveRestriction q y)) ∧
      ∀ (T : ℝ) (hT : 0 ≤ T) (v : C(Icc (0 : ℝ) T, AllenCahnIntervalL2)),
        (∀ t, v t = allenCahnIntervalDuhamel (b - a) (fun s => N (v (projIcc 0 T hT s))) t) →
        ∃ C ≥ 0, (∀ t, ‖N (v t)‖ ≤ C) ∧
          ∀ s t : Icc (0 : ℝ) T, (s : ℝ) ≤ t →
            ‖N (v t) - N (v s)‖ ≤
              (L : ℝ) * C * (T + 2 + Real.sqrt T) * Real.sqrt ((t : ℝ) - (s : ℝ)) := by
  let L := (|m * (2 - m)| / (4 * a ^ 2) + max 1 (3 * M ^ 2 - 1) / ε ^ 2).toNNReal
  let R := allenCahnRealPositiveRestriction
  obtain ⟨F, ⟨hF, hFAE⟩, _⟩ :=
    allenCahn_annulus_realL2_source_exists_unique ε m M a b f ha hab hM hε hf hfFirst hfSecond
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
  refine ⟨N, hLip, fun q => allenCahn_odd_interval_sector (F (R q)), ?_, ?_⟩
  · intro q
    change R (allenCahnOddExtend (F (R q))) =ᵐ[_] _
    rw [real_positive_restriction_odd]
    exact hFAE (R q)
  · intro T hT v hv
    let G : C(Icc (0 : ℝ) T, AllenCahnIntervalL2) :=
      ⟨fun t => N (v t), hLip.continuous.comp v.continuous⟩
    let g := fun s : ℝ => N (v (projIcc 0 T hT s))
    let C := ‖G‖
    have hg : Continuous g := G.continuous.comp continuous_projIcc
    have hBound (s : ℝ) (_ : s ∈ Icc 0 T) : ‖g s‖ ≤ C :=
      ContinuousMap.norm_coe_le_norm G (projIcc 0 T hT s)
    have hV (s t : Icc (0 : ℝ) T) (hst : (s : ℝ) ≤ t) :
        ‖v t - v s‖ ≤ C * (T + 2 + Real.sqrt T) * Real.sqrt ((t : ℝ) - s) := by
      rw [hv t, hv s]
      exact allenCahn_interval_duhamel_half_holder (b - a) T C g hg (norm_nonneg G) hBound
        s s.property t t.property hst
    refine ⟨C, norm_nonneg _, (fun t => ContinuousMap.norm_coe_le_norm G t), ?_⟩
    intro s t hst
    calc
      _ ≤ ((L * ‖R‖₊ : ℝ≥0) : ℝ) * ‖v t - v s‖ := by
        simpa only [dist_eq_norm] using hLip.dist_le_mul (v t) (v s)
      _ ≤ ((L * ‖R‖₊ : ℝ≥0) : ℝ) *
          (C * (T + 2 + Real.sqrt T) * Real.sqrt ((t : ℝ) - (s : ℝ))) :=
        mul_le_mul_of_nonneg_left (hV s t hst) (by positivity)
      _ = _ := by ring

end Coelestis.Microstructure
