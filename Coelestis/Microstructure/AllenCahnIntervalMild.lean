import Coelestis.Microstructure.AllenCahnIntervalDuhamel
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc

/-!
# MK-14 · An odd real mild fixed point for interval heat

The causal interval heat integral contracts continuous trajectories in
the supremum-in-time `L²` norm when the time length times the global
Lipschitz constant of the force is less than one. The odd real sector
is closed and invariant under the integral, so Banach's theorem gives
a unique solution with zero initial value and real sine modes.

The input is an already-defined, globally Lipschitz source on Fourier
`L²` that preserves the odd real sector. Application to the physical
radial Allen–Cahn source requires its action on `L²` equivalence
classes and the corresponding spatial identification. Classical
regularity is a separate step.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal ComplexConjugate

namespace Coelestis.Microstructure

/-- The Fourier coordinates of a real odd interval extension. -/
def allenCahnIntervalOddReal (v : AllenCahnIntervalL2) : Prop :=
  ∀ k : ℤ, allenCahnIntervalFourier v (-k) = -allenCahnIntervalFourier v k ∧
    conj (allenCahnIntervalFourier v k) = -allenCahnIntervalFourier v k

private theorem interval_fourier_continuous (k : ℤ) : Continuous
    (fun v : AllenCahnIntervalL2 => allenCahnIntervalFourier v k) := by
  let c : AllenCahnIntervalL2 →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).comp
      AddCircle.fourierBasis.repr.toLinearIsometry.toContinuousLinearMap
  exact c.continuous

private theorem interval_odd_real_isClosed : IsClosed {v : AllenCahnIntervalL2 |
    allenCahnIntervalOddReal v} := by
  have hSet : {v : AllenCahnIntervalL2 | allenCahnIntervalOddReal v} =
      ⋂ k : ℤ, {v : AllenCahnIntervalL2 |
        allenCahnIntervalFourier v (-k) = -allenCahnIntervalFourier v k ∧
        conj (allenCahnIntervalFourier v k) = -allenCahnIntervalFourier v k} := by
    ext v
    simp [allenCahnIntervalOddReal]
  rw [hSet]
  apply isClosed_iInter
  intro k
  exact (isClosed_eq (interval_fourier_continuous (-k)) (interval_fourier_continuous k).neg).inter
    (isClosed_eq (Complex.continuous_conj.comp (interval_fourier_continuous k))
      (interval_fourier_continuous k).neg)

set_option maxHeartbeats 1400000 in
/-- A globally Lipschitz force preserving the odd real sector has a
unique zero-initial-data mild solution on a short interval. -/
theorem allenCahn_interval_mild_exists_unique (ell T : ℝ) (hT : 0 ≤ T)
    (N : AllenCahnIntervalL2 → AllenCahnIntervalL2) (L : ℝ≥0)
    (hLip : LipschitzWith L N) (hShort : T * (L : ℝ) < 1)
    (hPreserves : ∀ v, allenCahnIntervalOddReal v → allenCahnIntervalOddReal (N v)) :
    ∃! u : C(Icc (0 : ℝ) T, AllenCahnIntervalL2),
      (∀ t, allenCahnIntervalOddReal (u t)) ∧
        ∀ t, u t = allenCahnIntervalDuhamel ell (fun s => N (u (projIcc 0 T hT s))) t := by
  let X := C(Icc (0 : ℝ) T, AllenCahnIntervalL2)
  let pathForce (v : X) := fun s : ℝ => N (v (projIcc 0 T hT s))
  have hForce (v : X) : Continuous (pathForce v) :=
    hLip.continuous.comp (v.continuous.comp continuous_projIcc)
  let advance (v : X) : X :=
    ⟨fun t => allenCahnIntervalDuhamel ell (pathForce v) t,
      continuousOn_iff_continuous_restrict.mp
        (allenCahn_interval_duhamel_continuous ell T (pathForce v) (hForce v)).1⟩
  let P : Set X := {v | ∀ t, allenCahnIntervalOddReal (v t)}
  have hClosed : IsClosed P := by
    have hSet : P = ⋂ t : Icc (0 : ℝ) T, (fun v : X => v t) ⁻¹'
        {w : AllenCahnIntervalL2 | allenCahnIntervalOddReal w} := by
      ext v
      simp [P]
    rw [hSet]
    apply isClosed_iInter
    intro t
    have hEval : LipschitzWith 1 (fun v : X => v t) := LipschitzWith.of_dist_le_mul fun v w => by
      simpa only [NNReal.coe_one, one_mul] using ContinuousMap.dist_apply_le_dist (f := v) (g := w) t
    exact interval_odd_real_isClosed.preimage hEval.continuous
  have hMaps (v : X) (hv : v ∈ P) : advance v ∈ P := by
    intro t
    have hCompat (s : ℝ) : allenCahnIntervalOddReal (pathForce v s) :=
      hPreserves _ (hv (projIcc 0 T hT s))
    exact allenCahn_interval_duhamel_odd_real ell t t.property.1 (pathForce v) (hForce v)
      (fun s _ k => (hCompat s k).1) (fun s _ k => (hCompat s k).2)
  let K : ℝ≥0 := T.toNNReal * L
  have hKval : (K : ℝ) = T * (L : ℝ) := by
    simp only [K, NNReal.coe_mul, Real.coe_toNNReal _ hT]
  have hK : K < 1 := by
    exact_mod_cast hKval.trans_lt hShort
  have hContraction (v w : X) : dist (advance v) (advance w) ≤ (K : ℝ) * dist v w := by
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    have hPoint (s : ℝ) : ‖pathForce v s - pathForce w s‖ ≤ (L : ℝ) * dist v w := by
      rw [← dist_eq_norm]
      exact (hLip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        (ContinuousMap.dist_apply_le_dist (f := v) (g := w) (projIcc 0 T hT s)) L.coe_nonneg)
    rw [dist_eq_norm]
    change ‖allenCahnIntervalDuhamel ell (pathForce v) (t : ℝ) -
      allenCahnIntervalDuhamel ell (pathForce w) (t : ℝ)‖ ≤ _
    calc
      _ ≤ ((L : ℝ) * dist v w) * (t : ℝ) :=
        allenCahn_interval_duhamel_sub_le ell t ((L : ℝ) * dist v w) t.property.1
          (pathForce v) (pathForce w) (hForce v) (hForce w) (fun s _ => hPoint s)
      _ ≤ ((L : ℝ) * dist v w) * T :=
        mul_le_mul_of_nonneg_left t.property.2 (mul_nonneg L.coe_nonneg dist_nonneg)
      _ = _ := by rw [hKval]; ring
  letI : CompleteSpace P := hClosed.isComplete.completeSpace_coe
  have hZero : (0 : X) ∈ P := by
    intro t k
    simp [allenCahnIntervalFourier]
  letI : Nonempty P := ⟨⟨0, hZero⟩⟩
  let advanceP (v : P) : P := ⟨advance v.1, hMaps v.1 v.2⟩
  have hContract : ContractingWith K advanceP := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    exact hContraction v.1 w.1
  let u := ContractingWith.fixedPoint advanceP hContract
  have hu : advanceP u = u := hContract.fixedPoint_isFixedPt
  refine ⟨u.1, ⟨u.2, ?_⟩, ?_⟩
  · intro t
    have h : advance u.1 = u.1 := congrArg Subtype.val hu
    exact (congrArg (fun v : X => v t) h).symm
  · intro v hv
    have hvFixed : advanceP ⟨v, hv.1⟩ = ⟨v, hv.1⟩ := by
      apply Subtype.ext
      exact ContinuousMap.ext fun t => (hv.2 t).symm
    exact congrArg Subtype.val (hContract.fixedPoint_unique hvFixed)

end Coelestis.Microstructure
