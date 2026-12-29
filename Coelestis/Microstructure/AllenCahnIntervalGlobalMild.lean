import Coelestis.Microstructure.AllenCahnIntervalMild
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Floor

import Batteries.Tactic.OpenPrivate

/-!
# MK-14 · Global mild existence on each finite interval

For a globally Lipschitz map preserving the real odd Fourier sector,
the causal Picard iterates have Lipschitz constants bounded by
`(L*T)^n / n!`. This uses the contraction of the interval heat operator
and repeated integration over ordered times. A sufficiently high
iterate is a contraction on the complete space of real odd paths,
and its fixed point is also the unique fixed point of the original
update. This removes the short-time restriction from the clipped
mild problem.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Function MeasureTheory Set
open scoped NNReal Topology Interval

namespace Coelestis.Microstructure

open private interval_odd_real_isClosed from Coelestis.Microstructure.AllenCahnIntervalMild
open private interval_heat_norm_le interval_heat_map_sub interval_heat_history_continuous from
  Coelestis.Microstructure.AllenCahnIntervalDuhamel

set_option maxHeartbeats 2200000 in
/-- A globally Lipschitz, real-odd preserving source has a unique
zero-initial mild solution on any finite nonnegative time interval. -/
theorem allenCahn_interval_mild_exists_unique_global (ell T : ℝ) (hT : 0 ≤ T)
    (N : AllenCahnIntervalL2 → AllenCahnIntervalL2) (L : ℝ≥0)
    (hLip : LipschitzWith L N)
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
  have hIter (v w : X) (n : ℕ) (t : Icc (0 : ℝ) T) :
      dist ((advance^[n]) v t) ((advance^[n]) w t) ≤
        ((L : ℝ) * (t : ℝ)) ^ n / (n.factorial : ℝ) * dist v w := by
    induction n generalizing t with
    | zero => simpa only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, one_mul] using
        ContinuousMap.dist_apply_le_dist (f := v) (g := w) t
    | succ n ih =>
      let v' := (advance^[n]) v
      let w' := (advance^[n]) w
      let C := ((L : ℝ) ^ n / (n.factorial : ℝ)) * (L : ℝ) * dist v w
      let F := fun s : ℝ =>
        allenCahnIntervalHeat ell ((t : ℝ) - s) (pathForce v' s) -
          allenCahnIntervalHeat ell ((t : ℝ) - s) (pathForce w' s)
      have hPoint (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) : ‖F s‖ ≤ C * s ^ n := by
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.property.2⟩
        have hPro : projIcc 0 T hT s = (⟨s, hsT⟩ : Icc (0 : ℝ) T) :=
          projIcc_of_mem hT hsT
        change ‖allenCahnIntervalHeat ell ((t : ℝ) - s) (pathForce v' s) -
          allenCahnIntervalHeat ell ((t : ℝ) - s) (pathForce w' s)‖ ≤ _
        rw [← interval_heat_map_sub]
        calc
          _ ≤ ‖pathForce v' s - pathForce w' s‖ := interval_heat_norm_le _ _ _
          _ ≤ (L : ℝ) * dist (v' ⟨s, hsT⟩) (w' ⟨s, hsT⟩) := by
            rw [← dist_eq_norm]
            simpa only [pathForce, hPro] using hLip.dist_le_mul (v' ⟨s, hsT⟩) (w' ⟨s, hsT⟩)
          _ ≤ (L : ℝ) * (((L : ℝ) * s) ^ n / (n.factorial : ℝ) * dist v w) :=
            mul_le_mul_of_nonneg_left (ih ⟨s, hsT⟩) L.coe_nonneg
          _ = _ := by dsimp only [C]; rw [mul_pow]; ring
      have hDom : Continuous (fun s : ℝ => C * s ^ n) := by fun_prop
      have hInt : ‖∫ s in (0 : ℝ)..(t : ℝ), F s‖ ≤ ∫ s in (0 : ℝ)..(t : ℝ), C * s ^ n :=
        intervalIntegral.norm_integral_le_of_norm_le t.property.1
          (Eventually.of_forall hPoint) (hDom.intervalIntegrable 0 t)
      have hCalc : (∫ s in (0 : ℝ)..(t : ℝ), C * s ^ n) =
          ((L : ℝ) * (t : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) * dist v w := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow, pow_succ (L : ℝ)]
        dsimp only [C]
        have hnF : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        have hnS : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hnF, hnS] <;> ring
      rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm]
      change ‖allenCahnIntervalDuhamel ell (pathForce v') (t : ℝ) -
        allenCahnIntervalDuhamel ell (pathForce w') (t : ℝ)‖ ≤ _
      rw [allenCahnIntervalDuhamel, allenCahnIntervalDuhamel, ← intervalIntegral.integral_sub
        ((interval_heat_history_continuous ell t (pathForce v') (hForce v')).intervalIntegrable 0 t)
        ((interval_heat_history_continuous ell t (pathForce w') (hForce w')).intervalIntegrable 0 t)]
      exact hInt.trans_eq hCalc
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop ((L : ℝ) * T)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)) |>.exists
  let K : ℝ≥0 := ⟨((L : ℝ) * T) ^ n / (n.factorial : ℝ), by positivity⟩
  have hK : K < 1 := by exact_mod_cast hn
  letI : CompleteSpace P := hClosed.isComplete.completeSpace_coe
  have hZero : (0 : X) ∈ P := by
    intro t k
    simp [allenCahnIntervalFourier]
  letI : Nonempty P := ⟨⟨0, hZero⟩⟩
  let advanceP (v : P) : P := ⟨advance v.1, hMaps v.1 v.2⟩
  have hCoe (v : P) (j : ℕ) : ((advanceP^[j]) v).1 = (advance^[j]) v.1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact congrArg advance ih
  have hContract : ContractingWith K (advanceP^[n]) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist ((advanceP^[n]) v).1 ((advanceP^[n]) w).1 ≤ (K : ℝ) * dist v.1 w.1
    rw [hCoe, hCoe]
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    refine (hIter v.1 w.1 n t).trans ?_
    change ((L : ℝ) * (t : ℝ)) ^ n / (n.factorial : ℝ) * dist v.1 w.1 ≤
      (((L : ℝ) * T) ^ n / (n.factorial : ℝ)) * dist v.1 w.1
    have hBase : 0 ≤ (L : ℝ) * (t : ℝ) := mul_nonneg L.coe_nonneg t.property.1
    have hTime : (L : ℝ) * (t : ℝ) ≤ (L : ℝ) * T :=
      mul_le_mul_of_nonneg_left t.property.2 L.coe_nonneg
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hBase hTime n) (by positivity)) dist_nonneg
  let u := ContractingWith.fixedPoint (advanceP^[n]) hContract
  have hu : advanceP u = u := hContract.isFixedPt_fixedPoint_iterate
  refine ⟨u.1, ⟨u.2, ?_⟩, ?_⟩
  · intro t
    have h : advance u.1 = u.1 := congrArg Subtype.val hu
    exact (congrArg (fun v : X => v t) h).symm
  · intro v hv
    let w : P := ⟨v, hv.1⟩
    have hw : advanceP w = w := by
      apply Subtype.ext
      exact ContinuousMap.ext fun t => (hv.2 t).symm
    have hwIter (j : ℕ) : (advanceP^[j]) w = w := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply', ih, hw]
    exact congrArg Subtype.val (hContract.fixedPoint_unique (hwIter n))

end Coelestis.Microstructure
