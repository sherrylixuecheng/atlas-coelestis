import Coelestis.Microstructure.AllenCahnIntervalRemainderContinuityAssembly
import Batteries.Tactic.OpenPrivate

/-!
# MK-14 · Joint continuity of the frozen-source cancellation

Split the heat-smoothed frozen source into the initial data and its
time increment. The former has summable initial Fourier coefficients.
The latter is bounded by the three-quarter time Hölder estimate and
the heat damping, giving a uniform summable Fourier majorant. Together
with the continuous frozen remainder, this gives a jointly continuous
representative of the Duhamel time derivative, including time zero.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory AddCircle
open scoped ENNReal Topology Interval

namespace Coelestis.Microstructure

open private rpow_three_quarter_exp_le_two inverse_decay_three_quarter_summable from
  Coelestis.Microstructure.AllenCahnIntervalRemainderContinuityAssembly
open private interval_fourier_norm_le interval_fourier_continuous from
  Coelestis.Microstructure.AllenCahnIntervalTrace

set_option maxHeartbeats 2400000 in
/-- Three-quarter Hölder forcing, a zero mean, and absolute initial Fourier
summability give a jointly continuous representative of the time derivative. -/
theorem allenCahn_interval_duhamel_continuous_time_rhs (ell T B : ℝ) (hEll : 0 < ell)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g)
    (hMean : ∀ t ∈ Icc 0 T, allenCahnIntervalFourier (g t) 0 = 0)
    (hInitial : Summable (fun k : ℤ => ‖allenCahnIntervalFourier (g 0) k‖))
    (hHolder : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖g s - g t‖ ≤ B * (t - s) ^ (3 / 4 : ℝ)) :
    ∃ H : C(Icc (0 : ℝ) T × AddCircle (2 : ℝ), ℂ),
      ∀ (t : Icc (0 : ℝ) T) (k : ℤ), AddCircle.fourierCoeff (H.curry t) k =
        allenCahnIntervalFourier (g t) k -
        ((((k : ℝ) * Real.pi / ell) ^ 2 : ℝ) : ℂ) *
          allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k := by
  let A := AddCircle (2 : ℝ)
  let Time := Icc (0 : ℝ) T
  let d : ℤ → ℝ := fun k => ((k : ℝ) * Real.pi / ell) ^ 2
  let c : ℤ → ℝ → ℂ := fun k t => allenCahnIntervalFourier (g t) k
  let e : ℤ → ℝ → ℝ := fun k t => Real.exp (-d k * t)
  let u : ℤ → ℝ → ℂ := fun k t => (e k t : ℂ) * c k t
  let w : ℤ → ℝ := fun k => ‖c k 0‖ + 2 * B * (d k) ^ (-(3 / 4 : ℝ))
  have hw : Summable w :=
    hInitial.add ((inverse_decay_three_quarter_summable ell hEll).mul_left (2 * B))
  have hZeroT : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTerm (k : ℤ) (t : Time) : ‖u k t‖ ≤ w k := by
    by_cases hk : k = 0
    · subst k
      change ‖(e 0 t : ℂ) * c 0 t‖ ≤ w 0
      have hMeanT : c 0 t = 0 := hMean t t.property
      have hMean0 : c 0 0 = 0 := hMean 0 hZeroT
      simp [w, d, hMeanT, hMean0, Real.zero_rpow (by norm_num : -(3 / 4 : ℝ) ≠ 0)]
    have hd : 0 < d k := sq_pos_of_ne_zero
      (div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero) hEll.ne')
    have hE : e k t ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) t.property.1)
    have hE0 : 0 ≤ e k t := (Real.exp_pos _).le
    have hΔ : ‖c k t - c k 0‖ ≤ B * (t : ℝ) ^ (3 / 4 : ℝ) := by
      have hNeg : c k t - c k 0 = -(c k 0 - c k t) := by ring
      rw [hNeg, norm_neg]
      have hSub : c k 0 - c k t = allenCahnIntervalFourier (g 0 - g t) k := by
        simp [c, allenCahnIntervalFourier, map_sub]
      rw [hSub]
      exact (interval_fourier_norm_le (g 0 - g t) k).trans
        (by simpa only [sub_zero] using hHolder 0 hZeroT t t.property t.property.1)
    have hBound : (t : ℝ) ^ (3 / 4 : ℝ) * e k t ≤ 2 * (d k) ^ (-(3 / 4 : ℝ)) := by
      let x := d k * (t : ℝ)
      have hx : 0 ≤ x := mul_nonneg hd.le t.property.1
      have hExp : e k t ≤ Real.exp (-(x / 2)) := Real.exp_le_exp.mpr (by
        change -d k * (t : ℝ) ≤ -(x / 2)
        rw [neg_mul]
        change -x ≤ -(x / 2)
        linarith only [hx])
      have htFact : (t : ℝ) ^ (3 / 4 : ℝ) = x ^ (3 / 4 : ℝ) * (d k) ^ (-(3 / 4 : ℝ)) := by
        dsimp only [x]
        rw [Real.mul_rpow hd.le t.property.1, mul_right_comm, ← Real.rpow_add hd,
          add_neg_cancel, Real.rpow_zero, one_mul]
      calc
        _ ≤ (t : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-(x / 2)) :=
          mul_le_mul_of_nonneg_left hExp (Real.rpow_nonneg t.property.1 _)
        _ ≤ _ := by
          rw [htFact, mul_right_comm]
          exact mul_le_mul_of_nonneg_right (rpow_three_quarter_exp_le_two x hx) (Real.rpow_nonneg hd.le _)
    have hStart : ‖(e k t : ℂ) * c k 0‖ ≤ ‖c k 0‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE0]
      exact mul_le_of_le_one_left (norm_nonneg _) hE
    have hMove : ‖(e k t : ℂ) * (c k t - c k 0)‖ ≤ 2 * B * (d k) ^ (-(3 / 4 : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE0]
      calc
        _ ≤ e k t * (B * (t : ℝ) ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hΔ hE0
        _ = B * ((t : ℝ) ^ (3 / 4 : ℝ) * e k t) := by ring
        _ ≤ B * (2 * (d k) ^ (-(3 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hBound hB
        _ = _ := by ring
    change ‖(e k t : ℂ) * c k t‖ ≤ w k
    calc
      _ = ‖(e k t : ℂ) * c k 0 + (e k t : ℂ) * (c k t - c k 0)‖ := by
        rw [← mul_add, show c k 0 + (c k t - c k 0) = c k t by abel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hStart hMove)
  let term : ℤ → Time × A → ℂ := fun k p => u k p.1 * AddCircle.fourier k p.2
  have hCont (k : ℤ) : Continuous (term k) := by
    have hc : Continuous (c k) := (interval_fourier_continuous k).comp hg
    have he : Continuous (e k) := by unfold e; fun_prop
    have hu : Continuous (u k) := (Complex.continuous_ofReal.comp he).mul hc
    exact ((hu.comp continuous_subtype_val).comp continuous_fst).mul
      ((AddCircle.fourier k).continuous.comp continuous_snd)
  have hDom (k : ℤ) (p : Time × A) : ‖term k p‖ ≤ w k := by
    change ‖u k p.1 * AddCircle.fourier k p.2‖ ≤ w k
    rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
    exact hTerm k p.1
  let Q : C(Time × A, ℂ) := ⟨fun p => ∑' k, term k p, continuous_tsum hCont hw hDom⟩
  obtain ⟨W, _, hW⟩ := allenCahn_interval_frozen_remainder_continuous ell T B hEll hT hB g hg hHolder
  refine ⟨Q - W, ?_⟩
  intro t k
  have hSum : Summable (fun n => ‖u n t‖) := hw.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hTerm n t)
  have hQ : AddCircle.fourierCoeff (fun x => Q (t, x)) k = u k t := by
    refine congrFun (AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm ?_ hSum) k
    intro x
    have hs := (hw.of_norm_bounded (fun n => hDom n (t, x))).hasSum
    change HasSum (fun n : ℤ => AddCircle.fourier n x • u n (t : ℝ))
      (∑' n : ℤ, term n (t, x))
    simpa only [term, smul_eq_mul, mul_comm] using hs
  have hJ : AddCircle.fourierCoeff ((Q - W).curry t) k = u k t -
      AddCircle.fourierCoeff (fun x => W (t, x)) k := by
    rw [← hQ]
    unfold AddCircle.fourierCoeff
    simp only [ContinuousMap.curry_apply, ContinuousMap.sub_apply, smul_sub]
    exact integral_sub
      (((AddCircle.fourier (-k)).continuous.smul (Q.curry t).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((AddCircle.fourier (-k)).continuous.smul (W.curry t).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  rw [hJ, hW t k]
  have hFrozen := allenCahn_interval_duhamel_frozen_mode ell t t.property.1 g hg k
  change (d k : ℂ) * allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k =
    (1 - (e k t : ℂ)) * c k t + _ at hFrozen
  change u k t - _ = c k t - (d k : ℂ) * allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k
  rw [hFrozen]
  dsimp only [u]
  ring

end Coelestis.Microstructure
