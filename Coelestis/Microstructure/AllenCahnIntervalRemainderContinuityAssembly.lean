import Coelestis.Microstructure.AllenCahnIntervalFrozenRemainder
import Coelestis.Microstructure.AllenCahnIntervalTrace
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Batteries.Tactic.OpenPrivate

/-!
# MK-14 · Joint continuity of the frozen-source remainder

For a force that is three-quarter Hölder in Fourier `L²`, each
Laplacian-applied frozen remainder coefficient is uniformly bounded by
a multiple of `|k|^(-3/2)`. The coefficient is continuous in time and the
summable majorant makes the Fourier reconstruction jointly continuous.
In particular, the reconstruction has value zero at the initial time.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle
open scoped ENNReal NNReal Topology Interval

namespace Coelestis.Microstructure

open private norm_damped_integral_le interval_fourier_norm_le interval_fourier_continuous from
  Coelestis.Microstructure.AllenCahnIntervalTrace

private theorem rpow_three_quarter_exp_le_two (x : ℝ) (hx : 0 ≤ x) :
    x ^ (3 / 4 : ℝ) * Real.exp (-(x / 2)) ≤ 2 := by
  rcases le_total x 1 with hSmall | hLarge
  · have hPow := Real.rpow_le_one hx hSmall (by norm_num : 0 ≤ (3 / 4 : ℝ))
    have hExp := Real.exp_le_one_iff.mpr (by linarith : -(x / 2) ≤ 0)
    calc
      _ ≤ 1 * 1 := mul_le_mul hPow hExp (Real.exp_pos _).le zero_le_one
      _ ≤ 2 := by norm_num
  · have hPow : x ^ (3 / 4 : ℝ) ≤ x := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hLarge (by norm_num : (3 / 4 : ℝ) ≤ 1)
    calc
      _ ≤ x * Real.exp (-(x / 2)) := mul_le_mul_of_nonneg_right hPow (Real.exp_pos _).le
      _ ≤ (2 * Real.exp (x / 2)) * Real.exp (-(x / 2)) :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (x / 2)]) (Real.exp_pos _).le
      _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private theorem inverse_decay_three_quarter_summable (ell : ℝ) (hEll : 0 < ell) :
    Summable (fun k : ℤ => (((k : ℝ) * Real.pi / ell) ^ 2) ^ (-(3 / 4 : ℝ))) := by
  have hPiEll : 0 < Real.pi / ell := div_pos Real.pi_pos hEll
  refine ((Real.summable_abs_int_rpow (by norm_num : 1 < (3 / 2 : ℝ))).mul_left
    ((Real.pi / ell) ^ (-(3 / 2 : ℝ)))).congr ?_
  intro k
  let a := |(k : ℝ)| * (Real.pi / ell)
  have ha : 0 ≤ a := mul_nonneg (abs_nonneg _) hPiEll.le
  have hFactor : ((k : ℝ) * Real.pi / ell) ^ 2 = a ^ 2 := by
    dsimp only [a]
    rw [mul_div_assoc, mul_pow, mul_pow, sq_abs]
  rw [hFactor, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) * -(3 / 4 : ℝ) = -(3 / 2 : ℝ) by norm_num]
  dsimp only [a]
  rw [Real.mul_rpow (abs_nonneg _) hPiEll.le, mul_comm]

private theorem frozen_remainder_mode_le (d t T B : ℝ) (hd : 0 < d)
    (hB : 0 ≤ B) (ht : t ∈ Icc 0 T) (u : ℝ → ℂ)
    (hHolder : ∀ s ∈ Icc 0 t, ‖u s - u t‖ ≤ B * (t - s) ^ (3 / 4 : ℝ)) :
    ‖∫ s in (0 : ℝ)..t, (d : ℂ) * (Real.exp (-d * (t - s)) : ℂ) * (u s - u t)‖ ≤
      4 * B * d ^ (-(3 / 4 : ℝ)) := by
  let C := 2 * B * d * d ^ (-(3 / 4 : ℝ))
  let F := fun s : ℝ => (d : ℂ) * (Real.exp (-(d / 2) * (t - s)) : ℂ) * (u s - u t)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hFBound (s : ℝ) (hs : s ∈ Icc 0 t) : ‖F s‖ ≤ C := by
    let τ := t - s
    have hτ : 0 ≤ τ := sub_nonneg.mpr hs.2
    have hFact : τ ^ (3 / 4 : ℝ) = (d * τ) ^ (3 / 4 : ℝ) * d ^ (-(3 / 4 : ℝ)) := by
      rw [Real.mul_rpow hd.le hτ, mul_right_comm, ← Real.rpow_add hd, add_neg_cancel,
        Real.rpow_zero, one_mul]
    have hScalar : τ ^ (3 / 4 : ℝ) * Real.exp (-(d / 2) * τ) ≤
        2 * d ^ (-(3 / 4 : ℝ)) := by
      rw [hFact, mul_right_comm, show -(d / 2) * τ = -(d * τ / 2) by ring]
      exact mul_le_mul_of_nonneg_right (rpow_three_quarter_exp_le_two (d * τ) (mul_nonneg hd.le hτ))
        (Real.rpow_nonneg hd.le _)
    change ‖(d : ℂ) * (Real.exp (-(d / 2) * τ) : ℂ) * (u s - u t)‖ ≤ C
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hd, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (d * Real.exp (-(d / 2) * τ)) * (B * τ ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hHolder s hs) (by positivity)
      _ = d * B * (τ ^ (3 / 4 : ℝ) * Real.exp (-(d / 2) * τ)) := by ring
      _ ≤ d * B * (2 * d ^ (-(3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hScalar (mul_nonneg hd.le hB)
      _ = C := by dsimp [C]; ring
  have hInt := norm_damped_integral_le (d / 2) t C (by positivity) ht.1 hC F hFBound
  have hSplit (s : ℝ) :
      (d : ℂ) * (Real.exp (-d * (t - s)) : ℂ) * (u s - u t) =
        (Real.exp (-(d / 2) * (t - s)) : ℂ) * F s := by
    rw [show -d * (t - s) = -(d / 2) * (t - s) + -(d / 2) * (t - s) by ring,
      Real.exp_add, Complex.ofReal_mul]
    dsimp only [F]
    ring
  simp_rw [hSplit]
  refine hInt.trans_eq ?_
  dsimp [C]
  field_simp [hd.ne'] <;> ring

set_option maxHeartbeats 1800000 in
/-- A three-quarter Hölder force has a jointly continuous Fourier
representative for its Laplacian-applied frozen-source remainder. -/
theorem allenCahn_interval_frozen_remainder_continuous (ell T B : ℝ) (hEll : 0 < ell)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g)
    (hHolder : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖g s - g t‖ ≤ B * (t - s) ^ (3 / 4 : ℝ)) :
    ∃ W : C(Icc (0 : ℝ) T × AddCircle (2 : ℝ), ℂ),
      (∀ x, W (⟨0, ⟨le_rfl, hT⟩⟩, x) = 0) ∧
      ∀ (t : Icc (0 : ℝ) T) (k : ℤ),
        AddCircle.fourierCoeff (fun x => W (t, x)) k =
          let decay := ((k : ℝ) * Real.pi / ell) ^ 2
          ∫ s in 0..(t : ℝ), (decay : ℂ) * (Real.exp (-decay * ((t : ℝ) - s)) : ℂ) *
            (allenCahnIntervalFourier (g s) k - allenCahnIntervalFourier (g t) k) := by
  let A := AddCircle (2 : ℝ)
  let Time := Icc (0 : ℝ) T
  let d := fun k : ℤ => ((k : ℝ) * Real.pi / ell) ^ 2
  let c := fun (k : ℤ) (t s : ℝ) => (d k : ℂ) * (Real.exp (-d k * (t - s)) : ℂ) *
    (allenCahnIntervalFourier (g s) k - allenCahnIntervalFourier (g t) k)
  let r := fun (k : ℤ) (t : ℝ) => ∫ s in (0 : ℝ)..t, c k t s
  let Wt : ℤ → ℝ := fun k => 4 * B * (d k) ^ (-(3 / 4 : ℝ))
  have hWt : Summable Wt := (inverse_decay_three_quarter_summable ell hEll).mul_left (4 * B)
  have hR (k : ℤ) : Continuous (r k) := by
    have hCoef : Continuous (fun s : ℝ => allenCahnIntervalFourier (g s) k) :=
      (interval_fourier_continuous k).comp hg
    have hExp : Continuous (fun p : ℝ × ℝ => Real.exp (-d k * (p.1 - p.2))) := by fun_prop
    have hKernel : Continuous (Function.uncurry (c k)) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp hExp)).mul
        ((hCoef.comp continuous_snd).sub (hCoef.comp continuous_fst))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hKernel continuous_id
  have hMajorant (k : ℤ) (t : Time) : ‖r k t‖ ≤ Wt k := by
    by_cases hk : k = 0
    · subst k
      simp [r, c, d, Wt, Real.zero_rpow (by norm_num : -(3 / 4 : ℝ) ≠ 0)]
    have hkReal : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hd : 0 < d k := by
      dsimp [d]
      exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero hkReal Real.pi_ne_zero) hEll.ne')
    have hMode s (hs : s ∈ Icc 0 (t : ℝ)) :
        ‖allenCahnIntervalFourier (g s) k - allenCahnIntervalFourier (g t) k‖ ≤
          B * ((t : ℝ) - s) ^ (3 / 4 : ℝ) := by
      have hSub : allenCahnIntervalFourier (g s) k - allenCahnIntervalFourier (g t) k =
          allenCahnIntervalFourier (g s - g t) k := by simp [allenCahnIntervalFourier, map_sub]
      rw [hSub]
      exact (interval_fourier_norm_le (g s - g t) k).trans
        (hHolder s ⟨hs.1, hs.2.trans t.property.2⟩ t t.property hs.2)
    exact frozen_remainder_mode_le (d k) t T B hd hB t.property
      (fun s => allenCahnIntervalFourier (g s) k) hMode
  let term := fun (k : ℤ) (p : Time × A) => r k p.1 * AddCircle.fourier k p.2
  have hTerm (k : ℤ) : Continuous (term k) :=
    (((hR k).comp continuous_subtype_val).comp continuous_fst).mul
      ((AddCircle.fourier k).continuous.comp continuous_snd)
  have hDom (k : ℤ) (p : Time × A) : ‖term k p‖ ≤ Wt k := by
    change ‖r k p.1 * AddCircle.fourier k p.2‖ ≤ Wt k
    rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
    exact hMajorant k p.1
  let W : C(Time × A, ℂ) := ⟨fun p => ∑' k, term k p, continuous_tsum hTerm hWt hDom⟩
  refine ⟨W, ?_, ?_⟩
  · intro x
    change (∑' k, r k 0 * AddCircle.fourier k x) = 0
    simp [r]
  · intro t k
    have hSum : Summable (fun n => ‖r n t‖) :=
      hWt.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hMajorant n t)
    change AddCircle.fourierCoeff (fun x => W (t, x)) k = r k t
    refine congrFun (AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm ?_ hSum) k
    intro x
    have hs := (hWt.of_norm_bounded (fun n => hDom n (t, x))).hasSum
    change HasSum (fun n : ℤ => AddCircle.fourier n x • r n (t : ℝ))
      (∑' n : ℤ, term n (t, x))
    simpa only [term, smul_eq_mul, mul_comm] using hs

end Coelestis.Microstructure
