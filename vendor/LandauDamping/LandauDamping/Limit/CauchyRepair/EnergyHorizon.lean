import LandauDamping.Limit.CauchyRepair.Energy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniqueness energy closure with derivatives only on the open horizon

The epsilon-limit equation supplies derivatives on `(0,T)`. Uniqueness needs continuity on
`[0,T]`, but no derivative at either endpoint. The integrating factor proves exactly this form.
These are carrier-independent helpers; constructing the horizon class and its energy continuity
remains `MATH-R9-limit-class-membership`. Source-level implementation, Lean validation pending.
-/

namespace LandauDamping
namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

/-- Closed-horizon continuity of the squared Sobolev norm from coefficient continuity and one
integrable majorant of the weighted square. This is dominated convergence, requiring no time
derivative at an endpoint or in the interior. -/
theorem continuousOn_sq_sobolevNormQ_of_dominated {d : ℕ} (q : ℝ)
    (a : ℝ → MixedCoeffField d d) (I : Set ℝ)
    (hmeas : ∀ t ∈ I,
      AEStronglyMeasurable (mixedCoeffUncurry (a t)) (coeffMeasure d d))
    (hcont : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun t => a t k eta) I)
    (G : CoeffIndex d d → ℝ) (hG : Integrable G (coeffMeasure d d))
    (hbound : ∀ t ∈ I, ∀ p : CoeffIndex d d,
      (sobolevWeight q p.1 p.2 * ‖a t p.1 p.2‖) ^ 2 ≤ G p) :
    ContinuousOn (fun t => sobolevNormQ q (mixedCoeffUncurry (a t)) ^ 2) I := by
  -- The type has to be written out: with no expected type, neither dimension of the
  -- coefficient index is determined by `measurable_sobolevWeight`'s explicit arguments.
  have hw : Measurable (fun p : CoeffIndex d d => sobolevWeight q p.1 p.2) :=
    measurable_weight_uncurry (measurable_sobolevWeight q)
  have hm : ∀ t ∈ I, AEStronglyMeasurable
      (fun p : CoeffIndex d d => (sobolevWeight q p.1 p.2 * ‖a t p.1 p.2‖) ^ 2)
        (coeffMeasure d d) := by
    intro t ht
    exact (hw.aestronglyMeasurable.mul (hmeas t ht).norm).pow 2
  have hc : ContinuousOn (fun t => ∫ p : CoeffIndex d d,
      (sobolevWeight q p.1 p.2 * ‖a t p.1 p.2‖) ^ 2 ∂(coeffMeasure d d)) I := by
    apply MeasureTheory.continuousOn_of_dominated hm ?_ hG ?_
    · intro t ht
      exact Filter.Eventually.of_forall fun p => by
        simpa only [Real.norm_eq_abs, abs_sq] using hbound t ht p
    · exact Filter.Eventually.of_forall fun p =>
        (continuousOn_const.mul (hcont p.1 p.2).norm).pow 2
  apply hc.congr
  intro t ht
  simp only [sobolevNormQ_def, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact weightedCoeffSq_toReal_eq_integral_sqNorm (sobolevWeight q)
    (measurable_sobolevWeight q) (fun k eta => (sobolevWeight_pos q k eta).le) (a t)
    (hmeas t ht)

/-- Pair-difference energy continuity from separate single-solution majorants. The common
majorant is twice their sum; no pair continuity or pair integrability is assumed. -/
theorem continuousOn_sq_sobolevNormQ_sub_of_dominated {d : ℕ} (q : ℝ)
    (a b : ℝ → MixedCoeffField d d) (I : Set ℝ)
    (hameas : ∀ t ∈ I, AEStronglyMeasurable (mixedCoeffUncurry (a t)) (coeffMeasure d d))
    (hbmeas : ∀ t ∈ I, AEStronglyMeasurable (mixedCoeffUncurry (b t)) (coeffMeasure d d))
    (hacont : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun t => a t k eta) I)
    (hbcont : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun t => b t k eta) I)
    (Ga Gb : CoeffIndex d d → ℝ)
    (hGa : Integrable Ga (coeffMeasure d d)) (hGb : Integrable Gb (coeffMeasure d d))
    (ha : ∀ t ∈ I, ∀ p : CoeffIndex d d,
      (sobolevWeight q p.1 p.2 * ‖a t p.1 p.2‖) ^ 2 ≤ Ga p)
    (hb : ∀ t ∈ I, ∀ p : CoeffIndex d d,
      (sobolevWeight q p.1 p.2 * ‖b t p.1 p.2‖) ^ 2 ≤ Gb p) :
    ContinuousOn (fun t => sobolevNormQ q (mixedCoeffUncurry (a t - b t)) ^ 2) I := by
  apply continuousOn_sq_sobolevNormQ_of_dominated q (fun t => a t - b t) I
    (fun t ht => (hameas t ht).sub (hbmeas t ht))
    (fun k eta => (hacont k eta).sub (hbcont k eta))
    (fun p => 2 * (Ga p + Gb p)) ((hGa.add hGb).const_mul 2) ?_
  intro t ht p
  have hw : 0 ≤ sobolevWeight q p.1 p.2 := (sobolevWeight_pos q p.1 p.2).le
  have hx := mul_nonneg hw (norm_nonneg (a t p.1 p.2 - b t p.1 p.2))
  have ha0 := mul_nonneg hw (norm_nonneg (a t p.1 p.2))
  have hb0 := mul_nonneg hw (norm_nonneg (b t p.1 p.2))
  have htri := mul_le_mul_of_nonneg_left (norm_sub_le (a t p.1 p.2) (b t p.1 p.2)) hw
  have hsa := ha t ht p
  have hsb := hb t ht p
  change (sobolevWeight q p.1 p.2 * ‖a t p.1 p.2 - b t p.1 p.2‖) ^ 2 ≤ _
  nlinarith [sq_nonneg (sobolevWeight q p.1 p.2 * ‖a t p.1 p.2‖ -
    sobolevWeight q p.1 p.2 * ‖b t p.1 p.2‖)]

/-- Finite retained-moment energy continuity uses only continuity of the individual squared
Sobolev norms. No data outside the retained index set enter the sum. -/
theorem continuousOn_sqXlow {d : ℕ} (P : LDParameters d) (q : ℝ)
    (a : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (I : Set ℝ)
    (hc : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      ContinuousOn (fun t => sobolevNormQ q (mixedCoeffUncurry (a t alpha)) ^ 2) I) :
    ContinuousOn (fun t => sqXlow P q (a t)) I := by
  classical
  have hsum : ∀ s : Finset (Fin d → ℕ),
      (∀ alpha ∈ s, ContinuousOn
        (fun t => sobolevNormQ q (mixedCoeffUncurry (a t alpha)) ^ 2) I) →
      ContinuousOn (fun t => ∑ alpha ∈ s,
        sobolevNormQ q (mixedCoeffUncurry (a t alpha)) ^ 2) I := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) I)
    | @insert alpha s hmem ih =>
      intro hs
      simpa only [Finset.sum_insert hmem] using
        (hs alpha (Finset.mem_insert_self _ _)).fun_add
          (ih (fun beta hbeta => hs beta (Finset.mem_insert_of_mem hbeta)))
  exact hsum _ hc

/-- A nonnegative energy with zero initial value vanishes on the closed horizon if its
derivative is bounded by a constant times itself only on the open horizon.
No endpoint derivative or sign restriction on the rate is needed. -/
theorem eq_zero_on_Icc_of_deriv_le_mul {S Sd : ℝ → ℝ} {T K : ℝ}
    (hT : 0 ≤ T) (hcont : ContinuousOn S (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt S (Sd t) t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Sd t ≤ K * S t)
    (hnonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ S t) (hzero : S 0 = 0) :
    ∀ t ∈ Set.Icc 0 T, S t = 0 := by
  let g : ℝ → ℝ := fun t => Real.exp (-K * t) * S t
  have hgcont : ContinuousOn g (Set.Icc 0 T) :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-K * t))).continuousOn.mul hcont
  have hgderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt g (Real.exp (-K * t) * (Sd t - K * S t)) t := by
    intro t ht
    have he := ((hasDerivAt_id t).const_mul (-K)).exp
    convert he.fun_mul (hderiv t ht) using 1 <;> dsimp [g] <;> ring
  have hganti : AntitoneOn g (Set.Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) T) hgcont
      (f' := fun t => Real.exp (-K * t) * (Sd t - K * S t))
    · intro t ht
      exact (hgderiv t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt
    · intro t ht
      have hb := hbound t (by simpa only [interior_Icc] using ht)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hb)
  intro t ht
  have hg := hganti (show (0 : ℝ) ∈ Set.Icc 0 T from ⟨le_rfl, hT⟩) ht ht.1
  have hle : Real.exp (-K * t) * S t ≤ 0 := by simpa [g, hzero] using hg
  have hSle : S t ≤ 0 := by nlinarith [Real.exp_pos (-K * t)]
  exact le_antisymm hSle (hnonneg t ht)

/-- The squared uniqueness energy closes with closed-horizon continuity and open-horizon
derivatives. The differential inequality is deliberately explicit: this helper does not assert
or assume any undisclosed nonlinear estimate. -/
theorem sqXlow_eq_zero_on_Icc {d : ℕ} (P : LDParameters d) {q0 T K : ℝ}
    (h : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (Sd : ℝ → ℝ)
    (hT : 0 ≤ T) (hcont : ContinuousOn (fun t => sqXlow P q0 (h t)) (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s => sqXlow P q0 (h s)) (Sd t) t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, Sd t ≤ K * sqXlow P q0 (h t))
    (hzero : sqXlow P q0 (h 0) = 0) :
    ∀ t ∈ Set.Icc 0 T, sqXlow P q0 (h t) = 0 :=
  eq_zero_on_Icc_of_deriv_le_mul hT hcont hderiv hbound
    (fun t _ => sqXlow_nonneg P q0 (h t)) hzero

/-- A vanishing squared uniqueness energy also annihilates the sum-of-norms convention used
by the existing comparison theorem, with no additional moment or regularity assumption. -/
theorem xlowNorm_eq_zero_of_sqXlow_eq_zero {d : ℕ} (P : LDParameters d) (q0 : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (ha : sqXlow P q0 a = 0) :
    xlowNorm P q0 (fun alpha => mixedCoeffUncurry (a alpha)) = 0 := by
  have hle := xlowNorm_le_card_mul_sqXlow P q0 a
  rw [ha, Real.sqrt_zero, mul_zero] at hle
  exact le_antisymm hle (xlowNorm_nonneg P q0 _)

end
end Limit
end LandauDamping
