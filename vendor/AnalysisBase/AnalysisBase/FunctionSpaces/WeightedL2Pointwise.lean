import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Pointwise decay from a weighted square integral and Lipschitz regularity

The local-ball lemma isolates the measure-theoretic part of the standard argument. Its exponential
specialization chooses a radius which shrinks at exactly the rate needed to pay for ball volume.
-/

namespace FunctionSpaces

open MeasureTheory Metric Set

noncomputable section

variable {d : ℕ}

/-- The exponential rate left after paying for the volume of a shrinking `d`-ball. -/
def weightedL2PointwiseRate (d : ℕ) (lam : ℝ) : ℝ := 2 * lam / (d + 2)

theorem weightedL2PointwiseRate_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < weightedL2PointwiseRate d lam := by
  unfold weightedL2PointwiseRate
  positivity

/-- The radius used at `x`; it is positive and at most one for positive exponential rate. -/
def weightedL2PointwiseRadius (d : ℕ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(weightedL2PointwiseRate d lam * ‖x‖))

theorem weightedL2PointwiseRadius_pos (d : ℕ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < weightedL2PointwiseRadius d lam x := by
  unfold weightedL2PointwiseRadius
  positivity

theorem weightedL2PointwiseRadius_le_one {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    weightedL2PointwiseRadius d lam x ≤ 1 := by
  rw [weightedL2PointwiseRadius, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr <|
    mul_nonneg (weightedL2PointwiseRate_pos hlam).le (norm_nonneg x))

/-- A Lipschitz function cannot have a narrow point spike: throughout a ball around `x`, its value
at `x` is controlled by its value at the integration point and the ball radius. -/
theorem norm_sq_le_on_ball_of_lipschitz
    {E F : Type*} [SeminormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} {K : NNReal} (hf : LipschitzWith K f)
    {x y : E} {delta : ℝ} (hy : y ∈ ball x delta) :
    ‖f x‖ ^ 2 ≤ 2 * ‖f y‖ ^ 2 + 2 * (K : ℝ) ^ 2 * delta ^ 2 := by
  have hxy : ‖f x - f y‖ ≤ (K : ℝ) * delta := by
    have hd : ‖x - y‖ ≤ delta := by
      exact (by simpa [dist_eq_norm, norm_sub_rev] using hy : ‖x - y‖ < delta).le
    exact (hf.norm_sub_le x y).trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg)
  have htri : ‖f x‖ ≤ ‖f y‖ + (K : ℝ) * delta := by
    calc
      ‖f x‖ ≤ ‖f x - f y‖ + ‖f y‖ := by
        simpa [sub_add_cancel] using norm_add_le (f x - f y) (f y)
      _ ≤ ‖f y‖ + (K : ℝ) * delta := by linarith
  have hdelta : 0 ≤ delta := (dist_nonneg.trans_lt hy).le
  have hKd : 0 ≤ (K : ℝ) * delta := mul_nonneg K.coe_nonneg hdelta
  nlinarith [norm_nonneg (f x), norm_nonneg (f y), sq_nonneg (‖f y‖ - (K : ℝ) * delta)]

/-- On a radius-at-most-one ball, the exponential weight at the integration point is bounded below
by the weight at the centre with a loss `exp (-lam)`. -/
theorem exp_weight_norm_sq_lower_on_ball
    {F : Type*} [NormedAddCommGroup F] {f : EuclideanSpace ℝ (Fin d) → F}
    {lam delta : ℝ} (hlam : 0 ≤ lam) {x y : EuclideanSpace ℝ (Fin d)}
    (hdelta : delta ≤ 1) (hy : y ∈ ball x delta) :
    Real.exp (2 * lam * (‖x‖ - 1)) * ‖f y‖ ^ 2 ≤
      (Real.exp (lam * ‖y‖) * ‖f y‖) ^ 2 := by
  have hnorm : ‖x‖ - 1 ≤ ‖y‖ := by
    have hrev : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
    have hd : ‖x - y‖ < delta := by simpa [dist_eq_norm, norm_sub_rev] using hy
    linarith
  have hexp : Real.exp (2 * lam * (‖x‖ - 1)) ≤ Real.exp (2 * lam * ‖y‖) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm (by positivity))
  rw [mul_pow, ← Real.exp_nat_mul]
  convert mul_le_mul_of_nonneg_right hexp (sq_nonneg ‖f y‖) using 1
  all_goals ring_nf

/-- Integrating the local Lipschitz inequality against a lower bound for the exponential
weight controls a point value by the global weighted square integral. -/
theorem weightedL2_ball_bound
    {F : Type*} [NormedAddCommGroup F] {f : EuclideanSpace ℝ (Fin d) → F}
    {K : NNReal} (hf : LipschitzWith K f) {lam : ℝ} (hlam : 0 ≤ lam)
    (hint : Integrable (fun y => (Real.exp (lam * ‖y‖) * ‖f y‖) ^ 2))
    (x : EuclideanSpace ℝ (Fin d)) {delta : ℝ} (hdelta : delta ≤ 1) :
    volume.real (ball x delta) *
        (Real.exp (2 * lam * (‖x‖ - 1)) * ‖f x‖ ^ 2) ≤
      2 * (∫ y, (Real.exp (lam * ‖y‖) * ‖f y‖) ^ 2) +
        volume.real (ball x delta) *
          (Real.exp (2 * lam * (‖x‖ - 1)) * (2 * (K : ℝ) ^ 2 * delta ^ 2)) := by
  let a := Real.exp (2 * lam * (‖x‖ - 1))
  let g := fun y => (Real.exp (lam * ‖y‖) * ‖f y‖) ^ 2
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hfinite : volume (ball x delta) ≠ ⊤ := measure_ball_lt_top.ne
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) =>
      a * ‖f x‖ ^ 2) (ball x delta) := integrableOn_const hfinite
  have hrhs : IntegrableOn (fun y => 2 * g y + a * (2 * (K : ℝ) ^ 2 * delta ^ 2))
      (ball x delta) :=
    (hint.integrableOn.const_mul 2).add (integrableOn_const hfinite)
  have hlocal := setIntegral_mono_on hconst hrhs measurableSet_ball (fun y hy => by
    have h1 := mul_le_mul_of_nonneg_left (norm_sq_le_on_ball_of_lipschitz hf hy) ha
    have h2 := exp_weight_norm_sq_lower_on_ball (f := f) hlam hdelta hy
    change a * ‖f y‖ ^ 2 ≤ g y at h2
    nlinarith)
  rw [setIntegral_const, integral_add (hint.integrableOn.const_mul 2)
    (integrableOn_const hfinite), integral_const_mul, setIntegral_const] at hlocal
  simp only [smul_eq_mul] at hlocal
  have hglobal : (∫ y in ball x delta, g y) ≤ ∫ y, g y :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun y => sq_nonneg _)
  change volume.real (ball x delta) * (a * ‖f x‖ ^ 2) ≤
    2 * (∫ y, g y) + volume.real (ball x delta) *
      (a * (2 * (K : ℝ) ^ 2 * delta ^ 2))
  linarith

/-- Ball scaling in real volume, including zero-dimensional Euclidean space. -/
theorem real_volume_ball_eq_unit_mul_pow (x : EuclideanSpace ℝ (Fin d))
    {delta : ℝ} (hdelta : 0 < delta) :
    volume.real (ball x delta) =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * delta ^ d := by
  rw [MeasureTheory.measureReal_def, Measure.addHaar_ball_of_pos volume x hdelta,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace]
  simp only [Fintype.card_fin, mul_comm, MeasureTheory.measureReal_def]

/-- The explicit pointwise bound in terms of the weighted square integral and Lipschitz constant. -/
def weightedL2PointwiseConst (d : ℕ) (lam : ℝ) (K : NNReal) (I : ℝ) : ℝ :=
  Real.sqrt (2 * I * Real.exp (2 * lam) /
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) + 2 * (K : ℝ) ^ 2)

theorem weightedL2PointwiseConst_nonneg (d : ℕ) (lam : ℝ) (K : NNReal) (I : ℝ) :
    0 ≤ weightedL2PointwiseConst d lam K I := Real.sqrt_nonneg _

/-- Global Lipschitz regularity and an exponentially weighted square integral imply
pointwise exponential decay, with rate `2 * lam / (d + 2)`. -/
theorem norm_le_exp_decay_of_weightedL2
    {F : Type*} [NormedAddCommGroup F] {f : EuclideanSpace ℝ (Fin d) → F}
    {K : NNReal} (hf : LipschitzWith K f) {lam : ℝ} (hlam : 0 < lam)
    (hint : Integrable (fun y => (Real.exp (lam * ‖y‖) * ‖f y‖) ^ 2))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖f x‖ ≤ weightedL2PointwiseConst d lam K
      (∫ y, (Real.exp (lam * ‖y‖) * ‖f y‖) ^ 2) *
        Real.exp (-(weightedL2PointwiseRate d lam * ‖x‖)) := by
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let I := ∫ y, (Real.exp (lam * ‖y‖) * ‖f y‖) ^ 2
  let c := weightedL2PointwiseRate d lam
  let delta := weightedL2PointwiseRadius d lam x
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hbal : c * ((d : ℝ) + 2) = 2 * lam := by
    dsimp [c, weightedL2PointwiseRate]
    exact div_mul_cancel₀ _ (by positivity)
  have hvol : volume.real (ball x delta) = V * delta ^ d :=
    real_volume_ball_eq_unit_mul_pow x (weightedL2PointwiseRadius_pos d lam x)
  have hexp (n : ℕ) : delta ^ n * Real.exp (2 * lam * (‖x‖ - 1)) *
      Real.exp (2 * lam) = Real.exp ((2 * lam - (n : ℝ) * c) * ‖x‖) := by
    dsimp [delta, weightedL2PointwiseRadius, c]
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hexpd : delta ^ d * Real.exp (2 * lam * (‖x‖ - 1)) *
      Real.exp (2 * lam) = Real.exp (c * ‖x‖) ^ 2 := by
    rw [hexp, ← Real.exp_nat_mul]
    congr 1
    have hcd : 2 * lam - (d : ℝ) * c = 2 * c := by nlinarith [hbal]
    rw [hcd]
    ring
  have hexpd2 : delta ^ (d + 2) * Real.exp (2 * lam * (‖x‖ - 1)) *
      Real.exp (2 * lam) = 1 := by
    rw [hexp]
    have hz : (2 * lam - ((d + 2 : ℕ) : ℝ) * c) * ‖x‖ = 0 := by
      push_cast
      have hc : 2 * lam - ((d : ℝ) + 2) * c = 0 := by nlinarith [hbal]
      rw [hc, zero_mul]
    rw [hz, Real.exp_zero]
  have hball := weightedL2_ball_bound hf hlam.le hint x
    (weightedL2PointwiseRadius_le_one hlam x)
  rw [hvol] at hball
  have hmul := mul_le_mul_of_nonneg_right hball (Real.exp_pos (2 * lam)).le
  have hleft : V * delta ^ d *
      (Real.exp (2 * lam * (‖x‖ - 1)) * ‖f x‖ ^ 2) * Real.exp (2 * lam) =
      V * (Real.exp (c * ‖x‖) * ‖f x‖) ^ 2 := by
    calc
      _ = V * (delta ^ d * Real.exp (2 * lam * (‖x‖ - 1)) *
          Real.exp (2 * lam)) * ‖f x‖ ^ 2 := by ring
      _ = _ := by rw [hexpd]; ring
  have hright : V * delta ^ d *
      (Real.exp (2 * lam * (‖x‖ - 1)) * (2 * (K : ℝ) ^ 2 * delta ^ 2)) *
        Real.exp (2 * lam) = 2 * (K : ℝ) ^ 2 * V := by
    calc
      _ = 2 * (K : ℝ) ^ 2 * V * (delta ^ (d + 2) *
          Real.exp (2 * lam * (‖x‖ - 1)) * Real.exp (2 * lam)) := by rw [pow_add]; ring
      _ = _ := by rw [hexpd2, mul_one]
  rw [add_mul, hleft, hright] at hmul
  have hsquare : (Real.exp (c * ‖x‖) * ‖f x‖) ^ 2 ≤
      2 * I * Real.exp (2 * lam) / V + 2 * (K : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hV).mp
    calc
      V * (Real.exp (c * ‖x‖) * ‖f x‖) ^ 2 ≤
          2 * I * Real.exp (2 * lam) + 2 * (K : ℝ) ^ 2 * V := hmul
      _ = V * (2 * I * Real.exp (2 * lam) / V + 2 * (K : ℝ) ^ 2) := by
        field_simp [hV.ne']
  have hsqrt := Real.sqrt_le_sqrt hsquare
  rw [Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))] at hsqrt
  have hcancel : Real.exp (c * ‖x‖) * Real.exp (-(c * ‖x‖)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfinal := mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos (-(c * ‖x‖))).le
  have heq : Real.exp (c * ‖x‖) * ‖f x‖ * Real.exp (-(c * ‖x‖)) = ‖f x‖ := by
    calc
      _ = ‖f x‖ * (Real.exp (c * ‖x‖) * Real.exp (-(c * ‖x‖))) := by ring
      _ = ‖f x‖ := by rw [hcancel, mul_one]
  rw [heq] at hfinal
  exact hfinal

/-- Existential form of the exponential decay estimate. -/
theorem exists_exp_decay_of_weightedL2_of_lipschitz
    {F : Type*} [NormedAddCommGroup F] (f : EuclideanSpace ℝ (Fin d) → F)
    {lam : ℝ} (hlam : 0 < lam) {K : NNReal} (hf : LipschitzWith K f)
    (hint : Integrable (fun y => (Real.exp (lam * ‖y‖) * ‖f y‖) ^ 2)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * Real.exp (-(c * ‖x‖)) :=
  ⟨weightedL2PointwiseRate d lam, weightedL2PointwiseConst d lam K _,
    weightedL2PointwiseRate_pos hlam, weightedL2PointwiseConst_nonneg d lam K _,
    norm_le_exp_decay_of_weightedL2 hf hlam hint⟩

end
end FunctionSpaces
