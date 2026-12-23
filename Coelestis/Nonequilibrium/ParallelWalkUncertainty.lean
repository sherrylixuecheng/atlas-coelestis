import Coelestis.Nonequilibrium.BiasedWalkUncertainty
import Mathlib.Analysis.Real.Sqrt

/-!
# NE-56 · Thermodynamic uncertainty for parallel biased walk channels (part of NE-38)

For positive forward and backward rates, use the supplied additive mean, variance and
entropy production of independent homogeneous biased currents over positive time.
The single-channel bound and weighted Cauchy–Schwarz give the uncertainty relation
for real current weights. Interacting networks and moment derivations remain open.
-/

open scoped BigOperators

namespace Coelestis.Nonequilibrium
set_option autoImplicit false

private theorem channel_entropy_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (a - b)^2 / (a + b) ≤ (a - b) * Real.log (a / b) := by
  by_cases hab : a = b
  · simp [hab]
  have he : 0 < (a - b) * Real.log (a / b) := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h)
        (Real.log_neg (div_pos ha hb) ((div_lt_one hb).mpr h))
    · exact mul_pos (sub_pos.mpr h) (Real.log_pos ((one_lt_div hb).mpr h))
  have h := biasedWalkUncertainty ha hb hab (T := 1) one_pos
  simp only [one_mul] at h
  have hd : 0 < (a - b)^2 := by positivity
  exact (div_le_iff₀ (add_pos ha hb)).mpr (by
    linarith [(div_le_div_iff₀ he hd).mp h])

theorem parallelWalkUncertainty {ι : Type*} [Fintype ι]
    (a b w : ι → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {T : ℝ} (hT : 0 < T) :
    2 * (T * ∑ i, w i * (a i - b i))^2 ≤
      (T * ∑ i, w i ^ 2 * (a i + b i)) *
        (T * ∑ i, (a i - b i) * Real.log (a i / b i)) := by
  classical
  let u (i : ι) := w i * √(a i + b i)
  let v (i : ι) := (a i - b i) / √(a i + b i)
  have huv (i : ι) : u i * v i = w i * (a i - b i) := by
    dsimp [u, v]
    field_simp [(Real.sqrt_pos.2 (add_pos (ha i) (hb i))).ne']
  have hu (i : ι) : u i ^ 2 = w i ^ 2 * (a i + b i) := by
    rw [show u i = w i * √(a i + b i) from rfl, mul_pow,
      Real.sq_sqrt (add_pos (ha i) (hb i)).le]
  have hv (i : ι) : v i ^ 2 = (a i - b i)^2 / (a i + b i) := by
    rw [show v i = _ from rfl, div_pow, Real.sq_sqrt (add_pos (ha i) (hb i)).le]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simp_rw [huv, hu] at hCS
  have hEntropy : 2 * ∑ i, v i ^ 2 ≤ ∑ i, (a i - b i) * Real.log (a i / b i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [hv]
      simpa [mul_div_assoc] using channel_entropy_bound (ha i) (hb i)
  have hVar : 0 ≤ ∑ i, w i ^ 2 * (a i + b i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (add_pos (ha i) (hb i)).le
  have hCore :
      2 * (∑ i, w i * (a i - b i)) ^ 2 ≤
        (∑ i, w i ^ 2 * (a i + b i)) * ∑ i, (a i - b i) * Real.log (a i / b i) := by
    calc
      _ ≤ 2 * ((∑ i, w i ^ 2 * (a i + b i)) * ∑ i, v i ^ 2) := by gcongr
      _ = (∑ i, w i ^ 2 * (a i + b i)) * (2 * ∑ i, v i ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hEntropy hVar
  convert mul_le_mul_of_nonneg_left hCore (sq_nonneg T) using 1 <;> ring

end Coelestis.Nonequilibrium
