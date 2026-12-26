import Coelestis.SoftMatter.SquareSAWRefinement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# PS-04 · A necessary consequence of the square-lattice scaling conjecture

Theory: counts `c_n` of `n`-step self-avoiding walks on the square lattice and the conjectured form
`c_n ~ A μⁿ n^{11/32}`. The conjecture itself is not proved here.

Results. (1) Any sequence with `a_n/(μⁿ n^α) → A ≠ 0`, `μ ≠ 0`, has `a_{n+1}/a_n → μ`; so the
conjecture implies the ratio limit `c_{n+1}/c_n → μ`. (2) The ratio limit does not imply the scaling
form: `a_n = μⁿ` has the ratio limit and no positive amplitude at exponent `11/32`.

Proof idea: divide the normalized sequence by its shift and use `((n+1)/n)^α → 1`.
Catalogue id: PS-04. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter Topology Conjectures.SquareLatticeSAW

namespace Coelestis.SoftMatter

private theorem tendsto_succ_div_rpow (α : ℝ) :
    Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / n) ^ α) atTop (𝓝 1) := by
  have hInv : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (Tendsto.const_div_atTop tendsto_natCast_atTop_atTop 1)
  rw [add_zero] at hInv
  have hBase : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    apply hInv.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
  have h := hBase.rpow_const (p := α) (Or.inl one_ne_zero)
  rwa [Real.one_rpow] at h

/-- Power-law scaling with nonzero amplitude forces convergence of successive ratios. -/
theorem ratio_tendsto_of_scaling {a : ℕ → ℝ} {A μ α : ℝ} (hA : A ≠ 0) (hμ : μ ≠ 0)
    (hScaling : Tendsto (fun n : ℕ => a n / (μ ^ n * (n : ℝ) ^ α)) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => a (n + 1) / a n) atTop (𝓝 μ) := by
  have hShift := (tendsto_add_atTop_iff_nat 1).mpr hScaling
  have hQuot := (hShift.div hScaling hA).mul ((tendsto_succ_div_rpow α).const_mul μ)
  rw [div_self hA, one_mul, mul_one] at hQuot
  apply hQuot.congr'
  filter_upwards [eventually_ge_atTop 1, hScaling.eventually_ne hA] with n hn hne
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsPos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hp : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hnPos α).ne'
  have hs : ((n + 1 : ℕ) : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hsPos α).ne'
  have hm : μ ^ n ≠ 0 := pow_ne_zero n hμ
  have ha : a n ≠ 0 := by
    intro h
    exact hne (by rw [h, zero_div])
  change a (n + 1) / (μ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ α) / (a n / (μ ^ n * (n : ℝ) ^ α)) *
    (μ * (((n + 1 : ℕ) : ℝ) / n) ^ α) = a (n + 1) / a n
  rw [Real.div_rpow hsPos.le hnPos.le, pow_succ]
  field_simp

/-- The conjectured square-lattice scaling implies the ratio limit `c_{n+1}/c_n → μ`. -/
theorem sawCount_ratio_tendsto_of_scaling (hConjecture : NienhuisSquareLatticeScaling) :
    ∃ μ : ℝ, 1 < μ ∧
      Tendsto (fun n : ℕ => (sawCount (n + 1) : ℝ) / sawCount n) atTop (𝓝 μ) := by
  obtain ⟨A, μ, hA, hμ, hLimit⟩ := hConjecture
  exact ⟨μ, hμ, ratio_tendsto_of_scaling (a := fun n => (sawCount n : ℝ)) hA.ne'
    (by linarith) hLimit⟩

/-- The ratio limit alone does not give the scaling form with exponent `11/32`. -/
theorem ratio_limit_not_sufficient {μ : ℝ} (hμ : 1 < μ) :
    Tendsto (fun n : ℕ => μ ^ (n + 1) / μ ^ n) atTop (𝓝 μ) ∧
      ¬ ∃ A : ℝ, 0 < A ∧
        Tendsto (fun n : ℕ => μ ^ n / (μ ^ n * (n : ℝ) ^ ((11 : ℝ) / 32))) atTop (𝓝 A) := by
  have hNe : μ ≠ 0 := by linarith
  constructor
  · have hEq : (fun n : ℕ => μ ^ (n + 1) / μ ^ n) = fun _ => μ := by
      funext n
      rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero n hNe)]
    rw [hEq]
    exact tendsto_const_nhds
  · rintro ⟨A, hA, hLimit⟩
    have hZero : Tendsto (fun n : ℕ => μ ^ n / (μ ^ n * (n : ℝ) ^ ((11 : ℝ) / 32))) atTop
        (𝓝 0) := by
      have hPow : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ ((11 : ℝ) / 32)) atTop (𝓝 0) :=
        Tendsto.const_div_atTop
          ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop) 1
      apply hPow.congr
      intro n
      rw [← div_div, div_self (pow_ne_zero n hNe)]
    exact hA.ne' (tendsto_nhds_unique hLimit hZero)

end Coelestis.SoftMatter
