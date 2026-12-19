import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# EC-24 · Explicit planar Poisson–Boltzmann profile

For a planar symmetric electrolyte the dimensionless potential satisfies
`u'' = κ² sinh u` with positive inverse screening length `κ`.
The wall is at zero and the bulk is at positive infinity. A wall parameter
`g ∈ (−1,1)` describes the potential `2 log((1+g)/(1−g))`. The proof
uses `q(x)=g exp(−κx)`, differentiates the logarithmic profile twice,
and computes the bulk limit. No curved interface or unequal valence is used.
-/
namespace Coelestis.Electrochemistry

open Real Filter
open scoped Topology

/-- Dimensionless planar potential with wall parameter `g`. -/
noncomputable def planarPBPotential (κ g x : ℝ) : ℝ :=
  let q := g * exp (-κ * x)
  2 * (log (1 + q) - log (1 - q))

/-- Normal derivative of the dimensionless solution. -/
noncomputable def planarPBField (κ g x : ℝ) : ℝ :=
  let q := g * exp (-κ * x)
  (-4 : ℝ) * κ * q / (1 - q ^ 2)

/-- A screened logarithmic profile solves the nonlinear planar equation, has
the prescribed wall value, and tends to zero along with its derivative. -/
theorem planarPB_solution {κ g : ℝ} (hκ : 0 < κ) (hg : |g| < 1) :
    (∀ x, 0 ≤ x → HasDerivAt (planarPBPotential κ g) (planarPBField κ g x) x ∧
      HasDerivAt (planarPBField κ g) (κ ^ 2 * sinh (planarPBPotential κ g x)) x) ∧
    planarPBPotential κ g 0 = 2 * log ((1 + g) / (1 - g)) ∧
    Tendsto (planarPBPotential κ g) atTop (𝓝 0) ∧ Tendsto (planarPBField κ g) atTop (𝓝 0) := by
  let q : ℝ → ℝ := fun x ↦ g * exp (-κ * x)
  have hq (x : ℝ) : HasDerivAt q (-κ * q x) x := by
    have hd := (((hasDerivAt_id x).const_mul (-κ)).exp).const_mul g
    convert hd using 1 <;> dsimp [q] <;> ring
  have hqBound (x : ℝ) (hx : 0 ≤ x) : |q x| < 1 := by
    have he : exp (-κ * x) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hκ.le) hx)
    rw [show q x = g * exp (-κ * x) from rfl, abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) he).trans_lt hg
  have hq0 : Tendsto q atTop (𝓝 0) := by
    have he := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hκ))
    simpa [q] using he.const_mul g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hLeft, hRight⟩ := abs_lt.mp (hqBound x hx)
    have hPlus : 0 < 1 + q x := by linarith
    have hMinus : 0 < 1 - q x := by linarith
    have hSq : 0 < 1 - q x ^ 2 := by
      nlinarith only [mul_pos hPlus hMinus]
    have hd := hq x
    constructor
    · have hp := ((hd.const_add 1).log hPlus.ne')
      have hm := (((hasDerivAt_const x (1 : ℝ)).sub hd).log hMinus.ne')
      convert (hp.sub hm).const_mul 2 using 1
      · funext t
        rfl
      · change -4 * κ * q x / (1 - q x ^ 2) =
          2 * ((-κ * q x) / (1 + q x) - (0 - -κ * q x) / (1 - q x))
        field_simp
        ring
    · have hu : exp (planarPBPotential κ g x) = ((1 + q x) / (1 - q x)) ^ 2 := by
        change exp (2 * (log (1 + q x) - log (1 - q x))) = _
        simp [two_mul, exp_add, exp_sub, exp_log hPlus, exp_log hMinus, pow_two]
      have hsinh : sinh (planarPBPotential κ g x) =
          4 * q x * (1 + q x ^ 2) / (1 - q x ^ 2) ^ 2 := by
        rw [sinh_eq, exp_neg, hu]
        field_simp
        ring
      have hden := (hasDerivAt_const x (1 : ℝ)).sub (hd.pow 2)
      convert (hd.const_mul (-4 * κ)).div hden hSq.ne' using 1
      · funext t
        rfl
      · rw [hsinh]
        change κ ^ 2 * (4 * q x * (1 + q x ^ 2) / (1 - q x ^ 2) ^ 2) =
          ((-4 * κ * (-κ * q x)) * (1 - q x ^ 2) -
            (-4 * κ * q x) * (0 - 2 * q x ^ 1 * (-κ * q x))) / (1 - q x ^ 2) ^ 2
        ring
  · obtain ⟨hgL, hgR⟩ := abs_lt.mp hg
    have hPlus : 1 + g ≠ 0 := by linarith
    have hMinus : 1 - g ≠ 0 := by linarith
    simp [planarPBPotential, log_div hPlus hMinus]
  · have hcont : ContinuousAt (fun u : ℝ ↦ 2 * (log (1 + u) - log (1 - u))) 0 := by
      have hp : ContinuousAt (fun u : ℝ ↦ 1 + u) 0 := continuous_const.add continuous_id |>.continuousAt
      have hm : ContinuousAt (fun u : ℝ ↦ 1 - u) 0 := continuous_const.sub continuous_id |>.continuousAt
      exact ((hp.log (by norm_num)).sub (hm.log (by norm_num))).const_mul _
    change Tendsto (fun x ↦ 2 * (log (1 + q x) - log (1 - q x))) atTop (𝓝 0)
    simpa [Function.comp_def] using hcont.tendsto.comp hq0
  · have hnum := hq0.const_mul (-4 * κ)
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub (hq0.pow 2)
    change Tendsto (fun x ↦ -4 * κ * q x / (1 - q x ^ 2)) atTop (𝓝 0)
    have hLim := hnum.div hden (by norm_num)
    change Tendsto (fun x ↦ -4 * κ * q x / (1 - q x ^ 2)) atTop
      (𝓝 ((-4 * κ * 0) / (1 - (0 : ℝ) ^ 2))) at hLim
    simpa using hLim

end Coelestis.Electrochemistry
