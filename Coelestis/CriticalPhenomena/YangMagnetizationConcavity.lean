import Coelestis.CriticalPhenomena.YangMagnetizationAsymptotics
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# CP-06 · Strict monotonicity and concavity of the ordered Yang formula

Use the dimensionless coupling K = β J and the closed magnetization
formula on K ≥ Kc. The base of its eighth root is nonnegative and
continuous up to Kc, with positive first derivative and negative second
derivative in the interior. The increasing concave eighth root preserves
the strict inequalities. This gives strict bounds on interpolation
between any two distinct ordered couplings, including Kc.

The statement concerns the supplied closed formula for the infinite
isotropic square-lattice model. It does not derive the formula from
finite-volume plus states or make claims about an applied field.
Catalogue id: CP-06. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.CriticalPhenomena

/-- Yang's ordered magnetization strictly increases and is strictly
concave on the closed ordered-coupling ray. -/
theorem yang_ordered_magnetization_monotone_concave :
    StrictMonoOn yangOrderedMagnetization (Ici criticalCoupling) ∧
      StrictConcaveOn ℝ (Ici criticalCoupling) yangOrderedMagnetization := by
  let s (K : ℝ) := Real.sinh (2 * K)
  let c (K : ℝ) := Real.cosh (2 * K)
  let F (K : ℝ) := 1 - (s K)⁻¹ ^ 4
  let F₁ (K : ℝ) := 8 * c K / s K ^ 5
  have hS (K : ℝ) (hK : criticalCoupling ≤ K) : 1 ≤ s K := by
    rw [← sinh_two_mul_criticalCoupling]
    exact Real.sinh_le_sinh.mpr (by linarith)
  have hSpos (K : ℝ) (hK : criticalCoupling ≤ K) : 0 < s K := zero_lt_one.trans_le (hS K hK)
  have hFnonneg (K : ℝ) (hK : criticalCoupling ≤ K) : 0 ≤ F K := by
    change 0 ≤ 1 - (s K)⁻¹ ^ 4
    have hInv := (inv_le_one₀ (hSpos K hK)).2 (hS K hK)
    exact sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (inv_nonneg.mpr (hSpos K hK).le) hInv 4)
  have hSd (K : ℝ) : HasDerivAt s (2 * c K) K := by
    apply ((Real.hasDerivAt_sinh (2 * K)).comp K ((hasDerivAt_id' K).const_mul 2)).congr_deriv
    dsimp only [c]
    ring
  have hCd (K : ℝ) : HasDerivAt c (2 * s K) K := by
    apply ((Real.hasDerivAt_cosh (2 * K)).comp K ((hasDerivAt_id' K).const_mul 2)).congr_deriv
    dsimp only [s]
    ring
  have hFd (K : ℝ) (hK : criticalCoupling ≤ K) : HasDerivAt F (F₁ K) K := by
    have hNe := (hSpos K hK).ne'
    apply ((((hSd K).inv hNe).pow 4).const_sub 1).congr_deriv
    change -(4 * ((s K)⁻¹) ^ 3 * (-(2 * c K) / (s K) ^ 2)) = 8 * c K / (s K) ^ 5
    field_simp [hNe] <;> ring
  have hFcont : ContinuousOn F (Ici criticalCoupling) := fun K hK =>
    (hFd K hK).continuousAt.continuousWithinAt
  have hFmono : StrictMonoOn F (Ici criticalCoupling) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hFcont
    intro K hK
    have hOrd : criticalCoupling ≤ K := interior_subset hK
    rw [(hFd K hOrd).deriv]
    exact div_pos (mul_pos (by norm_num) (Real.cosh_pos _)) (pow_pos (hSpos K hOrd) 5)
  have hFconc : StrictConcaveOn ℝ (Ici criticalCoupling) F := by
    apply strictConcaveOn_of_deriv2_neg (convex_Ici _) hFcont
    intro K hK
    rw [interior_Ici] at hK
    have hOrd : criticalCoupling < K := hK
    have hEq : deriv F =ᶠ[𝓝 K] F₁ := by
      filter_upwards [lt_mem_nhds hOrd] with k hk
      have hk' : criticalCoupling < k := hk
      exact (hFd k hk'.le).deriv
    let d := (16 * s K * s K ^ 5 - 80 * c K ^ 2 * s K ^ 4) / (s K ^ 5) ^ 2
    have hD : HasDerivAt F₁ d K := by
      apply (((hCd K).const_mul 8).div ((hSd K).pow 5)
        (pow_ne_zero _ (hSpos K hOrd.le).ne')).congr_deriv
      dsimp only [d]
      norm_num <;> ring
    change deriv (deriv F) K < 0
    rw [(hD.congr_of_eventuallyEq hEq).deriv]
    have hNumerator : 16 * s K * s K ^ 5 - 80 * c K ^ 2 * s K ^ 4 =
        s K ^ 4 * (16 * s K ^ 2 - 80 * c K ^ 2) := by ring
    have hCosh : c K ^ 2 = s K ^ 2 + 1 := Real.cosh_sq (2 * K)
    have hInner : 16 * s K ^ 2 - 80 * c K ^ 2 < 0 := by
      rw [hCosh]
      linarith only [sq_nonneg (s K)]
    dsimp only [d]
    rw [hNumerator]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos (hSpos K hOrd.le) 4) hInner)
      (sq_pos_of_pos (pow_pos (hSpos K hOrd.le) 5))
  constructor
  · intro x hx y hy hxy
    exact Real.rpow_lt_rpow (hFnonneg x hx) (hFmono hx hy hxy) (by norm_num)
  · refine ⟨convex_Ici _, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hBase := hFconc.2 hx hy hxy ha hb hab
    have hConcavePower := Real.concaveOn_rpow
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1)
    have hPow := hConcavePower.2 (hFnonneg x hx) (hFnonneg y hy) ha.le hb.le hab
    have hNonneg : 0 ≤ a • F x + b • F y :=
      add_nonneg (mul_nonneg ha.le (hFnonneg x hx)) (mul_nonneg hb.le (hFnonneg y hy))
    exact hPow.trans_lt (Real.rpow_lt_rpow hNonneg hBase (by norm_num))

end Coelestis.CriticalPhenomena
