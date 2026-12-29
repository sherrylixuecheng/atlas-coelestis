import Coelestis.PhaseTransformations.BraggWilliams
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# PT-05 · Bragg–Williams: below `T_c` the ordered state is the global free-energy minimum

Theory: in the Bragg–Williams mean-field theory of order–disorder, below the critical temperature
the equilibrium state is ordered: the free energy per site `f(η)` attains its minimum over all
order parameters `η ∈ [−1, 1]` at a nonzero solution of the self-consistency equation
`η = tanh(T_c η/T)`, strictly below the disordered value `f(0)`.

Setting and assumptions: `f = braggWilliamsFreeEnergy k T_c T` of PT-05 (with `0 · log 0 = 0`,
Mathlib's convention, so `f` is defined and continuous on `[−1, 1]`); Boltzmann constant
`0 < k` (`hk`), temperature `0 < T` (`hT`) and `T < T_c` (`hlt`).
Version: global minimality over the closed interval of order parameters; existence of a
minimizing positive root, without uniqueness of the positive root.
Proof sketch: `f` is continuous (`x log x` is), so it has a minimum `m` on `[−1, 1]`.
(i) `m ≠ ±1`: with `ε = e^{−2T_c/T − 1}`, `f(1 − 2ε) − f(1) = −2kT_cε² + kT(1 − ε)log(1 − ε) − kTε < 0`,
and `f` is even. (ii) `m ≠ 0`: `f'(0) = 0`, `f''(0) = k(T − T_c) < 0`, so `0` is a local maximum;
were it also a minimum on `[−1, 1]`, `f` would be locally constant and `f''(0) = 0`.
(iii) An interior minimum is stationary (Fermat), hence self-consistent (PT-05.1); evenness turns
a negative minimizer into a positive one.
Not covered: uniqueness of the positive root (so of the minimizer up to sign), the specific-heat
jump, first-order (non-equiatomic) cases.
Catalogue id: PT-05 (proposed PT-05.9). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.PhaseTransformations

open Real Set Filter Topology

/-- **Ordered equilibrium below `T_c`.** For `0 < T < T_c` the Bragg–Williams free energy attains
its minimum over `[−1, 1]` at a positive solution `η` of `η = tanh(T_c η/T)`, and `f(η) < f(0)`. -/
theorem braggWilliams_ordered_global_min {k Tc T : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hlt : T < Tc) :
    ∃ η ∈ Ioo (0 : ℝ) 1, η = tanh (Tc * η / T) ∧
      (∀ ξ ∈ Icc (-1 : ℝ) 1, braggWilliamsFreeEnergy k Tc T η ≤ braggWilliamsFreeEnergy k Tc T ξ) ∧
      braggWilliamsFreeEnergy k Tc T η < braggWilliamsFreeEnergy k Tc T 0 := by
  set f := braggWilliamsFreeEnergy k Tc T with hfdef
  have hTc : 0 < Tc := hT.trans hlt
  -- continuity and evenness
  have hcont : Continuous f := by
    have hg := Real.continuous_mul_log
    have h1 : Continuous fun η : ℝ => (1 + η) / 2 := by fun_prop
    have h2 : Continuous fun η : ℝ => (1 - η) / 2 := by fun_prop
    show Continuous fun η : ℝ => -(k * Tc / 2) * η ^ 2 +
      k * T * ((1 + η) / 2 * Real.log ((1 + η) / 2) + (1 - η) / 2 * Real.log ((1 - η) / 2))
    exact (continuous_const.mul (continuous_id.pow 2)).add
      (continuous_const.mul ((hg.comp h1).add (hg.comp h2)))
  have heven : ∀ η, f (-η) = f η := by
    intro η
    simp only [hfdef, braggWilliamsFreeEnergy]
    rw [neg_sq, show (1 : ℝ) + -η = 1 - η by ring, show (1 : ℝ) - -η = 1 + η by ring]
    ring
  -- a minimizer on [−1, 1]
  obtain ⟨m, hmI, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hcont.continuousOn
  have hminle : ∀ ξ ∈ Icc (-1 : ℝ) 1, f m ≤ f ξ := fun ξ hξ => hmin hξ
  -- (ii) the disordered state is not a minimizer
  have hnot0 : ¬ ∀ ξ ∈ Icc (-1 : ℝ) 1, f 0 ≤ f ξ := by
    intro h0
    have h0I : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hd2 : deriv (deriv f) 0 < 0 := by
      rw [hfdef, deriv_deriv_braggWilliamsFreeEnergy k Tc T h0I]
      have : k * T / (1 - (0 : ℝ) ^ 2) = k * T := by norm_num
      rw [this]
      nlinarith
    have hd1 : deriv f 0 = 0 := by
      rw [hfdef, (hasDerivAt_braggWilliamsFreeEnergy k Tc T h0I).deriv, artanh_zero]
      ring
    have hmax : IsLocalMax f 0 :=
      isLocalMax_of_deriv_deriv_neg hd2 hd1 hcont.continuousAt
    have hconst : f =ᶠ[𝓝 0] fun _ => f 0 := by
      filter_upwards [(hmax : ∀ᶠ x in 𝓝 (0 : ℝ), f x ≤ f 0), Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with x hx hxI
      exact le_antisymm hx (h0 x hxI)
    have hzero : deriv (deriv f) 0 = 0 := by
      rw [hconst.deriv.deriv_eq]
      simp
    linarith
  -- (i) the fully ordered endpoints are not minimizers
  set ε := Real.exp (-(2 * Tc / T) - 1) with hεdef
  have hε : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < 2 * Tc / T := by positivity
    linarith)
  have hlogε : Real.log ε = -(2 * Tc / T) - 1 := Real.log_exp _
  have hA : (1 - ε) * Real.log (1 - ε) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
  have hf1 : f 1 = -(k * Tc / 2) := by
    simp only [hfdef, braggWilliamsFreeEnergy]
    norm_num
  have hfη : f (1 - 2 * ε) =
      -(k * Tc / 2) * (1 - 2 * ε) ^ 2 + k * T * ((1 - ε) * Real.log (1 - ε) + ε * Real.log ε) := by
    simp only [hfdef, braggWilliamsFreeEnergy]
    rw [show (1 + (1 - 2 * ε)) / 2 = 1 - ε by ring, show (1 - (1 - 2 * ε)) / 2 = ε by ring]
  have hTne : T ≠ 0 := hT.ne'
  have hlower : f (1 - 2 * ε) < f 1 := by
    rw [hfη, hf1, hlogε]
    have hsplit : k * T * ((1 - ε) * Real.log (1 - ε) + ε * (-(2 * Tc / T) - 1))
        = k * T * ((1 - ε) * Real.log (1 - ε)) - 2 * k * Tc * ε - k * T * ε := by
      field_simp
      ring
    rw [hsplit]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hk hT).le hA, mul_pos (mul_pos hk hT) hε,
      mul_nonneg (mul_pos hk hTc).le (sq_nonneg ε)]
  have hηI : 1 - 2 * ε ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hnegηI : -(1 - 2 * ε) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact absurd (hminle _ hηI) (not_le.mpr hlower)
  have hmneg1 : m ≠ -1 := by
    rintro rfl
    have h := hminle _ hnegηI
    rw [heven, heven] at h
    exact absurd h (not_le.mpr hlower)
  -- (iii) the minimizer is an interior, nonzero, stationary point
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hnot0 hminle
  have hmIoo : m ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hmI.1 (Ne.symm hmneg1), lt_of_le_of_ne hmI.2 hm1⟩
  have hstat : deriv f m = 0 :=
    (hmin.isLocalMin (Icc_mem_nhds hmIoo.1 hmIoo.2)).deriv_eq_zero
  have hsc : m = tanh (Tc * m / T) := (braggWilliams_stationary_iff hk hT hmIoo).mp hstat
  have hbelow : f m < f 0 := by
    by_contra hge
    exact hnot0 fun ξ hξ => (not_lt.mp hge).trans (hminle ξ hξ)
  rcases lt_or_gt_of_ne hm0 with hneg | hpos
  · refine ⟨-m, ⟨by linarith, by linarith [hmIoo.1]⟩, ?_, ?_, ?_⟩
    · rw [mul_neg, neg_div, Real.tanh_neg, ← hsc]
    · intro ξ hξ
      rw [heven]
      exact hminle ξ hξ
    · rw [heven]
      exact hbelow
  · exact ⟨m, ⟨hpos, hmIoo.2⟩, hsc, hminle, hbelow⟩

end Coelestis.PhaseTransformations
