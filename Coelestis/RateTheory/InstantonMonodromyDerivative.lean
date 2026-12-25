import Coelestis.RateTheory.InstantonJacobiExistence

/-!
# The continuum primed determinant: the `ε`-derivative of the monodromy (RT-13)

Theory. For the periodic fluctuation operator `−m d²/dτ² + W + ε` on `[0, L]`, the normalised
periodic determinant is `tr M_ε(L) − 2` (RT-13.43). When `ε = 0` is an exact zero mode
(`tr M_0(L) = 2`), the continuum primed determinant is, in the same normalisation, the
derivative `∂_ε (tr M_ε(L) − 2)|_{ε=0}`. This module proves that the derivative exists and
computes it from the unperturbed fundamental solutions `u` (`u(0) = 1`, `u̇(0) = 0`) and `v`
(`v(0) = 0`, `v̇(0) = 1`):

`∂_ε tr M_ε(L)|₀ = (1/m) [ v(L) ∫_0^L u² − u(L) ∫_0^L u v + v̇(L) ∫_0^L u v − u̇(L) ∫_0^L v² ]`.

Setting and assumptions (explicit hypotheses): `m > 0`, `L > 0`, `W` continuous; for every `ε`
the fundamental solutions `uF ε`, `vF ε` of `m ÿ = (W + ε) y` are given functions with
`HasDerivAt` hypotheses on `ℝ` (they exist by `jacobi_solution_exists`).

Proof sketch.
* `wronskian_eq_one`: `u v̇ − u̇ v ≡ 1`.
* `variation_of_constants`: `z = v ∫ u s/m − u ∫ v s/m` solves `m z̈ = W z + s`, `z(0) = ż(0) = 0`.
* `jacobi_perturbation_bound`: Gronwall bound for `m d̈ = W d + m r`, `d(0) = ḋ(0) = 0`.
* The remainder `uF ε − u − ε z_u` solves the Jacobi equation for `W + ε` with source `ε² z_u`,
  so it is `O(ε²)` at `L`, uniformly for `|ε| ≤ 1`; likewise for `v̇`.
* `hasDerivAt_of_sq_bound`: an `O(ε²)` remainder gives the derivative.

Contents: the four items above and `monodromy_trace_hasDerivAt`, with `monodromyTraceDeriv`
the explicit derivative.

Not covered: the exchange with the bead limit (in `InstantonPrimedLimit`).

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology Matrix Asymptotics

namespace Coelestis.RateTheory

/-- **Wronskian.** For two solutions of `m ÿ = W y` with data `(1, 0)` and `(0, 1)`,
`u v̇ − u̇ v ≡ 1`. -/
theorem wronskian_eq_one (m : ℝ) (W u u' v v' : ℝ → ℝ) (hm : 0 < m)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t)
    (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1) (t : ℝ) :
    u t * v' t - u' t * v t = 1 := by
  have hD : ∀ s, HasDerivAt (fun r => u r * v' r - u' r * v r) 0 s := by
    intro s
    have h := ((hu s).mul (hv' s)).sub ((hu' s).mul (hv s))
    convert h using 1
    ring
  have hConst := is_const_of_deriv_eq_zero (f := fun r => u r * v' r - u' r * v r)
    (fun s => (hD s).differentiableAt) (fun s => (hD s).deriv) t 0
  rw [hConst, hu0, hu'0, hv0, hv'0]
  ring

/-- The variation-of-constants solution with source `s`. -/
noncomputable def variationSol (m : ℝ) (u v s : ℝ → ℝ) (t : ℝ) : ℝ :=
  v t * (∫ x in (0 : ℝ)..t, u x * s x / m) - u t * ∫ x in (0 : ℝ)..t, v x * s x / m

/-- Its derivative. -/
noncomputable def variationSol' (m : ℝ) (u u' v v' s : ℝ → ℝ) (t : ℝ) : ℝ :=
  v' t * (∫ x in (0 : ℝ)..t, u x * s x / m) - u' t * ∫ x in (0 : ℝ)..t, v x * s x / m

/-- **Variation of constants.** `z = variationSol` solves `m z̈ = W z + s`, `z(0) = ż(0) = 0`. -/
theorem variation_of_constants (m : ℝ) (W u u' v v' s : ℝ → ℝ) (hm : 0 < m)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (W t * u t / m) t)
    (hu0 : u 0 = 1) (hu'0 : u' 0 = 0)
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (W t * v t / m) t)
    (hv0 : v 0 = 0) (hv'0 : v' 0 = 1) (hs : Continuous s) :
    (∀ t, HasDerivAt (variationSol m u v s) (variationSol' m u u' v v' s t) t) ∧
      (∀ t, HasDerivAt (variationSol' m u u' v v' s)
        (W t * variationSol m u v s t / m + s t / m) t) ∧
      variationSol m u v s 0 = 0 ∧ variationSol' m u u' v v' s 0 = 0 := by
  have huC : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hvC : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hA : ∀ t, HasDerivAt (fun r => ∫ x in (0 : ℝ)..r, u x * s x / m) (u t * s t / m) t :=
    fun t => ((show Continuous fun x => u x * s x / m by fun_prop).integral_hasStrictDerivAt
      0 t).hasDerivAt
  have hB : ∀ t, HasDerivAt (fun r => ∫ x in (0 : ℝ)..r, v x * s x / m) (v t * s t / m) t :=
    fun t => ((show Continuous fun x => v x * s x / m by fun_prop).integral_hasStrictDerivAt
      0 t).hasDerivAt
  have hW := wronskian_eq_one m W u u' v v' hm hu hu' hu0 hu'0 hv hv' hv0 hv'0
  refine ⟨fun t => ?_, fun t => ?_, by simp [variationSol], by simp [variationSol']⟩
  · have h := ((hv t).mul (hA t)).sub ((hu t).mul (hB t))
    unfold variationSol variationSol'
    convert h using 1
    ring
  · have h := ((hv' t).mul (hA t)).sub ((hu' t).mul (hB t))
    unfold variationSol variationSol'
    convert h using 1
    have hWt := hW t
    have hS : v' t * (u t * s t / m) - u' t * (v t * s t / m) = s t / m := by
      rw [show v' t * (u t * s t / m) - u' t * (v t * s t / m) =
        s t / m * (u t * v' t - u' t * v t) by ring, hWt, mul_one]
    linear_combination -hS

/-- **Gronwall bound** for `ḋ = d'`, `ḋ' = W d/m + r`, `d(0) = d'(0) = 0`, with
`|W|/m ≤ K`, `K ≥ 1`, `|r| ≤ R` on `[0, L]`. -/
theorem jacobi_perturbation_bound (m L K R : ℝ) (W d d' r : ℝ → ℝ) (hm : 0 < m) (hL : 0 ≤ L)
    (hK : 1 ≤ K) (hW : ∀ t ∈ Icc 0 L, |W t| / m ≤ K) (hr : ∀ t ∈ Icc 0 L, |r t| ≤ R)
    (hd : ∀ t, HasDerivAt d (d' t) t) (hd' : ∀ t, HasDerivAt d' (W t * d t / m + r t) t)
    (h0 : d 0 = 0) (h0' : d' 0 = 0) :
    |d L| ≤ gronwallBound 0 K R L ∧ |d' L| ≤ gronwallBound 0 K R L := by
  set X : ℝ → ℝ × ℝ := fun t => (d t, d' t) with hX
  have hXD : ∀ t, HasDerivAt X (d' t, W t * d t / m + r t) t := fun t => (hd t).prodMk (hd' t)
  have hXC : Continuous X := continuous_iff_continuousAt.2 fun t => (hXD t).continuousAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := X)
    (f' := fun t => (d' t, W t * d t / m + r t)) (δ := 0) (K := K) (ε := R) (a := 0) (b := L)
    hXC.continuousOn (fun t _ => (hXD t).hasDerivWithinAt) (by simp [hX, h0, h0'])
    (fun t ht => by
      have ht' : t ∈ Icc 0 L := Ico_subset_Icc_self ht
      have hR0 : 0 ≤ R := (abs_nonneg _).trans (hr t ht')
      apply norm_prod_le_of
      · calc |d' t| ≤ ‖X t‖ := abs_snd_le_norm (X t)
          _ ≤ K * ‖X t‖ := le_mul_of_one_le_left (norm_nonneg _) hK
          _ ≤ K * ‖X t‖ + R := le_add_of_nonneg_right hR0
      · calc |W t * d t / m + r t| ≤ |W t| / m * |d t| + |r t| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_div, abs_mul, abs_of_pos hm]
              apply le_of_eq; ring
          _ ≤ K * ‖X t‖ + R := by
              gcongr
              · exact hW t ht'
              · exact abs_fst_le_norm (X t)
              · exact hr t ht')
    L ⟨hL, le_rfl⟩
  rw [sub_zero] at h
  exact ⟨(abs_fst_le_norm (X L)).trans h, (abs_snd_le_norm (X L)).trans h⟩

/-- An `O(ε²)` remainder gives a derivative. -/
theorem hasDerivAt_of_sq_bound (f : ℝ → ℝ) (D C : ℝ)
    (hBound : ∀ ε, |ε| ≤ 1 → |f ε - f 0 - ε * D| ≤ C * ε ^ 2) : HasDerivAt f D 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h => f (0 + h) - f 0 - h • D) =O[𝓝 0] fun h : ℝ => h ^ 2 := by
    refine IsBigO.of_bound C ?_
    have hEv : ∀ᶠ h : ℝ in 𝓝 0, |h| ≤ 1 := by
      have := (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))
      exact this.mono fun h hh => hh.le
    filter_upwards [hEv] with h hh
    rw [zero_add, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
    exact hBound h hh
  exact hO.trans_isLittleO (isLittleO_pow_id (by norm_num))

/-- The derivative of the monodromy trace, from the unperturbed fundamental solutions. -/
noncomputable def monodromyTraceDeriv (m L : ℝ) (u u' v v' : ℝ → ℝ) : ℝ :=
  variationSol m u v u L + variationSol' m u u' v v' v L

/-- **The `ε`-derivative of the monodromy trace (continuum primed determinant).** For families
`uF ε`, `vF ε` of fundamental solutions of `m ÿ = (W + ε) y`, the trace `tr M_ε(L)` has
derivative `monodromyTraceDeriv` at `ε = 0`. -/
theorem monodromy_trace_hasDerivAt (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) (uF u'F vF v'F : ℝ → ℝ → ℝ)
    (hu : ∀ ε t, HasDerivAt (uF ε) (u'F ε t) t)
    (hu' : ∀ ε t, HasDerivAt (u'F ε) ((W t + ε) * uF ε t / m) t)
    (hu0 : ∀ ε, uF ε 0 = 1) (hu'0 : ∀ ε, u'F ε 0 = 0)
    (hv : ∀ ε t, HasDerivAt (vF ε) (v'F ε t) t)
    (hv' : ∀ ε t, HasDerivAt (v'F ε) ((W t + ε) * vF ε t / m) t)
    (hv0 : ∀ ε, vF ε 0 = 0) (hv'0 : ∀ ε, v'F ε 0 = 1) :
    HasDerivAt (fun ε => (monodromy (uF ε) (u'F ε) (vF ε) (v'F ε) L).trace)
      (monodromyTraceDeriv m L (uF 0) (u'F 0) (vF 0) (v'F 0)) 0 := by
  set u := uF 0 with hudef
  set u' := u'F 0 with hu'def
  set v := vF 0 with hvdef
  set v' := v'F 0 with hv'def
  have hu00 : ∀ t, HasDerivAt u (u' t) t := hu 0
  have hu00' : ∀ t, HasDerivAt u' (W t * u t / m) t := fun t => by
    simpa using hu' 0 t
  have hv00 : ∀ t, HasDerivAt v (v' t) t := hv 0
  have hv00' : ∀ t, HasDerivAt v' (W t * v t / m) t := fun t => by
    simpa using hv' 0 t
  have huC : Continuous u := continuous_iff_continuousAt.2 fun t => (hu00 t).continuousAt
  have hvC : Continuous v := continuous_iff_continuousAt.2 fun t => (hv00 t).continuousAt
  obtain ⟨hzu, hzu', hzu0, hzu'0⟩ := variation_of_constants m W u u' v v' u hm hu00 hu00'
    (hu0 0) (hu'0 0) hv00 hv00' (hv0 0) (hv'0 0) huC
  obtain ⟨hzv, hzv', hzv0, hzv'0⟩ := variation_of_constants m W u u' v v' v hm hu00 hu00'
    (hu0 0) (hu'0 0) hv00 hv00' (hv0 0) (hv'0 0) hvC
  set zu := variationSol m u v u with hzudef
  set zu' := variationSol' m u u' v v' u with hzu'def
  set zv := variationSol m u v v with hzvdef
  set zv' := variationSol' m u u' v v' v with hzv'def
  have hzuC : Continuous zu := continuous_iff_continuousAt.2 fun t => (hzu t).continuousAt
  have hzvC : Continuous zv := continuous_iff_continuousAt.2 fun t => (hzv t).continuousAt
  -- Uniform constants on `[0, L]`.
  have hIcc : IsCompact (Icc (0 : ℝ) L) := isCompact_Icc
  obtain ⟨Cb, hCb⟩ := hIcc.exists_bound_of_continuousOn hW.continuousOn
  obtain ⟨Zub, hZub⟩ := hIcc.exists_bound_of_continuousOn hzuC.continuousOn
  obtain ⟨Zvb, hZvb⟩ := hIcc.exists_bound_of_continuousOn hzvC.continuousOn
  set K : ℝ := max 1 ((max Cb 0 + 1) / m) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  set Zu : ℝ := max Zub 0 with hZu
  set Zv : ℝ := max Zvb 0 with hZv
  set gB : ℝ := gronwallBound 0 K 1 L with hgB
  have hScale : ∀ c : ℝ, gronwallBound 0 K c L = c * gB := by
    intro c
    rw [hgB, gronwallBound_of_K_ne_0 (by linarith), gronwallBound_of_K_ne_0 (by linarith)]
    simp only
    ring
  have hWε : ∀ ε : ℝ, |ε| ≤ 1 → ∀ t ∈ Icc 0 L, |W t + ε| / m ≤ K := by
    intro ε hε t ht
    have h1 : |W t| ≤ max Cb 0 := by
      rw [← Real.norm_eq_abs]; exact (hCb t ht).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hm.le
  -- The remainder for `u`.
  have hRu : ∀ ε : ℝ, |ε| ≤ 1 → |uF ε L - u L - ε * zu L| ≤ ε ^ 2 * (Zu / m) * gB := by
    intro ε hε
    have hdD : ∀ t, HasDerivAt (fun r => uF ε r - u r - ε * zu r) (u'F ε t - u' t - ε * zu' t) t :=
      fun t => ((hu ε t).sub (hu00 t)).sub ((hzu t).const_mul ε)
    have hd'D : ∀ t, HasDerivAt (fun r => u'F ε r - u' r - ε * zu' r)
        ((W t + ε) * (uF ε t - u t - ε * zu t) / m + ε ^ 2 * zu t / m) t := by
      intro t
      have h := ((hu' ε t).sub (hu00' t)).sub ((hzu' t).const_mul ε)
      convert h using 1
      field_simp
      ring
    have hB := jacobi_perturbation_bound m L K (ε ^ 2 * (Zu / m)) (fun t => W t + ε)
      (fun r => uF ε r - u r - ε * zu r) (fun r => u'F ε r - u' r - ε * zu' r)
      (fun t => ε ^ 2 * zu t / m) hm hL.le hK1 (hWε ε hε)
      (fun t ht => by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_pos hm, mul_div_assoc]
        have : |zu t| ≤ Zu := by
          rw [← Real.norm_eq_abs]; exact (hZub t ht).trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this hm.le) (sq_nonneg ε))
      hdD hd'D (by simp [hu0, hzu0, hudef]) (by simp [hu'0, hzu'0, hu'def])
    rw [hScale] at hB
    exact hB.1
  -- The remainder for `v̇`.
  have hRv : ∀ ε : ℝ, |ε| ≤ 1 → |v'F ε L - v' L - ε * zv' L| ≤ ε ^ 2 * (Zv / m) * gB := by
    intro ε hε
    have hdD : ∀ t, HasDerivAt (fun r => vF ε r - v r - ε * zv r) (v'F ε t - v' t - ε * zv' t) t :=
      fun t => ((hv ε t).sub (hv00 t)).sub ((hzv t).const_mul ε)
    have hd'D : ∀ t, HasDerivAt (fun r => v'F ε r - v' r - ε * zv' r)
        ((W t + ε) * (vF ε t - v t - ε * zv t) / m + ε ^ 2 * zv t / m) t := by
      intro t
      have h := ((hv' ε t).sub (hv00' t)).sub ((hzv' t).const_mul ε)
      convert h using 1
      field_simp
      ring
    have hB := jacobi_perturbation_bound m L K (ε ^ 2 * (Zv / m)) (fun t => W t + ε)
      (fun r => vF ε r - v r - ε * zv r) (fun r => v'F ε r - v' r - ε * zv' r)
      (fun t => ε ^ 2 * zv t / m) hm hL.le hK1 (hWε ε hε)
      (fun t ht => by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_pos hm, mul_div_assoc]
        have : |zv t| ≤ Zv := by
          rw [← Real.norm_eq_abs]; exact (hZvb t ht).trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this hm.le) (sq_nonneg ε))
      hdD hd'D (by simp [hv0, hzv0, hvdef]) (by simp [hv'0, hzv'0, hv'def])
    rw [hScale] at hB
    exact hB.2
  refine hasDerivAt_of_sq_bound _ _ ((Zu / m) * gB + (Zv / m) * gB) fun ε hε => ?_
  simp only [monodromy, trace_fin_two_of, monodromyTraceDeriv]
  have hEq : uF ε L + v'F ε L - (uF 0 L + v'F 0 L) -
      ε * (variationSol m (uF 0) (vF 0) (uF 0) L +
        variationSol' m (uF 0) (u'F 0) (vF 0) (v'F 0) (vF 0) L) =
      (uF ε L - u L - ε * zu L) + (v'F ε L - v' L - ε * zv' L) := by
    simp only [hudef, hvdef, hu'def, hv'def, hzudef, hzv'def]
    ring
  rw [hEq]
  calc |(uF ε L - u L - ε * zu L) + (v'F ε L - v' L - ε * zv' L)| ≤
        |uF ε L - u L - ε * zu L| + |v'F ε L - v' L - ε * zv' L| := abs_add_le _ _
    _ ≤ ε ^ 2 * (Zu / m) * gB + ε ^ 2 * (Zv / m) * gB := add_le_add (hRu ε hε) (hRv ε hε)
    _ = ((Zu / m) * gB + (Zv / m) * gB) * ε ^ 2 := by ring

end Coelestis.RateTheory
