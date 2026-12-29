import Coelestis.DefectsDiffusion.FrenkelSchottky

/-!
# DD-04 · Dilute (high formation energy) limits of Frenkel and Schottky pair numbers

Theory: the textbook concentrations `n ≈ √(N N') e^{-E/2kT}` (Frenkel) and
`n ≈ N e^{-E/2kT}` (Schottky) are the dilute limits of the exact Stirling-model
equilibria. In the Stirling model they are not exact identities (DD-04.9–DD-04.10
and `schottkyPairs_gt_dilute` give strict one-sided bounds); this module proves
the asymptotic statement `n*/n_dilute → 1` as `E/kT → ∞`.

Setting and assumptions: `N, N' > 0` lattice and interstitial site numbers,
`kT > 0` fixed, formation energy `E → +∞` (equivalently `E/kT → ∞` at fixed
`kT`). `frenkelPairs` and `schottkyPairs` are the exact minimizers of the DD-04
Stirling Gibbs energies (DD-04.1–DD-04.8).

Proof sketch: with `s = e^{-E/2kT} → 0` the ratios are
`2NN'/(√(NN') (s(N+N') + √(s²(N-N')² + 4NN')))` and `1/(1-s)`, both continuous at
`s = 0` with value `1`.

Not covered: explicit relative-error bounds, and limits at fixed `E` as
`kT → 0⁺` (the same functions of `E/kT`, but not stated).

Catalogue id: DD-04. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

open Real Filter Topology

/-- The half Boltzmann factor `e^{-E/2kT}` tends to `0` as `E → ∞`. -/
private theorem halfBoltzmann_tendsto_zero {kT : ℝ} (hkT : 0 < kT) :
    Tendsto (fun E : ℝ => Real.exp (-E / (2 * kT))) atTop (𝓝 0) := by
  have hDiv : Tendsto (fun E : ℝ => E / (2 * kT)) atTop atTop :=
    tendsto_id.atTop_div_const (by linarith)
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hDiv)
  refine h.congr fun E => ?_
  simp only [Function.comp_apply, neg_div]

/-- **Dilute Schottky law.** `n*_Schottky / (N e^{-E/2kT}) → 1` as `E → ∞`. -/
theorem schottkyPairs_ratio_tendsto_one {N kT : ℝ} (hN : 0 < N) (hkT : 0 < kT) :
    Tendsto (fun E => schottkyPairs N kT E / (N * Real.exp (-E / (2 * kT)))) atTop (𝓝 1) := by
  have hs := halfBoltzmann_tendsto_zero hkT
  have hLim : Tendsto (fun E : ℝ => 1 / (1 - Real.exp (-E / (2 * kT)))) atTop
      (𝓝 (1 / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub hs) (by norm_num)
  rw [sub_zero, div_one] at hLim
  refine hLim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with E hE
  have hsPos := Real.exp_pos (-E / (2 * kT))
  have hsLt : Real.exp (-E / (2 * kT)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (by linarith))
  unfold schottkyPairs
  generalize Real.exp (-E / (2 * kT)) = s at hsPos hsLt ⊢
  have h1s : 1 - s ≠ 0 := by linarith
  have hNs : N * s ≠ 0 := (mul_pos hN hsPos).ne'
  rw [div_div, div_eq_div_iff h1s (mul_ne_zero h1s hNs)]
  ring

/-- **Dilute Frenkel law.** `n*_Frenkel / (√(N N') e^{-E/2kT}) → 1` as `E → ∞`. -/
theorem frenkelPairs_ratio_tendsto_one {N N' kT : ℝ} (hN : 0 < N) (hN' : 0 < N')
    (hkT : 0 < kT) :
    Tendsto (fun E => frenkelPairs N N' kT E / (Real.sqrt (N * N') * Real.exp (-E / (2 * kT))))
      atTop (𝓝 1) := by
  have hNN : 0 < N * N' := mul_pos hN hN'
  have hRoot : 0 < Real.sqrt (N * N') := Real.sqrt_pos.mpr hNN
  have hSum : 0 < N + N' := by linarith
  have hs := halfBoltzmann_tendsto_zero hkT
  -- the limit profile as a function of `s = e^{-E/2kT}`
  have hDen : Continuous fun s : ℝ =>
      Real.sqrt (N * N') * (s * (N + N') + Real.sqrt (s ^ 2 * (N - N') ^ 2 + 4 * N * N')) := by
    fun_prop
  have hDen0 : Real.sqrt (N * N') *
      ((0 : ℝ) * (N + N') + Real.sqrt ((0 : ℝ) ^ 2 * (N - N') ^ 2 + 4 * N * N')) = 2 * N * N' := by
    have h4 : (0 : ℝ) ^ 2 * (N - N') ^ 2 + 4 * N * N' = (2 * Real.sqrt (N * N')) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hNN.le]; ring
    rw [h4, Real.sqrt_sq (by positivity)]
    have hSq := Real.mul_self_sqrt hNN.le
    linear_combination 2 * hSq
  have hDenT : Tendsto (fun s : ℝ =>
      Real.sqrt (N * N') * (s * (N + N') + Real.sqrt (s ^ 2 * (N - N') ^ 2 + 4 * N * N')))
      (𝓝 0) (𝓝 (2 * N * N')) := by
    have h := hDen.tendsto 0
    convert h using 2
    exact hDen0.symm
  have hne : (2 * N * N' : ℝ) ≠ 0 := (mul_pos (mul_pos two_pos hN) hN').ne'
  have hProfile : Tendsto (fun s : ℝ => 2 * N * N' /
      (Real.sqrt (N * N') * (s * (N + N') + Real.sqrt (s ^ 2 * (N - N') ^ 2 + 4 * N * N'))))
      (𝓝 0) (𝓝 (2 * N * N' / (2 * N * N'))) :=
    tendsto_const_nhds.div hDenT hne
  rw [div_self hne] at hProfile
  refine (hProfile.comp hs).congr fun E => ?_
  simp only [Function.comp_apply]
  have hsPos := Real.exp_pos (-E / (2 * kT))
  have hq : Real.exp (-E / kT) = Real.exp (-E / (2 * kT)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  unfold frenkelPairs
  rw [hq]
  generalize Real.exp (-E / (2 * kT)) = s at hsPos ⊢
  have hRad : (s ^ 2) ^ 2 * (N - N') ^ 2 + 4 * s ^ 2 * N * N' =
      s ^ 2 * (s ^ 2 * (N - N') ^ 2 + 4 * N * N') := by ring
  rw [hRad, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hsPos.le]
  have hInner : 0 < s ^ 2 * (N - N') ^ 2 + 4 * N * N' := by
    have := mul_nonneg (sq_nonneg s) (sq_nonneg (N - N'))
    linarith
  have hR := Real.sqrt_pos.mpr hInner
  have hD₁ : 0 < s ^ 2 * (N + N') + s * Real.sqrt (s ^ 2 * (N - N') ^ 2 + 4 * N * N') :=
    add_pos (mul_pos (pow_pos hsPos 2) hSum) (mul_pos hsPos hR)
  have hD₂ : 0 < s * (N + N') + Real.sqrt (s ^ 2 * (N - N') ^ 2 + 4 * N * N') :=
    add_pos (mul_pos hsPos hSum) hR
  rw [div_div, div_eq_div_iff (mul_pos hRoot hD₂).ne'
    (mul_pos hD₁ (mul_pos hRoot hsPos)).ne']
  ring

end Coelestis.DefectsDiffusion
