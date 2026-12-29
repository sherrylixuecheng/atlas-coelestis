import Coelestis.ContinuumMechanics.RayleighBenardPeriodicStability
import Coelestis.ContinuumMechanics.RayleighBenardVerticalCompleteness

/-!
# FL-20 · Sine-mode initial-value flow and uniqueness of separated profiles

For a single horizontal wavenumber `k`, let `q = k² + (nπ)²`. The sine amplitudes
of the vertical velocity and temperature evolve by a constant two-component system.
Its matrix exponential supplies the mode with arbitrary prescribed initial amplitudes.
An energy estimate retains the damping proportional to `q`, independently of the
vertical mode index. Completeness of the vertical sine modes then proves uniqueness of
the classical separated evolution on the plate interval from its initial profiles.
-/

set_option autoImplicit false

open Set

namespace Coelestis.ContinuumMechanics

/-- Global temporal evolution of a single positive vertical sine mode. -/
theorem rayleigh_benard_sine_ivp (k Pr Ra W₀ T₀ : ℝ) (n : ℕ) :
    let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
    ∃ W T : ℝ → ℝ, W 0 = W₀ ∧ T 0 = T₀ ∧
      ∀ t : ℝ,
        HasDerivAt W (-(Pr * q) * W t + (Pr * Ra * k ^ 2 / q) * T t) t ∧
        HasDerivAt T (W t - q * T t) t := by
  dsimp only
  let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let G := ContinuousLinearMap.snd ℝ ℝ ℝ
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((-(Pr * q)) • F + (Pr * Ra * k ^ 2 / q) • G).prod (F - q • G)
  let U := fun t : ℝ => (NormedSpace.exp (t • A)) (W₀, T₀)
  have hU (t : ℝ) : HasDerivAt U (A (U t)) t := by
    exact (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (W₀, T₀)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' A t)
  have h₀ : U 0 = (W₀, T₀) := by simp [U]
  refine ⟨fun t => (U t).1, fun t => (U t).2, congrArg Prod.fst h₀, congrArg Prod.snd h₀, ?_⟩
  intro t
  have hF := F.hasFDerivAt.comp_hasDerivAt t (hU t)
  have hG := G.hasFDerivAt.comp_hasDerivAt t (hU t)
  exact ⟨by simpa [A, F, G, smul_eq_mul, q, Function.comp_def] using hF,
    by simpa [A, F, G, smul_eq_mul, q, Function.comp_def] using hG⟩

/-- A spectral damping estimate usable for summing arbitrary vertical initial data. -/
theorem rayleigh_benard_sine_energy_bound (k Pr Ra : ℝ) (hPr : 0 < Pr)
    (n : ℕ) (W T : ℝ → ℝ) (hW : Continuous W) (hT : Continuous T)
    (hODE : ∀ t > 0,
      let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
      HasDerivAt W (-(Pr * q) * W t + (Pr * Ra * k ^ 2 / q) * T t) t ∧
      HasDerivAt T (W t - q * T t) t) :
    let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
    ∀ t ≥ 0, W t ^ 2 + T t ^ 2 ≤
      (W 0 ^ 2 + T 0 ^ 2) * Real.exp ((1 + |Pr * Ra| - 2 * min Pr 1 * q) * t) := by
  dsimp only at hODE ⊢
  let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
  let b := Pr * Ra * k ^ 2 / q
  let V := fun t => W t ^ 2 + T t ^ 2
  let V' := fun t => 2 * W t * (-(Pr * q) * W t + b * T t) +
    2 * T t * (W t - q * T t)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hkq : k ^ 2 ≤ q := le_add_of_nonneg_right (sq_nonneg _)
  have hb : |b| ≤ |Pr * Ra| := by
    rw [show b = (Pr * Ra) * (k ^ 2 / q) by dsimp [b]; ring, abs_mul,
      abs_of_nonneg (div_nonneg (sq_nonneg k) hq)]
    exact mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀ hkq hq)
  have hV' (t : ℝ) (ht : 0 < t) : HasDerivAt V (V' t) t := by
    obtain ⟨hdW, hdT⟩ := hODE t ht
    convert (hdW.pow 2).add (hdT.pow 2) using 1
    dsimp only [V', b, q]
    ring
  let μ := 2 * min Pr 1 * q - (1 + |Pr * Ra|)
  have hdiff (t : ℝ) (ht : 0 < t) : V' t ≤ -μ * V t := by
    have hWq : 0 ≤ (Pr - min Pr 1) * q * W t ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) hq) (sq_nonneg _)
    have hTq : 0 ≤ (1 - min Pr 1) * q * T t ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) hq) (sq_nonneg _)
    have hc : |b + 1| ≤ 1 + |Pr * Ra| := by
      calc |b + 1| ≤ |b| + |(1 : ℝ)| := abs_add_le b 1
        _ ≤ 1 + |Pr * Ra| := by simpa [add_comm] using add_le_add_right hb (1 : ℝ)
    have hpair : 2 * |W t * T t| ≤ V t := by
      rw [abs_mul]
      dsimp only [V]
      nlinarith [sq_nonneg (|W t| - |T t|), sq_abs (W t), sq_abs (T t)]
    have hcross : 2 * ((b + 1) * (W t * T t)) ≤ (1 + |Pr * Ra|) * V t := calc
      _ ≤ 2 * |(b + 1) * (W t * T t)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ = |b + 1| * (2 * |W t * T t|) := by rw [abs_mul]; ring
      _ ≤ (1 + |Pr * Ra|) * V t :=
        mul_le_mul hc hpair (by positivity) (by positivity)
    dsimp only [V', μ, V] at hcross ⊢
    linarith only [hcross, hWq, hTq]
  have hV : Continuous V := (hW.pow 2).add (hT.pow 2)
  intro t ht
  simpa only [show -μ = 1 + |Pr * Ra| - 2 * min Pr 1 * q by dsimp [μ]; ring]
    using decay_of_deriv_le V V' μ hV hV' hdiff t ht

private theorem classical_sine_amplitudes (k Pr Ra : ℝ) (n : ℕ) (hn : 0 < n)
    (w θ wDot θDot : ℝ → ℝ → ℝ)
    (h : RayleighBenardClassicalEvolution k Pr Ra w θ wDot θDot) :
    let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
    let W := fun t => rayleighSineCoefficient n (w t)
    let T := fun t => rayleighSineCoefficient n (θ t)
    Continuous W ∧ Continuous T ∧ ∀ t > 0,
      HasDerivAt W (-(Pr * q) * W t + (Pr * Ra * k ^ 2 / q) * T t) t ∧
      HasDerivAt T (W t - q * T t) t := by
  dsimp only
  let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
  let X := fun t => rayleighSineCoefficient n (rayleighBenardVertical k (w t))
  let W := fun t => rayleighSineCoefficient n (w t)
  let T := fun t => rayleighSineCoefficient n (θ t)
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; positivity
  have hX (t : ℝ) : X t = -q * W t :=
    sine_project_vertical n k _ (h.velocity_smooth t) (h.velocity_lower t) (h.velocity_upper t)
  have hW : W = fun t => -(X t / q) := by
    funext t
    rw [hX]
    field_simp [hq.ne']
  refine ⟨?_, continuous_sineCoefficient n _ h.temperature_continuous, ?_⟩
  · change Continuous W
    rw [hW]
    exact ((continuous_sineCoefficient n _ h.laplacian_continuous).div_const q).neg
  intro t ht
  have hdX : HasDerivAt X (-(Pr * q) * X t - Pr * Ra * k ^ 2 * T t) t := by
    have hd := hasDerivAt_sineCoefficient n (fun s => rayleighBenardVertical k (w s)) wDot t ht
      (fun s => (h.laplacian_smooth s).continuous) h.laplacian_rate_continuous h.laplacian_rate
    convert hd using 1
    rw [sineCoefficient_congr n (wDot t)
      (fun z => Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z +
        (-(Pr * Ra * k ^ 2)) * θ t z) (fun z hz => by rw [h.momentum t ht z hz]; ring),
      sineCoefficient_linear n _ _ _ _ (continuous_vertical k _ (h.laplacian_smooth t))
        (h.temperature_smooth t).continuous,
      sine_project_vertical n k _ (h.laplacian_smooth t) (h.laplacian_lower t) (h.laplacian_upper t)]
    dsimp only [X, T, q]
    ring
  constructor
  · have hd := (hdX.div_const q).neg
    change HasDerivAt (fun s => -(X s / q)) _ t at hd
    rw [← hW] at hd
    change HasDerivAt W (-(Pr * q) * W t + (Pr * Ra * k ^ 2 / q) * T t) t
    refine hd.congr_deriv ?_
    rw [hX]
    field_simp [hq.ne']
    ring
  · have hd := hasDerivAt_sineCoefficient n θ θDot t ht
      (fun s => (h.temperature_smooth s).continuous) h.temperature_rate_continuous h.temperature_rate
    convert hd using 1
    rw [sineCoefficient_congr n (θDot t)
      (fun z => 1 * rayleighBenardVertical k (θ t) z + 1 * w t z)
        (fun z hz => by rw [h.heat t ht z hz]; ring),
      sineCoefficient_linear n _ _ _ _ (continuous_vertical k _ (h.temperature_smooth t))
        (h.velocity_smooth t).continuous,
      sine_project_vertical n k _ (h.temperature_smooth t) (h.temperature_lower t)
        (h.temperature_upper t)]
    ring

/-- The initial velocity and temperature determine the classical separated evolution
on the physical plate interval for all nonnegative times. -/
theorem rayleigh_benard_classical_initial_unique (k Pr Ra : ℝ) (hPr : 0 < Pr)
    (w₁ θ₁ wDot₁ θDot₁ w₂ θ₂ wDot₂ θDot₂ : ℝ → ℝ → ℝ)
    (h₁ : RayleighBenardClassicalEvolution k Pr Ra w₁ θ₁ wDot₁ θDot₁)
    (h₂ : RayleighBenardClassicalEvolution k Pr Ra w₂ θ₂ wDot₂ θDot₂)
    (hwInit : ∀ z ∈ Icc (0 : ℝ) 1, w₁ 0 z = w₂ 0 z)
    (hθInit : ∀ z ∈ Icc (0 : ℝ) 1, θ₁ 0 z = θ₂ 0 z) :
    ∀ t ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, w₁ t z = w₂ t z ∧ θ₁ t z = θ₂ t z := by
  intro t ht
  have hCoeff (n : ℕ) :
      rayleighSineCoefficient n (w₁ t) = rayleighSineCoefficient n (w₂ t) ∧
      rayleighSineCoefficient n (θ₁ t) = rayleighSineCoefficient n (θ₂ t) := by
    by_cases hn : n = 0
    · subst n
      simp [rayleighSineCoefficient]
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨hW₁, hT₁, hd₁⟩ := classical_sine_amplitudes k Pr Ra n hnPos w₁ θ₁ wDot₁ θDot₁ h₁
    obtain ⟨hW₂, hT₂, hd₂⟩ := classical_sine_amplitudes k Pr Ra n hnPos w₂ θ₂ wDot₂ θDot₂ h₂
    dsimp only at hW₁ hT₁ hd₁ hW₂ hT₂ hd₂
    let W := fun s => rayleighSineCoefficient n (w₁ s) - rayleighSineCoefficient n (w₂ s)
    let T := fun s => rayleighSineCoefficient n (θ₁ s) - rayleighSineCoefficient n (θ₂ s)
    have hd (s : ℝ) (hs : 0 < s) :
        let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
        HasDerivAt W (-(Pr * q) * W s + (Pr * Ra * k ^ 2 / q) * T s) s ∧
        HasDerivAt T (W s - q * T s) s := by
      dsimp only
      exact ⟨((hd₁ s hs).1.sub (hd₂ s hs).1).congr_deriv (by dsimp [W, T]; ring),
        ((hd₁ s hs).2.sub (hd₂ s hs).2).congr_deriv (by dsimp [W, T]; ring)⟩
    have hW₀ : W 0 = 0 := sub_eq_zero.mpr (sineCoefficient_congr n _ _ hwInit)
    have hT₀ : T 0 = 0 := sub_eq_zero.mpr (sineCoefficient_congr n _ _ hθInit)
    have hBound := rayleigh_benard_sine_energy_bound k Pr Ra hPr n W T
      (hW₁.sub hW₂) (hT₁.sub hT₂) hd t ht
    simp [hW₀, hT₀] at hBound
    have hWsq : W t ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (T t)]) (sq_nonneg _)
    have hTsq : T t ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (W t)]) (sq_nonneg _)
    exact ⟨sub_eq_zero.mp (eq_zero_of_pow_eq_zero hWsq),
      sub_eq_zero.mp (eq_zero_of_pow_eq_zero hTsq)⟩
  have hProfile (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
      (hEnd₀ : u 0 = v 0) (hEnd₁ : u 1 = v 1)
      (hc : ∀ n, rayleighSineCoefficient n u = rayleighSineCoefficient n v) :
      ∀ z ∈ Icc (0 : ℝ) 1, u z = v z := by
    have hzero (n : ℕ) : rayleighSineCoefficient n (fun z => u z - v z) = 0 := by
      have hlin := sineCoefficient_linear n 1 (-1) u v hu hv
      simp only [one_mul, neg_mul, one_mul, ← sub_eq_add_neg, hc, sub_self] at hlin
      exact hlin
    intro z hz
    exact sub_eq_zero.mp (rayleigh_sine_complete _ (hu.sub hv) (sub_eq_zero.mpr hEnd₀)
      (sub_eq_zero.mpr hEnd₁) hzero z hz)
  intro z hz
  exact ⟨hProfile _ _ (h₁.velocity_smooth t).continuous (h₂.velocity_smooth t).continuous
      ((h₁.velocity_lower t).trans (h₂.velocity_lower t).symm)
      ((h₁.velocity_upper t).trans (h₂.velocity_upper t).symm) (fun n => (hCoeff n).1) z hz,
    hProfile _ _ (h₁.temperature_smooth t).continuous (h₂.temperature_smooth t).continuous
      ((h₁.temperature_lower t).trans (h₂.temperature_lower t).symm)
      ((h₁.temperature_upper t).trans (h₂.temperature_upper t).symm) (fun n => (hCoeff n).2) z hz⟩

end Coelestis.ContinuumMechanics
