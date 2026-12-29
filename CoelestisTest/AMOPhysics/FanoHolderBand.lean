import Coelestis.AMOPhysics.FanoHolderBand

/-! # AM-28 · Tests for the Hölder-band Fano profile

Two channels on the band `[-1, 1]` at `x = 0`: couplings `c = (1, 0)` and drives
`τ = (1, |u|^(1/4))`. The summed spectral function `Σ τ_j² = 1 + |u|^(1/2)` satisfies the Hölder
condition with `α = 1/2`, `L = 1`, but has no bounded secant slope at `0`, so the earlier
several-continua theorem does not apply and the Hölder theorem does. The known answer is the
vanishing principal-value shift of the odd-ratio kernel `|u|^(1/2) / (0 − u)`. -/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.AMOPhysics

/-- The square-root threshold `|u|^(1/2)` has no bounded secant slope at `0` on `[-1, 1]`. -/
example : ¬ ∃ L : ℝ, ∀ u ∈ Icc (-1 : ℝ) 1,
    |(1 + |u| ^ (1 / 2 : ℝ)) - (1 + |(0 : ℝ)| ^ (1 / 2 : ℝ))| ≤ L * |0 - u| := by
  rintro ⟨L, hL⟩
  set t : ℝ := 1 / (|L| + 1) with ht
  have htpos : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    linarith [abs_nonneg L]
  have hu : t ^ 2 ∈ Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith, by nlinarith⟩
  have h := hL (t ^ 2) hu
  have hsq : |t ^ 2| ^ (1 / 2 : ℝ) = t := by
    rw [abs_of_nonneg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq htpos.le]
  have hz : |(0 : ℝ)| ^ (1 / 2 : ℝ) = 0 := by
    rw [abs_zero, Real.zero_rpow (by norm_num)]
  rw [hsq, hz, add_zero, add_sub_cancel_left, abs_of_pos htpos, zero_sub, abs_neg,
    abs_of_nonneg (by positivity)] at h
  -- t ≤ L t², hence 1 ≤ L t = L / (|L| + 1) < 1
  have h1 : 1 ≤ L * t := by nlinarith
  have h2 : L * t < 1 := by
    rw [ht, mul_one_div, div_lt_one (by positivity)]
    linarith [le_abs_self L]
  linarith

/-- Known answer: `|u|^(1/2)` vanishes at `0`, and its subtracted kernel is odd on `[-1, 1]`, so
its band shift at `0` is zero. -/
example : fanoBandShift (-1) 1 0 (fun u => |u| ^ (1 / 2 : ℝ)) = 0 := by
  have hz : |(0 : ℝ)| ^ (1 / 2 : ℝ) = 0 := by
    rw [abs_zero, Real.zero_rpow (by norm_num)]
  unfold fanoBandShift fanoFlatShift
  beta_reduce
  rw [hz, zero_mul, zero_add]
  set f : ℝ → ℝ := fun u => (|u| ^ (1 / 2 : ℝ) - 0) / (0 - u) with hf
  have hodd : ∀ u, f (-u) = -f u := by
    intro u
    simp only [hf, abs_neg, sub_zero, zero_sub, neg_neg, div_neg]
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp only [neg_neg, hodd, intervalIntegral.integral_neg] at h
  change (∫ u in (-1 : ℝ)..1, f u) = 0
  linarith

/-- Non-vacuity: the two-channel threshold model satisfies every hypothesis with `α = 1/2`. -/
example (E d : ℝ) :
    let c : Fin 2 → ℝ → ℝ := ![fun _ => 1, fun _ => 0]
    let τ : Fin 2 → ℝ → ℝ := ![fun _ => 1, fun u => |u| ^ (1 / 4 : ℝ)]
    let ε := (0 - E - fanoBandShift (-1) 1 0 (fun u => ∑ j, c j u ^ 2)) / Real.pi
    let q := (d + fanoBandShift (-1) 1 0 (fun u => ∑ j, c j u * τ j u)) / Real.pi
    ∃ (A : ℝ → ℂ) (ψ : ℝ → Fin 2 → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → (∀ j, Continuous (ψ r j)) ∧
        (((0 : ℝ) : ℂ) + (r : ℂ) * I - E) * A r -
          (∑ j, ∫ u in (-1 : ℝ)..1, (c j u : ℂ) * ψ r j u) = d ∧
        ∀ j (u : ℝ), (((0 : ℝ) : ℂ) + (r : ℂ) * I - u) * ψ r j u =
          (c j u : ℂ) * A r + τ j u) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + ∑ j, ∫ u in (-1 : ℝ)..1, (τ j u : ℂ) * ψ r j u).im))
        (𝓝[>] 0) (𝓝 (Real.pi * ((q + ε) ^ 2 / (1 + ε ^ 2)) + 0)) := by
  intro c τ ε q
  have hq4 : Continuous (fun u : ℝ => |u| ^ (1 / 4 : ℝ)) :=
    continuous_abs.rpow_const (fun _ => Or.inr (by norm_num))
  have hc : ∀ j, Continuous (c j) := fun j => by fin_cases j <;> exact continuous_const
  have hτ : ∀ j, Continuous (τ j) := fun j => by
    fin_cases j
    · exact continuous_const
    · exact hq4
  have hK : ∑ j, c j 0 * τ j 0 ≠ 0 := by simp [c, τ, Fin.sum_univ_two]
  have hsq (u : ℝ) : (|u| ^ (1 / 4 : ℝ)) ^ 2 = |u| ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg u)]
    norm_num
  have hz : |(0 : ℝ)| ^ (1 / 4 : ℝ) = 0 := by
    rw [abs_zero, Real.zero_rpow (by norm_num)]
  obtain ⟨A, ψ, hsol, hlim⟩ := fano_several_continua_holder_band_profile (-1) 1 E d 0 1
    (1 / 2) c τ (by norm_num) (by norm_num) hc hτ hK (by norm_num) zero_le_one
    (fun u _ => by simp [c, Fin.sum_univ_two]; positivity)
    (fun u _ => by simp [c, τ, Fin.sum_univ_two]; positivity)
    (fun u _ => by
      simp only [τ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hsq, hz]
      rw [zero_sub, abs_neg, one_mul]
      rw [show (1 : ℝ) ^ 2 + |u| ^ (1 / 2 : ℝ) - (1 ^ 2 + 0 ^ 2) = |u| ^ (1 / 2 : ℝ) by ring]
      exact le_of_eq (abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)))
  refine ⟨A, ψ, hsol, ?_⟩
  convert hlim using 3
  · simp [c, τ, ε, q, Fin.sum_univ_two]
  · simp [c, τ, Fin.sum_univ_two]

/-- Constant orthogonal channels on `[-1, 1]` at resonance give background `π` and a
Lorentzian peak `1 / π` for unit discrete drive. -/
example :
    let c : Fin 2 → ℝ → ℝ := ![fun _ => 1, fun _ => 0]
    let τ : Fin 2 → ℝ → ℝ := ![fun _ => 0, fun _ => 1]
    ∃ (A : ℝ → ℂ) (ψ : ℝ → Fin 2 → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → (∀ j, Continuous (ψ r j)) ∧
        ((0 : ℂ) + (r : ℂ) * I - 0) * A r -
          (∑ j, ∫ u in (-1 : ℝ)..1, (c j u : ℂ) * ψ r j u) = 1 ∧
        ∀ j (u : ℝ), ((0 : ℂ) + (r : ℂ) * I - u) * ψ r j u = (c j u : ℂ) * A r + τ j u) ∧
      Tendsto (fun r => -(((1 : ℂ) * A r + ∑ j, ∫ u in (-1 : ℝ)..1, (τ j u : ℂ) * ψ r j u).im))
        (𝓝[>] 0) (𝓝 (Real.pi + 1 / Real.pi)) := by
  intro c τ
  have hc : ∀ j, Continuous (c j) := fun j => by fin_cases j <;> exact continuous_const
  have hτ : ∀ j, Continuous (τ j) := fun j => by fin_cases j <;> exact continuous_const
  obtain ⟨A, ψ, hsol, hlim⟩ := fano_several_continua_zero_overlap_holder_band_profile
    (-1) 1 0 1 0 0 1 c τ (by norm_num) (by norm_num) hc hτ
    (by norm_num [c, Fin.sum_univ_two]) (by simp [c, τ, Fin.sum_univ_two]) zero_lt_one le_rfl
    (fun u _ => by simp [c, Fin.sum_univ_two])
    (fun u _ => by simp [c, τ, Fin.sum_univ_two])
    (fun u _ => by simp [τ, Fin.sum_univ_two])
  refine ⟨A, ψ, hsol, ?_⟩
  have hvalue :
      let Γ := Real.pi * ∑ j, c j 0 ^ 2
      let X := 0 - 0 - fanoBandShift (-1) 1 0 (fun u => ∑ j, c j u ^ 2)
      let P := 1 + fanoBandShift (-1) 1 0 (fun u => ∑ j, c j u * τ j u)
      Real.pi * (∑ j, τ j 0 ^ 2) + P ^ 2 * Γ / (X ^ 2 + Γ ^ 2) =
        Real.pi + 1 / Real.pi := by
    norm_num [c, τ, Fin.sum_univ_two, fanoBandShift, fanoFlatShift] <;>
      field_simp [Real.pi_ne_zero] <;> ring
  rw [← hvalue]
  exact hlim

end Coelestis.AMOPhysics
