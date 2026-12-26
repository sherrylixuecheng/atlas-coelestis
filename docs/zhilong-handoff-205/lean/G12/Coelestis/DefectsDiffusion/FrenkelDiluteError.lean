import Coelestis.DefectsDiffusion.FrenkelSchottky
import Mathlib.Tactic.Linarith

/-!
# DD-04 · Error of the dilute Frenkel formula

Theory: ideal Frenkel pairs with `N` lattice sites and `N'` interstitial sites. The exact
stationary count `n*` satisfies `n*² = e^{-E/kT} (N - n*)(N' - n*)`, and the textbook value is
`n_d = √(N N') e^{-E/2kT}`.

Results. (1) `n*² ≥ n_d² (1 - n* (1/N + 1/N'))`. (2) The relative error is at most
`n_d (1/N + 1/N')`, so the small parameter is the site occupation of both sublattices and not
`E/kT` alone. (3) For `N = N'` the exact value is `N s/(1+s)` with `s = e^{-E/2kT}`, hence the
dilute formula is never exact.

Proof idea: expand `(N - n)(N' - n) ≥ N N' - n (N + N')` and use `0 < n*/n_d < 1`.
Catalogue id: DD-04. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

/-- Textbook dilute Frenkel count `√(N N') e^{-E/2kT}`. -/
noncomputable def frenkelDilute (N N' kT E : ℝ) : ℝ :=
  Real.sqrt (N * N') * Real.exp (-E / (2 * kT))

private theorem exp_half_sq (kT E : ℝ) :
    Real.exp (-E / (2 * kT)) ^ 2 = Real.exp (-E / kT) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- The dilute count squared is `N N' e^{-E/kT}`. -/
theorem frenkelDilute_sq {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') :
    frenkelDilute N N' kT E ^ 2 = N * N' * Real.exp (-E / kT) := by
  unfold frenkelDilute
  rw [mul_pow, Real.sq_sqrt (mul_pos hN hN').le, exp_half_sq]

/-- Exact lower bound for the squared stationary count. -/
theorem frenkelPairs_sq_ge {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') :
    frenkelDilute N N' kT E ^ 2 * (1 - frenkelPairs N N' kT E * (1 / N + 1 / N')) ≤
      frenkelPairs N N' kT E ^ 2 := by
  have hMass := frenkelPairs_massAction (kT := kT) (E := E) hN hN'
  have hLeft := frenkelPairs_lt_left (kT := kT) (E := E) hN hN'
  have hRight := frenkelPairs_lt_right (kT := kT) (E := E) hN hN'
  rw [frenkelDilute_sq hN hN']
  generalize frenkelPairs N N' kT E = n at *
  have hq : 0 < Real.exp (-E / kT) := Real.exp_pos _
  have hDen : (N - n) * (N' - n) ≠ 0 := (mul_pos (sub_pos.mpr hLeft) (sub_pos.mpr hRight)).ne'
  rw [div_eq_iff hDen] at hMass
  have hExpand : N * N' * Real.exp (-E / kT) * (1 - n * (1 / N + 1 / N')) =
      Real.exp (-E / kT) * (N * N' - n * (N + N')) := by
    field_simp <;> ring
  rw [hExpand, hMass]
  apply mul_le_mul_of_nonneg_left _ hq.le
  nlinarith [sq_nonneg n]

/-- The exact count is below the dilute one, and the relative error is at most
`n_d (1/N + 1/N')`. -/
theorem frenkelPairs_dilute_error {N N' kT E : ℝ} (hN : 0 < N) (hN' : 0 < N') :
    1 - frenkelDilute N N' kT E * (1 / N + 1 / N') ≤
        frenkelPairs N N' kT E / frenkelDilute N N' kT E ∧
      frenkelPairs N N' kT E / frenkelDilute N N' kT E < 1 := by
  have hSq := frenkelPairs_sq_ge (kT := kT) (E := E) hN hN'
  have hPos := frenkelPairs_pos (kT := kT) (E := E) hN hN'
  have hMass := frenkelPairs_massAction (kT := kT) (E := E) hN hN'
  have hLeft := frenkelPairs_lt_left (kT := kT) (E := E) hN hN'
  have hRight := frenkelPairs_lt_right (kT := kT) (E := E) hN hN'
  have hDiluteSq := frenkelDilute_sq (kT := kT) (E := E) hN hN'
  have hd : 0 < frenkelDilute N N' kT E :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos hN hN')) (Real.exp_pos _)
  generalize frenkelPairs N N' kT E = n at *
  generalize frenkelDilute N N' kT E = d at *
  have hq : 0 < Real.exp (-E / kT) := Real.exp_pos _
  have hDen : (N - n) * (N' - n) ≠ 0 := (mul_pos (sub_pos.mpr hLeft) (sub_pos.mpr hRight)).ne'
  rw [div_eq_iff hDen] at hMass
  have hProd : (N - n) * (N' - n) < N * N' := by nlinarith
  have hSqLt : n ^ 2 < d ^ 2 := by
    rw [hDiluteSq, hMass, mul_comm (N * N')]
    exact mul_lt_mul_of_pos_left hProd hq
  have hLt : n < d := lt_of_pow_lt_pow_left₀ 2 hd.le hSqLt
  have hInv : 0 < 1 / N + 1 / N' := by positivity
  refine ⟨?_, (div_lt_one hd).mpr hLt⟩
  rw [le_div_iff₀ hd]
  have hStep : d ^ 2 * (1 - d * (1 / N + 1 / N')) ≤ d * n := by
    have h1 : d ^ 2 * (1 - d * (1 / N + 1 / N')) ≤ d ^ 2 * (1 - n * (1 / N + 1 / N')) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg d)
      have := mul_le_mul_of_nonneg_right hLt.le hInv.le
      linarith
    have h2 : n ^ 2 ≤ d * n := by nlinarith
    linarith
  have hCancel : d * ((1 - d * (1 / N + 1 / N')) * d) ≤ d * n := by
    calc d * ((1 - d * (1 / N + 1 / N')) * d) = d ^ 2 * (1 - d * (1 / N + 1 / N')) := by ring
      _ ≤ d * n := hStep
  exact le_of_mul_le_mul_left hCancel hd

/-- Equal sublattices: the exact count is `N s/(1+s)` with `s = e^{-E/2kT}`. -/
theorem frenkelPairs_equal_sites {N kT E : ℝ} (hN : 0 < N) :
    frenkelPairs N N kT E =
      N * Real.exp (-E / (2 * kT)) / (1 + Real.exp (-E / (2 * kT))) := by
  have hs : 0 < Real.exp (-E / (2 * kT)) := Real.exp_pos _
  unfold frenkelPairs
  rw [← exp_half_sq]
  generalize Real.exp (-E / (2 * kT)) = s at *
  have hRoot : Real.sqrt ((s ^ 2) ^ 2 * (N - N) ^ 2 + 4 * s ^ 2 * N * N) = 2 * s * N := by
    rw [show (s ^ 2) ^ 2 * (N - N) ^ 2 + 4 * s ^ 2 * N * N = (2 * s * N) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hRoot]
  have hDen₁ : s ^ 2 * (N + N) + 2 * s * N ≠ 0 := by positivity
  have hDen₂ : 1 + s ≠ 0 := by positivity
  rw [div_eq_div_iff hDen₁ hDen₂]
  ring

end Coelestis.DefectsDiffusion
