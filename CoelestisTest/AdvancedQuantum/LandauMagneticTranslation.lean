import Coelestis.AdvancedQuantum.LandauMagneticTranslation

/-!
# Tests for magnetic translations and magnetic-periodic Landau eigenspaces (toward QA-19)

1. **The hypotheses can hold together**: `m = e = B = 1`; the translated symmetric-gauge
   Gaussian `T_{(a,b)} ψ₀` is a nonzero element of the lowest smooth eigenspace; the Landau-gauge
   states `ψ_{n,k}` are covariant under `T_{(0,b)}` with multiplier `e^{−ikb}`.
2. **Known answers**: the zero translation acts trivially; in the Landau gauge `T_{(0,b)}` is the
   plain shift along `y`; the symmetric-gauge phase is `(eB/2ħ)(a y − b x)`; the explicit form of
   `T_{(a,b)} ψ₀`; `T_{(1,0)} T_{(0,1)} = e^{ieB/ħ} T_{(0,1)} T_{(1,0)}`.
3. **The theorems applied**: magnetic-periodic states of levels 0 and 3 have equal rank.
-/

open Complex Constants
open scoped ContDiff

namespace Coelestis.AdvancedQuantum.Test

open Coelestis.AdvancedQuantum

/-- The zero translation acts trivially, in every gauge. -/
example (α e B : ℝ) (ψ : ℝ → ℝ → ℂ) : magneticTranslation α e B 0 0 ψ = ψ := by
  funext x y
  simp [magneticTranslation, magneticPhase]

/-- Landau gauge `α = 0`: the translation along `y` carries no phase. -/
example (e B b : ℝ) (ψ : ℝ → ℝ → ℂ) (x y : ℝ) :
    magneticTranslation 0 e B 0 b ψ x y = ψ x (y - b) := by
  simp [magneticTranslation, magneticPhase]

/-- Symmetric gauge `α = 1/2`: the phase is `(eB/2ħ)(a y − b x)`. -/
example (e B a b x y : ℝ) :
    magneticPhase (1 / 2) e B a b x y = e * B / (2 * (ℏ : ℝ)) * (a * y - b * x) := by
  have hℏ : (ℏ : ℝ) ≠ 0 := ℏ_pos.ne'
  simp only [magneticPhase]
  field_simp
  ring

/-- Explicit form of the translated Gaussian `T_{(a,b)} ψ₀` in the symmetric gauge. -/
private lemma magneticTranslation_gaussian (e B a b x y : ℝ) :
    magneticTranslation (1 / 2) e B a b (lowestLevelState e B 0) x y =
      exp (I * ((e * B / (2 * (ℏ : ℝ)) * (a * y - b * x) : ℝ) : ℂ)) *
        (Real.exp (-(e * B / (4 * (ℏ : ℝ))) * ((x - a) ^ 2 + (y - b) ^ 2)) : ℂ) := by
  have hℏ : (ℏ : ℝ) ≠ 0 := ℏ_pos.ne'
  have hPhase : magneticPhase (1 / 2) e B a b x y = e * B / (2 * (ℏ : ℝ)) * (a * y - b * x) := by
    simp only [magneticPhase]
    field_simp
    ring
  simp only [magneticTranslation, lowestLevelState, pow_zero, one_mul, hPhase]

/-- The translated Gaussian lies in the lowest smooth eigenspace (`m = e = B = 1`). -/
example (a b : ℝ) :
    magneticTranslation (1 / 2) 1 1 a b (lowestLevelState 1 1 0) ∈
      landauLevelSpace (1 / 2) 1 1 1 0 :=
  magneticTranslation_mem_landauLevelSpace
    (lowestLevelState_mem_landauLevelSpace one_pos one_pos 0) a b

/-- The translated Gaussian is nonzero: its value at `(a, b)` has modulus `1`. -/
example (a b : ℝ) : magneticTranslation (1 / 2) 1 1 a b (lowestLevelState 1 1 0) ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h a) b
  rw [magneticTranslation_gaussian] at h0
  simp only [sub_self, Pi.zero_apply] at h0
  have hE : exp (I * ((1 * 1 / (2 * (ℏ : ℝ)) * (a * b - b * a) : ℝ) : ℂ)) ≠ 0 := exp_ne_zero _
  have hG : ((Real.exp (-(1 * 1 / (4 * (ℏ : ℝ))) * ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  exact mul_ne_zero hE hG h0

/-- Landau gauge: `T_{(0,b)} ψ_{n,k} = e^{−ikb} ψ_{n,k}`, so `ψ_{n,k}` is covariant under
translations along `y`; magnetic-periodic (`χ ≡ 1`) when `k b ∈ 2πℤ`. -/
example (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) (n : ℕ) (k b : ℝ) :
    magneticTranslation 0 e B 0 b (landauState m e B hMass hCharge hField n k) =
      exp (-(I * k * b)) • landauState m e B hMass hCharge hField n k := by
  funext x y
  simp only [magneticTranslation, magneticPhase, landauState, Pi.smul_apply, smul_eq_mul]
  simp only [sub_zero, mul_zero, zero_mul, sub_self, ofReal_zero, Complex.exp_zero, one_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Known answer of the translation algebra: `T_{(1,0)} T_{(0,1)} = e^{ieB/ħ} T_{(0,1)} T_{(1,0)}`
(flux `B` through the unit square). -/
example (α e B : ℝ) (ψ : ℝ → ℝ → ℂ) :
    magneticTranslation α e B 1 0 (magneticTranslation α e B 0 1 ψ) =
      exp (I * ((e * B / (ℏ : ℝ) : ℝ) : ℂ)) •
        magneticTranslation α e B 0 1 (magneticTranslation α e B 1 0 ψ) := by
  rw [magneticTranslation_commute]
  norm_num

/-- The zero function is a (trivial) magnetic-periodic state of every level. -/
example (n : ℕ) :
    (0 : ℝ → ℝ → ℂ) ∈ landauCovariantLevelSpace (1 / 2) 1 1 1 {(1, 0), (0, 1)} (fun _ => 1) n :=
  Submodule.zero_mem _

/-- Levels 0 and 3 have the same rank of magnetic-periodic states (unit-square translations,
`χ ≡ 1`, symmetric gauge, `m = e = B = 1`). -/
example :
    Module.rank ℂ (landauCovariantLevelSpace (1 / 2) 1 1 1 {(1, 0), (0, 1)} (fun _ => 1) 3) =
      Module.rank ℂ (landauCovariantLevelSpace (1 / 2) 1 1 1 {(1, 0), (0, 1)} (fun _ => 1) 0) :=
  rank_landauCovariantLevelSpace one_pos one_pos one_pos 3

end Coelestis.AdvancedQuantum.Test
