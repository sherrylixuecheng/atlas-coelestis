import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic

/-!
# Electron-only Debye screening over a fixed ion background (PL-02)

Theory: in a plasma whose electrons follow a Boltzmann distribution and whose ions form a
fixed uniform neutralizing background, the linearized Poisson–Boltzmann equation screens a
potential perturbation over the electron Debye length `λ_D² = ε₀ k_B T / (n e²)`.

Setting and sign conventions (one spatial dimension `x`): the elementary charge is `e`, the
electron charge is `-e`, and the electron potential energy is `-e φ`. Electrons have Boltzmann
density `n exp(e φ / (k_B T))`; the ions have the fixed density `n` and charge `+e`. The charge
density is therefore `ρ(φ) = e n - e n exp(e φ / (k_B T))`, and Poisson's equation is
`ε₀ φ'' = -ρ(φ)`. Linearizing `exp y ≈ 1 + y` gives `ρ_lin(φ) = -(n e² / (k_B T)) φ` and
`ε₀ φ'' = -ρ_lin(φ)`, that is `φ'' = φ / λ_D²`.

Assumptions, each an explicit hypothesis: `ε₀ > 0`, `k_B > 0`, `T > 0`, `n > 0`, `e ≠ 0` for
the Debye length and the screened solution; the linearization bound needs only
`|e φ / (k_B T)| ≤ 1`. The screened profile is `φ(x) = φ₀ exp(-|x| / λ)` for `λ > 0`.

Results: the exact linearization error `|ρ(φ) - ρ_lin(φ)| ≤ |e n| (e φ / (k_B T))²` when
`|e φ / (k_B T)| ≤ 1`; the squared electron Debye length; the coefficient identity
`ε₀ (φ / λ_D²) = -ρ_lin(φ)`; the profile `φ₀ exp(-|x| / λ)` has `φ'' = φ / λ²` at every
`x ≠ 0`, hence solves the linearized equation away from the sheet at `x = 0`; and it tends to
`0` as `x → ±∞`.

Proof sketch: `ρ - ρ_lin = -(e n)(exp y - 1 - y)` with `y = e φ / (k_B T)`, and Mathlib's
`|exp y - 1 - y| ≤ y²` for `|y| ≤ 1`. Away from `0` the profile agrees near `x` with
`φ₀ exp(c x)` for `c = ∓ 1/λ`, whose second derivative is `c² φ₀ exp(c x)`.

Not covered: the nonlinear equation and its solutions; the jump of `φ'` at `x = 0` (the
surface charge of the sheet); the three-dimensional Yukawa form (see PL-24); ion response,
several species (PL-02 imported part) and kinetic or degenerate corrections (see MR-18).

Catalogue parent: PL-02. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter Topology

/-- Charge density of a fixed ion background `n` (charge `+e`) and Boltzmann electrons
`n exp(e φ / (k_B T))` (charge `-e`). -/
noncomputable def electronIonChargeDensity (n e kB T φ : ℝ) : ℝ :=
  e * n - e * n * Real.exp (e * φ / (kB * T))

/-- The linearized charge density `-(n e² / (k_B T)) φ`. -/
noncomputable def linearizedElectronChargeDensity (n e kB T φ : ℝ) : ℝ :=
  -(n * e ^ 2 / (kB * T)) * φ

/-- The electron Debye length `√(ε₀ k_B T / (n e²))`. -/
noncomputable def electronDebyeLength (ε0 kB T n e : ℝ) : ℝ :=
  Real.sqrt (ε0 * kB * T / (n * e ^ 2))

/-- The planar screened profile `φ₀ exp(-|x| / λ)` around a charged sheet at `x = 0`. -/
noncomputable def debyeSheetPotential (φ0 lD x : ℝ) : ℝ :=
  φ0 * Real.exp (-|x| / lD)

private lemma hasDerivAt_scaledExp (φ0 c y : ℝ) :
    HasDerivAt (fun z => φ0 * Real.exp (c * z)) (φ0 * (Real.exp (c * y) * c)) y := by
  have hLin : HasDerivAt (fun z : ℝ => c * z) c y := by
    have hScaled := (hasDerivAt_id' y).const_mul c
    rwa [mul_one] at hScaled
  exact hLin.exp.const_mul φ0

private lemma scaledExp_second_deriv (φ0 c x : ℝ) :
    deriv (deriv (fun z => φ0 * Real.exp (c * z))) x = c ^ 2 * (φ0 * Real.exp (c * x)) := by
  have hFirst : deriv (fun z => φ0 * Real.exp (c * z)) =
      fun z => (φ0 * c) * Real.exp (c * z) := by
    funext z
    rw [(hasDerivAt_scaledExp φ0 c z).deriv]
    ring
  rw [hFirst, (hasDerivAt_scaledExp (φ0 * c) c x).deriv]
  ring

private lemma tendsto_sheet_of_abs {l : Filter ℝ} (φ0 lD : ℝ) (hLength : 0 < lD)
    (hAbs : Tendsto (fun x : ℝ => |x|) l atTop) :
    Tendsto (fun x => debyeSheetPotential φ0 lD x) l (𝓝 0) := by
  have hScaled : Tendsto (fun x : ℝ => |x| / lD) l atTop := hAbs.atTop_div_const hLength
  have hArg : Tendsto (fun x : ℝ => -|x| / lD) l atBot :=
    Tendsto.congr (fun x => show -(|x| / lD) = -|x| / lD by ring)
      (tendsto_neg_atTop_atBot.comp hScaled)
  have hMul : Tendsto (fun x => φ0 * Real.exp (-|x| / lD)) l (𝓝 (φ0 * 0)) :=
    (Real.tendsto_exp_atBot.comp hArg).const_mul φ0
  rw [mul_zero] at hMul
  exact hMul

/-- Linearization error of the Boltzmann charge density: for `|e φ / (k_B T)| ≤ 1`, the
nonlinear and linearized charge densities differ by at most `|e n| (e φ / (k_B T))²`. -/
theorem electron_charge_density_linearization_error (n e kB T φ : ℝ)
    (hSmall : |e * φ / (kB * T)| ≤ 1) :
    |electronIonChargeDensity n e kB T φ - linearizedElectronChargeDensity n e kB T φ| ≤
      |e * n| * (e * φ / (kB * T)) ^ 2 := by
  have hKey : electronIonChargeDensity n e kB T φ - linearizedElectronChargeDensity n e kB T φ =
      -(e * n) * (Real.exp (e * φ / (kB * T)) - 1 - e * φ / (kB * T)) := by
    simp only [electronIonChargeDensity, linearizedElectronChargeDensity]
    ring
  rw [hKey, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hSmall) (abs_nonneg _)

/-- The squared electron Debye length is `ε₀ k_B T / (n e²)`, and the length is positive. -/
theorem electronDebyeLength_sq (ε0 kB T n e : ℝ) (hε0 : 0 < ε0) (hkB : 0 < kB) (hT : 0 < T)
    (hn : 0 < n) (he : e ≠ 0) :
    electronDebyeLength ε0 kB T n e ^ 2 = ε0 * kB * T / (n * e ^ 2) ∧
      0 < electronDebyeLength ε0 kB T n e := by
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have hRatio : 0 < ε0 * kB * T / (n * e ^ 2) :=
    div_pos (mul_pos (mul_pos hε0 hkB) hT) (mul_pos hn he2)
  exact ⟨Real.sq_sqrt hRatio.le, Real.sqrt_pos.mpr hRatio⟩

/-- The linearized Poisson equation has the Debye form: `ε₀ (φ / λ_D²) = -ρ_lin(φ)`. -/
theorem electron_linearized_poisson_coefficient (ε0 kB T n e φ : ℝ) (hε0 : 0 < ε0)
    (hkB : 0 < kB) (hT : 0 < T) (hn : 0 < n) (he : e ≠ 0) :
    ε0 * (φ / electronDebyeLength ε0 kB T n e ^ 2) =
      -linearizedElectronChargeDensity n e kB T φ := by
  rw [(electronDebyeLength_sq ε0 kB T n e hε0 hkB hT hn he).1]
  simp only [linearizedElectronChargeDensity]
  field_simp [hε0.ne', hkB.ne', hT.ne', hn.ne', he] <;> ring

/-- Away from the sheet the screened profile satisfies `φ'' = φ / λ²`. -/
theorem debyeSheetPotential_second_deriv (φ0 lD x : ℝ) (hLength : 0 < lD) (hAway : x ≠ 0) :
    deriv (deriv (debyeSheetPotential φ0 lD)) x = debyeSheetPotential φ0 lD x / lD ^ 2 := by
  rcases lt_or_gt_of_ne hAway with hNeg | hPos
  · have hEq : debyeSheetPotential φ0 lD =ᶠ[𝓝 x] fun z => φ0 * Real.exp (1 / lD * z) :=
      eventually_of_mem (Iio_mem_nhds hNeg) fun y hy => by
        show φ0 * Real.exp (-|y| / lD) = φ0 * Real.exp (1 / lD * y)
        rw [abs_of_neg (show y < 0 from hy), show -(-y) / lD = 1 / lD * y by ring]
    rw [hEq.deriv.deriv_eq, scaledExp_second_deriv]
    show (1 / lD) ^ 2 * (φ0 * Real.exp (1 / lD * x)) = φ0 * Real.exp (-|x| / lD) / lD ^ 2
    rw [abs_of_neg hNeg, show -(-x) / lD = 1 / lD * x by ring]
    ring
  · have hEq : debyeSheetPotential φ0 lD =ᶠ[𝓝 x] fun z => φ0 * Real.exp (-1 / lD * z) :=
      eventually_of_mem (Ioi_mem_nhds hPos) fun y hy => by
        show φ0 * Real.exp (-|y| / lD) = φ0 * Real.exp (-1 / lD * y)
        rw [abs_of_pos (show 0 < y from hy), show -y / lD = -1 / lD * y by ring]
    rw [hEq.deriv.deriv_eq, scaledExp_second_deriv]
    show (-1 / lD) ^ 2 * (φ0 * Real.exp (-1 / lD * x)) = φ0 * Real.exp (-|x| / lD) / lD ^ 2
    rw [abs_of_pos hPos, show -x / lD = -1 / lD * x by ring]
    ring

/-- The screened profile built on the electron Debye length solves the linearized
Poisson–Boltzmann equation `ε₀ φ'' = -ρ_lin(φ)` at every `x ≠ 0`. -/
theorem electron_debye_sheet_solves_linearized (ε0 kB T n e φ0 x : ℝ) (hε0 : 0 < ε0)
    (hkB : 0 < kB) (hT : 0 < T) (hn : 0 < n) (he : e ≠ 0) (hAway : x ≠ 0) :
    ε0 * deriv (deriv (debyeSheetPotential φ0 (electronDebyeLength ε0 kB T n e))) x =
      -linearizedElectronChargeDensity n e kB T
        (debyeSheetPotential φ0 (electronDebyeLength ε0 kB T n e) x) := by
  rw [debyeSheetPotential_second_deriv φ0 _ x
    (electronDebyeLength_sq ε0 kB T n e hε0 hkB hT hn he).2 hAway]
  exact electron_linearized_poisson_coefficient ε0 kB T n e _ hε0 hkB hT hn he

/-- The screened profile decays on both sides of the sheet. -/
theorem debyeSheetPotential_decay (φ0 lD : ℝ) (hLength : 0 < lD) :
    Tendsto (fun x => debyeSheetPotential φ0 lD x) atTop (𝓝 0) ∧
      Tendsto (fun x => debyeSheetPotential φ0 lD x) atBot (𝓝 0) := by
  exact ⟨tendsto_sheet_of_abs φ0 lD hLength tendsto_abs_atTop_atTop,
    tendsto_sheet_of_abs φ0 lD hLength tendsto_abs_atBot_atTop⟩

end Coelestis.Plasma
