import CoelestisStatements.AdvancedQuantum.LandauMagneticTranslation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# QA-19 · Coefficient-wise weak eigenfunctions on the flux-`N` torus (statement)

**Theory.** On the integer-flux torus, a `C¹` magnetic-periodic function whose `y`-Fourier
coefficients solve the level-`n` Weber equation in the sense of distributions is one of the smooth
Landau states counted in `AdvancedQuantum.LandauTorusDegeneracy`; the span of such weak states has
dimension `N`.

**Setting.** QA-37/QA-46 conventions: spinless particle of charge `e > 0`, mass `m > 0`, field
`B > 0`, Landau gauge `A = (0, B x)` (`α = 0`), rectangular torus `Lx × Ly` with
`T_(Lx,0) ψ = ψ`, `T_(0,Ly) ψ = ψ` (`χ ≡ 1`), integer flux `e B Lx Ly = 2π ħ N`.

**Assumptions.** `ψ` is `C¹` on `ℝ²` (`hψ`); both boundary conditions (`hTx`, `hTy`); for every
`k : ℤ` the coefficient `c_k(x) = ∫₀^{Ly} e^{−i (2πk/Ly) t} ψ(x, t) dt` satisfies
`∫ c_k φ'' = ∫ φ Q_k c_k`, `Q_k(x) = ((ħ·2πk/Ly − e B x)² − 2 m E_n)/ħ²`,
`E_n = ħ ω_c (n + 1/2)`, for every real `C^∞` `φ` with compact support (`hweak`).

**Not covered.** `ψ ∈ L²_loc(ℝ²)` with weak derivatives; `H ψ = E ψ` in `𝒟'(ℝ²)`; the
`L²(torus)` Hamiltonian and its spectral projections; other gauges, lattices, multipliers.

Catalogue: QA-19.
-/

open Complex Constants MeasureTheory
open scoped Real ContDiff

namespace Coelestis.AdvancedQuantum

/-- **Coefficient-wise weak torus eigenfunctions are smooth Landau states.** -/
theorem landau_torus_weak_coeff_mem {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hTx : magneticTranslation 0 e B Lx 0 ψ = ψ) (hTy : magneticTranslation 0 e B 0 Ly ψ = ψ)
    (hweak : ∀ k : ℤ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) *
          ∫ t in (0:ℝ)..Ly, cexp (-(I * ((2 * π * k / Ly * t : ℝ) : ℂ))) * ψ x t =
        ∫ x, (φ x : ℂ) *
          (((((ℏ : ℝ) : ℂ) * ((2 * π * k / Ly : ℝ) : ℂ) - ((e * B * x : ℝ) : ℂ)) ^ 2 -
              2 * (m : ℂ) * (landauLevel m e B n : ℂ)) / ((ℏ : ℝ) : ℂ) ^ 2 *
            ∫ t in (0:ℝ)..Ly, cexp (-(I * ((2 * π * k / Ly * t : ℝ) : ℂ))) * ψ x t)) :
    ψ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n := by
  sorry

/-- **Every coefficient-wise weak Landau level on the flux-`N` torus has `N` states.** -/
theorem landau_torus_weak_coeff_finrank {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) :
    Module.finrank ℂ (Submodule.span ℂ {ψ : ℝ → ℝ → ℂ | ContDiff ℝ 1 (Function.uncurry ψ) ∧
      magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ ∧
      ∀ k : ℤ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) *
            ∫ t in (0:ℝ)..Ly, cexp (-(I * ((2 * π * k / Ly * t : ℝ) : ℂ))) * ψ x t =
          ∫ x, (φ x : ℂ) *
            (((((ℏ : ℝ) : ℂ) * ((2 * π * k / Ly : ℝ) : ℂ) - ((e * B * x : ℝ) : ℂ)) ^ 2 -
                2 * (m : ℂ) * (landauLevel m e B n : ℂ)) / ((ℏ : ℝ) : ℂ) ^ 2 *
              ∫ t in (0:ℝ)..Ly, cexp (-(I * ((2 * π * k / Ly * t : ℝ) : ℂ))) * ψ x t)}) = N := by
  sorry

end Coelestis.AdvancedQuantum
