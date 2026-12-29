import CoelestisStatements.AdvancedQuantum.LandauMagneticTranslation

/-!
# QA-19 · `C²` eigenfunctions on the flux-`N` torus are the smooth Landau states (statement)

**Theory.** On the integer-flux torus the Landau-level eigenfunctions need not be assumed smooth:
every `C²` magnetic-periodic solution of `H ψ = ħ ω_c (n + 1/2) ψ` is one of the smooth states
counted in `AdvancedQuantum.LandauTorusDegeneracy` (so it is `C^∞`), and the `C²` level space
still has dimension `N`.

**Setting.** QA-37/QA-46 conventions: spinless particle of charge `e > 0`, mass `m > 0`, field
`B > 0`, Landau gauge `A = (0, B x)` (`α = 0`), pointwise Hamiltonian `magneticHamiltonian`,
rectangular torus `Lx × Ly` (`Lx, Ly > 0`) with `T_(Lx,0) ψ = ψ` and `T_(0,Ly) ψ = ψ`
(multiplier `χ ≡ 1`).

**Assumptions.** Integer flux `e B Lx Ly = 2π ħ N` (`hFlux`); the eigenfunction is `C²` on `ℝ²`
(`hψ`), satisfies the eigenvalue equation pointwise (`hH`) and both boundary conditions
(`hTx`, `hTy`).

**Not covered.** Weak or distributional eigenfunctions (`L²_loc` with weak derivatives), the
`L²(torus)` Hamiltonian domain and its spectral projections, other gauges, oblique lattices,
nontrivial multipliers `χ`, and the spin Zeeman term.

Catalogue: QA-19.
-/

open Complex Constants
open scoped Real ContDiff

namespace Coelestis.AdvancedQuantum

/-- **`C²` torus eigenfunctions are smooth Landau states.** -/
theorem landau_torus_contDiff_two_mem {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hH : magneticHamiltonian 0 m e B ψ = (landauLevel m e B n : ℂ) • ψ)
    (hTx : magneticTranslation 0 e B Lx 0 ψ = ψ) (hTy : magneticTranslation 0 e B 0 Ly ψ = ψ) :
    ψ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n := by
  sorry

/-- **Automatic smoothness** of `C²` magnetic-periodic Landau eigenfunctions on the torus. -/
theorem landau_torus_contDiff_two_smooth {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hH : magneticHamiltonian 0 m e B ψ = (landauLevel m e B n : ℂ) • ψ)
    (hTx : magneticTranslation 0 e B Lx 0 ψ = ψ) (hTy : magneticTranslation 0 e B 0 Ly ψ = ψ) :
    ContDiff ℝ ∞ (Function.uncurry ψ) := by
  sorry

/-- **Every `C²` Landau level on the flux-`N` torus has `N` states.** -/
theorem landau_torus_contDiff_two_finrank {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) :
    Module.finrank ℂ (Submodule.span ℂ {ψ : ℝ → ℝ → ℂ | ContDiff ℝ 2 (Function.uncurry ψ) ∧
      magneticHamiltonian 0 m e B ψ = (landauLevel m e B n : ℂ) • ψ ∧
      magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ}) = N := by
  sorry

end Coelestis.AdvancedQuantum
