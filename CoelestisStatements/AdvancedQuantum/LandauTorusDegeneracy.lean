import CoelestisStatements.AdvancedQuantum.LandauMagneticTranslation

/-!
# QA-19 · Degeneracy of every Landau level on the flux-`N` torus (statement)

**Theory.** Landau levels on a torus: with an integer number `N` of flux quanta through the torus,
every Landau level has exactly `N` states, i.e. `e B / h` states per unit area.

**Setting.** QA-37/QA-46 conventions (`CoelestisStatements.AdvancedQuantum.LandauMagneticTranslation`):
spinless particle of charge `e > 0`, mass `m > 0`, uniform field `B > 0`, Landau gauge
`A = (0, B x)` (`α = 0`). The torus is the rectangle `Lx × Ly` (`Lx, Ly > 0`) with the
magnetic-periodic boundary conditions `T_(Lx,0) ψ = ψ` and `T_(0,Ly) ψ = ψ` (lattice
`{(Lx, 0), (0, Ly)}`, multiplier `χ ≡ 1`). The level-`n` state space is
`landauCovariantLevelSpace 0 m e B {(Lx, 0), (0, Ly)} 1 n`: the `C^∞` solutions on the plane of
`H ψ = ħ ω_c (n + 1/2) ψ` obeying both boundary conditions.

**Assumptions.** Integer flux `e B Lx Ly = 2π ħ N` (`hFlux`), which is the condition for the
magnetic translations of the two periods to commute.

**Not covered.** The `L²(torus)` Hilbert space, self-adjointness of the torus Hamiltonian and its
spectral projections (the count is of smooth eigenfunctions), other gauges, oblique lattices,
nontrivial multipliers `χ`, and the spin Zeeman term.

Catalogue: QA-19.
-/

open Complex Constants
open scoped Real

namespace Coelestis.AdvancedQuantum

/-- **Lowest Landau level on the flux-`N` torus** has dimension `N`. -/
theorem landau_torus_lowest_finrank {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    Module.finrank ℂ
      (landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) 0) = N := by
  sorry

/-- **Every Landau level on the flux-`N` torus has `N` states.** -/
theorem landau_torus_level_finrank {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) :
    Module.finrank ℂ
      (landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n) = N := by
  sorry

/-- **Landau degeneracy `e B / h` per unit area** on the integer-flux torus, for every level. -/
theorem landau_torus_degeneracy {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) (n : ℕ) :
    (Module.finrank ℂ
      (landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n) : ℝ) /
        (Lx * Ly) = e * B / (2 * π * (ℏ : ℝ)) := by
  sorry

end Coelestis.AdvancedQuantum
