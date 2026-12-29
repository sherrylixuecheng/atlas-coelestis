import CoelestisStatements.AdvancedQuantum.LandauMagneticTranslation
import Mathlib.MeasureTheory.Function.L2Space

/-!
# QA-19 · The Landau levels form a complete system in `L²` of the magnetic torus cell (statement)

**Theory.** On the rectangular magnetic torus `Lx × Ly` (Landau gauge) with integer flux, the torus
states of all Landau levels together are complete in `L²(cell)`: a square-integrable function on
the cell `(0, Lx] × (0, Ly]` orthogonal (cell pairing `∫_cell conj ψ · f`) to every state of every
level is zero almost everywhere; equivalently their `L²(cell)` classes span a dense subspace.

**Setting.** QA-37/QA-46 conventions: spinless particle of charge `e > 0`, mass `m > 0`, field
`B > 0`, Landau gauge `A = (0, B x)` (`α = 0`), rectangular cell with `Lx, Ly > 0`, integer flux
`e B Lx Ly = 2π ħ N`, boundary conditions `T_(Lx,0) ψ = ψ`, `T_(0,Ly) ψ = ψ` (`χ ≡ 1`) for the
level states, which are the smooth spaces `landauCovariantLevelSpace 0 m e B {(Lx, 0), (0, Ly)} 1 n`.

**Assumptions.** The tested function is only in `L²(cell)` (no continuity, no boundary
condition: every `L²(cell)` class extends uniquely to a magnetic-periodic one).

**Not covered.** The self-adjoint torus Hamiltonian, its domain and spectral projections. Other
gauges, lattices and multipliers.

Catalogue: QA-19.
-/

set_option autoImplicit false

open Complex Constants MeasureTheory Set
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- **The Landau levels are complete in `L²` of the torus cell.** For `m, e, B, Lx, Ly > 0` and
integer flux `e B Lx Ly = 2π ħ N`, a function that is square integrable on the cell
`(0, Lx] × (0, Ly]` and whose cell pairing with every state of every Landau level on the torus
(Landau gauge, `T_(Lx,0) ψ = ψ`, `T_(0,Ly) ψ = ψ`) vanishes is zero almost everywhere on the
cell. -/
theorem landau_torus_levels_complete_cellL2 {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) {f : ℝ → ℝ → ℂ}
    (hf : MemLp (Function.uncurry f) 2
      ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
    (hOrth : ∀ n : ℕ, ∀ ψ ∈
      landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n,
      ∫ p in Ioc 0 Lx ×ˢ Ioc 0 Ly, conj (ψ p.1 p.2) * f p.1 p.2 = 0) :
    Function.uncurry f =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)] 0 := by
  sorry

/-- **The Landau level states span a dense subspace of `L²` of the torus cell.** Under the
hypotheses of `landau_torus_levels_complete_cellL2`, the `L²(cell)` classes of the torus states
of all Landau levels span a dense subspace of `L²((0, Lx] × (0, Ly])`. -/
theorem landau_torus_levels_dense_cellL2 {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    (Submodule.span ℂ {g : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) |
      ∃ n : ℕ, ∃ ψ ∈
        landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n,
        (g : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
          fun p => ψ p.1 p.2}).topologicalClosure = ⊤ := by
  sorry

end Coelestis.AdvancedQuantum
