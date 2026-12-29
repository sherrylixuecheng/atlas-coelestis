import CoelestisStatements.AdvancedQuantum.LandauMagneticTranslation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# QA-19 · The Landau levels are complete on the magnetic torus (continuous functions) (statement)

**Theory.** On the rectangular magnetic torus `Lx × Ly` (Landau gauge) with integer flux, the torus
states of all Landau levels together are complete: a continuous magnetic-periodic function whose
`L²(cell)` pairing `∫_{(0,Lx]×(0,Ly]} conj ψ · f` with every state `ψ` of every level vanishes is
zero.

**Setting.** QA-37/QA-46 conventions: spinless particle of charge `e > 0`, mass `m > 0`, field
`B > 0`, Landau gauge `A = (0, B x)` (`α = 0`), rectangular cell with `Lx, Ly > 0`, integer flux
`e B Lx Ly = 2π ħ N`, boundary conditions `T_(Lx,0) f = f`, `T_(0,Ly) f = f` (`χ ≡ 1`). The level
spaces are `landauCovariantLevelSpace 0 m e B {(Lx, 0), (0, Ly)} 1 n` (smooth states, dimension
`N`, QA-19.44).

**Assumptions.** The tested function `f : ℝ → ℝ → ℂ` is continuous on `ℝ²` and magnetic-periodic;
no smoothness or decay is assumed.

**Not covered.** `L²` statements proper: density of continuous magnetic-periodic functions in
`L²(cell)`, the self-adjoint torus Hamiltonian, spectral projections and the resolution of the
identity. Other gauges, lattices and multipliers.

Catalogue: QA-19.
-/

set_option autoImplicit false

open Complex Constants MeasureTheory Set
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- **The Landau levels span `L²` of the torus** (continuous version). For `m, e, B, Lx, Ly > 0`
and integer flux `e B Lx Ly = 2π ħ N`, a continuous function on the plane that is
magnetic-periodic (`T_(Lx,0) f = f`, `T_(0,Ly) f = f`, Landau gauge) and whose cell pairing with
every state of every Landau level vanishes is zero. -/
theorem landau_torus_levels_complete {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) {f : ℝ → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f)) (hTx : magneticTranslation 0 e B Lx 0 f = f)
    (hTy : magneticTranslation 0 e B 0 Ly f = f)
    (hOrth : ∀ n : ℕ, ∀ ψ ∈
      landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n,
      ∫ p in Ioc 0 Lx ×ˢ Ioc 0 Ly, conj (ψ p.1 p.2) * f p.1 p.2 = 0) :
    f = 0 := by
  sorry

end Coelestis.AdvancedQuantum
