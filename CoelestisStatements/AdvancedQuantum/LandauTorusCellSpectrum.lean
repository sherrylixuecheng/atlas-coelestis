import CoelestisStatements.AdvancedQuantum.LandauMagneticTranslation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# QA-19 · Landau levels on the `L²` torus cell: symmetry, orthogonality, no other energies (statement)

**Theory.** On the rectangular magnetic torus `Lx × Ly` (Landau gauge), with the `L²` pairing of
the fundamental cell `⟨u, g⟩ = ∫_{(0,Lx]×(0,Ly]} conj u · g`:

* the magnetic Hamiltonian `H = (Πₓ² + Π_y²)/(2m)` is symmetric on smooth magnetic-periodic
  functions, `⟨u, H g⟩ = ⟨H u, g⟩`;
* torus states of distinct Landau levels are orthogonal;
* the Landau levels are the only energies: a nonzero smooth magnetic-periodic solution of
  `H ψ = E ψ`, `E ∈ ℂ`, has `E = ħω_c(n + 1/2)` for some `n` and lies in that level's torus space.

**Setting.** QA-37/QA-46 conventions: spinless particle of charge `e > 0`, mass `m > 0`, field
`B > 0`, Landau gauge `A = (0, B x)` (`α = 0`), rectangular cell with `Lx, Ly > 0`, boundary
conditions `T_(Lx,0) ψ = ψ`, `T_(0,Ly) ψ = ψ` (`χ ≡ 1`). No flux quantization is assumed (without it
the torus spaces are zero; with integer flux `N` they have dimension `N`, QA-19.44).

**Assumptions.** Wave functions are `C^∞` on `ℝ²`; `H` acts pointwise. The symmetry needs no sign
condition on `m, e, B`.

**Not covered.** Completeness in `L²(cell)`: that the torus level states of all `n` span a dense
subspace of the magnetic-periodic `L²` functions (equivalently, a self-adjoint torus Hamiltonian
with pure point spectrum `{ħω_c(n + 1/2)}`, each of multiplicity `N`). Domains, closures and
spectral projections are not formalized; eigenfunctions are smooth.

Catalogue: QA-19.
-/

open Complex Constants MeasureTheory Set
open scoped ContDiff ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- **`H` is symmetric on the `L²` torus cell.** -/
theorem landau_torus_hamiltonian_symmetric {m e B Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {u g : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hTux : magneticTranslation 0 e B Lx 0 u = u) (hTuy : magneticTranslation 0 e B 0 Ly u = u)
    (hTgx : magneticTranslation 0 e B Lx 0 g = g) (hTgy : magneticTranslation 0 e B 0 Ly g = g) :
    ∫ p in Ioc 0 Lx ×ˢ Ioc 0 Ly, conj (u p.1 p.2) * magneticHamiltonian 0 m e B g p.1 p.2 =
      ∫ p in Ioc 0 Lx ×ˢ Ioc 0 Ly, conj (magneticHamiltonian 0 m e B u p.1 p.2) * g p.1 p.2 := by
  sorry

/-- **Distinct Landau levels are orthogonal in `L²` of the torus cell.** -/
theorem landau_torus_levels_orthogonal {m e B Lx Ly : ℝ} (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly) {n n' : ℕ} (hnn : n ≠ n')
    {ψ φ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n)
    (hφ : φ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n') :
    ∫ p in Ioc 0 Lx ×ˢ Ioc 0 Ly, conj (ψ p.1 p.2) * φ p.1 p.2 = 0 := by
  sorry

/-- **The Landau levels are the only energies on the torus.** -/
theorem landau_torus_eigenvalue_mem_level {m e B Lx Ly : ℝ} (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly) {E : ℂ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ))
    (hTx : magneticTranslation 0 e B Lx 0 ψ = ψ) (hTy : magneticTranslation 0 e B 0 Ly ψ = ψ)
    (hne : ψ ≠ 0) (hH : magneticHamiltonian 0 m e B ψ = E • ψ) :
    ∃ n : ℕ, E = landauLevel m e B n ∧
      ψ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n := by
  sorry

end Coelestis.AdvancedQuantum
