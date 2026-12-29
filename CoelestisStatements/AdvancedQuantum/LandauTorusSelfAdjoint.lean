import CoelestisStatements.AdvancedQuantum.LandauMagneticTranslation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Hilbert6.Spectral.Unbounded.Spectrum

/-!
# QA-19 · The self-adjoint Landau Hamiltonian on the magnetic torus cell (statement)

**Theory.** On the rectangular magnetic torus `Lx × Ly` (Landau gauge) with integer flux
`e B Lx Ly = 2π ħ N`, `L²` of the cell `(0, Lx] × (0, Ly]` has a Hilbert basis `b (n, j)`,
`n ∈ ℕ`, `j < N`, of Landau level states, and the Landau Hamiltonian is a self-adjoint operator
on `L²(cell)`, diagonal in that basis, that agrees with the differential magnetic Hamiltonian on
smooth magnetic-periodic functions. Its spectrum is `{ħω_c(n + 1/2) : n ∈ ℕ}` and the
`ħω_c(n + 1/2)`-eigenspace is the span of the `N` orthonormal vectors `b (n, j)`.

**Setting.** QA-37/QA-46 conventions: spinless particle of charge `e > 0`, mass `m > 0`, field
`B > 0`, Landau gauge `A = (0, B x)` (`α = 0`), rectangular cell with `Lx, Ly > 0`, boundary
conditions `T_(Lx,0) ψ = ψ`, `T_(0,Ly) ψ = ψ` (`χ ≡ 1`); level spaces
`landauCovariantLevelSpace 0 m e B {(Lx, 0), (0, Ly)} 1 n`. Spectrum in the sense of Hilbert6
(`pmapSpectrum`: `z` is resolvent when `H − z` has a bounded everywhere-defined inverse into the
domain).

**Assumptions.** `m, e, B, Lx, Ly > 0` and integer flux (`hFlux`), all explicit.

**Not covered.** Uniqueness of the self-adjoint extension (stated only through its values on
smooth magnetic-periodic functions), spectral projections as a projection-valued measure, other
gauges, lattices and multipliers.

Catalogue: QA-19.
-/

set_option autoImplicit false

open Complex Constants MeasureTheory Set Filter LinearPMap
open scoped ContDiff Real ComplexConjugate InnerProductSpace
open Hilbert6.Spectral.Unbounded (pmapSpectrum)

namespace Coelestis.AdvancedQuantum

/-- **A Hilbert basis of `L²(cell)` made of torus Landau level states.** For `m, e, B, Lx, Ly > 0`
and integer flux `e B Lx Ly = 2π ħ N`, there is a Hilbert basis `b` of `L²((0, Lx] × (0, Ly])`
indexed by `ℕ × Fin N` such that each `b (n, j)` is the class of a smooth magnetic-periodic state
of Landau level `n`. -/
theorem landau_torus_hilbertBasis_cellL2 {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    ∃ b : HilbertBasis (ℕ × Fin N) ℂ
        (Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly))),
      ∀ i : ℕ × Fin N, ∃ ψ ∈
        landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) i.1,
        (b i : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
          fun p => ψ p.1 p.2 := by
  sorry

/-- **The self-adjoint Landau Hamiltonian on the magnetic torus cell.** For `m, e, B, Lx, Ly > 0`
and integer flux `e B Lx Ly = 2π ħ N`, there are a Hilbert basis `b` of `L²((0, Lx] × (0, Ly])`
whose vector `b (n, j)` is a level-`n` torus state and an operator `H` on `L²(cell)` such that:
`H` is self-adjoint; `f` is in its domain iff `(ħω_c(n + 1/2) ⟨b_(n,j), f⟩)_(n,j)` is square
summable, and then `⟨b_(n,j), H f⟩ = ħω_c(n + 1/2) ⟨b_(n,j), f⟩`; every smooth magnetic-periodic
`ψ` has its class in the domain, with `H [ψ] = [H_diff ψ]` (the differential magnetic
Hamiltonian); the spectrum of `H` is `{ħω_c(n + 1/2) : n ∈ ℕ}`; and the `ħω_c(n + 1/2)`-eigenspace
of `H` is the span of the `N` orthonormal vectors `b (n, j)`. -/
theorem landau_torus_selfAdjoint_hamiltonian {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    ∃ b : HilbertBasis (ℕ × Fin N) ℂ
        (Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly))),
      (∀ i : ℕ × Fin N, ∃ ψ ∈
        landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) i.1,
        (b i : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
          fun p => ψ p.1 p.2) ∧
      ∃ H : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) →ₗ.[ℂ]
          Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)),
        IsSelfAdjoint H ∧
        (∀ f, f ∈ H.domain ↔
          Memℓp (fun i : ℕ × Fin N => (landauLevel m e B i.1 : ℂ) * b.repr f i) 2) ∧
        (∀ (f : H.domain) (i : ℕ × Fin N),
          b.repr (H f) i = (landauLevel m e B i.1 : ℂ) * b.repr f i) ∧
        (∀ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) →
          magneticTranslation 0 e B Lx 0 ψ = ψ → magneticTranslation 0 e B 0 Ly ψ = ψ →
          ∃ (hψ : MemLp (Function.uncurry ψ) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hHψ : MemLp (Function.uncurry (magneticHamiltonian 0 m e B ψ)) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hd : hψ.toLp _ ∈ H.domain), H ⟨_, hd⟩ = hHψ.toLp _) ∧
        pmapSpectrum H = Set.range (fun n : ℕ => (landauLevel m e B n : ℂ)) ∧
        ∀ (n : ℕ) (f : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly))),
          (∃ h : f ∈ H.domain, H ⟨f, h⟩ = (landauLevel m e B n : ℂ) • f) ↔
            f ∈ Submodule.span ℂ (Set.range fun j : Fin N => b (n, j)) := by
  sorry

end Coelestis.AdvancedQuantum
