import CoelestisStatements.AdvancedQuantum.LandauMagneticTranslation
import CoelestisStatements.AdvancedQuantum.LandauPlanarBasis
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Hilbert6.Spectral.Unbounded.Spectrum

/-!
# QA-19 · Essential self-adjointness and spectral projections of the torus Landau Hamiltonian (statement)

**Theory.** On the rectangular magnetic torus `Lx × Ly` (Landau gauge) with integer flux
`e B Lx Ly = 2π ħ N`, the differential Landau Hamiltonian `H₀` on the classes in
`L²((0, Lx] × (0, Ly])` of the smooth magnetic-periodic functions is symmetric and essentially
self-adjoint; its closure is its unique self-adjoint extension, equals the closure of the operator
diagonal in every Hilbert basis of level states (`diagonalOperator`, eigenvalues `ħω_c(n + 1/2)`),
and has spectrum `{ħω_c(n + 1/2)}`. Its level-`n` spectral projections `Pₙ` are bounded, mutually
orthogonal orthogonal projections onto the level-`n` eigenspaces, `∑ₙ Pₙ = 1` strongly and
`H f = ∑ₙ ħω_c(n + 1/2) Pₙ f` on the domain.

**Setting.** QA-37/QA-46 conventions: spinless particle of charge `e > 0`, mass `m > 0`, field
`B > 0`, Landau gauge `A = (0, B x)` (`α = 0`), rectangular cell with `Lx, Ly > 0`, boundary
conditions `T_(Lx,0) ψ = ψ`, `T_(0,Ly) ψ = ψ` (`χ ≡ 1`). `H₀` is given by its domain (classes a.e.
equal on the cell to smooth magnetic-periodic functions) and its action (`[ψ] ↦ [Hψ]`); these two
clauses determine it. Spectrum in the sense of Hilbert6 (`pmapSpectrum`).

**Assumptions.** `m, e, B, Lx, Ly > 0` and integer flux (`hFlux`), all explicit.

**Not covered.** A projection-valued measure on the Borel sets of `ℝ` and the functional calculus;
other gauges, lattices and multipliers.

Catalogue: QA-19.
-/

set_option autoImplicit false

open Complex Constants MeasureTheory Set Filter LinearPMap
open scoped ContDiff Real ComplexConjugate InnerProductSpace
open Hilbert6.Spectral.Unbounded (pmapSpectrum)

namespace Coelestis.AdvancedQuantum

/-- **Essential self-adjointness of the torus Landau Hamiltonian.** For `m, e, B, Lx, Ly > 0` and
integer flux `e B Lx Ly = 2π ħ N`, let `H₀` be the differential magnetic Hamiltonian on the classes
in `L²((0, Lx] × (0, Ly])` of the smooth magnetic-periodic functions (domain and action are the
first two clauses, which determine `H₀`). Then `H₀` is symmetric and essentially self-adjoint:
its closure is self-adjoint and is the only self-adjoint extension of `H₀`. For every Hilbert basis
`b` of `L²(cell)` whose vector `b (n, j)` is a level-`n` state, the closure equals the closure of
the operator diagonal in `b` with eigenvalues `ħω_c(n + 1/2)`, so its domain is
`{f : (ħω_c(n + 1/2) ⟨b_(n,j), f⟩) ∈ ℓ²}` and it acts diagonally in `b`. Its spectrum is
`{ħω_c(n + 1/2) : n ∈ ℕ}`. -/
theorem landau_torus_hamiltonian_essentiallySelfAdjoint {m e B Lx Ly : ℝ} {N : ℕ}
    (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    ∃ H₀ : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) →ₗ.[ℂ]
          Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)),
      (∀ f, f ∈ H₀.domain ↔ ∃ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) ∧
        magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ ∧
        (f : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
          fun p => ψ p.1 p.2) ∧
      (∀ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) →
          magneticTranslation 0 e B Lx 0 ψ = ψ → magneticTranslation 0 e B 0 Ly ψ = ψ →
          ∃ (hψ : MemLp (Function.uncurry ψ) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hHψ : MemLp (Function.uncurry (magneticHamiltonian 0 m e B ψ)) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hd : hψ.toLp _ ∈ H₀.domain), H₀ ⟨_, hd⟩ = hHψ.toLp _) ∧
      (∀ f g : H₀.domain, ⟪H₀ f, (g : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict
          (Ioc 0 Lx ×ˢ Ioc 0 Ly)))⟫_ℂ = ⟪(f : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict
          (Ioc 0 Lx ×ˢ Ioc 0 Ly))), H₀ g⟫_ℂ) ∧
      IsSelfAdjoint H₀.closure ∧
      (∀ H' : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) →ₗ.[ℂ]
          Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)),
        H₀ ≤ H' → IsSelfAdjoint H' → H' = H₀.closure) ∧
      (∀ b : HilbertBasis (ℕ × Fin N) ℂ
          (Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly))),
        (∀ i : ℕ × Fin N, ∃ ψ ∈
          landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) i.1,
          (b i : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
            fun p => ψ p.1 p.2) →
        H₀.closure = (diagonalOperator b (fun i => landauLevel m e B i.1)).closure ∧
        (∀ f, f ∈ H₀.closure.domain ↔
          Memℓp (fun i : ℕ × Fin N => (landauLevel m e B i.1 : ℂ) * b.repr f i) 2) ∧
        ∀ (f : H₀.closure.domain) (i : ℕ × Fin N),
          b.repr (H₀.closure f) i = (landauLevel m e B i.1 : ℂ) * b.repr f i) ∧
      pmapSpectrum H₀.closure = Set.range (fun n : ℕ => (landauLevel m e B n : ℂ)) := by
  sorry

/-- **Spectral projections of the torus Landau Hamiltonian.** With `H₀` the differential magnetic
Hamiltonian on the smooth magnetic-periodic classes in `L²((0, Lx] × (0, Ly])` (as in
`landau_torus_hamiltonian_essentiallySelfAdjoint`) and `H = closure H₀`, there are bounded
operators `Pₙ` (`n ∈ ℕ`) that are orthogonal projections (`Pₙ² = Pₙ`, `Pₙ` symmetric), mutually
orthogonal (`Pₙ Pₙ' = 0` for `n ≠ n'`), whose fixed vectors are exactly the
`ħω_c(n + 1/2)`-eigenvectors of `H`, with `∑ₙ Pₙ f = f` for every `f` and
`H f = ∑ₙ ħω_c(n + 1/2) Pₙ f` for every `f` in the domain of `H`. -/
theorem landau_torus_spectral_projections {m e B Lx Ly : ℝ} {N : ℕ}
    (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    ∃ H₀ : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) →ₗ.[ℂ]
          Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)),
      (∀ f, f ∈ H₀.domain ↔ ∃ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) ∧
        magneticTranslation 0 e B Lx 0 ψ = ψ ∧ magneticTranslation 0 e B 0 Ly ψ = ψ ∧
        (f : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)]
          fun p => ψ p.1 p.2) ∧
      (∀ ψ : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry ψ) →
          magneticTranslation 0 e B Lx 0 ψ = ψ → magneticTranslation 0 e B 0 Ly ψ = ψ →
          ∃ (hψ : MemLp (Function.uncurry ψ) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hHψ : MemLp (Function.uncurry (magneticHamiltonian 0 m e B ψ)) 2
              ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)))
            (hd : hψ.toLp _ ∈ H₀.domain), H₀ ⟨_, hd⟩ = hHψ.toLp _) ∧
      IsSelfAdjoint H₀.closure ∧
      ∃ P : ℕ → Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)) →L[ℂ]
          Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (Ioc 0 Lx ×ˢ Ioc 0 Ly)),
        (∀ n f, P n (P n f) = P n f) ∧
        (∀ n f g, ⟪P n f, g⟫_ℂ = ⟪f, P n g⟫_ℂ) ∧
        (∀ n n', n ≠ n' → ∀ f, P n (P n' f) = 0) ∧
        (∀ n f, P n f = f ↔
          ∃ h : f ∈ H₀.closure.domain, H₀.closure ⟨f, h⟩ = (landauLevel m e B n : ℂ) • f) ∧
        (∀ f, HasSum (fun n => P n f) f) ∧
        ∀ f : H₀.closure.domain,
          HasSum (fun n => (landauLevel m e B n : ℂ) • P n f) (H₀.closure f) := by
  sorry

end Coelestis.AdvancedQuantum
