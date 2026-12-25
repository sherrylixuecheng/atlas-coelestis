import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusL2
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import CoelestisShared.ParticlePhysics.AxialAnomalyTorusL2Space

/-!
# The completion of the magnetic-torus spinors is `L²` of the fundamental cell (PP-10)

Theory: the smooth magnetic-torus spinors `TorusL2 K Lₓ L_y` (from `AxialAnomalyTorusL2`) form a
pre-Hilbert space for the cell inner product `⟪ψ, φ⟫ = ∫_{[0,Lₓ]×[0,L_y]} (ψ̄₊φ₊ + ψ̄₋φ₋)`. Its
completion is the Hilbert space `L²(T²)²` of square-integrable spinor fields: restriction to the
fundamental cell extends to an isometric isomorphism of the completion onto
`L²([0,Lₓ]×[0,L_y])²`.

Setting and assumptions.
* `Lₓ, L_y > 0` (as `Fact` instances, as in `AxialAnomalyTorusL2`).
* Flux quantization `K Lₓ L_y = 2πN` with `N ∈ ℤ`, needed for surjectivity only: without it
  there are no nonzero magnetic-torus functions at all.
* `CellL2 Lₓ L_y` is the `L²` direct sum of two copies of `L²(cell)` (Lebesgue measure).

Results.
* `cellEmbed`: restriction to the cell, a linear isometry `TorusL2 → CellL2`
  (`cellEmbed_coeFn` identifies its components).
* `cellEmbedCompletion`: its extension to the completion.
* `cellEmbedCompletion_surjective`: under flux quantization the extension is onto, so the
  completion of the smooth spinors is all of `L²(cell)²`.

Proof sketch for surjectivity. The range of an isometry from a complete space is closed, so it
suffices that the smooth spinors are dense. Given `F ∈ L²(cell)` and `ε > 0`:
1. approximate the zero extension of `F` in `L²(ℝ²)` by a smooth `g`
   (`MemLp.exist_eLpNorm_sub_le`);
2. multiply by a smooth cutoff `χ ∈ [0, 1]` built from `Real.smoothTransition`, equal to `1` on
   the inner box `[2δ, Lₓ−2δ]×[2δ, L_y−2δ]` and vanishing outside `(δ, Lₓ−δ)×(δ, L_y−δ)`; the
   error is at most `‖g − F‖ + ‖F·1_{outside the inner box}‖`, and the second term is small by
   absolute continuity of the integral (`MemLp.eLpNorm_indicator_le`), since the boundary layer
   has area at most `4δ(Lₓ+L_y)`;
3. periodize magnetically: `ψ(x, y) = ∑ᶠ (m, n), e^{iKmLₓy} h(x − mLₓ, y − nL_y)`. The family
   is locally finite, so `ψ` is smooth; `ψ(x+Lₓ, y) = e^{iKLₓy}ψ(x, y)` by reindexing `m`;
   `ψ(x, y+L_y) = ψ(x, y)` by reindexing `n` and `e^{iKmLₓL_y} = e^{2πimN} = 1`; on the closed cell
   only the `(0, 0)` term is nonzero, so `ψ = h` there.
Both spinor components are approximated in this way.

Not covered.
* The `L²` closure of the Dirac operator and its essential self-adjointness on this Hilbert
  space.
* Identification of `L²(cell)` with sections of the magnetic line bundle over the torus as an
  abstract Hilbert bundle; here the cell model is used directly.

Shared code: the declarations that contract definitions of PP-10 embed, with their proof closure,
live in `CoelestisShared.ParticlePhysics.AxialAnomalyTorusL2Space` and are imported here, so both
trees use one copy (names, statements and definitions unchanged): `CellL2`,
`measurableSet_torusCell`, `isFiniteMeasure_restrict_torusCell`, `memLp_cell`, `cellLp`,
`cellLp_coeFn`, `cellLp_add`, `cellLp_smul`, `inner_cellLp`, `cellEmbedLin`, `cellEmbedLin_inner`,
`cellEmbed`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory Set ComplexConjugate Filter Topology
open scoped ContDiff

noncomputable section

/-! ## Restriction to the cell -/

section Embed

variable {K Lx Ly : ℝ}

theorem cellEmbed_coeFn (K Lx Ly : ℝ) [Fact (0 < Lx)] [Fact (0 < Ly)] (ψ : TorusL2 K Lx Ly) :
    ((cellEmbed K Lx Ly ψ 0 : Lp ℂ 2 _) : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)]
        (fun p => (ψ.1 : ℝ → ℝ → ℂ) p.1 p.2) ∧
      ((cellEmbed K Lx Ly ψ 1 : Lp ℂ 2 _) : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)]
        (fun p => (ψ.2 : ℝ → ℝ → ℂ) p.1 p.2) := by
  sorry

/-- Its extension to the completion. -/
def cellEmbedCompletion (K Lx Ly : ℝ) [Fact (0 < Lx)] [Fact (0 < Ly)] :
    UniformSpace.Completion (TorusL2 K Lx Ly) →ₗᵢ[ℂ] CellL2 Lx Ly :=
  (cellEmbed K Lx Ly).fromCompletion

end Embed

/-! ## Density of the smooth magnetic-torus functions in `L²(cell)` -/

section Dense

variable {K Lx Ly : ℝ}

/-- Every `L²` class on the cell is approximated by restrictions of smooth magnetic-torus
functions, under flux quantization. -/
theorem exists_torusSmooth_near (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℤ)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N)
    (F : Lp ℂ 2 ((volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly))) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : torusSmooth K Lx Ly, dist (cellLp f) F < ε := by
  sorry

/-- Under flux quantization the restrictions of smooth spinors are dense in `L²(cell)²`. -/
theorem cellEmbed_denseRange {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)] (N : ℤ)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) : DenseRange (cellEmbed K Lx Ly) := by
  sorry

/-- **The completion is all of `L²` of the cell.** Under flux quantization the smooth
magnetic-torus spinors are dense in `L²(cell)²`, so the isometric extension is onto. -/
theorem cellEmbedCompletion_surjective {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (N : ℤ) (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    Function.Surjective (cellEmbedCompletion K Lx Ly) := by
  sorry

end Dense

end

end Coelestis.ParticlePhysics
