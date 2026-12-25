import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusESA
import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusUnfold
import CoelestisStatements.ParticlePhysics.AxialAnomalyHermiteMoments
import CoelestisShared.ParticlePhysics.AxialAnomalyTorusL2Space

/-!
# An orthonormal Landau-level basis of `L²` spinors on the magnetic torus (PP-10)

Theory: on the magnetic torus with `N` flux quanta, the Landau levels give an explicit
orthonormal family of smooth spinors, total in the `L²` completion. The scalar states are
`e_{ℓ,j} ∝ (a†)^ℓ θ_j`, where `θ_0, …, θ_{N−1}` is an orthonormal frame of the lowest Landau
level `ker a`. The spinors are `(e_{ℓ,j}, 0)` and `(0, e_{ℓ,j})`. The Dirac operator
`D̸ = [[0, i a†], [−i a, 0]]` maps `(e_{ℓ,j}, 0)` into the span of `(0, e_{ℓ−1,j})` and
`(0, e_{ℓ,j})` into the span of `(e_{ℓ+1,j}, 0)`, so it preserves the two-dimensional blocks
indexed by `torusLandauBlock`. Chirality is `+1` on the first family and `−1` on the second.
This is the input that `torus_l2_zero_modes` needs, up to diagonalizing `D̸` inside each block.

Setting and assumptions. Units `ħ = c = 1`, `K = eB > 0`, Landau gauge. Torus periods
`Lₓ, L_y > 0` (as `Fact` instances) and flux quantization `K Lₓ L_y = 2πN` with `N > 0`.
Spinors are pairs of smooth magnetic-torus functions with the cell inner product
(`TorusL2`); the completion is `UniformSpace.Completion (TorusL2 K Lₓ L_y)`.

Results.
* `exists_torusLLLFrame`, `torusLLLFrame`: an orthonormal frame of `ker a`.
* `torusLandauState`, `torusLandauSpinor`: the normalized Landau states and spinors.
* `torusLandauSpinor_orthonormal`: the spinors are orthonormal.
* `torusLandauSpinor_total`: their span is dense in the completion.
* `torusLandauSpinor_dirac_mem`: `D̸` preserves the blocks.
* `torusLandauSpinor_chirality`: chirality `±1`.

Proof sketch.
* Ladder: `[a, a†] = 2K` gives `a (a†)^{ℓ+1} θ = 2K(ℓ+1) (a†)^ℓ θ` for `θ ∈ ker a`. With the
  adjointness `⟪a† u, v⟫ = ⟪u, a v⟫`, this gives
  `⟪(a†)^ℓ θ, (a†)^m θ'⟫ = δ_{ℓm} (2K)^ℓ ℓ! ⟪θ, θ'⟫`, hence orthonormality.
* Modes: the Fourier coefficient of `a†ψ` is `−c_n' + (Kx − k_n) c_n`, so for `θ ∈ ker a` the
  coefficient of `(a†)^ℓ θ` is `c_n(θ)(0) p_ℓ(x) e^{k_n x − Kx²/2}` with the raising
  polynomials `p_ℓ`.
* Totality: the unfolding identity makes `ψ ↦ (L_y^{−1/2} c_r(ψ_±))_{±, r<N}` an isometry into
  `L²(ℝ)^{2N}`. It extends to the completion. A vector orthogonal to the family maps to a
  vector whose components are orthogonal to every `p_ℓ e^{k_r x − Kx²/2}`, using states of
  `ker a` with `c_{r'}(0) = δ_{r'r}`. Hermite completeness makes them vanish.

Not covered: the diagonalization of `D̸` inside each two-dimensional block (eigenvalues
`±√(2Kℓ)`), which turns this family into the Hilbert eigenbasis assumed by
`torus_l2_zero_modes`.

Shared code: the declarations that contract definitions of PP-10 embed, with their proof closure,
live in `CoelestisShared.ParticlePhysics.AxialAnomalyTorusL2Space` and are imported here, so both
trees use one copy (names, statements and definitions unchanged): `torusL2Inl`,
`exists_torusLLLFrame`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory ComplexConjugate
open scoped InnerProductSpace

noncomputable section

variable {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]

/-! ## Embedding scalar functions as spinors -/

/-- `ψ ↦ (0, ψ)`. -/
def torusL2Inr (K Lx Ly : ℝ) : torusSmooth K Lx Ly →ₗ[ℂ] TorusL2 K Lx Ly :=
  LinearMap.inr ℂ (torusSmooth K Lx Ly) (torusSmooth K Lx Ly)

/-! ## The orthonormal frame of the lowest Landau level and the Landau states -/

/-- An orthonormal frame of the smooth lowest Landau level. -/
def torusLLLFrame (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) : Fin N → torusSmooth K Lx Ly :=
  Classical.choose (exists_torusLLLFrame hK N hN hFlux)

/-- Smooth scalar Landau states `e_{ℓ,j}` (level ℓ, residue j), normalized so that the spinor
`(e_{ℓ,j}, 0)` has norm one. -/
def torusLandauState (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (i : ℕ × Fin N) : torusSmooth K Lx Ly :=
  ((‖torusL2Inl K Lx Ly ((smoothRaise K Lx Ly ^ i.1) (torusLLLFrame hK N hN hFlux i.2))‖⁻¹ : ℝ) :
    ℂ) • (smoothRaise K Lx Ly ^ i.1) (torusLLLFrame hK N hN hFlux i.2)

/-- The spinor family: `(true, i) ↦ (e_i, 0)`, `(false, i) ↦ (0, e_i)`. -/
def torusLandauSpinor (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) : Bool × (ℕ × Fin N) → TorusL2 K Lx Ly
  | (true, i) => torusL2Inl K Lx Ly (torusLandauState hK N hN hFlux i)
  | (false, i) => torusL2Inr K Lx Ly (torusLandauState hK N hN hFlux i)

/-- Block index pairing `(e_{ℓ,j}, 0)` with `(0, e_{ℓ−1,j})`. -/
def torusLandauBlock (N : ℕ) : Bool × (ℕ × Fin N) → ℕ × Fin N
  | (true, (l, j)) => (l, j)
  | (false, (l, j)) => (l + 1, j)

/-! ## Orthonormality, chirality and the block structure -/

/-- **Orthonormality.** The Landau spinors `(e_{ℓ,j}, 0)` and `(0, e_{ℓ,j})` are orthonormal in
the cell `L²` inner product. -/
theorem torusLandauSpinor_orthonormal (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    Orthonormal ℂ (torusLandauSpinor (Lx := Lx) (Ly := Ly) hK N hN hFlux) := by
  sorry

/-- **Chirality.** `γ⁵ = σ₃` is `+1` on `(e_{ℓ,j}, 0)` and `−1` on `(0, e_{ℓ,j})`. -/
theorem torusLandauSpinor_chirality (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (i : Bool × (ℕ × Fin N)) :
    l2Chirality K Lx Ly (torusLandauSpinor hK N hN hFlux i) =
      (if i.1 then (1 : ℂ) else -1) • torusLandauSpinor hK N hN hFlux i := by
  sorry

/-- **Blocks.** `D̸` maps each Landau spinor into the span of the spinors with the same block
index: `D̸(e_{ℓ,j}, 0) ∈ span (0, e_{ℓ−1,j})` (zero for `ℓ = 0`) and
`D̸(0, e_{ℓ,j}) ∈ span (e_{ℓ+1,j}, 0)`. -/
theorem torusLandauSpinor_dirac_mem (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (i : Bool × (ℕ × Fin N)) :
    l2Dirac K Lx Ly (torusLandauSpinor hK N hN hFlux i) ∈
      Submodule.span ℂ (torusLandauSpinor hK N hN hFlux ''
        (torusLandauBlock N ⁻¹' {torusLandauBlock N i})) := by
  sorry

/-- **Totality.** The Landau spinors span a dense subspace of the `L²` completion of the smooth
magnetic-torus spinors. -/
theorem torusLandauSpinor_total (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    (Submodule.span ℂ (Set.range fun i =>
      (torusLandauSpinor (Lx := Lx) (Ly := Ly) hK N hN hFlux i :
        UniformSpace.Completion (TorusL2 K Lx Ly)))).topologicalClosure = ⊤ := by
  sorry

end

end Coelestis.ParticlePhysics

