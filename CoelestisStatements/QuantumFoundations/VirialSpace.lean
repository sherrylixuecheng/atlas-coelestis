import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# QM-05 · Quantum virial theorem in a finite-dimensional configuration space (statement)

**Theory.** In a bound stationary state of `H = −c Δ + V` (`c = ħ²/2m`), `2⟨T⟩ = ⟨x·∇V⟩`
(Fock 1930), and `2⟨T⟩ = k⟨V⟩` for a potential homogeneous of degree `k`. Here the configuration
space is any finite-dimensional real inner product space `E` (for `N` particles in three
dimensions, `ℝ³ᴺ`), with an orthonormal basis `b`, a Haar measure `μ` (for example Lebesgue
measure) and a real eigenfunction.

**Setting and assumptions (explicit hypotheses).**
* Regularity: `ψ` has Fréchet derivative `Dψ x` everywhere and `Dψ` has derivative `D2ψ x`
  everywhere; `V` has derivative `DV x`. Then `|∇ψ|² = Σᵢ (Dψ x (b i))²`,
  `Δψ = Σᵢ D2ψ x (b i) (b i)` and `x·∇V = DV x x`. Symmetry of `D2ψ x` is derived (Mathlib
  `second_derivative_symmetric`), not assumed.
* Eigenvalue equation `−c Δψ + V ψ = E ψ` pointwise.
* Integrability of `|∇ψ|²` and `(x·∇V) ψ²` (finite kinetic energy and virial).
* Decay: for every `i`, the flux component `virialFlux … i` and its partial derivative
  `virialFluxPartial … i` along `b i` are integrable. These replace the boundary term of the
  divergence theorem; in one dimension the flux is the boundary function of `VirialLine`.

**Relation to the other QM-05 versions.** The commutator hypothesis `hComm` of the bounded-operator
version (`QuantumFoundations/Virial.lean`) is not needed: the identity is derived from the
eigenvalue equation by integration by parts. This extends the one-dimensional `VirialLine` to any
finite dimension.

**Proof sketch.** With `F = 2c∇ψ(x·∇ψ) − x(c|∇ψ|² + (V−E)ψ²) + ncψ∇ψ` one has
`div F = 2c|∇ψ|² − (x·∇V)ψ²` from `cΔψ = (V − E)ψ` and the symmetry of the Hessian. Each
`∫ ∂ᵢFᵢ = 0` by Mathlib's integration by parts for line derivatives
(`integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable` against the constant `1`).

**Not covered.** Complex eigenfunctions in more than one dimension (the one-dimensional complex case
is `VirialLineComplex`); the energy form `E = ⟨T⟩ + ⟨V⟩` in this setting; domain theory of the
self-adjoint operator; singular potentials such as Coulomb, whose derivatives do not exist at the
nuclei; derivation of the decay hypotheses from the spectral position of `E`.

Catalogue id: QM-05 (proposed propositions, see `catalog-draft.toml`). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open MeasureTheory

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Component `i` of the virial flux field
`F(x) = 2c ∇ψ (x·∇ψ) − x (c|∇ψ|² + (V − E)ψ²) + n c ψ ∇ψ` in the orthonormal basis `b`, with
`n = card ι` the dimension; its divergence is `2c|∇ψ|² − (x·∇V)ψ²` for an eigenfunction. -/
noncomputable def virialFlux (b : OrthonormalBasis ι ℝ E) (c En : ℝ) (ψ V : E → ℝ)
    (Dψ : E → E →L[ℝ] ℝ) (i : ι) (x : E) : ℝ :=
  2 * c * Dψ x (b i) * Dψ x x
    - inner ℝ (b i) x * (c * ∑ j, Dψ x (b j) ^ 2 + (V x - En) * ψ x ^ 2)
    + (Fintype.card ι : ℝ) * c * (ψ x * Dψ x (b i))

/-- The partial derivative `∂ᵢ Fᵢ` of `virialFlux` along `b i`, written out from the first and second
derivatives `Dψ`, `D2ψ` of `ψ` and the derivative `DV` of `V`. -/
noncomputable def virialFluxPartial (b : OrthonormalBasis ι ℝ E) (c En : ℝ) (ψ V : E → ℝ)
    (Dψ DV : E → E →L[ℝ] ℝ) (D2ψ : E → E →L[ℝ] E →L[ℝ] ℝ) (i : ι) (x : E) : ℝ :=
  2 * c * (D2ψ x (b i) (b i) * Dψ x x + Dψ x (b i) * (Dψ x (b i) + D2ψ x (b i) x))
    - (c * ∑ j, Dψ x (b j) ^ 2 + (V x - En) * ψ x ^ 2)
    - inner ℝ (b i) x * (c * ∑ j, 2 * Dψ x (b j) * D2ψ x (b i) (b j)
        + (DV x (b i) * ψ x ^ 2 + (V x - En) * (2 * ψ x * Dψ x (b i))))
    + (Fintype.card ι : ℝ) * c * (Dψ x (b i) * Dψ x (b i) + ψ x * D2ψ x (b i) (b i))

/-- **Virial theorem in a finite-dimensional configuration space.** For a real `C²` eigenfunction
of `−c Δ + V` on a finite-dimensional real inner product space (for example `ℝ³ᴺ`), with finite
kinetic energy and virial and integrable flux components and partial derivatives,
`2 · c∫|∇ψ|² = ∫ (x·∇V) ψ²`, that is `2⟨T⟩ = ⟨x·∇V⟩`. -/
theorem virial_space [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E)
    (c En : ℝ) (ψ V : E → ℝ) (Dψ DV : E → E →L[ℝ] ℝ) (D2ψ : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hψ : ∀ x, HasFDerivAt ψ (Dψ x) x) (hDψ : ∀ x, HasFDerivAt Dψ (D2ψ x) x)
    (hV : ∀ x, HasFDerivAt V (DV x) x)
    (hEig : ∀ x, -c * ∑ i, D2ψ x (b i) (b i) + V x * ψ x = En * ψ x)
    (hKin : Integrable (fun x => ∑ i, Dψ x (b i) ^ 2) μ)
    (hVir : Integrable (fun x => DV x x * ψ x ^ 2) μ)
    (hFlux : ∀ i, Integrable (virialFlux b c En ψ V Dψ i) μ)
    (hFluxPartial : ∀ i, Integrable (virialFluxPartial b c En ψ V Dψ DV D2ψ i) μ) :
    2 * (c * ∫ x, ∑ i, Dψ x (b i) ^ 2 ∂μ) = ∫ x, DV x x * ψ x ^ 2 ∂μ := by
  sorry

/-- **Homogeneous potential in a finite-dimensional configuration space.** If moreover
`x·∇V(x) = k V(x)` (Euler's relation for degree `k`), then `2 · c∫|∇ψ|² = k ∫ V ψ²`. -/
theorem virial_space_homogeneous [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : OrthonormalBasis ι ℝ E)
    (c En k : ℝ) (ψ V : E → ℝ) (Dψ DV : E → E →L[ℝ] ℝ) (D2ψ : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hψ : ∀ x, HasFDerivAt ψ (Dψ x) x) (hDψ : ∀ x, HasFDerivAt Dψ (D2ψ x) x)
    (hV : ∀ x, HasFDerivAt V (DV x) x)
    (hEig : ∀ x, -c * ∑ i, D2ψ x (b i) (b i) + V x * ψ x = En * ψ x)
    (hHom : ∀ x, DV x x = k * V x)
    (hKin : Integrable (fun x => ∑ i, Dψ x (b i) ^ 2) μ)
    (hVir : Integrable (fun x => DV x x * ψ x ^ 2) μ)
    (hFlux : ∀ i, Integrable (virialFlux b c En ψ V Dψ i) μ)
    (hFluxPartial : ∀ i, Integrable (virialFluxPartial b c En ψ V Dψ DV D2ψ i) μ) :
    2 * (c * ∫ x, ∑ i, Dψ x (b i) ^ 2 ∂μ) = k * ∫ x, V x * ψ x ^ 2 ∂μ := by
  sorry

/-- Two smooth real eigenfunctions of the same Hamiltonian and eigenvalue
satisfy the sum of their virial identities under integrability of the summed
flux and its summed partial derivatives. Written by GPT-6.2 Sol medium. -/
theorem virial_space_paired_flux [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E)
    (c En : ℝ) (u v V : E → ℝ) (Du Dv DV : E → E →L[ℝ] ℝ)
    (D2u D2v : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hu : ∀ x, HasFDerivAt u (Du x) x) (hDu : ∀ x, HasFDerivAt Du (D2u x) x)
    (hv : ∀ x, HasFDerivAt v (Dv x) x) (hDv : ∀ x, HasFDerivAt Dv (D2v x) x)
    (hV : ∀ x, HasFDerivAt V (DV x) x)
    (hEigU : ∀ x, -c * ∑ i, D2u x (b i) (b i) + V x * u x = En * u x)
    (hEigV : ∀ x, -c * ∑ i, D2v x (b i) (b i) + V x * v x = En * v x)
    (hKin : Integrable (fun x => ∑ i, (Du x (b i) ^ 2 + Dv x (b i) ^ 2)) μ)
    (hVir : Integrable (fun x => DV x x * (u x ^ 2 + v x ^ 2)) μ)
    (hFlux : ∀ i, Integrable
      (fun x => virialFlux b c En u V Du i x + virialFlux b c En v V Dv i x) μ)
    (hFluxPartial : ∀ i, Integrable
      (fun x => virialFluxPartial b c En u V Du DV D2u i x +
        virialFluxPartial b c En v V Dv DV D2v i x) μ) :
    2 * (c * ∫ x, ∑ i, (Du x (b i) ^ 2 + Dv x (b i) ^ 2) ∂μ) =
      ∫ x, DV x x * (u x ^ 2 + v x ^ 2) ∂μ := by
  sorry

end Coelestis.QuantumFoundations
