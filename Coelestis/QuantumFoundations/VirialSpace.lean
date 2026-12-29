import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# QM-05 · Quantum virial theorem in a finite-dimensional configuration space (proof)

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

/-- The integral of a line derivative of an integrable function vanishes when the derivative is
integrable (integration by parts against the constant `1`). -/
private theorem integral_lineDeriv_eq_zero [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (g g' : E → ℝ) (v : E)
    (hg : ∀ x, HasLineDerivAt ℝ g (g' x) x v) (hgi : Integrable g μ) (hg'i : Integrable g' μ) :
    ∫ x, g' x ∂μ = 0 := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := μ) (f := fun _ => (1 : ℝ)) (f' := fun _ => (0 : ℝ)) (g := g) (g' := g') (v := v)
    (B := ContinuousLinearMap.mul ℝ ℝ) (by simp) (by simpa using hg'i) (by simpa using hgi)
    (fun x _ => by simpa using (hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt v)
    (fun x _ => hg x)
  simpa using h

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

private theorem hasLineDerivAt_virialFlux (b : OrthonormalBasis ι ℝ E) (c En : ℝ) (ψ V : E → ℝ)
    (Dψ DV : E → E →L[ℝ] ℝ) (D2ψ : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hψ : ∀ x, HasFDerivAt ψ (Dψ x) x) (hDψ : ∀ x, HasFDerivAt Dψ (D2ψ x) x)
    (hV : ∀ x, HasFDerivAt V (DV x) x) (i : ι) (x : E) :
    HasLineDerivAt ℝ (virialFlux b c En ψ V Dψ i)
      (virialFluxPartial b c En ψ V Dψ DV D2ψ i x) x (b i) := by
  have hv : ∀ w : E, HasFDerivAt (fun y => Dψ y w) ((Dψ x).comp (0 : E →L[ℝ] E) + (D2ψ x).flip w) x :=
    fun w => (hDψ x).clm_apply (hasFDerivAt_const w x)
  have hid : HasFDerivAt (fun y => Dψ y y) ((Dψ x).comp (ContinuousLinearMap.id ℝ E) + (D2ψ x).flip x) x :=
    (hDψ x).clm_apply (hasFDerivAt_id x)
  have hin : HasFDerivAt (fun y => inner ℝ (b i) y) (innerSL ℝ (b i)) x :=
    (innerSL ℝ (b i)).hasFDerivAt
  have hK := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hv (b j)).pow 2)
  have h := ((((hv (b i)).const_mul (2 * c)).mul hid).sub (hin.mul
    ((hK.const_mul c).add (((hV x).sub_const En).mul ((hψ x).pow 2))))).add
    (((hψ x).mul (hv (b i))).const_mul ((Fintype.card ι : ℝ) * c))
  have h1 := h.hasLineDerivAt (b i)
  have hbb : inner ℝ (b i) (b i) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
  unfold virialFlux virialFluxPartial
  convert h1 using 1
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    zero_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply,
    FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply, hbb, map_zero,
    smul_eq_mul, nsmul_eq_mul, Pi.add_apply, Pi.mul_apply]
  have hS : ∑ j, (2 : ℕ) * Dψ x (b j) ^ (2 - 1) * (0 + D2ψ x (b i) (b j)) =
      ∑ j, 2 * Dψ x (b j) * D2ψ x (b i) (b j) :=
    Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [hS]
  ring

/-- Expansion of a linear functional in an orthonormal basis. -/
private theorem clm_apply_eq_sum (b : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] ℝ) (y : E) :
    L y = ∑ j, inner ℝ (b j) y * L (b j) := by
  conv_lhs => rw [← b.sum_repr' y]
  simp [map_sum, map_smul, smul_eq_mul]

/-- Pointwise divergence identity for an eigenfunction. -/
private theorem sum_virialFluxPartial (b : OrthonormalBasis ι ℝ E) (c En : ℝ) (ψ V : E → ℝ)
    (Dψ DV : E → E →L[ℝ] ℝ) (D2ψ : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E)
    (hsym : ∀ v w, D2ψ x v w = D2ψ x w v)
    (hEig : -c * ∑ i, D2ψ x (b i) (b i) + V x * ψ x = En * ψ x) :
    ∑ i, virialFluxPartial b c En ψ V Dψ DV D2ψ i x =
      2 * (c * ∑ i, Dψ x (b i) ^ 2) - DV x x * ψ x ^ 2 := by
  have hP := clm_apply_eq_sum b (Dψ x) x
  have hQ := clm_apply_eq_sum b (DV x) x
  have hM : ∑ i, Dψ x (b i) * D2ψ x (b i) x =
      ∑ i, inner ℝ (b i) x * ∑ j, Dψ x (b j) * D2ψ x (b i) (b j) := by
    simp_rw [clm_apply_eq_sum b (D2ψ x _) x, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym]; ring
  have hterm : ∀ i, virialFluxPartial b c En ψ V Dψ DV D2ψ i x =
      2 * c * Dψ x x * D2ψ x (b i) (b i) + (2 * c + Fintype.card ι * c) * Dψ x (b i) ^ 2
      + 2 * c * (Dψ x (b i) * D2ψ x (b i) x)
      - (c * ∑ j, Dψ x (b j) ^ 2 + (V x - En) * ψ x ^ 2)
      - 2 * c * (inner ℝ (b i) x * ∑ j, Dψ x (b j) * D2ψ x (b i) (b j))
      - ψ x ^ 2 * (inner ℝ (b i) x * DV x (b i))
      - 2 * (V x - En) * ψ x * (inner ℝ (b i) x * Dψ x (b i))
      + Fintype.card ι * c * ψ x * D2ψ x (b i) (b i) := by
    intro i
    unfold virialFluxPartial
    have h2 : ∑ j, 2 * Dψ x (b j) * D2ψ x (b i) (b j) = 2 * ∑ j, Dψ x (b j) * D2ψ x (b i) (b j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hP, ← hQ, hM]
  linear_combination (-(2 * Dψ x x) - Fintype.card ι * ψ x) * hEig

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
  have hzero : ∀ i, ∫ x, virialFluxPartial b c En ψ V Dψ DV D2ψ i x ∂μ = 0 := fun i =>
    integral_lineDeriv_eq_zero μ _ _ (b i)
      (hasLineDerivAt_virialFlux b c En ψ V Dψ DV D2ψ hψ hDψ hV i) (hFlux i) (hFluxPartial i)
  have hsum : ∫ x, ∑ i, virialFluxPartial b c En ψ V Dψ DV D2ψ i x ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ => hFluxPartial i]
    exact Finset.sum_eq_zero fun i _ => hzero i
  have hpt : (fun x => ∑ i, virialFluxPartial b c En ψ V Dψ DV D2ψ i x) =
      fun x => 2 * c * ∑ i, Dψ x (b i) ^ 2 - DV x x * ψ x ^ 2 := by
    funext x
    rw [sum_virialFluxPartial b c En ψ V Dψ DV D2ψ x
      (second_derivative_symmetric hψ (hDψ x)) (hEig x)]
    ring
  rw [hpt, integral_sub (hKin.const_mul (2 * c)) hVir, integral_const_mul] at hsum
  linear_combination hsum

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
  rw [virial_space μ b c En ψ V Dψ DV D2ψ hψ hDψ hV hEig hKin hVir hFlux hFluxPartial,
    ← integral_const_mul]
  congr 1
  funext x
  rw [hHom x]
  ring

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
  have hZero (i : ι) : ∫ x, (virialFluxPartial b c En u V Du DV D2u i x +
      virialFluxPartial b c En v V Dv DV D2v i x) ∂μ = 0 := by
    refine integral_lineDeriv_eq_zero μ _ _ (b i) ?_ (hFlux i) (hFluxPartial i)
    intro x
    exact (hasLineDerivAt_virialFlux b c En u V Du DV D2u hu hDu hV i x).add
      (hasLineDerivAt_virialFlux b c En v V Dv DV D2v hv hDv hV i x)
  have hSum : ∫ x, ∑ i, (virialFluxPartial b c En u V Du DV D2u i x +
      virialFluxPartial b c En v V Dv DV D2v i x) ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ => hFluxPartial i]
    exact Finset.sum_eq_zero fun i _ => hZero i
  have hPointwise : (fun x => ∑ i, (virialFluxPartial b c En u V Du DV D2u i x +
      virialFluxPartial b c En v V Dv DV D2v i x)) =
      fun x => 2 * c * ∑ i, (Du x (b i) ^ 2 + Dv x (b i) ^ 2) -
        DV x x * (u x ^ 2 + v x ^ 2) := by
    funext x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_virialFluxPartial b c En u V Du DV D2u x
        (second_derivative_symmetric hu (hDu x)) (hEigU x),
      sum_virialFluxPartial b c En v V Dv DV D2v x
        (second_derivative_symmetric hv (hDv x)) (hEigV x)]
    ring
  rw [hPointwise, integral_sub (hKin.const_mul (2 * c)) hVir, integral_const_mul] at hSum
  linear_combination hSum

end Coelestis.QuantumFoundations
