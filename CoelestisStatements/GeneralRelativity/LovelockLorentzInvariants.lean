import CoelestisStatements.GeneralRelativity.LovelockEinsteinTensorWitness
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# GR-15 · Lorentzian signature, step 1: invariant theory of `O(1,3)` and the normal form

**Theory.** Lovelock's theorem (Navarro–Navarro, *Lovelock's theorem revisited*,
arXiv:1005.2386, Theorem 2.6) holds for semi-Riemannian metrics of any signature.
Rounds 7–9 proved it in four dimensions at every positive-definite jet (GR-15.28) and
showed it non-vacuous (`lovelock_four_dim_einstein_general_einsteinSym`). Their two algebraic inputs are specific to the
Riemannian case: the invariant theory of `O(4)` (GR-15.21, GR-15.23) and the reduction of a
positive-definite `g` to `δ` (`lovelock_exists_orthonormalizing`). This module supplies the Lorentzian versions.

**Setting.** `η = diag(−1, 1, 1, 1)` (`lovelockMinkowski`; `lovelockEta t` puts the `−1` at
index `t`). A Lorentz transformation is a matrix `L` with `Lᵀ η L = η` (all of `O(1,3)`,
including reflections and time reversal). Indices are raised with `η⁻¹ = η`:
`Ric_bd = η^{ac} R_abcd` (`lovelockRicciWith η`), `Scal = η^{bd} Ric_bd`
(`lovelockScalarWith η`). Signature `(1, n − 1)` (`LovelockLorentzSignature`) means: `g`
symmetric (Hermitian over `ℝ`), `det g ≠ 0`, and exactly one eigenvalue of `g` negative.

**Results.**
* GR-15.30 `lovelock_lorentz_invariant_two_tensor`: a `(0,2)`-array invariant under every
  Lorentz transformation is `Λ η`.
* GR-15.31 `lovelock_lorentz_curvature_classification`: a linear map from 4-index arrays to
  `(0,2)`-arrays that is Lorentz-equivariant on algebraic curvature tensors equals
  `α Ric + β Scal η` on them.
* GR-15.32 `lovelock_lorentz_normal_form`: a metric of signature `(1, n − 1)` is brought to
  `η` by an invertible linear change, `Lᵀ g L = η` (any index type, any choice of time index).
* GR-15.33 `lovelock_lorentz_flat_linear_part` (first step on the flat Lorentzian slice): if
  `A` is differentiable at the jet `(η, 0, 0)` and obeys the `(0,2)` law under every
  Lorentz transformation on the jets `(η, 0, Q)`, then `A(η, 0, 0) = Λ η` and
  `DA(η, 0, 0)·(0, 0, N(R)) = α Ric(R) + β Scal(R) η` for every algebraic curvature tensor
  `R`, where `N(R)_{abef} = −⅓(R_aebf + R_afbe)` is round 6's normal jet. The equivariance of
  the linear part is obtained by differentiating the transformation law along the lines
  `s ↦ (η, 0, s N)` (Lorentz transformations preserve the slice).

**Proof sketch.** Only three kinds of Lorentz transformations are used: coordinate
reflections, permutations of the space coordinates, and one boost in the `01` plane with
rational `cosh = 5/4`, `sinh = 3/4`. Reflections and the space permutation `2 ↔ 3` reduce
the `01` and `10` components to one coefficient each (round 7's 256-component projection
`lovelockOffMask_proj` uses only the transposition `2 ↔ 3`, which fixes the time
coordinate); permutations fixing `0` give every time–space component. The boost then
yields, from the `02`, `20` and `01` components of the equivariance law, every space–space
component and the relation `ℓ_kk − z Ric_kk = −(ℓ_00 − z Ric_00)`; it also ties the
time–space and space–time coefficients together. Round 7's projection
`lovelockDiagMask_proj` (reflections only) expresses `ℓ_00` through the six coordinate
planes; one more boost applied to the plane `e_0 ∧ e_2` fixes the remaining coefficient,
giving `ℓ = z Ric − (y/2) Scal η`. The invariance of `Ric` and `Scal` under Lorentz
transformations follows from `L η Lᵀ = η`, itself a consequence of `Lᵀ η L = η`.
For the normal form: the spectral theorem diagonalises `g` by an orthogonal matrix, the
eigenvalues are non-zero because `det g = ∏ λ_i ≠ 0`, the rescaling by `|λ_i|^{-1/2}`
gives `diag(±1)` with exactly one `−1`, and a transposition moves it to index `t`.
`η` itself has this signature (`lovelockEta_signature`, via the roots of the characteristic
polynomial), so the hypothesis of GR-15.32 is satisfiable.

**Assumptions and what is not covered.** The invariant theory is for `n = 4` (GR-15.32 for
every `n`). GR-15.33 assumes the Lorentz transformation law only on the slice `(η, 0, Q)`
and differentiability only at `(η, 0, 0)`; it does not yet identify `A(η, 0, Q)` with its
linearisation (that needs the `η`-based copies of rounds 3–6: polynomial form along cubic
metrics through `η`, the normal-jet reduction and the divergence identity, which would give
`β = −α/2`). Not covered either: Sylvester's law of inertia in the converse direction (that
`Lᵀ g L = η` forces signature `(1, n − 1)`), quadratic changes at `η` (round 8's step 2), a
Lorentz-invariant replacement for round 8's cut-off, and the assembly of a Lorentzian
GR-15.28. Catalogue: GR-15.
-/

set_option autoImplicit false

open scoped Matrix ContDiff

namespace Coelestis.GeneralRelativity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Contract definitions -/

/-- The Minkowski-type form `diag(…, −1, …, 1, …)` with `−1` at the time index `t`. It is its
own inverse, so it serves both as the metric and as the inverse metric. -/
noncomputable def lovelockEta (t : ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i => if i = t then -1 else 1

/-- The Minkowski metric `η = diag(−1, 1, 1, 1)` in four dimensions. -/
noncomputable def lovelockMinkowski : Matrix (Fin 4) (Fin 4) ℝ := lovelockEta 0

/-- Ricci contraction with indices raised by `h` (the inverse metric): `Ric_bd = h^{ac} R_abcd`. -/
noncomputable def lovelockRicciWith (h : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) (b d : ι) : ℝ :=
  ∑ a, ∑ c, h a c * R a b c d

/-- Scalar curvature with indices raised by `h`: `Scal = h^{bd} Ric_bd`. -/
noncomputable def lovelockScalarWith (h : Matrix ι ι ℝ) (R : ι → ι → ι → ι → ℝ) : ℝ :=
  ∑ b, ∑ d, h b d * lovelockRicciWith h R b d

/-- Lorentzian signature `(1, n − 1)`: `g` is symmetric (Hermitian over `ℝ`), non-degenerate,
and has exactly one negative eigenvalue. -/
def LovelockLorentzSignature (g : Matrix ι ι ℝ) : Prop :=
  ∃ hH : g.IsHermitian, g.det ≠ 0 ∧
    (Finset.univ.filter fun i => hH.eigenvalues i < 0).card = 1


/-- The boost with `cosh = 5/4`, `sinh = 3/4` in the plane of coordinates `0`, `1`. -/
noncomputable def lovelockBoost : Matrix (Fin 4) (Fin 4) ℝ :=
  !![5 / 4, 3 / 4, 0, 0; 3 / 4, 5 / 4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- GR-15.30: a `(0,2)`-array invariant under every Lorentz transformation,
`S_ij = ∑ L_ki L_lj S_kl` whenever `Lᵀ η L = η`, is a multiple of `η`. -/
theorem lovelock_lorentz_invariant_two_tensor (S : Fin 4 → Fin 4 → ℝ)
    (hInv : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * lovelockMinkowski * L = lovelockMinkowski →
      ∀ i j, lovelockPull2 L S i j = S i j) :
    ∃ Λ : ℝ, ∀ i j, S i j = Λ * lovelockMinkowski i j := by
  sorry

/-- GR-15.31: invariant theory for the Lorentz group in four dimensions. A family of linear
maps from 4-index arrays to `(0,2)`-arrays that is equivariant under every Lorentz
transformation (`Lᵀ η L = η`) on the algebraic curvature tensors equals
`α Ric(R) + β Scal(R) η` on them, with `Ric_bd = η^{ac} R_abcd` and `Scal = η^{bd} Ric_bd`. -/
theorem lovelock_lorentz_curvature_classification
    (ℓ : Fin 4 → Fin 4 → (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hEquiv : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * lovelockMinkowski * L = lovelockMinkowski →
      ∀ R, LovelockCurvatureTensor R →
        ∀ i j, ℓ i j (lovelockPull4 L R) = lovelockPull2 L (fun k l => ℓ k l R) i j) :
    ∃ α β : ℝ, ∀ R, LovelockCurvatureTensor R → ∀ i j,
      ℓ i j R = α * lovelockRicciWith lovelockMinkowski R i j +
        β * lovelockScalarWith lovelockMinkowski R * lovelockMinkowski i j := by
  sorry

/-- GR-15.32: Sylvester normal form of a Lorentzian metric. A symmetric `g` of signature
`(1, n − 1)` (non-degenerate, exactly one negative eigenvalue) is brought to `η` (with time
index `t`) by an invertible linear change of coordinates: `Lᵀ g L = η`. -/
theorem lovelock_lorentz_normal_form (g : Matrix ι ι ℝ) (hg : LovelockLorentzSignature g)
    (t : ι) : ∃ L : Matrix ι ι ℝ, IsUnit L.det ∧ Lᵀ * g * L = lovelockEta t := by
  sorry

/-- GR-15.33 (first step on the flat Lorentzian slice): a tensor of the second jet that is
differentiable at the flat Lorentzian jet `(η, 0, 0)` and obeys the `(0,2)` transformation
law under every Lorentz transformation on the jets `(η, 0, Q)` has constant term
`A(η, 0, 0) = Λ η`, and its derivative in the direction of the normal jet `N(R)` of an
algebraic curvature tensor is `α Ric(R) + β Scal(R) η` (indices raised with `η`). -/
theorem lovelock_lorentz_flat_linear_part (A : Fin 4 → Fin 4 → LovelockJet (Fin 4) → ℝ)
    (hA : ∀ i j, DifferentiableAt ℝ (A i j) ((lovelockMinkowski, 0, 0) : LovelockJet (Fin 4)))
    (hNatLor : ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * lovelockMinkowski * L = lovelockMinkowski →
      ∀ (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j : Fin 4),
        A i j (lovelockLinearJet L (lovelockMinkowski, 0, Q)) =
          ∑ k, ∑ l, L k i * L l j * A k l (lovelockMinkowski, 0, Q)) :
    ∃ Λ α β : ℝ, (∀ i j, A i j (lovelockMinkowski, 0, 0) = Λ * lovelockMinkowski i j) ∧
      ∀ R, LovelockCurvatureTensor R → ∀ i j,
        fderiv ℝ (A i j) (lovelockMinkowski, 0, 0)
            ((0, 0, lovelockNormalJetOfRiemann R) : LovelockJet (Fin 4)) =
          α * lovelockRicciWith lovelockMinkowski R i j +
            β * lovelockScalarWith lovelockMinkowski R * lovelockMinkowski i j := by
  sorry

end Coelestis.GeneralRelativity
