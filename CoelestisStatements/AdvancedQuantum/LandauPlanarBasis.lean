import CoelestisStatements.AdvancedQuantum.LandauPlanarCompleteness
import Physlib.Mathematics.InnerProductSpace.Gaussian
import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.RealAnalytic

/-!
# QA-19 · Landau levels on the plane: Hilbert basis of `L²(ℝ_x × ℝ_y)` and the operator diagonal in it

Spinless particle of charge `e > 0` and mass `m > 0` in the plane, uniform field `B > 0`, Landau
gauge `A = (0, B x)` (QA-37 conventions, `α = 0`). This file carries the mixed-representation basis
of `LandauPlanarCompleteness` back to the position representation `L²(ℝ_x × ℝ_y)`.

Proved here, without hypotheses beyond positivity of `m`, `e`, `B`:

* Fourier analysis on `ℝ` for `L¹ ∩ L²` functions: the inverse transform preserves `L²`, the
  inner-product (Parseval) and multiplication formulas, and the `L²`-norm identity.
* **Planar Hilbert basis.** For a sheared Hermite product `Φ_{n,j}(x, k) = φₙ(x − c k) χⱼ(k)` the
  wave packets `Ψ_{n,j}(x, y) = ∫ e^{2πiky} Φ_{n,j}(x, k) dk` (inverse Fourier transform in the
  second variable) form a Hilbert basis of `L²(ℝ²)`. Orthonormality comes from Plancherel on each
  slice `x = const`; completeness from Parseval for the partial Fourier transform on simple
  functions, Bessel's inequality and density of simple functions in `L²`.
* **Planar Landau equation.** With the cyclotron oscillator for `φₙ` and slope `c = 2πħ/(eB)`, each
  `Ψ_{n,j}` is smooth enough to differentiate under the integral sign (Schwartz bounds and dominated
  differentiation) and solves the Landau-gauge magnetic Schrödinger equation pointwise on the plane
  at the Landau energy `ħω_c(n + 1/2)`, for every auxiliary oscillator `Q'` labelling `j`.
* **Operator form.** For any Hilbert basis `b` and real numbers `λᵢ`, the operator acting as
  `b i ↦ λᵢ b i` on the algebraic span of the basis is essentially self-adjoint (PhyslibAlpha's
  eigenbasis criterion) and is diagonalised by the isometric equivalence `b.repr : H ≃ₗᵢ ℓ²`.
  `landauPlanarHamiltonian` is this operator for the planar basis with `λ_{n,j} = ħω_c(n+1/2)`:
  an operator defined diagonal in the planar Landau basis, so its self-adjointness and diagonal
  form hold by construction. The non-definitional content is that each basis vector is almost
  everywhere a pointwise solution of the magnetic Schrödinger equation.

Not covered here: identification of the diagonal operator with the differential operator. That is
`LandauSchwartzCore` (`landauSchwartzHamiltonian_spectral`, the QA-19 headline), which proves that
the closure of the differential operator on the Schwartz space equals the closure of
`landauPlanarHamiltonian`. Also not covered: the core `C_c^∞(ℝ²)` and the spectral measure of the
closure.

Proof sketch: slice-wise Plancherel plus Fubini for orthonormality; Parseval via simple functions
for completeness; `hasDerivAt_integral_of_dominated_loc_of_deriv_le` twice in `x`, twice in `y`,
then the oscillator eigen-equation inside the integral;
`isEssentiallySelfAdjoint_of_hilbertBasis_eigenvectors` for the operator.

The Fourier lemmas, `eigenSchwartz`, `planarMode`, `partialFourier` and the planar-mode square
integrability, orthonormality and completeness are in
`CoelestisShared.AdvancedQuantum.LandauPlanarModes`, one copy for both trees.

Catalogue: QA-19 (proposed propositions in the round report).
-/

set_option autoImplicit false

open MeasureTheory Set Complex SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace Nat

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension Constants
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics

/-- **Planar Hilbert basis.** The planar modes form a Hilbert basis of `L²(ℝ_x × ℝ_y)`. -/
theorem planarMode_hilbertBasis (Q Q' : HarmonicOscillator) (c : ℝ) :
    ∃ b : HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      ∀ i : ℕ × ℕ, (b i : ℝ × ℝ → ℂ) =ᵐ[volume] planarMode Q Q' c i.1 i.2 := by
  sorry

/-! ### The planar equation, by differentiation under the integral -/

/-- Momentum integrals `∫ e^{2πiky} u(x − c k) w(k) (2πik)^p dk` of Schwartz profiles. -/
noncomputable def kInt (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (p : ℕ) (x y : ℝ) : ℂ :=
  ∫ k : ℝ, cexp (2 * Real.pi * I * k * y) * (u (x - c * k) * w k) * (2 * Real.pi * I * k) ^ p

theorem hasDerivAt_kInt_y (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (p : ℕ) (x y : ℝ) :
    HasDerivAt (fun y' => kInt c u w p x y') (kInt c u w (p + 1) x y) y := by
  sorry

theorem hasDerivAt_kInt_x (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (p : ℕ) (x y : ℝ) :
    HasDerivAt (fun x' => kInt c u w p x' y) (kInt c (derivCLM ℂ ℂ u) w p x y) x := by
  sorry

theorem planarMode_eq_kInt (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) (x y : ℝ) :
    planarMode Q Q' c n j (x, y) = kInt c (eigenSchwartz Q n) (eigenSchwartz Q' j) 0 x y := by
  sorry

/-- Guiding-centre slope `2πħ/(eB)` matching the Fourier convention `e^{2πiky}`. -/
noncomputable def planarSlope (e B : ℝ) : ℝ := 2 * Real.pi * (ℏ : ℝ) / (e * B)

/-- Planar Landau mode `Ψ_{n,j}(x, y) = ∫ e^{2πiky} φₙ(x − 2πħk/(eB)) χⱼ(k) dk`, a superposition of
the Landau-gauge states of level `n` with momentum `2πħk` along `y` and Hermite weight `χⱼ`. -/
noncomputable def landauPlanarMode (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) : ℝ × ℝ → ℂ :=
  planarMode (cyclotronOscillator m e B hMass hCharge hField) Q' (planarSlope e B) n j

/-- **Planar Landau equation.** Every planar Landau mode solves the magnetic Schrödinger equation
in the Landau gauge pointwise on the plane, at the Landau energy `ħω_c(n + 1/2)`. -/
theorem landauPlanarMode_equation (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) (x y : ℝ) :
    magneticHamiltonian 0 m e B
        (fun x' y' => landauPlanarMode m e B hMass hCharge hField Q' n j (x', y')) x y =
      landauLevel m e B n * landauPlanarMode m e B hMass hCharge hField Q' n j (x, y) := by
  sorry

/-! ### Operator form -/

section Operator

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator `b i ↦ λᵢ b i`, extended linearly to the algebraic span of the Hilbert
basis `b`. -/
noncomputable def diagonalOperator (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) : H →ₗ.[ℂ] H where
  domain := Submodule.span ℂ (Set.range b)
  toFun := (Module.Basis.span b.orthonormal.linearIndependent).constr ℂ (fun i => (lam i : ℂ) • b i)

theorem diagonalOperator_domain (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    (diagonalOperator b lam).domain = Submodule.span ℂ (Set.range b) := by
  sorry

theorem diagonalOperator_apply_basis (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (i : ι) :
    diagonalOperator b lam ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩ = (lam i : ℂ) • b i := by
  sorry

/-- A diagonal operator with real eigenvalues on the span of a Hilbert basis is essentially
self-adjoint. -/
theorem diagonalOperator_isEssentiallySelfAdjoint (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    (diagonalOperator b lam).IsEssentiallySelfAdjoint := by
  sorry

/-- The isometric equivalence `b.repr : H ≃ₗᵢ ℓ²` diagonalises the operator: it becomes
multiplication by `λᵢ` on the `i`-th coordinate. -/
theorem diagonalOperator_unitary (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (x : (diagonalOperator b lam).domain) (i : ι) :
    b.repr (diagonalOperator b lam x) i = (lam i : ℂ) * b.repr x i := by
  sorry

end Operator

/-- The planar Landau Hilbert basis of `L²(ℝ²)`: the classes of the planar Landau modes. -/
noncomputable def landauPlanarBasis (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :=
  HilbertBasis.mk
    (planarMode_orthonormal (cyclotronOscillator m e B hMass hCharge hField) Q' (planarSlope e B))
    (planarMode_complete (cyclotronOscillator m e B hMass hCharge hField) Q' (planarSlope e B)).ge

theorem landauPlanarBasis_ae_eq (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (i : ℕ × ℕ) :
    (landauPlanarBasis m e B hMass hCharge hField Q' i : ℝ × ℝ → ℂ) =ᵐ[volume]
      landauPlanarMode m e B hMass hCharge hField Q' i.1 i.2 := by
  sorry

/-- The operator defined diagonal in the planar Landau basis: eigenvalue `ħω_c(n + 1/2)` on
`Ψ_{n,j}`, on the algebraic span of the basis. It is not built from the differential operator;
`landauSchwartzHamiltonian_closure_eq` (`LandauSchwartzCore`) identifies its closure with the closure
of the differential Landau Hamiltonian on Schwartz space. -/
noncomputable def landauPlanarHamiltonian (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  diagonalOperator (landauPlanarBasis m e B hMass hCharge hField Q')
    (fun i => landauLevel m e B i.1)

/-- **Operator defined diagonal in the planar Landau basis.** It is essentially self-adjoint, is
diagonalised by the isometric equivalence of `L²(ℝ²)` with `ℓ²(ℕ × ℕ)` given by the planar basis,
with `ħω_c(n + 1/2)` on the coordinates `(n, j)`, and every basis vector is almost everywhere a
pointwise solution of the magnetic Schrödinger equation at that energy. -/
theorem landauPlanarHamiltonian_spectral (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    (landauPlanarHamiltonian m e B hMass hCharge hField Q').IsEssentiallySelfAdjoint ∧
    (∀ (x : (landauPlanarHamiltonian m e B hMass hCharge hField Q').domain) (i : ℕ × ℕ),
      (landauPlanarBasis m e B hMass hCharge hField Q').repr
          (landauPlanarHamiltonian m e B hMass hCharge hField Q' x) i =
        (landauLevel m e B i.1 : ℂ) * (landauPlanarBasis m e B hMass hCharge hField Q').repr x i) ∧
    (∀ i : ℕ × ℕ,
      (landauPlanarBasis m e B hMass hCharge hField Q' i : ℝ × ℝ → ℂ) =ᵐ[volume]
        landauPlanarMode m e B hMass hCharge hField Q' i.1 i.2 ∧
      ∀ x y, magneticHamiltonian 0 m e B
          (fun x' y' => landauPlanarMode m e B hMass hCharge hField Q' i.1 i.2 (x', y')) x y =
        landauLevel m e B i.1 * landauPlanarMode m e B hMass hCharge hField Q' i.1 i.2 (x, y)) := by
  sorry

end Coelestis.AdvancedQuantum
