import Coelestis.AdvancedQuantum.LandauSchwartzCore

/-!
# Landau levels on the plane: assembly (QA-19)

Theory. Landau (1930): a spinless particle of charge `e > 0` and mass `m > 0` in the plane, in a
uniform field `B > 0`, has the spectrum `ħω_c(n + 1/2)`, `ω_c = eB/m`, each level infinitely
degenerate on the plane.

This module re-exposes, under one module, the results proved in
`Coelestis.AdvancedQuantum.LandauPlanarCompleteness` (integral-form Plancherel, unconditional
Hermite completeness, sheared Hermite products, the Landau basis in the mixed `(x, k)`
representation), `Coelestis.AdvancedQuantum.LandauPlanarBasis` (the planar wave-packet Landau
basis of `L²(ℝ_x × ℝ_y)`, the pointwise Landau-gauge equation, the operator defined diagonal in that
basis) and `Coelestis.AdvancedQuantum.LandauSchwartzCore` (the differential Landau Hamiltonian on
Schwartz space, its essential self-adjointness and the closure identification; magnetic translates
of the modes, with the magnetic translations of QA-46 in the gauge `α = 0`). Each theorem below is a
wrapper with the hypotheses of the original intact. The headline is
`ll_landauSchwartzHamiltonian_spectral`.

Setting and inputs: Landau gauge `A = (0, B x)` (QA-37 conventions); the only hypotheses are
`m, e, B > 0`; an auxiliary oscillator `Q'` labels the degeneracy index.

Not covered: the degeneracy count `eB/h` per unit area (torus or finite-flux version,
QA-49–QA-53); a theorem stating the spectrum of the closure as a set (it is unitarily equivalent to
the diagonal operator through the closure identification, but no spectrum theorem is stated); the
core `C_c^∞(ℝ²)`; magnetic translations as unitaries on `L²(ℝ²)` commuting with the closure (proved
pointwise only); the spin Zeeman term and the motion along the field.

Catalogue id: QA-19. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set Complex SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace Nat

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension Constants
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics

/-- QA-19.1. Plancherel on `ℝ` for the integral Fourier transform of an `L¹ ∩ L²` function.
Wrapper of `real_plancherel_integral` (`LandauPlanarCompleteness`). -/
theorem ll_real_plancherel_integral {f : ℝ → ℂ} (hInt : Integrable f volume) (hL2 : MemLp f 2) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume :=
  real_plancherel_integral hInt hL2

/-- QA-19.2. The oscillator eigenfunctions (Hermite functions) have dense span in `L²(ℝ)`;
Physlib's completeness theorem with its Plancherel hypothesis discharged. Wrapper of
`oscillator_eigenfunction_complete` (`LandauPlanarCompleteness`). -/
theorem ll_oscillator_eigenfunction_complete (Q : HarmonicOscillator) :
    (Submodule.span ℂ
      (range (fun n => QuantumMechanics.OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n)))).topologicalClosure = ⊤ :=
  oscillator_eigenfunction_complete Q

/-- QA-19.3. Products of Hermite functions in two variables are complete in `L²(ℝ²)`. Wrapper of
`ae_zero_of_orthogonal_hermite_prod` (`LandauPlanarCompleteness`). -/
theorem ll_ae_zero_of_orthogonal_hermite_prod (Q Q' : HarmonicOscillator) {f : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 (volume : Measure (ℝ × ℝ)))
    (hOrth : ∀ n j, ∫ p : ℝ × ℝ,
      starRingEnd ℂ (Q.eigenfunction n p.1 * Q'.eigenfunction j p.2) * f p = 0) :
    f =ᵐ[volume] 0 :=
  ae_zero_of_orthogonal_hermite_prod Q Q' hf hOrth

/-- QA-19.4. Sheared Hermite products are square integrable on the plane. Wrapper of
`shearedHermite_memLp` (`LandauPlanarCompleteness`). -/
theorem ll_shearedHermite_memLp (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) :
    MemLp (shearedHermite Q Q' c n j) 2 (volume : Measure (ℝ × ℝ)) :=
  shearedHermite_memLp Q Q' c n j

/-- QA-19.5. Sheared Hermite products are orthonormal in `L²(ℝ²)`. Wrapper of
`shearedHermite_orthonormal` (`LandauPlanarCompleteness`). -/
theorem ll_shearedHermite_orthonormal (Q Q' : HarmonicOscillator) (c : ℝ) :
    Orthonormal ℂ (fun i : ℕ × ℕ => (shearedHermite_memLp Q Q' c i.1 i.2).toLp _) :=
  shearedHermite_orthonormal Q Q' c

/-- QA-19.6. Sheared Hermite products have dense span in `L²(ℝ²)`. Wrapper of
`shearedHermite_complete` (`LandauPlanarCompleteness`). -/
theorem ll_shearedHermite_complete (Q Q' : HarmonicOscillator) (c : ℝ) :
    (Submodule.span ℂ (range (fun i : ℕ × ℕ =>
      (shearedHermite_memLp Q Q' c i.1 i.2).toLp _))).topologicalClosure = ⊤ :=
  shearedHermite_complete Q Q' c

/-- QA-19.7. The Landau mode is the cyclotron eigenfunction centred at the guiding centre
`ħk/(eB)`. Wrapper of `landauMixedMode_apply` (`LandauPlanarCompleteness`). -/
theorem ll_landauMixedMode_apply (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (Q' : HarmonicOscillator) (n j : ℕ) (x k : ℝ) :
    landauMixedMode m e B hMass hCharge hField Q' n j (x, k) =
      (cyclotronOscillator m e B hMass hCharge hField).eigenfunction n
        (x - guidingCentre e B k) * Q'.eigenfunction j k :=
  landauMixedMode_apply m e B hMass hCharge hField Q' n j x k

/-- QA-19.8. **Fibre equation.** For every momentum label `k`, the Landau-gauge state `e^{iky}
Φ_{n,j}(x, k)` solves the magnetic Schrödinger equation pointwise at the Landau energy `ħω_c(n +
1/2)`. Wrapper of `landauMixedMode_fibre_equation` (`LandauPlanarCompleteness`). -/
theorem ll_landauMixedMode_fibre_equation (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) (k x y : ℝ) :
    magneticHamiltonian 0 m e B
        (fun x' y' => exp (I * k * y') * landauMixedMode m e B hMass hCharge hField Q' n j (x', k))
        x y =
      landauLevel m e B n *
        (exp (I * k * y) * landauMixedMode m e B hMass hCharge hField Q' n j (x, k)) :=
  landauMixedMode_fibre_equation m e B hMass hCharge hField Q' n j k x y

/-- QA-19.9. Every Landau mode is square integrable in the mixed representation. Wrapper of
`landauMixedMode_memLp` (`LandauPlanarCompleteness`). -/
theorem ll_landauMixedMode_memLp (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (Q' : HarmonicOscillator) (n j : ℕ) :
    MemLp (landauMixedMode m e B hMass hCharge hField Q' n j) 2 (volume : Measure (ℝ × ℝ)) :=
  landauMixedMode_memLp m e B hMass hCharge hField Q' n j

/-- QA-19.10. **Landau levels: complete orthonormal eigenbasis.** The Landau modes form a Hilbert
basis of `L²(ℝ²)` in the mixed representation, indexed by the Landau level `n` and the degeneracy
label `j`. Wrapper of `landau_mixed_hilbertBasis` (`LandauPlanarCompleteness`). -/
theorem ll_landau_mixed_hilbertBasis (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (Q' : HarmonicOscillator) :
    ∃ b : HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      ∀ i : ℕ × ℕ, (b i : ℝ × ℝ → ℂ) =ᵐ[volume]
        landauMixedMode m e B hMass hCharge hField Q' i.1 i.2 :=
  landau_mixed_hilbertBasis m e B hMass hCharge hField Q'

/-- QA-19.11. Inner-product Plancherel identity for the inverse integral Fourier transform.
Wrapper of `integral_conj_fourierInv_mul` (`LandauPlanarBasis`). -/
theorem ll_integral_conj_fourierInv_mul {a b : ℝ → ℂ} (ha : Integrable a) (ha2 : MemLp a 2)
    (hb : Integrable b) (hb2 : MemLp b 2) :
    ∫ y, starRingEnd ℂ (𝓕⁻ a y) * 𝓕⁻ b y = ∫ y, starRingEnd ℂ (a y) * b y :=
  integral_conj_fourierInv_mul ha ha2 hb hb2

/-- QA-19.12.  Wrapper of `planarMode_memLp` (`LandauPlanarBasis`). -/
theorem ll_planarMode_memLp (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) :
    MemLp (planarMode Q Q' c n j) 2 (volume : Measure (ℝ × ℝ)) :=
  planarMode_memLp Q Q' c n j

/-- QA-19.13.  Wrapper of `planarMode_orthonormal` (`LandauPlanarBasis`). -/
theorem ll_planarMode_orthonormal (Q Q' : HarmonicOscillator) (c : ℝ) :
    Orthonormal ℂ (fun i : ℕ × ℕ => (planarMode_memLp Q Q' c i.1 i.2).toLp _) :=
  planarMode_orthonormal Q Q' c

/-- QA-19.14.  Wrapper of `planarMode_complete` (`LandauPlanarBasis`). -/
theorem ll_planarMode_complete (Q Q' : HarmonicOscillator) (c : ℝ) :
    (Submodule.span ℂ (range (fun i : ℕ × ℕ =>
      (planarMode_memLp Q Q' c i.1 i.2).toLp _))).topologicalClosure = ⊤ :=
  planarMode_complete Q Q' c

/-- QA-19.15. **Planar Hilbert basis.** The planar modes form a Hilbert basis of `L²(ℝ_x × ℝ_y)`.
Wrapper of `planarMode_hilbertBasis` (`LandauPlanarBasis`). -/
theorem ll_planarMode_hilbertBasis (Q Q' : HarmonicOscillator) (c : ℝ) :
    ∃ b : HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      ∀ i : ℕ × ℕ, (b i : ℝ × ℝ → ℂ) =ᵐ[volume] planarMode Q Q' c i.1 i.2 :=
  planarMode_hilbertBasis Q Q' c

/-- QA-19.16.  Wrapper of `hasDerivAt_kInt_y` (`LandauPlanarBasis`). -/
theorem ll_hasDerivAt_kInt_y (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (p : ℕ) (x y : ℝ) :
    HasDerivAt (fun y' => kInt c u w p x y') (kInt c u w (p + 1) x y) y :=
  hasDerivAt_kInt_y c u w p x y

/-- QA-19.17.  Wrapper of `hasDerivAt_kInt_x` (`LandauPlanarBasis`). -/
theorem ll_hasDerivAt_kInt_x (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (p : ℕ) (x y : ℝ) :
    HasDerivAt (fun x' => kInt c u w p x' y) (kInt c (derivCLM ℂ ℂ u) w p x y) x :=
  hasDerivAt_kInt_x c u w p x y

/-- QA-19.18.  Wrapper of `planarMode_eq_kInt` (`LandauPlanarBasis`). -/
theorem ll_planarMode_eq_kInt (Q Q' : HarmonicOscillator) (c : ℝ) (n j : ℕ) (x y : ℝ) :
    planarMode Q Q' c n j (x, y) = kInt c (eigenSchwartz Q n) (eigenSchwartz Q' j) 0 x y :=
  planarMode_eq_kInt Q Q' c n j x y

/-- QA-19.19. **Planar Landau equation.** Every planar Landau mode solves the magnetic Schrödinger
equation in the Landau gauge pointwise on the plane, at the Landau energy `ħω_c(n + 1/2)`. Wrapper
of `landauPlanarMode_equation` (`LandauPlanarBasis`). -/
theorem ll_landauPlanarMode_equation (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) (x y : ℝ) :
    magneticHamiltonian 0 m e B
        (fun x' y' => landauPlanarMode m e B hMass hCharge hField Q' n j (x', y')) x y =
      landauLevel m e B n * landauPlanarMode m e B hMass hCharge hField Q' n j (x, y) :=
  landauPlanarMode_equation m e B hMass hCharge hField Q' n j x y

section DiagonalOperator

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- QA-19.20. A diagonal operator with real eigenvalues on the span of a Hilbert basis is
essentially self-adjoint. Wrapper of `diagonalOperator_isEssentiallySelfAdjoint`
(`LandauPlanarBasis`). -/
theorem ll_diagonalOperator_isEssentiallySelfAdjoint (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    (diagonalOperator b lam).IsEssentiallySelfAdjoint :=
  diagonalOperator_isEssentiallySelfAdjoint b lam

/-- QA-19.21. The isometric equivalence `b.repr : H ≃ₗᵢ ℓ²` diagonalises the operator: it becomes
multiplication by `λᵢ` on the `i`-th coordinate. Wrapper of `diagonalOperator_unitary`
(`LandauPlanarBasis`). -/
theorem ll_diagonalOperator_unitary (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (x : (diagonalOperator b lam).domain) (i : ι) :
    b.repr (diagonalOperator b lam x) i = (lam i : ℂ) * b.repr x i :=
  diagonalOperator_unitary b lam x i

end DiagonalOperator

/-- QA-19.22. **Operator defined diagonal in the planar Landau basis.** It is essentially self-
adjoint, is diagonalised by the isometric equivalence of `L²(ℝ²)` with `ℓ²(ℕ × ℕ)` given by the
planar basis, with `ħω_c(n + 1/2)` on the coordinates `(n, j)`, and every basis vector is almost
everywhere a pointwise solution of the magnetic Schrödinger equation at that energy. Wrapper of
`landauPlanarHamiltonian_spectral` (`LandauPlanarBasis`). -/
theorem ll_landauPlanarHamiltonian_spectral (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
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
        landauLevel m e B i.1 * landauPlanarMode m e B hMass hCharge hField Q' i.1 i.2 (x, y)) :=
  landauPlanarHamiltonian_spectral m e B hMass hCharge hField Q'

/-- QA-19.23. Schwartz decay of the tensor product `(ξ, k) ↦ f ξ g k` of two Schwartz functions on
`ℝ`. Wrapper of `schwartzTensor_decay` (`LandauSchwartzCore`). -/
theorem ll_schwartzTensor_decay (f g : 𝓢(ℝ, ℂ)) (k n : ℕ) : ∃ C : ℝ, ∀ p : ℝ × ℝ,
    ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun q : ℝ × ℝ => f q.1 * g q.2) p‖ ≤ C :=
  schwartzTensor_decay f g k n

/-- QA-19.24.  Wrapper of `wavePacketSchwartz_apply` (`LandauSchwartzCore`). -/
theorem ll_wavePacketSchwartz_apply (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (x y : ℝ) :
    wavePacketSchwartz c u w (x, y) = kInt c u w 0 x y :=
  wavePacketSchwartz_apply c u w x y

/-- QA-19.25.  Wrapper of `landauModeSchwartz_apply` (`LandauSchwartzCore`). -/
theorem ll_landauModeSchwartz_apply (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) (p : ℝ × ℝ) :
    landauModeSchwartz m e B hMass hCharge hField Q' n j p =
      landauPlanarMode m e B hMass hCharge hField Q' n j p :=
  landauModeSchwartz_apply m e B hMass hCharge hField Q' n j p

/-- QA-19.26. On Schwartz functions the operator is the magnetic Schrödinger operator of QA-37 in
the Landau gauge, acting pointwise. Wrapper of `schwartzLandauOp_apply` (`LandauSchwartzCore`). -/
theorem ll_schwartzLandauOp_apply (m e B : ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) (x y : ℝ) :
    schwartzLandauOp m e B s (x, y) =
      magneticHamiltonian 0 m e B (fun x' y' => s (x', y')) x y :=
  schwartzLandauOp_apply m e B s x y

/-- QA-19.27. The Schwartz-space Landau Hamiltonian is symmetric for the `L²` pairing (integration
by parts). Wrapper of `schwartzLandauOp_symmetric` (`LandauSchwartzCore`). -/
theorem ll_schwartzLandauOp_symmetric (m e B : ℝ) : SchwartzSymmetric (schwartzLandauOp m e B) :=
  schwartzLandauOp_symmetric m e B

/-- QA-19.28. The Schwartz-space Landau Hamiltonian is symmetric. Wrapper of
`landauSchwartzHamiltonian_isSymmetric` (`LandauSchwartzCore`). -/
theorem ll_landauSchwartzHamiltonian_isSymmetric (m e B : ℝ) :
    (landauSchwartzHamiltonian m e B).IsSymmetric :=
  landauSchwartzHamiltonian_isSymmetric m e B

/-- QA-19.29. Every planar Landau basis vector lies in the Schwartz domain and is an eigenvector
of the Schwartz-space operator at its Landau energy. Wrapper of `landauSchwartzHamiltonian_basis`
(`LandauSchwartzCore`). -/
theorem ll_landauSchwartzHamiltonian_basis (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (i : ℕ × ℕ) :
    ∃ hDom : landauPlanarBasis m e B hMass hCharge hField Q' i ∈
        (landauSchwartzHamiltonian m e B).domain,
      landauSchwartzHamiltonian m e B ⟨_, hDom⟩ =
        (landauLevel m e B i.1 : ℂ) • landauPlanarBasis m e B hMass hCharge hField Q' i :=
  landauSchwartzHamiltonian_basis m e B hMass hCharge hField Q' i

/-- QA-19.30. The Schwartz-space operator extends the operator diagonal in the planar Landau
basis. Wrapper of `landauPlanarHamiltonian_le_schwartz` (`LandauSchwartzCore`). -/
theorem ll_landauPlanarHamiltonian_le_schwartz (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    landauPlanarHamiltonian m e B hMass hCharge hField Q' ≤ landauSchwartzHamiltonian m e B :=
  landauPlanarHamiltonian_le_schwartz m e B hMass hCharge hField Q'

/-- QA-19.31. **Closure identification.** The closure of the differential Landau Hamiltonian on
the Schwartz space equals the closure of the operator diagonal in the planar Landau basis, for
every auxiliary oscillator `Q'` labelling the degeneracy index. Wrapper of
`landauSchwartzHamiltonian_closure_eq` (`LandauSchwartzCore`). -/
theorem ll_landauSchwartzHamiltonian_closure_eq (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    (landauSchwartzHamiltonian m e B).closure =
      (landauPlanarHamiltonian m e B hMass hCharge hField Q').closure :=
  landauSchwartzHamiltonian_closure_eq m e B hMass hCharge hField Q'

/-- QA-19.32. **Essential self-adjointness on Schwartz space.** The differential Landau
Hamiltonian with domain `𝓢(ℝ², ℂ)` is essentially self-adjoint. Wrapper of
`landauSchwartzHamiltonian_isEssentiallySelfAdjoint` (`LandauSchwartzCore`). -/
theorem ll_landauSchwartzHamiltonian_isEssentiallySelfAdjoint (m e B : ℝ) (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) :
    (landauSchwartzHamiltonian m e B).IsEssentiallySelfAdjoint :=
  landauSchwartzHamiltonian_isEssentiallySelfAdjoint m e B hMass hCharge hField

/-- QA-19.33. **Landau Hamiltonian on Schwartz space, operator form (QA-19 headline).** The
differential operator on `𝓢(ℝ², ℂ)` is essentially self-adjoint, its closure is the closure of the
operator defined diagonal in the planar Landau basis (for any auxiliary oscillator `Q'`), and
every basis vector `Ψ_{n,j}` lies in its domain with eigenvalue `ħω_c(n + 1/2)`. Wrapper of
`landauSchwartzHamiltonian_spectral` (`LandauSchwartzCore`). -/
theorem ll_landauSchwartzHamiltonian_spectral (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    (landauSchwartzHamiltonian m e B).IsEssentiallySelfAdjoint ∧
    (landauSchwartzHamiltonian m e B).closure =
      (landauPlanarHamiltonian m e B hMass hCharge hField Q').closure ∧
    ∀ i : ℕ × ℕ, ∃ hDom : landauPlanarBasis m e B hMass hCharge hField Q' i ∈
        (landauSchwartzHamiltonian m e B).domain,
      landauSchwartzHamiltonian m e B ⟨_, hDom⟩ =
        (landauLevel m e B i.1 : ℂ) • landauPlanarBasis m e B hMass hCharge hField Q' i :=
  landauSchwartzHamiltonian_spectral m e B hMass hCharge hField Q'

/-- QA-19.35. Every magnetic translate of a planar Landau mode solves the magnetic Schrödinger
equation pointwise at the same Landau energy: each level is invariant under the magnetic
translations of QA-46 (Landau gauge `α = 0`). Wrapper of `magneticTranslation_landauPlanarMode`
(`LandauSchwartzCore`). -/
theorem ll_magneticTranslation_landauPlanarMode (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) (a b x y : ℝ) :
    magneticHamiltonian 0 m e B (magneticTranslation 0 e B a b
        (fun x' y' => landauPlanarMode m e B hMass hCharge hField Q' n j (x', y'))) x y =
      landauLevel m e B n * magneticTranslation 0 e B a b
        (fun x' y' => landauPlanarMode m e B hMass hCharge hField Q' n j (x', y')) x y :=
  magneticTranslation_landauPlanarMode m e B hMass hCharge hField Q' n j a b x y

end Coelestis.AdvancedQuantum
