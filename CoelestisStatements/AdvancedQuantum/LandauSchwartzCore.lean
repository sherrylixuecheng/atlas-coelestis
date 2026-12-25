import CoelestisStatements.AdvancedQuantum.LandauPlanarBasis
import CoelestisStatements.AdvancedQuantum.LandauMagneticTranslation

/-!
# QA-19 · Landau levels on the plane: the differential Hamiltonian on Schwartz space and its closure

Spinless particle of charge `e > 0` and mass `m > 0` in the plane, uniform field `B > 0`, Landau
gauge `A = (0, B x)` (QA-37 conventions, `α = 0`):
`Πₓ = −iħ∂ₓ`, `Π_y = −iħ∂_y − eBx`, `H = (Πₓ² + Π_y²)/(2m)` (`magneticHamiltonian 0 m e B`).

Stated here, with no hypotheses beyond positivity of `m`, `e`, `B`. The headline result of QA-19
is `landauSchwartzHamiltonian_spectral`: the differential Landau Hamiltonian on `𝓢(ℝ², ℂ)` is
essentially self-adjoint, its closure is the closure of the operator defined diagonal in the planar
Landau basis, and every `Ψ_{n,j}` is a Schwartz-domain eigenvector at `ħω_c(n + 1/2)`.

* **Landau modes are Schwartz.** Each planar Landau mode `Ψ_{n,j}` of `LandauPlanarBasis` is a
  Schwartz function on `ℝ²` (`landauModeSchwartz`). The general wave packet
  `∫ e^{2πiky} u(x − ck) w(k) dk` of Schwartz profiles is Schwartz (`wavePacketSchwartz`).
* **Differential operator on Schwartz space.** `H` acts on `𝓢(ℝ², ℂ)` as a continuous linear map
  agreeing pointwise with `magneticHamiltonian 0 m e B`. It is symmetric for the `L²` pairing.
  `landauSchwartzHamiltonian` is the unbounded operator on `L²(ℝ²)` with domain the Schwartz
  classes. It is densely defined and symmetric.
* **Closure identification.** Its closure equals the closure of the operator defined diagonal in
  the planar Landau basis (`landauPlanarHamiltonian`), for every auxiliary oscillator labelling the
  degeneracy index. Hence the differential Landau Hamiltonian is essentially self-adjoint on
  `𝓢(ℝ²)`. Through this closure identification it is unitarily equivalent to the diagonal operator
  on `ℓ²(ℕ × ℕ)` with eigenvalues `ħω_c(n + 1/2)` (`landauPlanarHamiltonian_spectral` in
  `LandauPlanarBasis`); each level is infinitely degenerate because the basis index `j` runs over
  `ℕ`.
* **Magnetic translates of the modes.** With the magnetic translations of QA-46
  (`LandauMagneticTranslation`, gauge `α = 0`: `T_{a,b}ψ(x, y) = e^{ieBay/ħ} ψ(x − a, y − b)`),
  every magnetic translate of `Ψ_{n,j}` solves the equation at `ħω_c(n + 1/2)`. The commutation of
  `T_{a,b}` with `Πₓ`, `Π_y` and `H` and the translation algebra are QA-46.1–QA-46.10 and are not
  restated here.

Not covered:
* the degeneracy count `eB/h` per unit area (it needs the torus or finite-flux version,
  QA-49–QA-53); only infinite degeneracy on the plane follows here;
* a theorem stating the spectrum of the closure as a set, `σ = {ħω_c(n + 1/2)}`, pure point: it is
  implied by the closure identification and the Hilbert basis of eigenvectors, but not stated;
* the core `C_c^∞(ℝ²)` (the core used is the Schwartz space);
* magnetic translations as unitary operators on `L²(ℝ²)` commuting with the closure (the
  commutation is stated pointwise);
* the torus Fourier synthesis tied to the Hamiltonian domain (QA-49–QA-53);
* the spin Zeeman term and the motion along the field.

`schwartzTensor` and `schwartzTensor_decay` are in
`CoelestisShared.AdvancedQuantum.LandauPlanarModes`, one copy for both trees.

Catalogue: QA-19 (proposed propositions in the round report).
-/

set_option autoImplicit false

open MeasureTheory Set Complex SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace Nat

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension Constants

@[simp]
theorem schwartzTensor_apply (f g : 𝓢(ℝ, ℂ)) (p : ℝ × ℝ) :
    schwartzTensor f g p = f p.1 * g p.2 := by
  sorry

/-- The chirp `(ξ, k) ↦ e^{−2πi c ξ k}`. -/
noncomputable def chirp (c : ℝ) (p : ℝ × ℝ) : ℂ :=
  cexp (((-2 * Real.pi * c * (p.1 * p.2) : ℝ) : ℂ) * I)

/-- The chirp has temperate growth, so multiplication by it preserves Schwartz space. -/
theorem chirp_hasTemperateGrowth (c : ℝ) : (chirp c).HasTemperateGrowth := by
  sorry

/-- The planar wave packet `(x, y) ↦ ∫ e^{2πiky} u(x − c k) w(k) dk` as a Schwartz function on
the plane: the two-dimensional inverse Fourier transform of `e^{−2πicξk} û(ξ) w(k)`. -/
noncomputable def wavePacketSchwartz (c : ℝ) (u w : 𝓢(ℝ, ℂ)) : 𝓢(ℝ × ℝ, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ Complex.equivRealProdCLM.symm
    (𝓕⁻ (compCLMOfContinuousLinearEquiv ℂ Complex.equivRealProdCLM
      (smulLeftCLM ℂ (chirp c) (schwartzTensor (𝓕 u) w))))

theorem wavePacketSchwartz_apply (c : ℝ) (u w : 𝓢(ℝ, ℂ)) (x y : ℝ) :
    wavePacketSchwartz c u w (x, y) = kInt c u w 0 x y := by
  sorry

/-! ### Planar Landau modes are Schwartz functions -/

/-- The planar Landau mode `Ψ_{n,j}` as a Schwartz function on the plane. -/
noncomputable def landauModeSchwartz (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) : 𝓢(ℝ × ℝ, ℂ) :=
  wavePacketSchwartz (planarSlope e B)
    (eigenSchwartz (cyclotronOscillator m e B hMass hCharge hField) n) (eigenSchwartz Q' j)

theorem landauModeSchwartz_apply (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) (p : ℝ × ℝ) :
    landauModeSchwartz m e B hMass hCharge hField Q' n j p =
      landauPlanarMode m e B hMass hCharge hField Q' n j p := by
  sorry

/-! ### The differential Landau Hamiltonian on Schwartz space -/

/-- Directional derivative `∂ᵥ` on `𝓢(ℝ², ℂ)`. -/
noncomputable def schwartzPartial (v : ℝ × ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  SchwartzMap.evalCLM ℂ (ℝ × ℝ) ℂ v ∘L SchwartzMap.fderivCLM ℂ (ℝ × ℝ) ℂ

theorem schwartzPartial_apply (v : ℝ × ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) :
    schwartzPartial v s p = fderiv ℝ s p v := by
  sorry

/-- Kinetic momentum `Πₓ = −iħ∂ₓ` (Landau gauge) on Schwartz space. -/
noncomputable def schwartzKineticX : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (-(I * ((ℏ : ℝ) : ℂ))) • schwartzPartial (1, 0)

/-- Kinetic momentum `Π_y = −iħ∂_y − eBx` (Landau gauge) on Schwartz space. -/
noncomputable def schwartzKineticY (e B : ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (-(I * ((ℏ : ℝ) : ℂ))) • schwartzPartial (0, 1) +
    smulLeftCLM ℂ (fun p : ℝ × ℝ => ((-(e * B) * p.1 : ℝ) : ℂ))

/-- The Landau Hamiltonian `(Πₓ² + Π_y²)/(2m)` as a continuous linear map on `𝓢(ℝ², ℂ)`. -/
noncomputable def schwartzLandauOp (m e B : ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  ((1 / (2 * m) : ℝ) : ℂ) • (schwartzKineticX ∘L schwartzKineticX +
    schwartzKineticY e B ∘L schwartzKineticY e B)

/-- On Schwartz functions the operator is the magnetic Schrödinger operator of QA-37 in the Landau
gauge, acting pointwise. -/
theorem schwartzLandauOp_apply (m e B : ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) (x y : ℝ) :
    schwartzLandauOp m e B s (x, y) =
      magneticHamiltonian 0 m e B (fun x' y' => s (x', y')) x y := by
  sorry

/-! ### Symmetry on Schwartz space -/

/-- Symmetry of a Schwartz-space operator with respect to the `L²` pairing. -/
def SchwartzSymmetric (A : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ)) : Prop :=
  ∀ s t : 𝓢(ℝ × ℝ, ℂ), ∫ p, starRingEnd ℂ (A s p) * t p = ∫ p, starRingEnd ℂ (s p) * A t p

/-- The Schwartz-space Landau Hamiltonian is symmetric for the `L²` pairing (integration by
parts). -/
theorem schwartzLandauOp_symmetric (m e B : ℝ) : SchwartzSymmetric (schwartzLandauOp m e B) := by
  sorry

/-! ### The Schwartz-space Hamiltonian on `L²(ℝ²)` and its closure -/

/-- The inclusion of `𝓢(ℝ², ℂ)` into `L²(ℝ²)`. -/
noncomputable def schwartzL2 : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  toLpCLM ℂ ℂ 2 volume

/-- `𝓢(ℝ², ℂ)` is linearly equivalent to its image in `L²(ℝ²)`. -/
noncomputable def schwartzL2Equiv : 𝓢(ℝ × ℝ, ℂ) ≃ₗ[ℂ] schwartzL2.range :=
  LinearEquiv.ofInjective schwartzL2.toLinearMap (injective_toLp two_ne_zero volume)

/-- **Landau Hamiltonian on Schwartz space.** The magnetic Schrödinger operator
`H = (Πₓ² + Π_y²)/(2m)` of QA-37 in the Landau gauge, as an unbounded operator on `L²(ℝ²)` with
domain the Schwartz functions. -/
noncomputable def landauSchwartzHamiltonian (m e B : ℝ) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  domain := schwartzL2.range
  toFun := schwartzL2.toLinearMap ∘ₗ (schwartzLandauOp m e B).toLinearMap ∘ₗ
    schwartzL2Equiv.symm.toLinearMap

theorem landauSchwartzHamiltonian_domain (m e B : ℝ) :
    (landauSchwartzHamiltonian m e B).domain = schwartzL2.range := by
  sorry

/-- On the class of a Schwartz function `s`, the operator acts as the differential expression
`magneticHamiltonian 0 m e B` applied to `s` pointwise. -/
theorem landauSchwartzHamiltonian_apply_ae (m e B : ℝ) (s : 𝓢(ℝ × ℝ, ℂ)) :
    (landauSchwartzHamiltonian m e B (schwartzL2Equiv s) : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticHamiltonian 0 m e B (fun x y => s (x, y)) p.1 p.2 := by
  sorry

/-- The Schwartz domain is dense in `L²(ℝ²)`. -/
theorem landauSchwartzHamiltonian_hasDenseDomain (m e B : ℝ) :
    (landauSchwartzHamiltonian m e B).HasDenseDomain := by
  sorry

/-- The Schwartz-space Landau Hamiltonian is symmetric. -/
theorem landauSchwartzHamiltonian_isSymmetric (m e B : ℝ) :
    (landauSchwartzHamiltonian m e B).IsSymmetric := by
  sorry

/-- Each planar Landau mode is an eigenvector of the Schwartz-space operator. -/
theorem schwartzLandauOp_landauModeSchwartz (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) :
    schwartzLandauOp m e B (landauModeSchwartz m e B hMass hCharge hField Q' n j) =
      (landauLevel m e B n : ℂ) • landauModeSchwartz m e B hMass hCharge hField Q' n j := by
  sorry

/-- Each planar Landau basis vector is the `L²` class of the Schwartz function `Ψ_{n,j}`. -/
theorem landauPlanarBasis_eq_schwartzL2 (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (i : ℕ × ℕ) :
    landauPlanarBasis m e B hMass hCharge hField Q' i =
      schwartzL2 (landauModeSchwartz m e B hMass hCharge hField Q' i.1 i.2) := by
  sorry

/-- Every planar Landau basis vector lies in the Schwartz domain and is an eigenvector of the
Schwartz-space operator at its Landau energy. -/
theorem landauSchwartzHamiltonian_basis (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (i : ℕ × ℕ) :
    ∃ hDom : landauPlanarBasis m e B hMass hCharge hField Q' i ∈
        (landauSchwartzHamiltonian m e B).domain,
      landauSchwartzHamiltonian m e B ⟨_, hDom⟩ =
        (landauLevel m e B i.1 : ℂ) • landauPlanarBasis m e B hMass hCharge hField Q' i := by
  sorry

/-- The Schwartz-space operator extends the operator diagonal in the planar Landau basis. -/
theorem landauPlanarHamiltonian_le_schwartz (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    landauPlanarHamiltonian m e B hMass hCharge hField Q' ≤ landauSchwartzHamiltonian m e B := by
  sorry

/-- **Closure identification.** The closure of the differential Landau Hamiltonian on the
Schwartz space equals the closure of the operator diagonal in the planar Landau basis, for every
auxiliary oscillator `Q'` labelling the degeneracy index. -/
theorem landauSchwartzHamiltonian_closure_eq (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    (landauSchwartzHamiltonian m e B).closure =
      (landauPlanarHamiltonian m e B hMass hCharge hField Q').closure := by
  sorry

/-- **Essential self-adjointness on Schwartz space.** The differential Landau Hamiltonian with
domain `𝓢(ℝ², ℂ)` is essentially self-adjoint. -/
theorem landauSchwartzHamiltonian_isEssentiallySelfAdjoint (m e B : ℝ) (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) :
    (landauSchwartzHamiltonian m e B).IsEssentiallySelfAdjoint := by
  sorry

/-- **Landau Hamiltonian on Schwartz space, operator form (QA-19 headline).** The differential
operator on `𝓢(ℝ², ℂ)` is essentially self-adjoint, its closure is the closure of the operator
defined diagonal in the planar Landau basis (for any auxiliary oscillator `Q'`), and every basis vector `Ψ_{n,j}` lies
in its domain with eigenvalue `ħω_c(n + 1/2)`. -/
theorem landauSchwartzHamiltonian_spectral (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    (landauSchwartzHamiltonian m e B).IsEssentiallySelfAdjoint ∧
    (landauSchwartzHamiltonian m e B).closure =
      (landauPlanarHamiltonian m e B hMass hCharge hField Q').closure ∧
    ∀ i : ℕ × ℕ, ∃ hDom : landauPlanarBasis m e B hMass hCharge hField Q' i ∈
        (landauSchwartzHamiltonian m e B).domain,
      landauSchwartzHamiltonian m e B ⟨_, hDom⟩ =
        (landauLevel m e B i.1 : ℂ) • landauPlanarBasis m e B hMass hCharge hField Q' i := by
  sorry

/-! ### Magnetic translations of the Landau modes

Magnetic translations and their algebra are QA-46 (`LandauMagneticTranslation`), used here in the
Landau gauge `α = 0`: `magneticTranslation 0 e B a b ψ (x, y) = e^{ieBay/ħ} ψ(x − a, y − b)`.
Their commutation with `Πₓ`, `Π_y` and `H` is QA-46.1, QA-46.2 and QA-46.5; the translation
algebra is QA-46.9 and QA-46.10. -/

/-- Every magnetic translate of a planar Landau mode solves the magnetic Schrödinger equation
pointwise at the same Landau energy: each level is invariant under the magnetic translations of
QA-46 (Landau gauge `α = 0`). -/
theorem magneticTranslation_landauPlanarMode (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) (a b x y : ℝ) :
    magneticHamiltonian 0 m e B (magneticTranslation 0 e B a b
        (fun x' y' => landauPlanarMode m e B hMass hCharge hField Q' n j (x', y'))) x y =
      landauLevel m e B n * magneticTranslation 0 e B a b
        (fun x' y' => landauPlanarMode m e B hMass hCharge hField Q' n j (x', y')) x y := by
  sorry

end Coelestis.AdvancedQuantum
