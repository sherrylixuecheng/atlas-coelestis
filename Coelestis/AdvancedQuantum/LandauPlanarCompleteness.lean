import Coelestis.AdvancedQuantum.LandauTorusUnfoldedBasis
import AnalysisBase.HarmonicAnalysis.FourierPlancherelL1L2
import CoelestisShared.AdvancedQuantum.LandauPlanarModes

/-!
# QA-19 · Landau levels: complete orthonormal Landau-gauge basis of `L²(ℝ²)` in the mixed representation

Spinless particle of charge `e > 0` and mass `m > 0` in the plane, uniform field `B > 0`, Landau
gauge `A = (0, B x)` (QA-37 conventions, `α = 0`). A Landau-gauge state with momentum `ħk` along `y`
is `e^{iky} f(x)`; the Hamiltonian acts on it fibrewise. The mixed representation records a state
by its profile `Φ(x, k)` in the position `x` and the momentum label `k`; this is the representation
reached from `L²(ℝ_x × ℝ_y)` by the partial Fourier transform in `y`, which this file does not
construct.

Proved here, without hypotheses beyond positivity of `m`, `e`, `B`:

* Integral-form Plancherel on `ℝ` for `L¹ ∩ L²` functions, from Mathlib's `L²` Fourier isometry and
  the vendored `L¹ ∩ L²` coincidence lemma (AnalysisBase). This discharges the Plancherel hypothesis
  of Physlib's oscillator completeness theorem, so the Hermite functions are complete in `L²(ℝ)`, and
  the unfolded magnetic-torus modes of QA-52 have dense span unconditionally.
* Products of Hermite functions are complete in `L²(ℝ²)` (Fubini and the one-dimensional result on
  almost every slice), and so are their images under the measure-preserving shear
  `(x, k) ↦ (x − c k, k)`.
* The Landau modes `Φ_{n,j}(x, k) = φₙ(x − x_k) χⱼ(k)`, with `φₙ` the cyclotron-oscillator
  eigenfunctions centred at the guiding centre `x_k = ħk/(eB)` and `χⱼ` the eigenfunctions of an
  arbitrary auxiliary oscillator `Q'` (any orthonormal basis of `L²(ℝ_k)` would do), form a Hilbert
  basis of `L²(ℝ²)`. For every `k`, `e^{iky} Φ_{n,j}(x, k)` solves the magnetic Schrödinger equation
  pointwise at the Landau energy `ħω_c(n + 1/2)` (from QA-37). Hence `L²` splits into the mutually
  orthogonal levels `n ∈ ℕ`, each carrying the infinite orthonormal family `j ∈ ℕ`.

Not covered: the partial Fourier transform `L²(ℝ_x × ℝ_y) → L²(ℝ_x × ℝ_k)` and the identification of
the fibrewise action with the magnetic Hamiltonian on its `L²` domain; the unbounded self-adjoint
operator itself (Mathlib has no usable spectral theory of unbounded operators), so self-adjointness
and the spectrum `{ħω_c(n + 1/2)}` are obtained only in the form of the complete eigenbasis above;
the torus Fourier synthesis on the physical torus.

Integral Plancherel, the Hermite-product completeness and the sheared Hermite products (with
their square integrability, orthonormality and completeness) are in
`CoelestisShared.AdvancedQuantum.LandauPlanarModes`, one copy for both trees.

Catalogue id: QA-19. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set Complex
open scoped ENNReal FourierTransform InnerProductSpace

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension Constants

/-- The oscillator eigenfunctions (Hermite functions) have dense span in `L²(ℝ)`; Physlib's
completeness theorem with its Plancherel hypothesis discharged. -/
theorem oscillator_eigenfunction_complete (Q : HarmonicOscillator) :
    (Submodule.span ℂ
      (range (fun n => QuantumMechanics.OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n)))).topologicalClosure = ⊤ :=
  Q.eigenfunction_completeness (fun hInt hL2 => real_plancherel_integral hInt hL2)

/-- The unfolded magnetic-torus oscillator modes of QA-52 have dense span, with no Plancherel
hypothesis. -/
theorem landau_unfolded_modes_complete_unconditional (N : ℕ) (Q : HarmonicOscillator) :
    (Submodule.span ℂ (range (landauUnfoldedMode N Q))).topologicalClosure = ⊤ :=
  landau_unfolded_modes_complete N Q (fun hInt hL2 => real_plancherel_integral hInt hL2)


/-- Scalar multiples commute with the kinetic momentum `Πₓ`. -/
private lemma kineticX_const_mul (α e B : ℝ) (c : ℂ) (ψ : ℝ → ℝ → ℂ) :
    kineticX α e B (fun x y => c * ψ x y) = fun x y => c * kineticX α e B ψ x y := by
  funext x y
  simp only [kineticX, partialX, deriv_const_mul_field']
  ring

/-- Scalar multiples commute with the kinetic momentum `Π_y`. -/
private lemma kineticY_const_mul (α e B : ℝ) (c : ℂ) (ψ : ℝ → ℝ → ℂ) :
    kineticY α e B (fun x y => c * ψ x y) = fun x y => c * kineticY α e B ψ x y := by
  funext x y
  simp only [kineticY, partialY, deriv_const_mul_field']
  ring

private lemma magneticHamiltonian_const_mul (α m e B : ℝ) (c : ℂ) (ψ : ℝ → ℝ → ℂ) (x y : ℝ) :
    magneticHamiltonian α m e B (fun x y => c * ψ x y) x y =
      c * magneticHamiltonian α m e B ψ x y := by
  simp only [magneticHamiltonian, kineticX_const_mul, kineticY_const_mul]
  ring

/-- Guiding-centre slope `ħ/(eB)`: the guiding centre of momentum label `k` is this times `k`. -/
noncomputable def guidingSlope (e B : ℝ) : ℝ := (ℏ : ℝ) / (e * B)

/-- Landau mode in the mixed representation: `Φ_{n,j}(x, k) = φₙ(x − x_k) χⱼ(k)`, the `n`-th
cyclotron-oscillator eigenfunction centred at the guiding centre `x_k = ħk/(eB)`, times the `j`-th
eigenfunction of the auxiliary oscillator `Q'` in the momentum label `k`. -/
noncomputable def landauMixedMode (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (Q' : HarmonicOscillator) (n j : ℕ) : ℝ × ℝ → ℂ :=
  shearedHermite (cyclotronOscillator m e B hMass hCharge hField) Q' (guidingSlope e B) n j

/-- The Landau mode is the cyclotron eigenfunction centred at the guiding centre `ħk/(eB)`. -/
theorem landauMixedMode_apply (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (Q' : HarmonicOscillator) (n j : ℕ) (x k : ℝ) :
    landauMixedMode m e B hMass hCharge hField Q' n j (x, k) =
      (cyclotronOscillator m e B hMass hCharge hField).eigenfunction n
        (x - guidingCentre e B k) * Q'.eigenfunction j k := by
  simp only [landauMixedMode, shearedHermite, guidingSlope, guidingCentre]
  congr 2
  ring

/-- **Fibre equation.** For every momentum label `k`, the Landau-gauge state
`e^{iky} Φ_{n,j}(x, k)` solves the magnetic Schrödinger equation pointwise at the Landau energy
`ħω_c(n + 1/2)`. -/
theorem landauMixedMode_fibre_equation (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (n j : ℕ) (k x y : ℝ) :
    magneticHamiltonian 0 m e B
        (fun x' y' => exp (I * k * y') * landauMixedMode m e B hMass hCharge hField Q' n j (x', k))
        x y =
      landauLevel m e B n *
        (exp (I * k * y) * landauMixedMode m e B hMass hCharge hField Q' n j (x, k)) := by
  have hψ : (fun x' y' : ℝ =>
        exp (I * k * y') * landauMixedMode m e B hMass hCharge hField Q' n j (x', k)) =
      fun x' y' => Q'.eigenfunction j k * landauState m e B hMass hCharge hField n k x' y' := by
    funext x' y'
    rw [landauMixedMode_apply]
    simp only [landauState]
    ring
  rw [hψ, magneticHamiltonian_const_mul, magneticHamiltonian_landauState, landauMixedMode_apply]
  simp only [landauState]
  ring

/-- Every Landau mode is square integrable in the mixed representation. -/
theorem landauMixedMode_memLp (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (Q' : HarmonicOscillator) (n j : ℕ) :
    MemLp (landauMixedMode m e B hMass hCharge hField Q' n j) 2 (volume : Measure (ℝ × ℝ)) :=
  shearedHermite_memLp _ _ _ n j

/-- **Landau levels: complete orthonormal eigenbasis.** The Landau modes form a Hilbert basis of
`L²(ℝ²)` in the mixed representation, indexed by the Landau level `n` and the degeneracy label `j`. -/
theorem landau_mixed_hilbertBasis (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (Q' : HarmonicOscillator) :
    ∃ b : HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      ∀ i : ℕ × ℕ, (b i : ℝ × ℝ → ℂ) =ᵐ[volume]
        landauMixedMode m e B hMass hCharge hField Q' i.1 i.2 := by
  refine ⟨HilbertBasis.mk
    (shearedHermite_orthonormal (cyclotronOscillator m e B hMass hCharge hField) Q'
      (guidingSlope e B))
    (shearedHermite_complete (cyclotronOscillator m e B hMass hCharge hField) Q'
      (guidingSlope e B)).ge, fun i => ?_⟩
  rw [HilbertBasis.coe_mk]
  exact MemLp.coeFn_toLp _

end Coelestis.AdvancedQuantum
