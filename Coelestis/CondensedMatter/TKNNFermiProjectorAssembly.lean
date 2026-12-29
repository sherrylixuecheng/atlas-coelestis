import Coelestis.CondensedMatter.TKNNCompositeHallAssembly
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# CD-12 · Composite TKNN quantization for a Fermi cutoff

For a finite-dimensional Hermitian Bloch Hamiltonian, the occupied projector is
the functional calculus of the indicator of `(-∞, μ)`. The spectral theorem
supplies a unitary energy basis at each momentum. Occupied and empty indices
lie on opposite sides of the Fermi energy, so the interband denominators are
nonzero even with degeneracies inside either sector. The projector commutes
with the Hamiltonian, and the pointwise Kubo identity gives its signed
curvature. A supplied C² orthonormal frame and periodic edge values then give
the integer conductance on the Brillouin square. Frame existence and smoothness
of the spectral projector from Hamiltonian hypotheses alone are separate issues.
-/

set_option autoImplicit false
open MeasureTheory Coelestis.SolidElectronic
open scoped Matrix

namespace Coelestis.CondensedMatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spectral projector onto energies strictly below `μ`. Every function
on the finite real spectrum is continuous in its subspace topology. -/
noncomputable def tknnFermiProjector (μ : ℝ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if x < μ then 1 else 0) H

/-- Occupied labels in Mathlib's pointwise Hermitian eigenbasis. -/
noncomputable def tknnFermiOccupation (μ : ℝ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    Finset ι :=
  Finset.univ.filter fun i => hH.eigenvalues i < μ

/-- The interband Kubo sum with occupation prescribed by the Fermi cutoff.
The Hamiltonian derivatives are taken in the fixed orbital coordinates. -/
noncomputable def tknnFermiHallIntegrand
    (μ : ℝ) (A : ℝ × ℝ → Matrix ι ι ℂ) (k : ℝ × ℝ) (hHerm : (A k).IsHermitian) : ℂ :=
  tknnMatrixHallIntegrand A k hHerm.eigenvectorUnitary hHerm.eigenvalues
    (tknnFermiOccupation μ hHerm)

/-- Kubo Hall conductance for a Fermi cutoff on the positively oriented
Brillouin square. The integrated density takes the real part. -/
noncomputable def tknnFermiHallConductance (e hbar μ : ℝ) (A : ℝ × ℝ → Matrix ι ι ℂ)
    (hHerm : ∀ k, (A k).IsHermitian) : ℝ :=
  e ^ 2 / hbar * (1 / (2 * Real.pi) ^ 2) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      (tknnFermiHallIntegrand μ A (x, y) (hHerm (x, y))).re

private lemma tknn_fermiProjector_spectral (μ : ℝ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    tknnFermiProjector μ H = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
      (tknnOccupationProjector (tknnFermiOccupation μ hH)) := by
  rw [tknnFermiProjector, hH.cfc_eq, Matrix.IsHermitian.cfc]
  congr 1
  unfold tknnOccupationProjector
  congr 1
  funext i
  by_cases hi : hH.eigenvalues i < μ <;>
    simp [Function.comp_apply, tknnFermiOccupation, hi]

/-- For a differentiable Fermi projector, the real interband Hall density is
minus the imaginary projector commutator trace. No smooth energy basis or
nondegeneracy inside either spectral sector is required. -/
theorem tknnFermiHallIntegrand_eq_neg_projectorTraceCurvature
    (μ : ℝ) (A : ℝ × ℝ → Matrix ι ι ℂ) (k : ℝ × ℝ)
    (hHerm : ∀ q, (A q).IsHermitian)
    (hFermiGap : μ ∉ spectrum ℝ (A k))
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) k)
    (hP : ∀ i j, DifferentiableAt ℝ (fun q => tknnFermiProjector μ (A q) i j) k) :
    (tknnFermiHallIntegrand μ A k (hHerm k)).re =
      -wannierProjectorTraceCurvature (fun q => tknnFermiProjector μ (A q)) (1, 0) (0, 1) k := by
  have hIdem (q : ℝ × ℝ) :
      tknnFermiProjector μ (A q) * tknnFermiProjector μ (A q) =
        tknnFermiProjector μ (A q) := by
    rw [tknn_fermiProjector_spectral μ (hHerm q), ← map_mul]
    congr 1
    unfold tknnOccupationProjector
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i ∈ tknnFermiOccupation μ (hHerm q) <;> simp [hi]
  have hComm (q : ℝ × ℝ) :
      A q * tknnFermiProjector μ (A q) = tknnFermiProjector μ (A q) * A q := by
    rw [tknn_fermiProjector_spectral μ (hHerm q)]
    conv_lhs =>
      arg 1
      rw [(hHerm q).spectral_theorem]
    conv_rhs =>
      arg 2
      rw [(hHerm q).spectral_theorem]
    rw [← map_mul, ← map_mul]
    congr 1
    unfold tknnOccupationProjector
    simp only [Matrix.diagonal_mul_diagonal, mul_comm]
  let W : Matrix ι ι ℂ := (hHerm k).eigenvectorUnitary
  have hUnit : W * Wᴴ = 1 := Unitary.coe_mul_star_self (hHerm k).eigenvectorUnitary
  have hUnit' : Wᴴ * W = 1 := Unitary.coe_star_mul_self (hHerm k).eigenvectorUnitary
  have hEnergy : Wᴴ * A k * W = Matrix.diagonal (fun i => ((hHerm k).eigenvalues i : ℂ)) := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal, W] using
      (hHerm k).conjStarAlgAut_star_eigenvectorUnitary
  have hOcc : Wᴴ * tknnFermiProjector μ (A k) * W =
      tknnOccupationProjector (tknnFermiOccupation μ (hHerm k)) := by
    rw [tknn_fermiProjector_spectral μ (hHerm k), Unitary.conjStarAlgAut_apply]
    change Wᴴ * (W * _ * Wᴴ) * W = _
    simp only [← Matrix.mul_assoc, hUnit', Matrix.one_mul]
    rw [Matrix.mul_assoc, hUnit', Matrix.mul_one]
  have hGap : ∀ n ∈ tknnFermiOccupation μ (hHerm k),
      ∀ m ∉ tknnFermiOccupation μ (hHerm k), (hHerm k).eigenvalues n ≠ (hHerm k).eigenvalues m := by
    intro n hn m hm
    have hnLt : (hHerm k).eigenvalues n < μ := by simpa [tknnFermiOccupation] using hn
    have hmLe : μ ≤ (hHerm k).eigenvalues m := by simpa [tknnFermiOccupation, not_lt] using hm
    have hmNe : μ ≠ (hHerm k).eigenvalues m := fun h =>
      hFermiGap (h ▸ (hHerm k).eigenvalues_mem_spectrum_real m)
    exact (hnLt.trans (lt_of_le_of_ne hmLe hmNe)).ne
  exact tknnMatrixHallIntegrand_eq_neg_projectorTraceCurvature A
    (fun q => tknnFermiProjector μ (A q)) k W (hHerm k).eigenvalues
    (tknnFermiOccupation μ (hHerm k)) hA hP hIdem hComm hUnit hEnergy hOcc hGap

/-- For a supplied smooth orthonormal frame of a periodic Fermi projector,
the signed Chern integral is an integer and the Brillouin-zone interband Hall
conductance equals that integer times `e²/(2πℏ)`. The gap excludes the Fermi
energy from the spectrum, with no internal band isolation assumption. -/
theorem tknn_fermiHallConductance_integer_of_periodic_projector
    {r : Type*} [Fintype r] [DecidableEq r] (e hbar μ : ℝ)
    (A : ℝ × ℝ → Matrix ι ι ℂ) (U : ℝ × ℝ → Matrix ι r ℂ)
    (hHerm : ∀ k, (A k).IsHermitian)
    (hFermiGap : ∀ k, μ ∉ spectrum ℝ (A k))
    (hA : ∀ i j, Differentiable ℝ (fun k => A k i j))
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1)
    (hFrame : ∀ k, U k * (U k)ᴴ = tknnFermiProjector μ (A k))
    (hPeriodicX : ∀ y, tknnFermiProjector μ (A (2 * Real.pi, y)) =
      tknnFermiProjector μ (A (0, y)))
    (hPeriodicY : ∀ x, tknnFermiProjector μ (A (x, 2 * Real.pi)) =
      tknnFermiProjector μ (A (x, 0))) :
    ∃ C : ℤ, tknnProjectorChernIntegral (fun q => tknnFermiProjector μ (A q)) = C ∧
      tknnFermiHallConductance e hbar μ A hHerm = e ^ 2 / (2 * Real.pi * hbar) * C := by
  have hFrameEq : (fun q => U q * (U q)ᴴ) = (fun q => tknnFermiProjector μ (A q)) :=
    funext hFrame
  have hP : ∀ i j, Differentiable ℝ (fun k => tknnFermiProjector μ (A k) i j) := by
    intro i j k
    simp only [← hFrame]
    change DifferentiableAt ℝ (fun q => ∑ a, U q i a * star (U q j a)) k
    have hTerm (a : r) : DifferentiableAt ℝ (fun q => U q i a * star (U q j a)) k := by
      have hUi := (hSmooth i a).differentiable (by norm_num) k
      have hUj := (hSmooth j a).differentiable (by norm_num) k
      exact hUi.mul (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp k hUj)
    exact (HasFDerivAt.fun_sum (fun a _ => (hTerm a).hasFDerivAt)).differentiableAt
  obtain ⟨c, hFlux⟩ := tknn_composite_periodic_projector_flux_integer U hSmooth hIso
    (fun y => by simpa only [hFrame] using hPeriodicX y)
    (fun x => by simpa only [hFrame] using hPeriodicY x)
  rw [hFrameEq] at hFlux
  have hChern : tknnProjectorChernIntegral (fun q => tknnFermiProjector μ (A q)) =
      ((-c : ℤ) : ℝ) := by
    unfold tknnProjectorChernIntegral
    rw [hFlux, Int.cast_neg]
    have hPeriod : 2 * Real.pi ≠ 0 := by positivity
    field_simp
  have hPoint (k : ℝ × ℝ) := tknnFermiHallIntegrand_eq_neg_projectorTraceCurvature
    μ A k hHerm (hFermiGap k) (fun i j => hA i j k) (fun i j => hP i j k)
  refine ⟨-c, hChern, ?_⟩
  rw [← hChern]
  unfold tknnFermiHallConductance tknnProjectorChernIntegral
  simp_rw [hPoint, intervalIntegral.integral_neg]
  ring

end Coelestis.CondensedMatter
