import Coelestis.SolidElectronic.WannierGraphResolvent
import CoelestisShared.WannierCellBlochPhase
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Module

/-!
# BS-15 · Analytic Bloch phases on the cell Hilbert space

The Bloch multiplication phases on a compact cell act on its complex
L² space. The bounded cell coordinates make the phase entire in momentum.
For the reciprocal lattice convention see Brouder et al.,
https://doi.org/10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex MeasureTheory Set
open scoped Classical InnerProduct

namespace Coelestis.SolidElectronic

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- The Bloch phase multiplies a wavefunction by the scalar exponential
of the momentum-coordinate pairing almost everywhere. -/
theorem wannier_cell_bloch_phase_ae (μ : Measure K) (q : Fin 3 → C(K, ℝ))
    (z : Fin 3 → ℂ) (f : Lp ℂ 2 μ) :
    wannierCellBlochPhase μ q z f =ᵐ[μ] fun x =>
      Complex.exp (∑ k, z k * (I * (q k x : ℂ))) * f x :=
  WannierCellPhase.ae μ q z f

/-- The phase is entire as an operator-valued function of momentum. -/
theorem wannier_cell_bloch_phase_analytic (μ : Measure K) (q : Fin 3 → C(K, ℝ))
    (z : Fin 3 → ℂ) :
    AnalyticAt ℂ (wannierCellBlochPhase μ q) z :=
  ((wannierCellMultiplier μ).analyticAt _).comp
    ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp ((wannierCellPhaseGenerator q).analyticAt z))

/-- Phase multiplication trivializes the reciprocal-coordinate action. -/
theorem wannier_cell_bloch_phase_trivializes (μ : Measure K) (q : Fin 3 → C(K, ℝ))
    (z : Fin 3 → ℂ) (k : Fin 3) :
    wannierCellBlochPhase μ q (Function.update z k (z k + 2 * Real.pi)) *
      (wannierCellBlochTranslation μ q k).toContinuousLinearMap = wannierCellBlochPhase μ q z :=
  WannierCellPhase.trivializes μ q z k

/-- Real-momentum phases are unitary, with the opposite phase as inverse. -/
theorem wannier_cell_bloch_phase_unitary (μ : Measure K) (q : Fin 3 → C(K, ℝ))
    (x : Fin 3 → ℝ) :
    let z : Fin 3 → ℂ := fun k => x k
    star (wannierCellBlochPhase μ q z) = Ring.inverse (wannierCellBlochPhase μ q z) :=
  WannierCellPhase.unitary μ q x

/-- Ordinary Cartesian coordinates on the closed unit cube. -/
def wannierUnitCubeCoordinates : Fin 3 → C(Fin 3 → unitInterval, ℝ) :=
  fun k => ⟨fun x => (x k : ℝ), continuous_subtype_val.comp (continuous_apply k)⟩

/-- The kinetic Bloch polynomial from a zero-momentum Hamiltonian and
three graph-bounded momentum operators, in units with kinetic energy p². -/
noncomputable def wannierBlochGraphPolynomial {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J H₀ : D →L[ℂ] E) (P : Fin 3 → D →L[ℂ] E) (z : Fin 3 → ℂ) :
    D →L[ℂ] E :=
  H₀ + ∑ k, ((2 * z k) • P k + (z k)^2 • J)

/-- The kinetic Bloch polynomial is entire in the graph-operator norm. -/
theorem wannier_bloch_graph_polynomial_analytic {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J H₀ : D →L[ℂ] E) (P : Fin 3 → D →L[ℂ] E) (z : Fin 3 → ℂ) :
    AnalyticAt ℂ (wannierBlochGraphPolynomial J H₀ P) z := by
  have hTerm (k : Fin 3) : AnalyticAt ℂ
      (fun w : Fin 3 → ℂ => (2 * w k) • P k + (w k)^2 • J) z := by
    have hk : AnalyticAt ℂ (fun w : Fin 3 → ℂ => w k) z :=
      (ContinuousLinearMap.proj k : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z
    exact ((analyticAt_const.mul hk).smul analyticAt_const).add ((hk.pow 2).smul analyticAt_const)
  have hBase : AnalyticAt ℂ (fun _ : Fin 3 → ℂ => H₀) z := analyticAt_const
  unfold wannierBlochGraphPolynomial
  simp only [Fin.sum_univ_three]
  exact hBase.fun_add (((hTerm 0).fun_add (hTerm 1)).fun_add (hTerm 2))

/-- First- and second-order momentum shift identities on the common
domain imply covariance of the whole polynomial family. -/
theorem wannier_bloch_graph_polynomial_covariant {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J H₀ : D →L[ℂ] E) (P : Fin 3 → D →L[ℂ] E)
    (S : Fin 3 → D ≃L[ℂ] D) (T : Fin 3 → E ≃L[ℂ] E)
    (hJ : ∀ k x, J (S k x) = T k (J x))
    (hP : ∀ k j x, P j (S k x) =
      T k (P j x - if j = k then (2 * (Real.pi : ℂ)) • J x else 0))
    (hH₀ : ∀ k x, H₀ (S k x) =
      T k (H₀ x - (4 * (Real.pi : ℂ)) • P k x + (2 * (Real.pi : ℂ))^2 • J x))
    (z : Fin 3 → ℂ) (k : Fin 3) (x : D) :
    wannierBlochGraphPolynomial J H₀ P (Function.update z k (z k + 2 * Real.pi)) (S k x) =
      T k (wannierBlochGraphPolynomial J H₀ P z x) := by
  simp only [wannierBlochGraphPolynomial, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, hJ, hH₀, hP,
    map_add, map_sub, map_smul, map_sum, Fin.sum_univ_three]
  fin_cases k <;> simp [Function.update_apply] <;> module

/-- The cell phase supplies a periodic trivialization for a covariant graph
Hamiltonian on L². The flux criterion concerns the Riesz eigencluster
of the realized graph family. -/
theorem wannier_cell_graph_hamiltonian_localization_criterion {D ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D] {r : ℕ}
    (μ : Measure K) (q : Fin 3 → C(K, ℝ))
    (J : D →L[ℂ] Lp ℂ 2 μ) (H : (Fin 3 → ℂ) → D →L[ℂ] Lp ℂ 2 μ)
    (S : Fin 3 → D ≃L[ℂ] D)
    (hInc : ∀ k x, J (S k x) = wannierCellBlochTranslation μ q k (J x))
    (hHCov : ∀ z k x, H (Function.update z k (z k + 2 * Real.pi)) (S k x) =
      wannierCellBlochTranslation μ q k (H z x))
    (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ H s)
    (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hRes : ∀ (x : Fin 3 → ℝ), ∀ w ∈ Metric.sphere c R,
      WannierGraphInvertible (w • J - H (fun i => (x i : ℂ))))
    (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ (Lp ℂ 2 μ)) (u : (Fin 3 → ℝ) → ι → D)
    (eig : (Fin 3 → ℝ) → ι → ℝ)
    (hJ : ∀ x i, J (u x i) = b x i)
    (hEig : ∀ x i, H (fun k => (x k : ℂ)) (u x i) = (eig x i : ℂ) • b x i)
    (C : (Fin 3 → ℝ) → Finset ι)
    (hC : ∀ x i, i ∈ C x ↔ (eig x i : ℂ) ∈ Metric.ball c R)
    (hRank : ∀ x, (C x).card = r + 1) :
    let U := wannierCellBlochPhase μ q
    let Q (z : Fin 3 → ℂ) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
    let t := s ∩ {z | ∀ w ∈ Metric.sphere c R, WannierGraphInvertible (w • J - H z)}
    IsOpen t ∧ (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
    ∃ (W : Submodule ℂ (Lp ℂ 2 μ)) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ β : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W,
        (WannierThreeFaceFluxZero
          (fun p => wannierHilbertCompressedMatrix W β (Q (wannierGappedMomentum p))) ↔
          WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  exact wannier_covariant_graph_hamiltonian_localization_criterion J H S
    (wannierCellBlochTranslation μ q) hInc hHCov (wannierCellBlochPhase μ q) s hs hReal hHol
    (fun z _ => wannier_cell_bloch_phase_analytic μ q z)
    (WannierCellPhase.isUnit μ q) (wannier_cell_bloch_phase_unitary μ q)
    (wannier_cell_bloch_phase_trivializes μ q)
    c hR hRes b u eig hJ hEig C hC hRank

/-- The cell localization criterion for the kinetic Bloch polynomial.
Only the three generator shift identities and the zero-momentum shift
identity are needed to supply graph covariance. -/
theorem wannier_cell_polynomial_hamiltonian_localization_criterion {D ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D] {r : ℕ}
    (μ : Measure K) (q : Fin 3 → C(K, ℝ))
    (J H₀ : D →L[ℂ] Lp ℂ 2 μ) (P : Fin 3 → D →L[ℂ] Lp ℂ 2 μ)
    (S : Fin 3 → D ≃L[ℂ] D)
    (hInc : ∀ k x, J (S k x) = wannierCellBlochTranslation μ q k (J x))
    (hP : ∀ k j x, P j (S k x) = wannierCellBlochTranslation μ q k
      (P j x - if j = k then (2 * (Real.pi : ℂ)) • J x else 0))
    (hH₀ : ∀ k x, H₀ (S k x) = wannierCellBlochTranslation μ q k
      (H₀ x - (4 * (Real.pi : ℂ)) • P k x + (2 * (Real.pi : ℂ))^2 • J x))
    (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hRes : ∀ (x : Fin 3 → ℝ), ∀ w ∈ Metric.sphere c R,
      WannierGraphInvertible (w • J - wannierBlochGraphPolynomial J H₀ P (fun i => (x i : ℂ))))
    (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ (Lp ℂ 2 μ)) (u : (Fin 3 → ℝ) → ι → D)
    (eig : (Fin 3 → ℝ) → ι → ℝ)
    (hJ : ∀ x i, J (u x i) = b x i)
    (hEig : ∀ x i, wannierBlochGraphPolynomial J H₀ P (fun k => (x k : ℂ)) (u x i) = (eig x i : ℂ) • b x i)
    (C : (Fin 3 → ℝ) → Finset ι)
    (hC : ∀ x i, i ∈ C x ↔ (eig x i : ℂ) ∈ Metric.ball c R)
    (hRank : ∀ x, (C x).card = r + 1) :
    let U := wannierCellBlochPhase μ q
    let Q (z : Fin 3 → ℂ) := U z * wannierGraphRiesz J (wannierBlochGraphPolynomial J H₀ P z) c R * Ring.inverse (U z)
    let t := {z | ∀ w ∈ Metric.sphere c R, WannierGraphInvertible (w • J - wannierBlochGraphPolynomial J H₀ P z)}
    IsOpen t ∧ (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
    ∃ (W : Submodule ℂ (Lp ℂ 2 μ)) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ β : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W,
        (WannierThreeFaceFluxZero
          (fun p => wannierHilbertCompressedMatrix W β (Q (wannierGappedMomentum p))) ↔
          WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  simpa only [univ_inter] using wannier_cell_graph_hamiltonian_localization_criterion μ q J
    (wannierBlochGraphPolynomial J H₀ P) S hInc
    (wannier_bloch_graph_polynomial_covariant J H₀ P S (wannierCellBlochTranslation μ q)
      hInc hP hH₀)
    univ isOpen_univ (fun _ => mem_univ _)
    (fun z _ => wannier_bloch_graph_polynomial_analytic J H₀ P z)
    c hR hRes b u eig hJ hEig C hC hRank

end Coelestis.SolidElectronic
