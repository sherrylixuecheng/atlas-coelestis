import Coelestis.AdvancedQuantum.AharonovBohmKineticClosureAssembly

/-!
# QA-11 · Green energy identity for the punctured-plane magnetic kinetic operator

In the Cartesian convention `Π_v(α) = -i ∂_v - α A_v`,
the kinetic expression `Π_1² + Π_i²` pairs with a smooth compact
core wave function to give the sum of the two integrated squared
momentum norms. This proves nonnegativity of the actual minimal
partial operator on the punctured planar L² space. Each momentum
preserves the core, so its established symmetric pairing applies
to the wave function and its magnetic derivative.

Physical background: Y. Aharonov and D. Bohm (1959),
doi:10.1103/physrev.115.485. The positive form and the choice of a
self-adjoint realization require further results.
Catalogue parent QA-11. Written by GPT-6.2 Sol medium.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace LinearPMap
set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

theorem ab_cartesian_kinetic_green_energy (α : ℝ) (ψ : ℂ → ℂ)
    (hψ : abCartesianCore ψ) :
    (∫ z : ℂ, conj (ψ z) * abCartesianKinetic α ψ z) =
      (abCartesianEnergy α ψ : ℂ) := by
  let P (v : ℂ) : ℂ → ℂ := fun z => abCartesianMomentum α ψ z v
  let Q (v : ℂ) : ℂ → ℂ := fun z => abCartesianMomentum α (P v) z v
  have hP (v : ℂ) : abCartesianCore (P v) :=
    ab_cartesian_momentum_preserves_core α ψ hψ v
  have hQ (v : ℂ) : abCartesianCore (Q v) :=
    ab_cartesian_momentum_preserves_core α (P v) (hP v) v
  have hPair (v : ℂ) : Integrable (fun z => conj (ψ z) * Q v z) (volume : Measure ℂ) := by
    have hContinuous : Continuous (fun z => conj (ψ z) * Q v z) :=
      (Complex.continuous_conj.comp hψ.1.continuous).mul (hQ v).1.continuous
    exact hContinuous.integrable_of_hasCompactSupport (hQ v).2.1.mul_left
  have hSquare (v : ℂ) :
      Integrable (fun z => (‖P v z‖ ^ 2 : ℂ)) (volume : Measure ℂ) := by
    have hNormC : Continuous (fun z => (‖P v z‖ : ℂ)) :=
      Complex.continuous_ofReal.comp (hP v).1.continuous.norm
    have hContinuous : Continuous (fun z => (‖P v z‖ ^ 2 : ℂ)) := by
      change Continuous ((fun z => (‖P v z‖ : ℂ)) ^ 2)
      exact hNormC.pow 2
    let square : ℂ → ℂ := fun w => (‖w‖ : ℂ) ^ 2
    have hCompact : HasCompactSupport (fun z => (‖P v z‖ ^ 2 : ℂ)) := by
      change HasCompactSupport (square ∘ P v)
      exact (hP v).2.1.comp_left (g := square) (by simp [square])
    exact hContinuous.integrable_of_hasCompactSupport hCompact
  have hGreen (v : ℂ) : (∫ z, conj (ψ z) * Q v z) = ∫ z, (‖P v z‖ ^ 2 : ℂ) := by
    calc
      _ = ∫ z, conj (P v z) * P v z :=
        (ab_cartesian_momentum_symmetric α ψ (P v) hψ (hP v) v).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun z => Complex.conj_mul' (P v z))
  have hVolume : (volume : Measure ℂ).restrict ({0}ᶜ : Set ℂ) = volume :=
    restrict_compl_singleton (0 : ℂ)
  rw [abCartesianEnergy, hVolume, ← integral_complex_ofReal]
  change (∫ z, conj (ψ z) * (Q 1 z + Q I z)) =
    ∫ z, ((‖P 1 z‖ ^ 2 + ‖P I z‖ ^ 2 : ℝ) : ℂ)
  simp only [mul_add, Complex.ofReal_add, Complex.ofReal_pow]
  rw [integral_add (hPair 1) (hPair I), integral_add (hSquare 1) (hSquare I),
    hGreen 1, hGreen I]

theorem ab_cartesian_kinetic_core_nonnegative (α : ℝ) :
    ∃ T : ABPlaneL2 →ₗ.[ℂ] ABPlaneL2,
      (T.graph : Set (ABPlaneL2 × ABPlaneL2)) = abCartesianCoreGraph α ∧
      T.HasDenseDomain ∧ T.IsSymmetric ∧ T.IsClosable ∧
      ∀ f : T.domain, 0 ≤ (⟪(f : ABPlaneL2), T f⟫_ℂ).re := by
  obtain ⟨T, hGraph, hDense, hSym, hClose⟩ := ab_cartesian_kinetic_core_closable α
  refine ⟨T, hGraph, hDense, hSym, hClose, ?_⟩
  intro f
  have hEdge : ((f : ABPlaneL2), T f) ∈ abCartesianCoreGraph α := by
    rw [← hGraph]
    exact T.mem_graph f
  obtain ⟨ψ, hψ, hIn, hOut⟩ := hEdge
  have hPair : (∫ z, ⟪((f : ABPlaneL2) : ℂ → ℂ) z, (T f : ℂ → ℂ) z⟫_ℂ
      ∂abPuncturedVolume) =
      ∫ z, conj (ψ z) * abCartesianKinetic α ψ z ∂abPuncturedVolume := by
    refine integral_congr_ae ?_
    filter_upwards [hIn, hOut] with z hP hQ
    rw [RCLike.inner_apply, hP, hQ, mul_comm]
  have hVolume : abPuncturedVolume = (volume : Measure ℂ) := by
    simp only [abPuncturedVolume, restrict_compl_singleton]
  rw [L2.inner_def, hPair, hVolume, ab_cartesian_kinetic_green_energy α ψ hψ,
    Complex.ofReal_re]
  exact integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

end Coelestis.AdvancedQuantum
