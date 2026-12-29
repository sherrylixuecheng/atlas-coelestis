import Coelestis.AdvancedQuantum.AharonovBohmPuncturedCoreDense
import Coelestis.AdvancedQuantum.AharonovBohmCartesianMomentumSymmetry
import Mathlib.MeasureTheory.Function.L2Space
import Physlib.QuantumMechanics.Operators.Symmetric

/-!
# QA-11 · Closability of the minimal magnetic kinetic graph

The Cartesian kinetic expression on smooth compactly supported
wave functions away from the origin defines a densely defined
complex linear partial operator on the punctured planar L² space.
The two directional magnetic momentum pairings give symmetry on
this domain. Physlib's densely defined symmetric operator theorem
gives closability of this exact graph.

Physical background: Y. Aharonov and D. Bohm (1959),
doi:10.1103/physrev.115.485. This result concerns the minimal
graph. A self-adjoint realization and scattering require separate
domain and asymptotic analysis. Catalogue parent QA-11.
Written by GPT-6.2 Sol medium.
-/

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate ContDiff InnerProductSpace LinearPMap
set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

private theorem core_add {ψ φ : ℂ → ℂ} (hψ : abCartesianCore ψ) (hφ : abCartesianCore φ) :
    abCartesianCore (ψ + φ) := by
  have hIncluded : tsupport (ψ + φ) ⊆ tsupport ψ ∪ tsupport φ := by
    apply closure_minimal _ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))
    intro z hz
    by_contra hOut
    have hP : ψ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hOut (Or.inl h))
    have hQ : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hOut (Or.inr h))
    exact hz (by simp [hP, hQ])
  exact ⟨hψ.1.add hφ.1, hψ.2.1.add hφ.2.1, fun h => (hIncluded h).elim hψ.2.2 hφ.2.2⟩

private theorem core_smul {ψ : ℂ → ℂ} (hψ : abCartesianCore ψ) (c : ℂ) :
    abCartesianCore (c • ψ) := by
  have hIncluded : tsupport (c • ψ) ⊆ tsupport ψ :=
    tsupport_smul_subset_right (fun _ => c) ψ
  have hSmooth : ContDiff ℝ ∞ (c • ψ) := by
    change ContDiff ℝ ∞ (fun z : ℂ => c * ψ z)
    exact contDiff_const.mul hψ.1
  exact ⟨hSmooth, hψ.2.1.of_isClosed_subset (isClosed_tsupport _) hIncluded,
    fun h => hψ.2.2 (hIncluded h)⟩

private theorem momentum_add (α : ℝ) {ψ φ : ℂ → ℂ} (hψ : abCartesianCore ψ)
    (hφ : abCartesianCore φ) (v : ℂ) :
    (fun z => abCartesianMomentum α (ψ + φ) z v) =
      (fun z => abCartesianMomentum α ψ z v) + (fun z => abCartesianMomentum α φ z v) := by
  funext z
  simp only [abCartesianMomentum, fderiv_add
    (hψ.1.differentiable (by simp) z) (hφ.1.differentiable (by simp) z),
    add_apply, Pi.add_apply]
  ring

private theorem momentum_smul (α : ℝ) {ψ : ℂ → ℂ} (hψ : abCartesianCore ψ) (c v : ℂ) :
    (fun z => abCartesianMomentum α (c • ψ) z v) =
      c • (fun z => abCartesianMomentum α ψ z v) := by
  funext z
  have hDiff : fderiv ℝ (c • ψ) z = c • fderiv ℝ ψ z :=
    fderiv_const_mul (hψ.1.differentiable (by simp) z) c
  simp only [abCartesianMomentum, hDiff, smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem kinetic_add (α : ℝ) {ψ φ : ℂ → ℂ} (hψ : abCartesianCore ψ)
    (hφ : abCartesianCore φ) :
    abCartesianKinetic α (ψ + φ) = abCartesianKinetic α ψ + abCartesianKinetic α φ := by
  let P (v : ℂ) (f : ℂ → ℂ) := fun z => abCartesianMomentum α f z v
  have hP (v : ℂ) (f : ℂ → ℂ) (hf : abCartesianCore f) : abCartesianCore (P v f) :=
    ab_cartesian_momentum_preserves_core α f hf v
  have hSquare (v : ℂ) :
      P v (P v (ψ + φ)) = P v (P v ψ) + P v (P v φ) := by
    change P v (P v (ψ + φ)) = _
    have hFirst : P v (ψ + φ) = P v ψ + P v φ := momentum_add α hψ hφ v
    rw [hFirst]
    exact momentum_add α (hP v ψ hψ) (hP v φ hφ) v
  funext z
  change P 1 (P 1 (ψ + φ)) z + P I (P I (ψ + φ)) z =
    (P 1 (P 1 ψ) z + P I (P I ψ) z) + (P 1 (P 1 φ) z + P I (P I φ) z)
  simp only [hSquare, Pi.add_apply]
  ring

private theorem kinetic_smul (α : ℝ) {ψ : ℂ → ℂ} (hψ : abCartesianCore ψ) (c : ℂ) :
    abCartesianKinetic α (c • ψ) = c • abCartesianKinetic α ψ := by
  let P (v : ℂ) (f : ℂ → ℂ) := fun z => abCartesianMomentum α f z v
  have hSquare (v : ℂ) : P v (P v (c • ψ)) = c • P v (P v ψ) := by
    have hFirst : P v (c • ψ) = c • P v ψ := momentum_smul α hψ c v
    rw [hFirst]
    exact momentum_smul α (ab_cartesian_momentum_preserves_core α ψ hψ v) c v
  funext z
  change P 1 (P 1 (c • ψ)) z + P I (P I (c • ψ)) z =
    c * (P 1 (P 1 ψ) z + P I (P I ψ) z)
  simp only [hSquare, Pi.smul_apply, smul_eq_mul, mul_add]

private def kineticGraphSubmodule (α : ℝ) : Submodule ℂ (ABPlaneL2 × ABPlaneL2) where
  carrier := abCartesianCoreGraph α
  zero_mem' := by
    refine ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, Lp.coeFn_zero _ _ _, ?_⟩
    have hKineticZero : abCartesianKinetic α 0 = 0 := by
      funext z
      simp [abCartesianKinetic, abCartesianMomentum, fderiv_const_apply]
    rw [hKineticZero]
    exact Lp.coeFn_zero ℂ 2 abPuncturedVolume
  add_mem' := by
    rintro ⟨f, g⟩ ⟨f', g'⟩ ⟨ψ, hψ, hIn, hOut⟩ ⟨φ, hφ, hIn', hOut'⟩
    refine ⟨ψ + φ, core_add hψ hφ, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add f f', hIn, hIn'] with z hAdd hP hQ
      exact hAdd.trans (by simp [Pi.add_apply, hP, hQ])
    · filter_upwards [Lp.coeFn_add g g', hOut, hOut'] with z hAdd hP hQ
      exact hAdd.trans (by rw [kinetic_add α hψ hφ]; simp [Pi.add_apply, hP, hQ])
  smul_mem' := by
    rintro c ⟨f, g⟩ ⟨ψ, hψ, hIn, hOut⟩
    refine ⟨c • ψ, core_smul hψ c, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c f, hIn] with z hSmul hP
      exact hSmul.trans (by simp [Pi.smul_apply, hP])
    · filter_upwards [Lp.coeFn_smul c g, hOut] with z hSmul hP
      exact hSmul.trans (by rw [kinetic_smul α hψ c]; simp [Pi.smul_apply, hP])

theorem ab_cartesian_kinetic_core_closable (α : ℝ) :
    ∃ T : ABPlaneL2 →ₗ.[ℂ] ABPlaneL2, (T.graph : Set (ABPlaneL2 × ABPlaneL2)) =
      abCartesianCoreGraph α ∧ T.HasDenseDomain ∧ T.IsSymmetric ∧ T.IsClosable := by
  let G := kineticGraphSubmodule α
  let T := G.toLinearPMap
  have hVertical (p : ABPlaneL2 × ABPlaneL2) (hp : p ∈ G) (hZero : p.1 = 0) : p.2 = 0 := by
    obtain ⟨f, g⟩ := p
    change f = 0 at hZero
    subst f
    exact ab_cartesian_L2_core_graph_single_valued α hp (G.zero_mem)
  have hGraph : (T.graph : Set (ABPlaneL2 × ABPlaneL2)) = abCartesianCoreGraph α := by
    exact congrArg (fun S : Submodule ℂ (ABPlaneL2 × ABPlaneL2) =>
      (S : Set (ABPlaneL2 × ABPlaneL2))) (G.toLinearPMap_graph_eq hVertical)
  have hDense : T.HasDenseDomain := by
    refine ab_cartesian_L2_punctured_core_dense.mono ?_
    intro f hf
    obtain ⟨ψ, hψ, hRep⟩ := hf
    obtain ⟨f', g, hRep', _, hPair⟩ := ab_cartesian_L2_core_graph_exists α ψ hψ
    have hEq : f' = f := Lp.ext (hRep'.trans hRep.symm)
    subst f'
    rw [← hGraph] at hPair
    exact LinearPMap.mem_domain_of_mem_graph hPair
  have hSym : T.IsSymmetric := by
    intro f g
    have hEdges (p : T.domain) : ((p : ABPlaneL2), T p) ∈ abCartesianCoreGraph α := by
      rw [← hGraph]
      exact T.mem_graph p
    obtain ⟨ψ, hψ, hInψ, hOutψ⟩ := hEdges f
    obtain ⟨φ, hφ, hInφ, hOutφ⟩ := hEdges g
    have hLeft : (∫ z, ⟪(T f : ℂ → ℂ) z, ((g : ABPlaneL2) : ℂ → ℂ) z⟫_ℂ
        ∂abPuncturedVolume) =
        ∫ z, conj (abCartesianKinetic α ψ z) * φ z ∂abPuncturedVolume := by
      refine integral_congr_ae ?_
      filter_upwards [hOutψ, hInφ] with z hP hQ
      rw [RCLike.inner_apply, hP, hQ, mul_comm]
    have hRight : (∫ z, ⟪((f : ABPlaneL2) : ℂ → ℂ) z, (T g : ℂ → ℂ) z⟫_ℂ
        ∂abPuncturedVolume) =
        ∫ z, conj (ψ z) * abCartesianKinetic α φ z ∂abPuncturedVolume := by
      refine integral_congr_ae ?_
      filter_upwards [hInψ, hOutφ] with z hP hQ
      rw [RCLike.inner_apply, hP, hQ, mul_comm]
    have hVolume : abPuncturedVolume = (volume : Measure ℂ) := by
      simp only [abPuncturedVolume, restrict_compl_singleton]
    change ⟪T f, (g : ABPlaneL2)⟫_ℂ = ⟪(f : ABPlaneL2), T g⟫_ℂ
    rw [L2.inner_def, L2.inner_def, hLeft, hRight, hVolume]
    exact ab_cartesian_kinetic_symmetric α ψ φ hψ hφ
  exact ⟨T, hGraph, hDense, hSym, hSym.isClosable hDense⟩

end Coelestis.AdvancedQuantum
