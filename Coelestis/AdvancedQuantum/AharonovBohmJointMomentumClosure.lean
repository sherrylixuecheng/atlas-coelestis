import Coelestis.AdvancedQuantum.AharonovBohmKineticEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# QA-11 · The jointly closed magnetic momentum and integer winding

Use the Hilbert sum of two copies of the punctured-plane L² space as
the target of the two Cartesian magnetic momenta. The actual
smooth compact core determines a densely defined complex linear
partial map to this sum. Its adjoint domain contains the dense
product core, since on that core the sum of the two coordinate
momenta is a formal adjoint witness. Thus the joint graph is
closable. The phase unitary acts componentwise on the target,
and transports the actual graph and its closure under an integer
flux shift.

Physical background: Y. Aharonov and D. Bohm (1959),
doi:10.1103/physrev.115.485. The closed joint graph supplies a form
domain. The self-adjoint operator represented by that form and
its radial boundary condition are separate results.
Catalogue parent QA-11. Written by GPT-6.2 Sol medium.
-/

open Complex MeasureTheory Set Filter WithLp
open scoped ComplexConjugate ContDiff InnerProductSpace LinearPMap
set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

/-- The Hilbert sum of the two wave-function components. -/
noncomputable abbrev ABMomentumL2 := PiLp 2 (fun _ : Fin 2 => ABPlaneL2)

/-- The two real unit coordinate directions of the complex plane. -/
noncomputable def abMomentumDirection (i : Fin 2) : ℂ := if i = 0 then 1 else I

/-- Exact L² representatives of both momentum components of a single core wave function. -/
def abCartesianJointMomentumGraph (α : ℝ) : Set (ABPlaneL2 × ABMomentumL2) :=
  {p | ∃ ψ : ℂ → ℂ, abCartesianCore ψ ∧
    (p.1 : ℂ → ℂ) =ᵐ[abPuncturedVolume] ψ ∧
    ∀ i, (p.2 i : ℂ → ℂ) =ᵐ[abPuncturedVolume]
      fun z => abCartesianMomentum α ψ z (abMomentumDirection i)}

/-- The same wave-function unitary acting in each coordinate of the Hilbert sum. -/
noncomputable def abCartesianJointGauge (U : ABPlaneL2 ≃ₗᵢ[ℂ] ABPlaneL2) :
    ABMomentumL2 ≃ₗᵢ[ℂ] ABMomentumL2 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => U)

private theorem joint_core_add {ψ φ : ℂ → ℂ}
    (hψ : abCartesianCore ψ) (hφ : abCartesianCore φ) : abCartesianCore (ψ + φ) := by
  have hIncluded : tsupport (ψ + φ) ⊆ tsupport ψ ∪ tsupport φ := by
    apply closure_minimal _ ((isClosed_tsupport ψ).union (isClosed_tsupport φ))
    intro z hz
    by_contra hOut
    have hP : ψ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hOut (Or.inl h))
    have hQ : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hOut (Or.inr h))
    exact hz (by simp [hP, hQ])
  exact ⟨hψ.1.add hφ.1, hψ.2.1.add hφ.2.1, fun h => (hIncluded h).elim hψ.2.2 hφ.2.2⟩

private theorem joint_core_smul {ψ : ℂ → ℂ} (hψ : abCartesianCore ψ) (c : ℂ) :
    abCartesianCore (c • ψ) := by
  have hIncluded : tsupport (c • ψ) ⊆ tsupport ψ :=
    tsupport_smul_subset_right (fun _ => c) ψ
  have hSmooth : ContDiff ℝ ∞ (c • ψ) := by
    change ContDiff ℝ ∞ (fun z : ℂ => c * ψ z)
    exact contDiff_const.mul hψ.1
  exact ⟨hSmooth, hψ.2.1.of_isClosed_subset (isClosed_tsupport _) hIncluded,
    fun h => hψ.2.2 (hIncluded h)⟩

private theorem joint_momentum_add (α : ℝ) {ψ φ : ℂ → ℂ}
    (hψ : abCartesianCore ψ) (hφ : abCartesianCore φ) (z v : ℂ) :
    abCartesianMomentum α (ψ + φ) z v =
      abCartesianMomentum α ψ z v + abCartesianMomentum α φ z v := by
  simp only [abCartesianMomentum, fderiv_add
    (hψ.1.differentiable (by simp) z) (hφ.1.differentiable (by simp) z), add_apply, Pi.add_apply]
  ring

private theorem joint_momentum_smul (α : ℝ) {ψ : ℂ → ℂ}
    (hψ : abCartesianCore ψ) (c z v : ℂ) :
    abCartesianMomentum α (c • ψ) z v = c * abCartesianMomentum α ψ z v := by
  have hDiff : fderiv ℝ (c • ψ) z = c • fderiv ℝ ψ z :=
    fderiv_const_mul (hψ.1.differentiable (by simp) z) c
  simp only [abCartesianMomentum, hDiff, smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def jointGraphSubmodule (α : ℝ) : Submodule ℂ (ABPlaneL2 × ABMomentumL2) where
  carrier := abCartesianJointMomentumGraph α
  zero_mem' := by
    refine ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, Lp.coeFn_zero _ _ _, ?_⟩
    intro i
    have hZero : (fun z => abCartesianMomentum α 0 z (abMomentumDirection i)) = 0 := by
      funext z
      simp [abCartesianMomentum, fderiv_const_apply]
    rw [hZero]
    exact Lp.coeFn_zero ℂ 2 abPuncturedVolume
  add_mem' := by
    rintro ⟨f, g⟩ ⟨f', g'⟩ ⟨ψ, hψ, hIn, hOut⟩ ⟨φ, hφ, hIn', hOut'⟩
    refine ⟨ψ + φ, joint_core_add hψ hφ, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add f f', hIn, hIn'] with z hAdd hP hQ
      exact hAdd.trans (by simp [Pi.add_apply, hP, hQ])
    · intro i
      change ((g i + g' i : ABPlaneL2) : ℂ → ℂ) =ᵐ[abPuncturedVolume]
        fun z => abCartesianMomentum α (ψ + φ) z (abMomentumDirection i)
      filter_upwards [Lp.coeFn_add (g i) (g' i), hOut i, hOut' i] with z hAdd hP hQ
      exact hAdd.trans (by rw [joint_momentum_add α hψ hφ]; simp [Pi.add_apply, hP, hQ])
  smul_mem' := by
    rintro c ⟨f, g⟩ ⟨ψ, hψ, hIn, hOut⟩
    refine ⟨c • ψ, joint_core_smul hψ c, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c f, hIn] with z hSmul hP
      exact hSmul.trans (by simp [Pi.smul_apply, hP])
    · intro i
      change ((c • g i : ABPlaneL2) : ℂ → ℂ) =ᵐ[abPuncturedVolume]
        fun z => abCartesianMomentum α (c • ψ) z (abMomentumDirection i)
      filter_upwards [Lp.coeFn_smul c (g i), hOut i] with z hSmul hP
      exact hSmul.trans (by rw [joint_momentum_smul α hψ]; simp [Pi.smul_apply, hP, smul_eq_mul])

private theorem punctured_volume_eq_full : abPuncturedVolume = (volume : Measure ℂ) := by
  simp only [abPuncturedVolume, restrict_compl_singleton]

private theorem joint_graph_single_valued (α : ℝ) {f : ABPlaneL2} {g g' : ABMomentumL2}
    (h : (f, g) ∈ abCartesianJointMomentumGraph α)
    (h' : (f, g') ∈ abCartesianJointMomentumGraph α) : g = g' := by
  obtain ⟨ψ, hψ, hIn, hOut⟩ := h
  obtain ⟨φ, hφ, hIn', hOut'⟩ := h'
  have hEq : ψ = φ := by
    have hAe := hIn.symm.trans hIn'
    rw [punctured_volume_eq_full] at hAe
    exact Measure.eq_of_ae_eq hAe hψ.1.continuous hφ.1.continuous
  subst φ
  apply PiLp.ext
  intro i
  exact Lp.ext ((hOut i).trans (hOut' i).symm)

private theorem joint_momentum_memLp (α : ℝ) {ψ : ℂ → ℂ} (hψ : abCartesianCore ψ) (i : Fin 2) :
    MemLp (fun z => abCartesianMomentum α ψ z (abMomentumDirection i)) 2 abPuncturedVolume := by
  have hProfile := ab_cartesian_momentum_preserves_core α ψ hψ (abMomentumDirection i)
  exact hProfile.1.continuous.memLp_of_hasCompactSupport hProfile.2.1

private theorem joint_map_adjoint_dense (α : ℝ) (D : ABPlaneL2 →ₗ.[ℂ] ABMomentumL2)
    (hD : (D.graph : Set (ABPlaneL2 × ABMomentumL2)) = abCartesianJointMomentumGraph α) :
    D.adjoint.HasDenseDomain := by
  let C : Set ABPlaneL2 :=
    {f | ∃ ψ : ℂ → ℂ, abCartesianCore ψ ∧ (f : ℂ → ℂ) =ᵐ[abPuncturedVolume] ψ}
  let E := PiLp.homeomorph 2 (fun _ : Fin 2 => ABPlaneL2)
  have hProduct : Dense (Set.pi univ fun _ : Fin 2 => C) :=
    dense_pi _ fun _ _ => ab_cartesian_L2_punctured_core_dense
  have hJoint : Dense (E.symm '' (Set.pi univ fun _ : Fin 2 => C)) :=
    E.symm.surjective.denseRange.dense_image E.symm.continuous hProduct
  refine hJoint.mono ?_
  rintro _ ⟨g, hg, rfl⟩
  let y : ABMomentumL2 := E.symm g
  have hCore (i : Fin 2) : ∃ φ : ℂ → ℂ, abCartesianCore φ ∧
      (y i : ℂ → ℂ) =ᵐ[abPuncturedVolume] φ := hg i (mem_univ i)
  choose φ hφ hy using hCore
  let w (i : Fin 2) : ABPlaneL2 := (joint_momentum_memLp α (hφ i) i).toLp _
  have hw (i : Fin 2) : (w i : ℂ → ℂ) =ᵐ[abPuncturedVolume]
      fun z => abCartesianMomentum α (φ i) z (abMomentumDirection i) :=
    MemLp.coeFn_toLp _
  refine LinearPMap.mem_adjoint_domain_of_exists y ⟨∑ i, w i, ?_⟩
  intro x
  have hEdge : ((x : ABPlaneL2), D x) ∈ abCartesianJointMomentumGraph α := by
    rw [← hD]
    exact D.mem_graph x
  obtain ⟨ψ, hψ, hx, hDx⟩ := hEdge
  have hPair (i : Fin 2) : ⟪w i, (x : ABPlaneL2)⟫_ℂ = ⟪y i, D x i⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    have hLeft : (∫ z, ⟪(w i : ℂ → ℂ) z, ((x : ABPlaneL2) : ℂ → ℂ) z⟫_ℂ
        ∂abPuncturedVolume) =
        ∫ z, conj (abCartesianMomentum α (φ i) z (abMomentumDirection i)) * ψ z
          ∂abPuncturedVolume := by
      refine integral_congr_ae ?_
      filter_upwards [hw i, hx] with z hW hX
      rw [RCLike.inner_apply, hW, hX, mul_comm]
    have hRight : (∫ z, ⟪(y i : ℂ → ℂ) z, (D x i : ℂ → ℂ) z⟫_ℂ
        ∂abPuncturedVolume) =
        ∫ z, conj (φ i z) * abCartesianMomentum α ψ z (abMomentumDirection i)
          ∂abPuncturedVolume := by
      refine integral_congr_ae ?_
      filter_upwards [hy i, hDx i] with z hY hD'
      rw [RCLike.inner_apply, hY, hD', mul_comm]
    rw [hLeft, hRight, punctured_volume_eq_full]
    exact ab_cartesian_momentum_symmetric α (φ i) ψ (hφ i) hψ (abMomentumDirection i)
  rw [sum_inner, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => hPair i

theorem ab_cartesian_joint_momentum_closable (α : ℝ) :
    ∃ D : ABPlaneL2 →ₗ.[ℂ] ABMomentumL2,
      (D.graph : Set (ABPlaneL2 × ABMomentumL2)) = abCartesianJointMomentumGraph α ∧
      D.HasDenseDomain ∧ D.adjoint.HasDenseDomain ∧ D.IsClosable := by
  let G := jointGraphSubmodule α
  let D := G.toLinearPMap
  have hVertical (p : ABPlaneL2 × ABMomentumL2) (hp : p ∈ G) (hZero : p.1 = 0) : p.2 = 0 := by
    obtain ⟨f, g⟩ := p
    change f = 0 at hZero
    subst f
    exact joint_graph_single_valued α hp G.zero_mem
  have hD : (D.graph : Set (ABPlaneL2 × ABMomentumL2)) = abCartesianJointMomentumGraph α :=
    congrArg (fun S : Submodule ℂ (ABPlaneL2 × ABMomentumL2) =>
      (S : Set (ABPlaneL2 × ABMomentumL2))) (G.toLinearPMap_graph_eq hVertical)
  have hDense : D.HasDenseDomain := by
    refine ab_cartesian_L2_punctured_core_dense.mono ?_
    intro f hf
    obtain ⟨ψ, hψ, hIn⟩ := hf
    let g : ABMomentumL2 := toLp 2 (fun i => (joint_momentum_memLp α hψ i).toLp _)
    have hEdge : (f, g) ∈ abCartesianJointMomentumGraph α :=
      ⟨ψ, hψ, hIn, fun i => (joint_momentum_memLp α hψ i).coeFn_toLp⟩
    rw [← hD] at hEdge
    exact LinearPMap.mem_domain_of_mem_graph hEdge
  have hAdjDense := joint_map_adjoint_dense α D hD
  exact ⟨D, hD, hDense, hAdjDense, LinearPMap.isClosable_of_exists_dense_formalAdjoint hDense
    ⟨D.adjoint, hAdjDense, LinearPMap.adjoint_isFormalAdjoint hDense⟩⟩

private theorem joint_gauge_forward (α : ℝ) (m : ℤ)
    (U : ABPlaneL2 ≃ₗᵢ[ℂ] ABPlaneL2)
    (hU : ∀ f : ABPlaneL2, (U f : ℂ → ℂ) =ᵐ[abPuncturedVolume]
      fun z => abCartesianGaugePhase m z * f z)
    {p : ABPlaneL2 × ABMomentumL2} (hp : p ∈ abCartesianJointMomentumGraph α) :
    (U p.1, abCartesianJointGauge U p.2) ∈ abCartesianJointMomentumGraph (α + (m : ℝ)) := by
  obtain ⟨ψ, hψ, hInput, hOutput⟩ := hp
  have hAway : ∀ᵐ z ∂abPuncturedVolume, z ≠ (0 : ℂ) := by
    simpa [abPuncturedVolume] using (ae_restrict_mem (μ := (volume : Measure ℂ))
      (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.measurableSet)
  refine ⟨fun z => abCartesianGaugePhase m z * ψ z, ab_cartesian_gauge_core m ψ hψ, ?_, ?_⟩
  · filter_upwards [hU p.1, hInput] with z hPhase hIn
    rw [hPhase, hIn]
  · intro i
    change (U (p.2 i) : ℂ → ℂ) =ᵐ[abPuncturedVolume] _
    filter_upwards [hU (p.2 i), hOutput i, hAway] with z hPhase hOut hz
    change U (p.2 i) z = _
    rw [hPhase, hOut, ab_cartesian_momentum_integer_gauge α m ψ hz _
      (hψ.1.differentiable (by simp) z)]

theorem ab_cartesian_joint_momentum_gauge_transport (α : ℝ) (m : ℤ) :
    ∃ U : ABPlaneL2 ≃ₗᵢ[ℂ] ABPlaneL2,
      (∀ f : ABPlaneL2, (U f : ℂ → ℂ) =ᵐ[abPuncturedVolume]
        fun z => abCartesianGaugePhase m z * f z) ∧
      (fun p : ABPlaneL2 × ABMomentumL2 => (U p.1, abCartesianJointGauge U p.2)) ''
        abCartesianJointMomentumGraph α = abCartesianJointMomentumGraph (α + (m : ℝ)) ∧
      (fun p : ABPlaneL2 × ABMomentumL2 => (U p.1, abCartesianJointGauge U p.2)) ''
        closure (abCartesianJointMomentumGraph α) =
          closure (abCartesianJointMomentumGraph (α + (m : ℝ))) := by
  obtain ⟨U, hU, hInverse⟩ := ab_cartesian_L2_gauge m
  refine ⟨U, hU, ?_⟩
  let V := abCartesianJointGauge U
  let W := U.toHomeomorph.prodCongr V.toHomeomorph
  have hImage : W '' abCartesianJointMomentumGraph α = abCartesianJointMomentumGraph (α + (m : ℝ)) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact joint_gauge_forward α m U hU hq
    · intro hp
      have hq := joint_gauge_forward (α + (m : ℝ)) (-m) U.symm hInverse hp
      have hFlux : (α + (m : ℝ)) + ((-m : ℤ) : ℝ) = α := by push_cast; ring
      rw [hFlux] at hq
      refine ⟨(U.symm p.1, abCartesianJointGauge U.symm p.2), hq, ?_⟩
      apply Prod.ext
      · exact U.apply_symm_apply p.1
      · change V (abCartesianJointGauge U.symm p.2) = p.2
        have hInverseV : abCartesianJointGauge U.symm = V.symm := by
          unfold V abCartesianJointGauge
          rw [LinearIsometryEquiv.piLpCongrRight_symm]
        rw [hInverseV, V.apply_symm_apply]
  exact ⟨hImage, (W.image_closure _).trans (congrArg closure hImage)⟩

end Coelestis.AdvancedQuantum
