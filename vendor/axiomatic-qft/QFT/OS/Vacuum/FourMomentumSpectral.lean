import QFT.OS.Reconstruction
import QFT.OS.Vacuum.FreeWitness

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp]
theorem vladimirovSchwinger_weylFermionW :
    vladimirovSchwinger weylFermionW = weylFermionS := by
  ext n α x
  rw [vladimirovSchwinger_eq_zero_eval weylFermionZeroMomentumSpectrumCondition,
      vladimirov_H_zero_weylFermionW]
  rfl

@[simp]
theorem vladimirov_H_zero_diracFermionW (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) :
    vladimirov_H diracFermionW n α 0 = diracFermionConst n α := by
  have h := W_n_eq_vladimirov_H_zero_mul_integral
    diracFermionZeroMomentumSpectrumCondition n α (unitIntegralSchwartz n)
  rw [diracFermionW_unitIntegralSchwartz, integral_unitIntegralSchwartz, mul_one] at h
  exact h.symm

@[simp]
theorem vladimirovSchwinger_diracFermionW :
    vladimirovSchwinger diracFermionW = diracFermionS := by
  ext n α x
  rw [vladimirovSchwinger_eq_zero_eval diracFermionZeroMomentumSpectrumCondition,
      vladimirov_H_zero_diracFermionW]
  rfl

theorem not_diracFermionS_osReflectionPositive :
    ¬ OSReflectionPositive diracStarStructure diracFermionS := by
  intro hrp
  apply not_diracFermionW_positivity
  exact positivity_of_osReflectionPositiveData
    { 𝒮 := diracFermionS
      hermiticity := diracFermionOSHermiticity
      positivity := hrp }
    diracFermionZeroMomentumSpectrumCondition vladimirovSchwinger_diracFermionW.symm

theorem weylFermion_os0_smooth (n : ℕ) (α : Fin n → Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (weylFermionS n α) (orderedEuclidN n) :=
  schwingerFromTube_contDiffOn weylFermionTubeExtension n α

theorem weylFermion_os1_translation :
    OSTranslationInvariant weylFermionS :=
  schwingerFromTube_translation_invariant weylFermionTubeExtension
    weylFermionTubeTranslationInvariant

theorem weylFermion_os1_rotation
    (n : ℕ) (U V : SU2) (x : Fin n → Fin 4 → ℝ)
    (hx : x ∈ orderedEuclidN n) (hRx : euclidRotN n U V x ∈ orderedEuclidN n)
    (α : Fin n → Fin 2) :
    weylFermionS n α (euclidRotN n U V x) =
      ∑ β : Fin n → Fin 2,
        (∏ i : Fin n, leftWeylRep.σ (su2ToSL2C U, su2ToSL2C V) (α i) (β i)) *
          weylFermionS n β x :=
  schwingerFromTube_euclidCovariant leftWeylRep weylFermionW
    weylFermionTubeExtension weylFermionTubeCovariant n U V x hx hRx α

theorem weylFermion_os3_symmetry
    (n : ℕ) (α : Fin n → Fin 2) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n) :
    weylFermionS n α (-(x ∘ Fin.rev)) =
      (-1 : ℂ) ^ (n * (n - 1) / 2) * weylFermionS n (α ∘ Fin.rev) x :=
  schwingerFromTube_weakLocality weylFermionTubeExtension
    weylFermionTubeWeakLocality n α x hx

theorem weylFermion_euclid_spin_statistics {η : ℂ}
    (hsym : ∀ (n : ℕ) (α : Fin n → Fin 2) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n →
      weylFermionS n α (-(x ∘ Fin.rev)) =
        η ^ (n * (n - 1) / 2) * weylFermionS n (α ∘ Fin.rev) x) :
    η = -1 := by
  have hloc : WeakLocality η weylFermionW := by
    rw [vladimirovSchwinger_weakLocality_iff leftWeylRep weylFermionW
        weylFermionZeroMomentumSpectrumCondition weylFermionPoincareCovariant,
        vladimirovSchwinger_weylFermionW]
    exact hsym
  exact weylFermion_spin_statistics_unconditional hloc

theorem diracFermion_os0_smooth (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (diracFermionS n α) (orderedEuclidN n) :=
  schwingerFromTube_contDiffOn diracFermionTubeExtension n α

theorem diracFermion_os1_translation :
    OSTranslationInvariant diracFermionS :=
  schwingerFromTube_translation_invariant diracFermionTubeExtension
    diracFermionTubeTranslationInvariant

theorem diracFermion_os1_rotation
    (n : ℕ) (U V : SU2) (x : Fin n → Fin 4 → ℝ)
    (hx : x ∈ orderedEuclidN n) (hRx : euclidRotN n U V x ∈ orderedEuclidN n)
    (α : Fin n → Fin 2 ⊕ Fin 2) :
    diracFermionS n α (euclidRotN n U V x) =
      ∑ β : Fin n → Fin 2 ⊕ Fin 2,
        (∏ i : Fin n, diracRep.σ (su2ToSL2C U, su2ToSL2C V) (α i) (β i)) *
          diracFermionS n β x :=
  schwingerFromTube_euclidCovariant diracRep diracFermionW
    diracFermionTubeExtension diracFermionTubeCovariant n U V x hx hRx α

theorem diracFermion_os3_symmetry
    (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) (x : Fin n → Fin 4 → ℝ)
    (hx : x ∈ orderedEuclidN n) :
    diracFermionS n α (-(x ∘ Fin.rev)) =
      (-1 : ℂ) ^ (n * (n - 1) / 2) * diracFermionS n (α ∘ Fin.rev) x :=
  schwingerFromTube_weakLocality diracFermionTubeExtension
    diracFermionTubeWeakLocality n α x hx

theorem diracFermion_euclid_spin_statistics {η : ℂ}
    (hsym : ∀ (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n →
      diracFermionS n α (-(x ∘ Fin.rev)) =
        η ^ (n * (n - 1) / 2) * diracFermionS n (α ∘ Fin.rev) x) :
    η = -1 := by
  have hloc : WeakLocality η diracFermionW := by
    rw [vladimirovSchwinger_weakLocality_iff diracRep diracFermionW
        diracFermionZeroMomentumSpectrumCondition diracFermionPoincareCovariant,
        vladimirovSchwinger_diracFermionW]
    exact hsym
  exact diracFermion_spin_statistics_unconditional hloc

theorem diracOSReconstructedWightman_wightman_eq_zero
    {η : ℂ} {𝒮 : SchwingerFamily (Fin 2 ⊕ Fin 2)}
    (P : DiracOSReconstructedWightman η 𝒮)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → Fin 2 ⊕ Fin 2)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    P.W n α f = 0 :=
  wightman_diracRep_eq_zero_of_positivity P.W P.spectrum P.poincare P.positivity n hn α f

theorem diracOSReconstructedWightman_eq_vacW
    {η : ℂ} {𝒮 : SchwingerFamily (Fin 2 ⊕ Fin 2)}
    (P : DiracOSReconstructedWightman η 𝒮) (hnorm : OSVacuumNormalized 𝒮)
    (hinj : TubeBoundaryInjective P.E) :
    P.W = vacW :=
  (P.wightman_eq_vacW_iff_twoPoint_wightman_eq_zero hnorm hinj).mpr
    (fun β f => diracOSReconstructedWightman_wightman_eq_zero P 2 (by omega) β f)

@[simp]
theorem measureKallenLehmannTube_neg_comp_rev
    {A : Type*} [MeasurableSpace A] (μ : Measure A) (w E : A → ℝ)
    (z : Fin 2 → Fin 4 → ℂ) :
    measureKallenLehmannTube μ w E (-(z ∘ Fin.rev)) =
      measureKallenLehmannTube μ w E z := by
  unfold measureKallenLehmannTube
  simp_rw [spectralTwoPointTube_neg_comp_rev]

@[simp]
theorem measureKallenLehmannEuclid_neg_comp_rev
    {A : Type*} [MeasurableSpace A] (μ : Measure A) (w E : A → ℝ)
    (x : Fin 2 → Fin 4 → ℝ) :
    measureKallenLehmannEuclid μ w E (-(x ∘ Fin.rev)) =
      measureKallenLehmannEuclid μ w E x := by
  unfold measureKallenLehmannEuclid
  simp_rw [euclidSpectralTwoPoint_neg_comp_rev]

theorem star_measureKallenLehmannTube
    {A : Type*} [MeasurableSpace A] (μ : Measure A) (w E : A → ℝ)
    (z : Fin 2 → Fin 4 → ℂ) :
    star (measureKallenLehmannTube μ w E z) =
      measureKallenLehmannTube μ w E (fun i μ => star (z (Fin.rev i) μ)) := by
  unfold measureKallenLehmannTube
  rw [Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp
  rw [← Complex.star_def, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, star_spectralTwoPointTube]

@[simp]
theorem measureKallenLehmannTube_count_eq_discreteKallenLehmannTube
    (N : ℕ) (w E : Fin N → ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    measureKallenLehmannTube Measure.count w E z =
      discreteKallenLehmannTube N w E z := by
  unfold measureKallenLehmannTube discreteKallenLehmannTube
  exact integral_fintype_count _

@[simp]
theorem measureKallenLehmannEuclid_count_eq_discreteKallenLehmannEuclid
    (N : ℕ) (w E : Fin N → ℝ) (x : Fin 2 → Fin 4 → ℝ) :
    measureKallenLehmannEuclid Measure.count w E x =
      discreteKallenLehmannEuclid N w E x := by
  unfold measureKallenLehmannEuclid discreteKallenLehmannEuclid
  exact integral_fintype_count _

noncomputable def vacSpectralMeasure
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) :
    OSSpectralMeasure (vacOSData R S) (vacOSContraction R S) (Fin 1) :=
  (vacSpectralDecomposition R S).toOSSpectralMeasure

noncomputable def z2FreeSpectralMeasure :
    OSSpectralMeasure z2FreeOSData z2FreeOSContraction (Fin 2) :=
  z2FreeSpectralDecomposition.toOSSpectralMeasure

@[simp]
theorem vacSpectralMeasure_twoPointTubePropagator_eq
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (htrans : OSTranslationInvariant (vacOSData R S).𝒮)
    (Ψ Φ : OSHilbert (vacOSData R S))
    (b : Fin 3 → ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    (vacSpectralMeasure R S).twoPointTubePropagator htrans Ψ Φ b z =
      (vacSpectralDecomposition R S).twoPointTubePropagator htrans Ψ Φ b z :=
  (vacSpectralDecomposition R S).toOSSpectralMeasure_twoPointTubePropagator htrans Ψ Φ b z

@[simp]
theorem z2FreeSpectralMeasure_twoPointTubePropagator_eq
    (htrans : OSTranslationInvariant z2FreeOSData.𝒮)
    (Ψ Φ : OSHilbert z2FreeOSData)
    (b : Fin 3 → ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    z2FreeSpectralMeasure.twoPointTubePropagator htrans Ψ Φ b z =
      z2FreeSpectralDecomposition.twoPointTubePropagator htrans Ψ Φ b z :=
  z2FreeSpectralDecomposition.toOSSpectralMeasure_twoPointTubePropagator htrans Ψ Φ b z

theorem vacSpectralMeasure_diag_zero_eq_discreteKallenLehmannTube
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (htrans : OSTranslationInvariant (vacOSData R S).𝒮)
    (Ψ : OSHilbert (vacOSData R S)) (z : Fin 2 → Fin 4 → ℂ) :
    (vacSpectralMeasure R S).twoPointTubePropagator htrans Ψ Ψ 0 z =
      discreteKallenLehmannTube 1
        (fun a => ‖(vacSpectralMeasure R S).P a Ψ‖ ^ 2)
        (vacSpectralMeasure R S).E z := by
  rw [(vacSpectralMeasure R S).twoPointTubePropagator_diag_zero_eq_measureKallenLehmannTube]
  exact measureKallenLehmannTube_count_eq_discreteKallenLehmannTube 1 _ _ z

theorem z2FreeSpectralMeasure_diag_zero_eq_discreteKallenLehmannTube
    (htrans : OSTranslationInvariant z2FreeOSData.𝒮)
    (Ψ : OSHilbert z2FreeOSData) (z : Fin 2 → Fin 4 → ℂ) :
    z2FreeSpectralMeasure.twoPointTubePropagator htrans Ψ Ψ 0 z =
      discreteKallenLehmannTube 2
        (fun a => ‖z2FreeSpectralMeasure.P a Ψ‖ ^ 2)
        z2FreeSpectralMeasure.E z := by
  rw [z2FreeSpectralMeasure.twoPointTubePropagator_diag_zero_eq_measureKallenLehmannTube]
  exact measureKallenLehmannTube_count_eq_discreteKallenLehmannTube 2 _ _ z

theorem norm_vacSpectralMeasure_diag_zero_le_norm_sq
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (htrans : OSTranslationInvariant (vacOSData R S).𝒮)
    (Ψ : OSHilbert (vacOSData R S)) {z : Fin 2 → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n 2) :
    ‖(vacSpectralMeasure R S).twoPointTubePropagator htrans Ψ Ψ 0 z‖ ≤ ‖Ψ‖ ^ 2 :=
  (vacSpectralMeasure R S).norm_twoPointTubePropagator_diag_zero_le_norm_sq htrans Ψ hz

theorem norm_z2FreeSpectralMeasure_diag_zero_le_norm_sq
    (htrans : OSTranslationInvariant z2FreeOSData.𝒮)
    (Ψ : OSHilbert z2FreeOSData) {z : Fin 2 → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n 2) :
    ‖z2FreeSpectralMeasure.twoPointTubePropagator htrans Ψ Ψ 0 z‖ ≤ ‖Ψ‖ ^ 2 :=
  z2FreeSpectralMeasure.norm_twoPointTubePropagator_diag_zero_le_norm_sq htrans Ψ hz

omit [Fintype ι] [DecidableEq ι] in
theorem vacW_forwardConeSpectrumCondition :
    ForwardConeSpectrumCondition (vacW (ι := ι)) :=
  vacZeroMomentumSpectrumCondition.toForwardConeSpectrumCondition

omit [Fintype ι] [DecidableEq ι] in
theorem momentW_forwardConeSpectrumCondition (c : ℕ → ℂ) :
    ForwardConeSpectrumCondition (momentW (ι := ι) c) :=
  (momentZeroMomentumSpectrumCondition c).toForwardConeSpectrumCondition

theorem weylFermionW_forwardConeSpectrumCondition :
    ForwardConeSpectrumCondition weylFermionW :=
  weylFermionZeroMomentumSpectrumCondition.toForwardConeSpectrumCondition

theorem diracFermionW_forwardConeSpectrumCondition :
    ForwardConeSpectrumCondition diracFermionW :=
  diracFermionZeroMomentumSpectrumCondition.toForwardConeSpectrumCondition

theorem z2FreeW_forwardConeSpectrumCondition :
    ForwardConeSpectrumCondition z2FreeW :=
  (momentZeroMomentumSpectrumCondition z2FreeCoeff).toForwardConeSpectrumCondition

noncomputable def vacForwardConeEuclideanTubeBridge
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) :
    ForwardConeOSEuclideanTubeBridge R S η vacS :=
  (vacEuclideanTubeBridge R S η).toForwardConeOSEuclideanTubeBridge

noncomputable def vacForwardConeOSReconstruction
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) :
    ForwardConeOSReconstructedWightman R S η vacS :=
  (vacReconstructedWightmanOfTimeCluster R S η).toForwardConeOSReconstructedWightman

noncomputable def z2FreeForwardConeEuclideanTubeBridge :
    ForwardConeOSEuclideanTubeBridge trivialRep trivialStarStructure 1 z2FreeS :=
  z2FreeEuclideanTubeBridge.toForwardConeOSEuclideanTubeBridge

noncomputable def z2FreeForwardConeOSReconstruction :
    ForwardConeOSReconstructedWightman trivialRep trivialStarStructure 1 z2FreeS :=
  z2FreeOSReconstructedWightman.toForwardConeOSReconstructedWightman

def euclidTwoPointDoubleBase : Fin 2 → Fin 4 → ℝ :=
  fun i μ => if μ = 0 then 2 * ((i.val : ℝ) + 1) else 0

lemma euclidTwoPointDoubleBase_mem_posOrderedEuclidN :
    euclidTwoPointDoubleBase ∈ posOrderedEuclidN 2 := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · dsimp [euclidTwoPointDoubleBase]
    positivity
  · dsimp [euclidTwoPointDoubleBase]
    have hlt : (i.val : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self i.val
    linarith

lemma euclidTwoPointDoubleBase_mem_orderedEuclidN :
    euclidTwoPointDoubleBase ∈ orderedEuclidN 2 :=
  euclidTwoPointDoubleBase_mem_posOrderedEuclidN.2

@[simp]
lemma euclidOrderedBasePoint_two_time_diff :
    euclidOrderedBasePoint 2 1 0 - euclidOrderedBasePoint 2 0 0 = 1 := by
  dsimp [euclidOrderedBasePoint]
  norm_num

@[simp]
lemma euclidTwoPointDoubleBase_time_diff :
    euclidTwoPointDoubleBase 1 0 - euclidTwoPointDoubleBase 0 0 = 2 := by
  dsimp [euclidTwoPointDoubleBase]
  norm_num

theorem euclidSpectralTwoPoint_base_eq (E : ℝ) :
    euclidSpectralTwoPoint E (euclidOrderedBasePoint 2) =
      ((Real.exp (-E) : ℝ) : ℂ) := by
  rw [euclidSpectralTwoPoint_eq_ofReal_exp, euclidOrderedBasePoint_two_time_diff]
  congr 2
  ring

theorem euclidSpectralTwoPoint_doubleBase_eq (E : ℝ) :
    euclidSpectralTwoPoint E euclidTwoPointDoubleBase =
      ((Real.exp (-(2 * E)) : ℝ) : ℂ) := by
  rw [euclidSpectralTwoPoint_eq_ofReal_exp, euclidTwoPointDoubleBase_time_diff]
  congr 2
  ring

theorem euclidSpectralTwoPoint_base_ne_doubleBase {E : ℝ} (hE : E ≠ 0) :
    euclidSpectralTwoPoint E (euclidOrderedBasePoint 2) ≠
      euclidSpectralTwoPoint E euclidTwoPointDoubleBase := by
  rw [euclidSpectralTwoPoint_base_eq, euclidSpectralTwoPoint_doubleBase_eq]
  intro h_eq
  have h_re := Complex.ofReal_injective h_eq
  have h_arg := Real.exp_injective h_re
  apply hE
  linarith

theorem euclidSpectralTwoPoint_nonconstant_on_posOrderedEuclidN {E : ℝ} (hE : E ≠ 0) :
    ∃ x y : Fin 2 → Fin 4 → ℝ,
      x ∈ posOrderedEuclidN 2 ∧
      y ∈ posOrderedEuclidN 2 ∧
      euclidSpectralTwoPoint E x ≠ euclidSpectralTwoPoint E y :=
  ⟨euclidOrderedBasePoint 2, euclidTwoPointDoubleBase,
   euclidOrderedBasePoint_mem_posOrderedEuclidN 2,
   euclidTwoPointDoubleBase_mem_posOrderedEuclidN,
   euclidSpectralTwoPoint_base_ne_doubleBase hE⟩

theorem euclidSpectralTwoPoint_nonconstant_on_orderedEuclidN {E : ℝ} (hE : E ≠ 0) :
    ∃ x y : Fin 2 → Fin 4 → ℝ,
      x ∈ orderedEuclidN 2 ∧
      y ∈ orderedEuclidN 2 ∧
      euclidSpectralTwoPoint E x ≠ euclidSpectralTwoPoint E y :=
  ⟨euclidOrderedBasePoint 2, euclidTwoPointDoubleBase,
   euclidOrderedBasePoint_mem_orderedEuclidN 2,
   euclidTwoPointDoubleBase_mem_orderedEuclidN,
   euclidSpectralTwoPoint_base_ne_doubleBase hE⟩

theorem spectralTwoPointTube_nonconstant_on_forward_tube {E : ℝ} (hE : E ≠ 0) :
    ∃ z w : Fin 2 → Fin 4 → ℂ,
      z ∈ forward_tube_n 2 ∧
      w ∈ forward_tube_n 2 ∧
      spectralTwoPointTube E z ≠ spectralTwoPointTube E w := by
  refine ⟨wickEmbedN 2 (euclidOrderedBasePoint 2),
    wickEmbedN 2 euclidTwoPointDoubleBase,
    wickEmbedN_mem_forward_tube_n 2 (euclidOrderedBasePoint_mem_orderedEuclidN 2),
    wickEmbedN_mem_forward_tube_n 2 euclidTwoPointDoubleBase_mem_orderedEuclidN, ?_⟩
  rw [spectralTwoPointTube_wickEmbedN_eq_euclidSpectralTwoPoint,
      spectralTwoPointTube_wickEmbedN_eq_euclidSpectralTwoPoint]
  exact euclidSpectralTwoPoint_base_ne_doubleBase hE

@[simp]
theorem discreteKallenLehmannEuclid_one_eq
    (w E : Fin 1 → ℝ) (x : Fin 2 → Fin 4 → ℝ) :
    discreteKallenLehmannEuclid 1 w E x =
      (w 0 : ℂ) * euclidSpectralTwoPoint (E 0) x := by
  unfold discreteKallenLehmannEuclid
  exact Fin.sum_univ_one _

@[simp]
theorem discreteKallenLehmannTube_one_eq
    (w E : Fin 1 → ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    discreteKallenLehmannTube 1 w E z =
      (w 0 : ℂ) * spectralTwoPointTube (E 0) z := by
  unfold discreteKallenLehmannTube
  exact Fin.sum_univ_one _

theorem discreteKallenLehmannEuclid_one_nonconstant
    {w E : Fin 1 → ℝ} (hw : w 0 ≠ 0) (hE : E 0 ≠ 0) :
    ∃ x y : Fin 2 → Fin 4 → ℝ,
      x ∈ posOrderedEuclidN 2 ∧
      y ∈ posOrderedEuclidN 2 ∧
      discreteKallenLehmannEuclid 1 w E x ≠
        discreteKallenLehmannEuclid 1 w E y := by
  refine ⟨euclidOrderedBasePoint 2, euclidTwoPointDoubleBase,
    euclidOrderedBasePoint_mem_posOrderedEuclidN 2,
    euclidTwoPointDoubleBase_mem_posOrderedEuclidN, ?_⟩
  rw [discreteKallenLehmannEuclid_one_eq, discreteKallenLehmannEuclid_one_eq]
  have hwC : (w 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  exact mul_right_injective₀ hwC |>.ne (euclidSpectralTwoPoint_base_ne_doubleBase hE)

theorem discreteKallenLehmannTube_one_nonconstant
    {w E : Fin 1 → ℝ} (hw : w 0 ≠ 0) (hE : E 0 ≠ 0) :
    ∃ z₁ z₂ : Fin 2 → Fin 4 → ℂ,
      z₁ ∈ forward_tube_n 2 ∧
      z₂ ∈ forward_tube_n 2 ∧
      discreteKallenLehmannTube 1 w E z₁ ≠
        discreteKallenLehmannTube 1 w E z₂ := by
  rcases spectralTwoPointTube_nonconstant_on_forward_tube hE with
    ⟨z₁, z₂, hz₁, hz₂, hne⟩
  refine ⟨z₁, z₂, hz₁, hz₂, ?_⟩
  rw [discreteKallenLehmannTube_one_eq, discreteKallenLehmannTube_one_eq]
  have hwC : (w 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  exact mul_right_injective₀ hwC |>.ne hne

theorem singleMode_positiveEnergy_kallenLehmann_properties
    {w₀ E₀ : ℝ} (hw₀ : 0 < w₀) (hE₀ : 0 < E₀) :
    (∀ z ∈ forward_tube_n 2,
      ‖discreteKallenLehmannTube 1 (fun _ => w₀) (fun _ => E₀) z‖ ≤ w₀) ∧
    (∀ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin 1 → Fin 4 → ℝ),
      0 ≤ RCLike.re (∑ j : Fin m, ∑ k : Fin m,
        star (c j) * c k *
          discreteKallenLehmannEuclid 1 (fun _ => w₀) (fun _ => E₀)
            (osConcatPoint 1 1 (x j) (x k)))) ∧
    (∀ x y : Fin 1 → Fin 4 → ℝ,
      Tendsto
        (fun τ : ℝ =>
          discreteKallenLehmannEuclid 1 (fun _ => w₀) (fun _ => E₀)
            (osConcatPoint 1 1 x (fun i => y i + euclidTimeVec τ)))
        atTop (𝓝 0)) ∧
    (∃ x y : Fin 2 → Fin 4 → ℝ,
      x ∈ posOrderedEuclidN 2 ∧
      y ∈ posOrderedEuclidN 2 ∧
      discreteKallenLehmannEuclid 1 (fun _ => w₀) (fun _ => E₀) x ≠
        discreteKallenLehmannEuclid 1 (fun _ => w₀) (fun _ => E₀) y) ∧
    (∃ z₁ z₂ : Fin 2 → Fin 4 → ℂ,
      z₁ ∈ forward_tube_n 2 ∧
      z₂ ∈ forward_tube_n 2 ∧
      discreteKallenLehmannTube 1 (fun _ => w₀) (fun _ => E₀) z₁ ≠
        discreteKallenLehmannTube 1 (fun _ => w₀) (fun _ => E₀) z₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [discreteKallenLehmannTube_one_eq]
    exact norm_measureKallenLehmannTube_integrand_le
      (w := fun _ : Fin 1 => w₀) (E := fun _ : Fin 1 => E₀) (a := 0)
      (le_of_lt hw₀) (le_of_lt hE₀) hz
  · intro m c x
    exact discreteKallenLehmannEuclid_reflectionPositive
      (fun _ => le_of_lt hw₀) (fun _ => E₀) m c x
  · intro x y
    exact tendsto_discreteKallenLehmannEuclid_timeShift_atTop_zero
      (fun _ => w₀) (fun _ => hE₀) x y
  · exact discreteKallenLehmannEuclid_one_nonconstant
      (ne_of_gt hw₀) (ne_of_gt hE₀)
  · exact discreteKallenLehmannTube_one_nonconstant
      (ne_of_gt hw₀) (ne_of_gt hE₀)

def alternatingMomentum (n : ℕ) (q : Fin 4 → ℝ) : Fin n → Fin 4 → ℝ :=
  fun i => if i.val % 2 = 0 then q else -q

@[simp]
lemma alternatingMomentum_apply (n : ℕ) (q : Fin 4 → ℝ) (i : Fin n) :
    alternatingMomentum n q i = if i.val % 2 = 0 then q else -q := rfl

@[simp]
lemma alternatingMomentum_two_eq_twoPointMomentum (q : Fin 4 → ℝ) :
    alternatingMomentum 2 q = twoPointMomentum q := by
  ext i μ
  fin_cases i <;> rfl

lemma sum_range_alternating (m : ℕ) (q : Fin 4 → ℝ) :
    (∑ j ∈ Finset.range m, if j % 2 = 0 then q else -q) =
      if m % 2 = 0 then 0 else q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · have hm1' : (m + 1) % 2 ≠ 0 := by omega
      simp [hm0, hm1']
    · have hm_ne : m % 2 ≠ 0 := by omega
      have hm1' : (m + 1) % 2 = 0 := by omega
      simp [hm_ne, hm1']

lemma sum_alternatingMomentum_of_even (n : ℕ) (hn : n % 2 = 0) (q : Fin 4 → ℝ) :
    ∑ i : Fin n, alternatingMomentum n q i = 0 := by
  change (∑ i : Fin n, if i.val % 2 = 0 then q else -q) = 0
  rw [Fin.sum_univ_eq_sum_range (fun j => if j % 2 = 0 then q else -q) n,
      sum_range_alternating n q, ite_eq_left hn]

lemma partial_sum_alternatingMomentum (n : ℕ) (q : Fin 4 → ℝ) (k : Fin n) :
    (∑ i ∈ Finset.univ.filter (· ≤ k), alternatingMomentum n q i) =
      if k.val % 2 = 0 then q else 0 := by
  have h_eq := partial_sum_p_eq n (alternatingMomentum n q) k
    (fun j => if j % 2 = 0 then q else -q) (fun _ => rfl)
  change partial_sum_p n (alternatingMomentum n q) k = _
  rw [h_eq, sum_range_alternating (k.val + 1) q]
  rcases Nat.mod_two_eq_zero_or_one k.val with hk0 | hk1
  · have hk1 : (k.val + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right hk1, ite_eq_left hk0]
  · have hk_ne : k.val % 2 ≠ 0 := by omega
    have hk1' : (k.val + 1) % 2 = 0 := by omega
    rw [ite_eq_left hk1', ite_eq_right hk_ne]

theorem alternatingMomentum_mem_forwardConeSpectralRegion
    (n : ℕ) (hn : n % 2 = 0) {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    alternatingMomentum n q ∈ forwardConeSpectralRegion n := by
  refine ⟨sum_alternatingMomentum_of_even n hn q, fun k => ?_⟩
  rw [partial_sum_alternatingMomentum]
  split_ifs
  · exact hq
  · exact zero_mem_closure_forward_light_cone

noncomputable def fourMomentumSpectralFamily (q : Fin 4 → ℝ)
    (hq : q ∈ closure forward_light_cone) :
    ForwardConeSpectralFamily Unit where
  m n := if n % 2 = 0 then 1 else 0
  c n _ _ := if n % 2 = 0 then 1 else 0
  p n _ _ := if n % 2 = 0 then alternatingMomentum n q else 0
  mem_forwardCone n _ k := by
    by_cases hn : n % 2 = 0
    · rw [ite_eq_left hn]
      exact alternatingMomentum_mem_forwardConeSpectralRegion n hn hq
    · exact False.elim (Fin.elim0 (Fin.cast (ite_eq_right hn) k))

noncomputable def fourMomentumW (q : Fin 4 → ℝ) : WightmanFamily Unit :=
  fun n _ => if n % 2 = 0 then minkowskiFourierEvalTD n (alternatingMomentum n q) else 0

@[simp]
theorem fourMomentumW_apply (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Unit)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    fourMomentumW q n α f =
      if n % 2 = 0 then minkowskiFourier f (alternatingMomentum n q) else 0 := by
  dsimp [fourMomentumW]
  split_ifs
  · exact minkowskiFourierEvalTD_apply n (alternatingMomentum n q) f
  · rfl

noncomputable def fourMomentumH (q : Fin 4 → ℝ)
    (n : ℕ) (_α : Fin n → Unit) (z : Fin n → Fin 4 → ℂ) : ℂ :=
  if n % 2 = 0 then vladimirov_kernel n z (alternatingMomentum n q) else 0

@[simp]
theorem fourMomentumSpectralFamily_toWightmanFamily
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    (fourMomentumSpectralFamily q hq).toWightmanFamily = fourMomentumW q := by
  ext n α f
  rw [ForwardConeSpectralFamily.toWightmanFamily_apply, fourMomentumW_apply]
  unfold fourMomentumSpectralFamily
  by_cases hn : n % 2 = 0
  · simp [hn]
  · simp [hn]

@[simp]
theorem fourMomentumSpectralFamily_H
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone)
    (n : ℕ) (α : Fin n → Unit) (z : Fin n → Fin 4 → ℂ) :
    (fourMomentumSpectralFamily q hq).H n α z = fourMomentumH q n α z := by
  unfold ForwardConeSpectralFamily.H fourMomentumSpectralFamily fourMomentumH
  by_cases hn : n % 2 = 0
  · simp [hn]
  · simp [hn]

noncomputable def fourMomentumTubeExtension (q : Fin 4 → ℝ) :
    TubeExtension (fourMomentumW q) where
  H := fourMomentumH q
  analytic n α := by
    unfold fourMomentumH
    by_cases hn : n % 2 = 0
    · simp only [ite_eq_left hn]
      exact vladimirov_kernel_analyticOn n (alternatingMomentum n q) (forward_tube_n n)
    · simp only [ite_eq_right hn]
      exact analyticOn_const
  boundary n α f v _hv := by
    rw [fourMomentumW_apply]
    unfold fourMomentumH
    by_cases hn : n % 2 = 0
    · simp only [ite_eq_left hn]
      exact tendsto_integral_vladimirov_kernel_line_mul_f n f (alternatingMomentum n q) v
    · simp only [ite_eq_right hn, zero_mul, integral_zero]
      exact tendsto_const_nhds

@[simp]
theorem fourMomentumTubeExtension_H (q : Fin 4 → ℝ) :
    (fourMomentumTubeExtension q).H = fourMomentumH q := rfl

noncomputable def fourMomentumS (q : Fin 4 → ℝ) : SchwingerFamily Unit :=
  schwingerFromTube (fourMomentumTubeExtension q)

@[simp]
theorem fourMomentumS_apply (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Unit)
    (x : Fin n → Fin 4 → ℝ) :
    fourMomentumS q n α x = fourMomentumH q n α (wickEmbedN n x) := rfl

@[simp]
theorem fourMomentumH_zero (q : Fin 4 → ℝ) (α : Fin 0 → Unit) (z : Fin 0 → Fin 4 → ℂ) :
    fourMomentumH q 0 α z = 1 := by
  unfold fourMomentumH vladimirov_kernel
  simp

@[simp]
theorem fourMomentumS_zero (q : Fin 4 → ℝ) (α : Fin 0 → Unit) (x : Fin 0 → Fin 4 → ℝ) :
    fourMomentumS q 0 α x = 1 :=
  fourMomentumH_zero q α (wickEmbedN 0 x)

theorem fourMomentumS_vacuumNormalized (q : Fin 4 → ℝ) :
    OSVacuumNormalized (fourMomentumS q) :=
  fourMomentumS_zero q Fin.elim0 (euclidOrderedBasePoint 0)

@[simp]
theorem fourMomentumH_two (q : Fin 4 → ℝ) (α : Fin 2 → Unit) (z : Fin 2 → Fin 4 → ℂ) :
    fourMomentumH q 2 α z = vladimirov_kernel 2 z (twoPointMomentum q) := by
  unfold fourMomentumH
  simp

@[simp]
theorem fourMomentumH_two_euclidTimeVec (E : ℝ) (α : Fin 2 → Unit) (z : Fin 2 → Fin 4 → ℂ) :
    fourMomentumH (euclidTimeVec E) 2 α z = spectralTwoPointTube E z := by
  rw [fourMomentumH_two, vladimirov_kernel_twoPointMomentum_euclidTimeVec_eq_spectralTwoPointTube]

@[simp]
theorem fourMomentumS_two_euclidTimeVec (E : ℝ) (α : Fin 2 → Unit) (x : Fin 2 → Fin 4 → ℝ) :
    fourMomentumS (euclidTimeVec E) 2 α x = euclidSpectralTwoPoint E x := by
  rw [fourMomentumS_apply, fourMomentumH_two_euclidTimeVec,
      spectralTwoPointTube_wickEmbedN_eq_euclidSpectralTwoPoint]

@[simp]
theorem fourMomentumW_two_apply (q : Fin 4 → ℝ) (α : Fin 2 → Unit)
    (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) :
    fourMomentumW q 2 α f = minkowskiFourier f (twoPointMomentum q) := by
  rw [fourMomentumW_apply, ite_eq_left rfl, alternatingMomentum_two_eq_twoPointMomentum]

theorem fourMomentumTubeTranslationInvariant (q : Fin 4 → ℝ) :
    TubeTranslationInvariant (fourMomentumTubeExtension q) := by
  intro n α z a _hz
  change fourMomentumH q n α (fun i => z i + a) = fourMomentumH q n α z
  unfold fourMomentumH
  by_cases hn : n % 2 = 0
  · simp only [ite_eq_left hn]
    exact vladimirov_kernel_add_const_of_sum_eq_zero n
      (sum_alternatingMomentum_of_even n hn q) z a
  · simp [hn]

theorem fourMomentumOSTranslationInvariant (q : Fin 4 → ℝ) :
    OSTranslationInvariant (fourMomentumS q) :=
  schwingerFromTube_translation_invariant (fourMomentumTubeExtension q)
    (fourMomentumTubeTranslationInvariant q)

theorem fourMomentumW_forwardConeSpectrumCondition
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    ForwardConeSpectrumCondition (fourMomentumW q) := by
  rw [← fourMomentumSpectralFamily_toWightmanFamily hq]
  exact (fourMomentumSpectralFamily q hq).forwardConeSpectrumCondition

theorem norm_fourMomentumH_le_one {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone)
    (n : ℕ) (α : Fin n → Unit) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    ‖fourMomentumH q n α z‖ ≤ 1 := by
  unfold fourMomentumH
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn]
    exact vladimirov_kernel_norm_le_one_of_forwardConeSpectralRegion n
      (alternatingMomentum n q) (alternatingMomentum_mem_forwardConeSpectralRegion n hn hq) z hz
  · rw [ite_eq_right hn, norm_zero]
    exact zero_le_one

lemma twoPointMomentum_ne_zero_of_ne_zero {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    twoPointMomentum q ≠ 0 := by
  intro h
  apply hq
  have h0 := congr_fun h 0
  simpa using h0

lemma vladimirov_psi_schwartz_eval_of_norm_le
    {n : ℕ} {R : ℝ} (hR : 0 < R) (z : Fin n → Fin 4 → ℂ)
    {p : Fin n → Fin 4 → ℝ} (hp : ‖p‖ ≤ R) :
    vladimirov_psi_schwartz n R hR z p = vladimirov_kernel n z p := by
  change vladimirov_psi n R hR z p = vladimirov_kernel n z p
  dsimp [vladimirov_psi]
  have h_bump : (vladimirovCutoffBump n R hR p : ℝ) = 1 := by
    apply (vladimirovCutoffBump n R hR).one_of_mem_closedBall
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact hp
  rw [h_bump, Complex.ofReal_one, one_mul]

theorem not_zeroMomentumSpectrumCondition_fourMomentumW {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    ¬ ZeroMomentumSpectrumCondition (fourMomentumW q) := by
  intro hspec
  let p₀ : Fin 2 → Fin 4 → ℝ := twoPointMomentum q
  let R : ℝ := ‖p₀‖ + 1
  have hR : 0 < R := by positivity
  let f₀ : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ :=
    invMinkowskiFourierCLM 2 (vladimirov_psi_schwartz 2 R hR 0)
  have h_zero : ∀ g : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ,
      minkowskiFourier g 0 = 0 → fourMomentumW q 2 default g = 0 :=
    hspec 2 default
  have h_int_eq := W_n_eq_integral_of_zero_fourier (fourMomentumW q) 2 default h_zero
  have h0_le_R : ‖(0 : Fin 2 → Fin 4 → ℝ)‖ ≤ R := by
    rw [norm_zero]
    exact le_of_lt hR
  have hp₀_le_R : ‖p₀‖ ≤ R := by
    dsimp [R]
    linarith
  have hf₀_int : (∫ x, f₀ x) = 1 := by
    rw [← minkowskiFourier_eval_zero_n]
    dsimp [f₀]
    rw [minkowskiFourier_invMinkowskiFourierCLM_all,
        vladimirov_psi_schwartz_eval_of_norm_le hR 0 h0_le_R]
    simp [vladimirov_kernel, minkowskiInnerC]
  have hf₀_p₀ : minkowskiFourier f₀ p₀ = 1 := by
    dsimp [f₀]
    rw [minkowskiFourier_invMinkowskiFourierCLM_all,
        vladimirov_psi_schwartz_eval_of_norm_le hR 0 hp₀_le_R]
    simp [vladimirov_kernel, minkowskiInnerC]
  have hW_f₀ : fourMomentumW q 2 default f₀ = 1 := by
    rw [fourMomentumW_two_apply]
    exact hf₀_p₀
  have hH0 : vladimirov_H (fourMomentumW q) 2 default 0 = 1 := by
    have h1 := h_int_eq f₀
    rw [hW_f₀, hf₀_int, mul_one] at h1
    exact h1.symm
  have h_all : ∀ g : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ,
      minkowskiFourier g p₀ = minkowskiFourier g 0 := by
    intro g
    have h1 := h_int_eq g
    rw [fourMomentumW_two_apply, hH0, one_mul, ← minkowskiFourier_eval_zero_n] at h1
    exact h1
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin 4, q μ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hq (funext hc)
  let sμ : ℝ := if μ = 0 then 1 else -1
  let z₁ : Fin 2 → Fin 4 → ℂ :=
    fun i ν => if i = 0 ∧ ν = μ then ((-1 / (sμ * q μ) : ℝ) : ℂ) else 0
  let f₁ : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ :=
    invMinkowskiFourierCLM 2 (vladimirov_psi_schwartz 2 R hR z₁)
  have hf₁_zero : minkowskiFourier f₁ 0 = 1 := by
    dsimp [f₁]
    rw [minkowskiFourier_invMinkowskiFourierCLM_all,
        vladimirov_psi_schwartz_eval_of_norm_le hR z₁ h0_le_R]
    simp [vladimirov_kernel, minkowskiInnerC]
  have hf₁_p₀ : minkowskiFourier f₁ p₀ =
      vladimirov_kernel 2 z₁ p₀ := by
    dsimp [f₁]
    rw [minkowskiFourier_invMinkowskiFourierCLM_all,
        vladimirov_psi_schwartz_eval_of_norm_le hR z₁ hp₀_le_R]
  have h_ker_eq_one : vladimirov_kernel 2 z₁ p₀ = 1 := by
    rw [← hf₁_p₀, h_all f₁, hf₁_zero]
  have h_ker_val : vladimirov_kernel 2 z₁ p₀ =
      Complex.exp (((1 : ℝ) : ℂ) * Complex.I) := by
    unfold vladimirov_kernel
    congr 1
    rw [Fin.sum_univ_two]
    have h_z1_1 : z₁ 1 = 0 := by
      ext ν
      dsimp [z₁]
    have h_inner1 : minkowskiInnerC (fun ν => (p₀ 1 ν : ℂ)) (z₁ 1) = 0 := by
      rw [h_z1_1]
      simp [minkowskiInnerC]
    rw [h_inner1, add_zero]
    have hp₀_0 : ∀ ν : Fin 4, p₀ 0 ν = q ν := fun _ => rfl
    have h_inner0 : minkowskiInnerC (fun ν => (p₀ 0 ν : ℂ)) (z₁ 0) = -1 := by
      dsimp [minkowskiInnerC, z₁, sμ]
      simp_rw [hp₀_0]
      fin_cases μ
      · dsimp
        push_cast
        have hqμ : (q 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
        field_simp [hqμ]
        ring
      · dsimp
        push_cast
        have hqμ : (q 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
        field_simp [hqμ]
        ring
      · dsimp
        push_cast
        have hqμ : (q 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
        field_simp [hqμ]
        ring
      · dsimp
        push_cast
        have hqμ : (q 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
        field_simp [hqμ]
        ring
    rw [h_inner0]
    push_cast
    ring
  rw [h_ker_val] at h_ker_eq_one
  have h_im := congrArg Complex.im h_ker_eq_one
  rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_I_im, Complex.sin_ofReal_re, zero_add, Complex.one_im] at h_im
  have h_sin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  linarith

theorem exists_wightman_forwardConeSpectrumCondition_not_zeroMomentumSpectrumCondition :
    ∃ W : WightmanFamily Unit,
      ForwardConeSpectrumCondition W ∧ ¬ ZeroMomentumSpectrumCondition W := by
  refine ⟨fourMomentumW (euclidTimeVec 1),
    fourMomentumW_forwardConeSpectrumCondition
      (euclidTimeVec_mem_closure_forward_light_cone zero_le_one),
    not_zeroMomentumSpectrumCondition_fourMomentumW ?_⟩
  intro h
  have h0 := congr_fun h 0
  simp [euclidTimeVec] at h0

lemma vladimirov_kernel_two_wickEmbedN_twoPointMomentum
    (q : Fin 4 → ℝ) (x : Fin 2 → Fin 4 → ℝ) :
    vladimirov_kernel 2 (wickEmbedN 2 x) (twoPointMomentum q) =
      ((Real.exp (-(x 1 0 - x 0 0) * q 0) : ℝ) : ℂ) *
        Complex.exp (- Complex.I *
          (((x 1 1 - x 0 1) * q 1 +
            (x 1 2 - x 0 2) * q 2 +
            (x 1 3 - x 0 3) * q 3 : ℝ) : ℂ)) := by
  unfold vladimirov_kernel
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  rw [Fin.sum_univ_two]
  dsimp [twoPointMomentum, wickEmbedN, wickEmbed, minkowskiInnerC]
  push_cast
  linear_combination
    (-(q 0 : ℂ) * (x 0 0 : ℂ) + (q 0 : ℂ) * (x 1 0 : ℂ)) * Complex.I_sq

theorem fourMomentumS_two_eq (q : Fin 4 → ℝ) (α : Fin 2 → Unit) (x : Fin 2 → Fin 4 → ℝ) :
    fourMomentumS q 2 α x =
      ((Real.exp (-(x 1 0 - x 0 0) * q 0) : ℝ) : ℂ) *
        Complex.exp (- Complex.I *
          (((x 1 1 - x 0 1) * q 1 +
            (x 1 2 - x 0 2) * q 2 +
            (x 1 3 - x 0 3) * q 3 : ℝ) : ℂ)) := by
  rw [fourMomentumS_apply, fourMomentumH_two]
  exact vladimirov_kernel_two_wickEmbedN_twoPointMomentum q x

theorem fourMomentumS_two_base_eq (q : Fin 4 → ℝ) (α : Fin 2 → Unit) :
    fourMomentumS q 2 α (euclidOrderedBasePoint 2) =
      ((Real.exp (-q 0) : ℝ) : ℂ) := by
  rw [fourMomentumS_two_eq]
  have h_time : euclidOrderedBasePoint 2 1 0 - euclidOrderedBasePoint 2 0 0 = 1 :=
    euclidOrderedBasePoint_two_time_diff
  have h_s1 : euclidOrderedBasePoint 2 1 1 - euclidOrderedBasePoint 2 0 1 = 0 := by
    simp [euclidOrderedBasePoint]
  have h_s2 : euclidOrderedBasePoint 2 1 2 - euclidOrderedBasePoint 2 0 2 = 0 := by
    simp [euclidOrderedBasePoint]
  have h_s3 : euclidOrderedBasePoint 2 1 3 - euclidOrderedBasePoint 2 0 3 = 0 := by
    simp [euclidOrderedBasePoint]
  rw [h_time, h_s1, h_s2, h_s3]
  simp

theorem fourMomentumS_two_doubleBase_eq (q : Fin 4 → ℝ) (α : Fin 2 → Unit) :
    fourMomentumS q 2 α euclidTwoPointDoubleBase =
      ((Real.exp (-(2 * q 0)) : ℝ) : ℂ) := by
  rw [fourMomentumS_two_eq]
  have h_time : euclidTwoPointDoubleBase 1 0 - euclidTwoPointDoubleBase 0 0 = 2 :=
    euclidTwoPointDoubleBase_time_diff
  have h_s1 : euclidTwoPointDoubleBase 1 1 - euclidTwoPointDoubleBase 0 1 = 0 := by
    simp [euclidTwoPointDoubleBase]
  have h_s2 : euclidTwoPointDoubleBase 1 2 - euclidTwoPointDoubleBase 0 2 = 0 := by
    simp [euclidTwoPointDoubleBase]
  have h_s3 : euclidTwoPointDoubleBase 1 3 - euclidTwoPointDoubleBase 0 3 = 0 := by
    simp [euclidTwoPointDoubleBase]
  rw [h_time, h_s1, h_s2, h_s3]
  simp

theorem fourMomentumS_two_base_ne_doubleBase {q : Fin 4 → ℝ} (hq0 : q 0 ≠ 0)
    (α : Fin 2 → Unit) :
    fourMomentumS q 2 α (euclidOrderedBasePoint 2) ≠
      fourMomentumS q 2 α euclidTwoPointDoubleBase := by
  rw [fourMomentumS_two_base_eq, fourMomentumS_two_doubleBase_eq]
  intro h_eq
  have h_re := Complex.ofReal_injective h_eq
  have h_arg := Real.exp_injective h_re
  apply hq0
  linarith

noncomputable def euclidTwoPointSpatialShift (s : ℝ) : Fin 2 → Fin 4 → ℝ :=
  fun i μ =>
    if μ = 0 then (i.val : ℝ) + 1
    else if i = 1 ∧ μ = 1 then s
    else 0

lemma euclidTwoPointSpatialShift_mem_posOrderedEuclidN (s : ℝ) :
    euclidTwoPointSpatialShift s ∈ posOrderedEuclidN 2 := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · dsimp [euclidTwoPointSpatialShift]
    positivity
  · dsimp [euclidTwoPointSpatialShift]
    have hlt : (i.val : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self i.val
    linarith

lemma euclidTwoPointSpatialShift_mem_orderedEuclidN (s : ℝ) :
    euclidTwoPointSpatialShift s ∈ orderedEuclidN 2 :=
  (euclidTwoPointSpatialShift_mem_posOrderedEuclidN s).2

theorem fourMomentumS_two_spatialShift_eq (q : Fin 4 → ℝ) (s : ℝ) (α : Fin 2 → Unit) :
    fourMomentumS q 2 α (euclidTwoPointSpatialShift s) =
      ((Real.exp (-q 0) : ℝ) : ℂ) *
        Complex.exp (- Complex.I * ((s * q 1 : ℝ) : ℂ)) := by
  rw [fourMomentumS_two_eq]
  have h_time :
      euclidTwoPointSpatialShift s 1 0 - euclidTwoPointSpatialShift s 0 0 = 1 := by
    dsimp [euclidTwoPointSpatialShift]
    norm_num
  have h_s1 :
      euclidTwoPointSpatialShift s 1 1 - euclidTwoPointSpatialShift s 0 1 = s := by
    dsimp [euclidTwoPointSpatialShift]
    norm_num
  have h_s2 :
      euclidTwoPointSpatialShift s 1 2 - euclidTwoPointSpatialShift s 0 2 = 0 := by
    dsimp [euclidTwoPointSpatialShift]
    norm_num
  have h_s3 :
      euclidTwoPointSpatialShift s 1 3 - euclidTwoPointSpatialShift s 0 3 = 0 := by
    dsimp [euclidTwoPointSpatialShift]
    norm_num
  rw [h_time, h_s1, h_s2, h_s3]
  simp

theorem fourMomentumS_two_base_ne_spatialShift {q : Fin 4 → ℝ} (hq1 : q 1 ≠ 0)
    (α : Fin 2 → Unit) :
    fourMomentumS q 2 α (euclidOrderedBasePoint 2) ≠
      fourMomentumS q 2 α (euclidTwoPointSpatialShift (Real.pi / q 1)) := by
  rw [fourMomentumS_two_base_eq, fourMomentumS_two_spatialShift_eq]
  have h_prod : Real.pi / q 1 * q 1 = Real.pi := div_mul_cancel₀ Real.pi hq1
  rw [h_prod]
  have h_exp_pi : Complex.exp (- Complex.I * (Real.pi : ℂ)) = -1 := by
    have h_eq : - Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) := by ring
    rw [h_eq, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [h_exp_pi, mul_neg_one]
  intro h_eq
  have h_re := congrArg Complex.re h_eq
  simp only [Complex.ofReal_re, Complex.neg_re] at h_re
  have h_pos : 0 < Real.exp (-q 0) := Real.exp_pos (-q 0)
  linarith

def sampleFourMomentum : Fin 4 → ℝ := ![2, 1, 0, 0]

lemma sampleFourMomentum_zero : sampleFourMomentum 0 = 2 := rfl

lemma sampleFourMomentum_one : sampleFourMomentum 1 = 1 := rfl

lemma sampleFourMomentum_zero_ne_zero : sampleFourMomentum 0 ≠ 0 := by
  rw [sampleFourMomentum_zero]
  norm_num

lemma sampleFourMomentum_one_ne_zero : sampleFourMomentum 1 ≠ 0 := by
  rw [sampleFourMomentum_one]
  norm_num

lemma sampleFourMomentum_mem_forward_light_cone :
    sampleFourMomentum ∈ forward_light_cone := by
  refine ⟨?_, ?_⟩
  · rw [sampleFourMomentum_zero]
    norm_num
  · rw [minkowskiInner_explicit]
    dsimp [sampleFourMomentum]
    norm_num

lemma sampleFourMomentum_mem_closure_forward_light_cone :
    sampleFourMomentum ∈ closure forward_light_cone :=
  subset_closure sampleFourMomentum_mem_forward_light_cone

lemma sampleFourMomentum_ne_zero : sampleFourMomentum ≠ 0 := by
  intro h
  exact sampleFourMomentum_zero_ne_zero (congr_fun h 0)

theorem sampleFourMomentum_twoPoint_4d_properties :
    ForwardConeSpectrumCondition (fourMomentumW sampleFourMomentum) ∧
    ¬ ZeroMomentumSpectrumCondition (fourMomentumW sampleFourMomentum) ∧
    (∀ (n : ℕ) (α : Fin n → Unit) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → ‖fourMomentumH sampleFourMomentum n α z‖ ≤ 1) ∧
    (∃ x y : Fin 2 → Fin 4 → ℝ,
      x ∈ posOrderedEuclidN 2 ∧
      y ∈ posOrderedEuclidN 2 ∧
      (∀ i : Fin 2, ∀ j : Fin 3, x i j.succ = y i j.succ) ∧
      fourMomentumS sampleFourMomentum 2 default x ≠
        fourMomentumS sampleFourMomentum 2 default y) ∧
    (∃ x y : Fin 2 → Fin 4 → ℝ,
      x ∈ posOrderedEuclidN 2 ∧
      y ∈ posOrderedEuclidN 2 ∧
      (∀ i : Fin 2, x i 0 = y i 0) ∧
      fourMomentumS sampleFourMomentum 2 default x ≠
        fourMomentumS sampleFourMomentum 2 default y) := by
  refine ⟨fourMomentumW_forwardConeSpectrumCondition
      sampleFourMomentum_mem_closure_forward_light_cone,
    not_zeroMomentumSpectrumCondition_fourMomentumW sampleFourMomentum_ne_zero,
    fun n α z hz => norm_fourMomentumH_le_one
      sampleFourMomentum_mem_closure_forward_light_cone n α hz,
    ?_, ?_⟩
  · refine ⟨euclidOrderedBasePoint 2, euclidTwoPointDoubleBase,
      euclidOrderedBasePoint_mem_posOrderedEuclidN 2,
      euclidTwoPointDoubleBase_mem_posOrderedEuclidN,
      fun i j => ?_,
      fourMomentumS_two_base_ne_doubleBase sampleFourMomentum_zero_ne_zero default⟩
    simp [euclidOrderedBasePoint, euclidTwoPointDoubleBase, Fin.succ_ne_zero]
  · refine ⟨euclidOrderedBasePoint 2,
      euclidTwoPointSpatialShift (Real.pi / sampleFourMomentum 1),
      euclidOrderedBasePoint_mem_posOrderedEuclidN 2,
      euclidTwoPointSpatialShift_mem_posOrderedEuclidN _,
      fun i => rfl,
      fourMomentumS_two_base_ne_spatialShift sampleFourMomentum_one_ne_zero default⟩

theorem fourMomentumS_euclidTimeVec_twoPoint_reflectionPositive
    (E : ℝ) (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin 1 → Fin 4 → ℝ) :
    0 ≤ RCLike.re (∑ j : Fin m, ∑ k : Fin m,
      star (c j) * c k *
        fourMomentumS (euclidTimeVec E) 2 default (osConcatPoint 1 1 (x j) (x k))) := by
  simp_rw [fourMomentumS_two_euclidTimeVec]
  exact euclidSpectralTwoPoint_reflectionPositive E m c x

theorem tendsto_fourMomentumS_euclidTimeVec_twoPoint_timeShift_atTop_zero
    {E : ℝ} (hE : 0 < E) (x y : Fin 1 → Fin 4 → ℝ) :
    Tendsto
      (fun τ : ℝ =>
        fourMomentumS (euclidTimeVec E) 2 default
          (osConcatPoint 1 1 x (fun i => y i + euclidTimeVec τ)))
      atTop (𝓝 0) := by
  simp_rw [fourMomentumS_two_euclidTimeVec]
  exact tendsto_euclidSpectralTwoPoint_timeShift_atTop_zero hE x y

@[simp]
lemma alternatingMomentum_neg (n : ℕ) (q : Fin 4 → ℝ) :
    alternatingMomentum n (-q) = -alternatingMomentum n q := by
  ext i μ
  dsimp [alternatingMomentum]
  split_ifs <;> simp

lemma alternatingMomentum_castAdd_rev (j k : ℕ) (q : Fin 4 → ℝ) (i : Fin j) :
    alternatingMomentum (j + k) q (Fin.castAdd k (Fin.rev i)) =
      if j % 2 = 0 then -alternatingMomentum j q i else alternatingMomentum j q i := by
  have hi : i.val < j := i.isLt
  have hrev : (Fin.castAdd k (Fin.rev i)).val = j - 1 - i.val := by
    simp [Fin.val_rev]
    omega
  ext μ
  unfold alternatingMomentum
  simp only [hrev]
  rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
  · rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1
    · have h1 : (j - 1 - i.val) % 2 ≠ 0 := by omega
      simp [hj0, hi0, h1]
    · have h1 : (j - 1 - i.val) % 2 = 0 := by omega
      have hi_ne : i.val % 2 ≠ 0 := by omega
      simp [hj0, hi_ne, h1]
  · have hj_ne : j % 2 ≠ 0 := by omega
    rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1
    · have h1 : (j - 1 - i.val) % 2 = 0 := by omega
      simp [hj_ne, hi0, h1]
    · have h1 : (j - 1 - i.val) % 2 ≠ 0 := by omega
      have hi_ne : i.val % 2 ≠ 0 := by omega
      simp [hj_ne, hi_ne, h1]

lemma alternatingMomentum_natAdd (j k : ℕ) (q : Fin 4 → ℝ) (i : Fin k) :
    alternatingMomentum (j + k) q (Fin.natAdd j i) =
      if j % 2 = 0 then alternatingMomentum k q i else -alternatingMomentum k q i := by
  ext μ
  dsimp [alternatingMomentum]
  rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
  · rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1
    · have h1 : (j + i.val) % 2 = 0 := by omega
      simp [hj0, hi0, h1]
    · have h1 : (j + i.val) % 2 ≠ 0 := by omega
      have hi_ne : i.val % 2 ≠ 0 := by omega
      simp [hj0, hi_ne, h1]
  · have hj_ne : j % 2 ≠ 0 := by omega
    rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1
    · have h1 : (j + i.val) % 2 ≠ 0 := by omega
      simp [hj_ne, hi0, h1]
    · have h1 : (j + i.val) % 2 = 0 := by omega
      have hi_ne : i.val % 2 ≠ 0 := by omega
      simp [hj_ne, hi_ne, h1]

lemma sum_fin_split_rev (j k : ℕ) (f : Fin (j + k) → ℝ) :
    (∑ m : Fin (j + k), f m) =
      (∑ i : Fin j, f (Fin.castAdd k (Fin.rev i))) +
        (∑ i : Fin k, f (Fin.natAdd j i)) := by
  rw [Fin.sum_univ_add]
  congr 1
  exact (Equiv.sum_comp Fin.revPerm (fun i : Fin j => f (Fin.castAdd k i))).symm

lemma minkowskiInner_neg_left (u v : Fin 4 → ℝ) :
    minkowskiInner (-u) v = -minkowskiInner u v := by
  simp [minkowskiInner_explicit]
  ring

theorem minkowskiFourier_split_rev_mul (j k : ℕ)
    (fj : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (fk : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hg : ∀ x : Fin (j + k) → Fin 4 → ℝ,
      g x = (starRingEnd ℂ) (fj (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        fk (fun i => x (Fin.natAdd j i)))
    (p : Fin (j + k) → Fin 4 → ℝ) :
    minkowskiFourier g p =
      (starRingEnd ℂ) (minkowskiFourier fj (fun i => -p (Fin.castAdd k (Fin.rev i)))) *
        minkowskiFourier fk (fun i => p (Fin.natAdd j i)) := by
  unfold minkowskiFourier
  have h_integrand :
      (fun x : Fin (j + k) → Fin 4 → ℝ =>
        g x * Complex.exp
          (-(Complex.I * ((∑ m : Fin (j + k), minkowskiInner (p m) (x m) : ℝ) : ℂ)))) =
      fun x : Fin (j + k) → Fin 4 → ℝ =>
        ((fun y : Fin j → Fin 4 → ℝ =>
          (starRingEnd ℂ) (fj y * Complex.exp (-(Complex.I *
            ((∑ i : Fin j, minkowskiInner (-p (Fin.castAdd k (Fin.rev i))) (y i) : ℝ) : ℂ)))))
          (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        ((fun z : Fin k → Fin 4 → ℝ =>
          fk z * Complex.exp (-(Complex.I *
            ((∑ i : Fin k, minkowskiInner (p (Fin.natAdd j i)) (z i) : ℝ) : ℂ))))
          (fun i => x (Fin.natAdd j i))) := by
    ext x
    dsimp only
    rw [hg x, sum_fin_split_rev j k (fun m => minkowskiInner (p m) (x m)),
        Complex.ofReal_add, mul_add, neg_add, Complex.exp_add]
    have h_conj_exp :
        (starRingEnd ℂ) (fj (fun i => x (Fin.castAdd k (Fin.rev i))) *
          Complex.exp (-(Complex.I *
            ((∑ i : Fin j,
              minkowskiInner (-p (Fin.castAdd k (Fin.rev i)))
                (x (Fin.castAdd k (Fin.rev i))) : ℝ) : ℂ)))) =
        (starRingEnd ℂ) (fj (fun i => x (Fin.castAdd k (Fin.rev i)))) *
          Complex.exp (-(Complex.I *
            ((∑ i : Fin j,
              minkowskiInner (p (Fin.castAdd k (Fin.rev i)))
                (x (Fin.castAdd k (Fin.rev i))) : ℝ) : ℂ))) := by
      rw [map_mul, ← Complex.exp_conj]
      congr 2
      simp_rw [minkowskiInner_neg_left, Finset.sum_neg_distrib]
      rw [Complex.ofReal_neg, map_neg, map_mul, Complex.conj_I, map_neg, Complex.conj_ofReal]
      ring
    rw [h_conj_exp]
    ring
  rw [h_integrand, integral_split_rev_mul j k
    (fun y => (starRingEnd ℂ) (fj y * Complex.exp (-(Complex.I *
      ((∑ i : Fin j, minkowskiInner (-p (Fin.castAdd k (Fin.rev i))) (y i) : ℝ) : ℂ)))))
    (fun z => fk z * Complex.exp (-(Complex.I *
      ((∑ i : Fin k, minkowskiInner (p (Fin.natAdd j i)) (z i) : ℝ) : ℂ)))),
    integral_conj]

theorem fourMomentumW_apply_split_rev_mul (q : Fin 4 → ℝ) (j k : ℕ)
    (fj : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (fk : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hg : ∀ x : Fin (j + k) → Fin 4 → ℝ,
      g x = (starRingEnd ℂ) (fj (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        fk (fun i => x (Fin.natAdd j i)))
    (α : Fin (j + k) → Unit) :
    fourMomentumW q (j + k) α g =
      (if j % 2 = 0 ∧ k % 2 = 0 then
        (starRingEnd ℂ) (minkowskiFourier fj (alternatingMomentum j q)) *
          minkowskiFourier fk (alternatingMomentum k q)
      else 0) +
      (if j % 2 = 1 ∧ k % 2 = 1 then
        (starRingEnd ℂ) (minkowskiFourier fj (-alternatingMomentum j q)) *
          minkowskiFourier fk (-alternatingMomentum k q)
      else 0) := by
  rw [fourMomentumW_apply]
  rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1 <;>
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · have hjk : (j + k) % 2 = 0 := by omega
    have hj_not1 : ¬ (j % 2 = 1 ∧ k % 2 = 1) := by omega
    rw [ite_eq_left hjk, ite_eq_left ⟨hj0, hk0⟩, ite_eq_right hj_not1, add_zero,
        minkowskiFourier_split_rev_mul j k fj fk g hg]
    have h_left :
        (fun i : Fin j => -alternatingMomentum (j + k) q (Fin.castAdd k (Fin.rev i))) =
          alternatingMomentum j q := by
      ext i μ
      rw [alternatingMomentum_castAdd_rev, ite_eq_left hj0, Pi.neg_apply, Pi.neg_apply, neg_neg]
    have h_right :
        (fun i : Fin k => alternatingMomentum (j + k) q (Fin.natAdd j i)) =
          alternatingMomentum k q := by
      ext i μ
      rw [alternatingMomentum_natAdd, ite_eq_left hj0]
    rw [h_left, h_right]
  · have hjk : (j + k) % 2 ≠ 0 := by omega
    have h1 : ¬ (j % 2 = 0 ∧ k % 2 = 0) := by omega
    have h2 : ¬ (j % 2 = 1 ∧ k % 2 = 1) := by omega
    rw [ite_eq_right hjk, ite_eq_right h1, ite_eq_right h2, add_zero]
  · have hjk : (j + k) % 2 ≠ 0 := by omega
    have h1 : ¬ (j % 2 = 0 ∧ k % 2 = 0) := by omega
    have h2 : ¬ (j % 2 = 1 ∧ k % 2 = 1) := by omega
    rw [ite_eq_right hjk, ite_eq_right h1, ite_eq_right h2, add_zero]
  · have hjk : (j + k) % 2 = 0 := by omega
    have hj_not0 : ¬ (j % 2 = 0 ∧ k % 2 = 0) := by omega
    have hj_ne0 : j % 2 ≠ 0 := by omega
    rw [ite_eq_left hjk, ite_eq_right hj_not0, ite_eq_left ⟨hj1, hk1⟩, zero_add,
        minkowskiFourier_split_rev_mul j k fj fk g hg]
    have h_left :
        (fun i : Fin j => -alternatingMomentum (j + k) q (Fin.castAdd k (Fin.rev i))) =
          -alternatingMomentum j q := by
      ext i μ
      rw [alternatingMomentum_castAdd_rev, ite_eq_right hj_ne0]
      rfl
    have h_right :
        (fun i : Fin k => alternatingMomentum (j + k) q (Fin.natAdd j i)) =
          -alternatingMomentum k q := by
      ext i μ
      rw [alternatingMomentum_natAdd, ite_eq_right hj_ne0]
      rfl
    rw [h_left, h_right]

lemma sum_star_mul_eq_normSq {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ a ∈ s, ∑ b ∈ s, (starRingEnd ℂ) (f a) * f b) =
      ((Complex.normSq (∑ a ∈ s, f a) : ℝ) : ℂ) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
  rw [mul_comm, Complex.mul_conj]

theorem fourMomentumW_positivity (q : Fin 4 → ℝ) :
    Positivity trivialStarStructure (fourMomentumW q) := by
  intro N F G hG
  let A_even : ℕ → ℂ := fun j =>
    if j % 2 = 0 then minkowskiFourier (F j default) (alternatingMomentum j q) else 0
  let A_odd : ℕ → ℂ := fun j =>
    if j % 2 = 1 then minkowskiFourier (F j default) (-alternatingMomentum j q) else 0
  have h_term : ∀ j k : ℕ,
      (∑ α : Fin j → Unit, ∑ α' : Fin k → Unit, ∑ β : Fin j → Unit,
        (∏ i, trivialStarStructure.C (α i) (β i)) *
          fourMomentumW q (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
      (starRingEnd ℂ) (A_even j) * A_even k +
        (starRingEnd ℂ) (A_odd j) * A_odd k := by
    intro j k
    simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
      Finset.prod_const_one, one_mul]
    rw [fourMomentumW_apply_split_rev_mul q j k (F j default) (F k default)
        (G j k default default) (hG j k default default)]
    dsimp [A_even, A_odd]
    by_cases hj0 : j % 2 = 0 <;> by_cases hk0 : k % 2 = 0
    · simp [hj0, hk0]
    · simp [hj0, hk0]
    · simp [hj0, hk0]
    · have hj1 : j % 2 = 1 := by omega
      have hk1 : k % 2 = 1 := by omega
      simp [hj1, hk1]
  simp_rw [h_term, Finset.sum_add_distrib,
      sum_star_mul_eq_normSq (Finset.range (N + 1)) A_even,
      sum_star_mul_eq_normSq (Finset.range (N + 1)) A_odd]
  have h_nonneg : 0 ≤
      Complex.normSq (∑ j ∈ Finset.range (N + 1), A_even j) +
        Complex.normSq (∑ j ∈ Finset.range (N + 1), A_odd j) :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  exact_mod_cast h_nonneg

lemma alternatingMomentum_rev_of_even (n : ℕ) (hn : n % 2 = 0) (q : Fin 4 → ℝ) (i : Fin n) :
    alternatingMomentum n q (Fin.rev i) = -alternatingMomentum n q i := by
  have hi : i.val < n := i.isLt
  have hrev : (Fin.rev i).val = n - 1 - i.val := by
    rw [Fin.val_rev]
    omega
  ext μ
  unfold alternatingMomentum
  simp only [hrev]
  rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1
  · have h1 : (n - 1 - i.val) % 2 ≠ 0 := by omega
    simp [hi0, h1]
  · have h1 : (n - 1 - i.val) % 2 = 0 := by omega
    have hi_ne : i.val % 2 ≠ 0 := by omega
    simp [hi_ne, h1]

lemma minkowskiInnerC_real_left_star_right (u : Fin 4 → ℝ) (w : Fin 4 → ℂ) :
    minkowskiInnerC (fun μ => (u μ : ℂ)) (fun μ => star (w μ)) =
      star (minkowskiInnerC (fun μ => (u μ : ℂ)) w) := by
  unfold minkowskiInnerC
  simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]

lemma minkowskiInnerC_neg_real_left (u : Fin 4 → ℝ) (w : Fin 4 → ℂ) :
    minkowskiInnerC (fun μ => ((-u) μ : ℂ)) w =
      -minkowskiInnerC (fun μ => (u μ : ℂ)) w := by
  unfold minkowskiInnerC
  simp only [Pi.neg_apply, Complex.ofReal_neg]
  ring

theorem star_vladimirov_kernel_eq (n : ℕ) (z : Fin n → Fin 4 → ℂ) (p : Fin n → Fin 4 → ℝ) :
    star (vladimirov_kernel n z p) =
      vladimirov_kernel n (fun i μ => star (z (Fin.rev i) μ)) (fun i => -p (Fin.rev i)) := by
  unfold vladimirov_kernel
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_neg, Complex.conj_I, neg_neg, map_sum,
      ← Equiv.sum_comp Fin.revPerm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h_rev : Fin.revPerm i = Fin.rev i := rfl
  have h_star : ((fun i μ => (starRingEnd ℂ) (z (Fin.rev i) μ)) i) =
      fun μ => star (z (Fin.rev i) μ) := rfl
  rw [h_rev, minkowskiInnerC_neg_real_left, h_star,
      minkowskiInnerC_real_left_star_right (p (Fin.rev i)) (z (Fin.rev i)),
      Complex.star_def]
  ring

theorem fourMomentumTubeWickHermiticity (q : Fin 4 → ℝ) :
    TubeWickHermiticity trivialStarStructure (fourMomentumTubeExtension q) := by
  intro n α z _hz _hstar
  simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
    Finset.prod_const_one, one_mul, fourMomentumTubeExtension_H, fourMomentumH]
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, ite_eq_left hn, star_vladimirov_kernel_eq]
    congr 1
    ext i μ
    rw [alternatingMomentum_rev_of_even n hn q i, Pi.neg_apply, Pi.neg_apply, neg_neg]
  · simp [hn]

theorem fourMomentumOSHermiticity (q : Fin 4 → ℝ) :
    OSHermiticity trivialStarStructure (fourMomentumS q) :=
  schwingerFromTube_os_hermiticity trivialStarStructure (fourMomentumTubeExtension q)
    (fourMomentumTubeWickHermiticity q)

lemma sum_fin_split_rev_complex (j k : ℕ) (f : Fin (j + k) → ℂ) :
    (∑ m : Fin (j + k), f m) =
      (∑ i : Fin j, f (Fin.castAdd k (Fin.rev i))) +
        (∑ i : Fin k, f (Fin.natAdd j i)) := by
  rw [Fin.sum_univ_add]
  congr 1
  exact (Equiv.sum_comp Fin.revPerm (fun i : Fin j => f (Fin.castAdd k i))).symm

theorem vladimirov_kernel_wickEmbedN_osConcatPoint (j k : ℕ)
    (x : Fin j → Fin 4 → ℝ) (y : Fin k → Fin 4 → ℝ)
    (p : Fin (j + k) → Fin 4 → ℝ) :
    vladimirov_kernel (j + k) (wickEmbedN (j + k) (osConcatPoint j k x y)) p =
      star (vladimirov_kernel j (wickEmbedN j x)
        (fun i => -p (Fin.castAdd k (Fin.rev i)))) *
      vladimirov_kernel k (wickEmbedN k y)
        (fun i => p (Fin.natAdd j i)) := by
  unfold vladimirov_kernel
  rw [sum_fin_split_rev_complex j k
    (fun m => minkowskiInnerC (fun μ => (p m μ : ℂ))
      (wickEmbedN (j + k) (osConcatPoint j k x y) m)),
    mul_add, Complex.exp_add]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [Complex.star_def, ← Complex.exp_conj]
    refine congrArg Complex.exp ?_
    rw [map_mul, map_neg, Complex.conj_I, neg_neg, map_sum,
        Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h_cast : wickEmbedN (j + k) (osConcatPoint j k x y) (Fin.castAdd k (Fin.rev i)) =
        fun μ => star (wickEmbedN j x i μ) := by
      ext μ
      change wickEmbed (osConcatPoint j k x y (Fin.castAdd k (Fin.rev i))) μ =
        star (wickEmbed (x i) μ)
      rw [osConcatPoint_castAdd, Fin.rev_rev, ← star_wickEmbed]
    rw [h_cast, minkowskiInnerC_real_left_star_right, minkowskiInnerC_neg_real_left,
        Complex.star_def, map_neg]
    ring
  · refine congrArg Complex.exp ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h_nat : wickEmbedN (j + k) (osConcatPoint j k x y) (Fin.natAdd j i) =
        wickEmbedN k y i := by
      ext μ
      dsimp [wickEmbedN]
      rw [osConcatPoint_natAdd]
    rw [h_nat]

theorem fourMomentumS_osConcatPoint (q : Fin 4 → ℝ) (j k : ℕ)
    (x : Fin j → Fin 4 → ℝ) (y : Fin k → Fin 4 → ℝ)
    (α : Fin (j + k) → Unit) :
    fourMomentumS q (j + k) α (osConcatPoint j k x y) =
      (if j % 2 = 0 ∧ k % 2 = 0 then
        star (vladimirov_kernel j (wickEmbedN j x) (alternatingMomentum j q)) *
          vladimirov_kernel k (wickEmbedN k y) (alternatingMomentum k q)
      else 0) +
      (if j % 2 = 1 ∧ k % 2 = 1 then
        star (vladimirov_kernel j (wickEmbedN j x) (-alternatingMomentum j q)) *
          vladimirov_kernel k (wickEmbedN k y) (-alternatingMomentum k q)
      else 0) := by
  rw [fourMomentumS_apply, fourMomentumH]
  rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1 <;>
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · have hjk : (j + k) % 2 = 0 := by omega
    have hj_not1 : ¬ (j % 2 = 1 ∧ k % 2 = 1) := by omega
    rw [ite_eq_left hjk, ite_eq_left ⟨hj0, hk0⟩, ite_eq_right hj_not1, add_zero,
        vladimirov_kernel_wickEmbedN_osConcatPoint]
    have h_left :
        (fun i : Fin j => -alternatingMomentum (j + k) q (Fin.castAdd k (Fin.rev i))) =
          alternatingMomentum j q := by
      ext i μ
      rw [alternatingMomentum_castAdd_rev, ite_eq_left hj0, Pi.neg_apply, Pi.neg_apply, neg_neg]
    have h_right :
        (fun i : Fin k => alternatingMomentum (j + k) q (Fin.natAdd j i)) =
          alternatingMomentum k q := by
      ext i μ
      rw [alternatingMomentum_natAdd, ite_eq_left hj0]
    rw [h_left, h_right]
  · have hjk : (j + k) % 2 ≠ 0 := by omega
    have h1 : ¬ (j % 2 = 0 ∧ k % 2 = 0) := by omega
    have h2 : ¬ (j % 2 = 1 ∧ k % 2 = 1) := by omega
    rw [ite_eq_right hjk, ite_eq_right h1, ite_eq_right h2, add_zero]
  · have hjk : (j + k) % 2 ≠ 0 := by omega
    have h1 : ¬ (j % 2 = 0 ∧ k % 2 = 0) := by omega
    have h2 : ¬ (j % 2 = 1 ∧ k % 2 = 1) := by omega
    rw [ite_eq_right hjk, ite_eq_right h1, ite_eq_right h2, add_zero]
  · have hjk : (j + k) % 2 = 0 := by omega
    have hj_not0 : ¬ (j % 2 = 0 ∧ k % 2 = 0) := by omega
    have hj_ne0 : j % 2 ≠ 0 := by omega
    rw [ite_eq_left hjk, ite_eq_right hj_not0, ite_eq_left ⟨hj1, hk1⟩, zero_add,
        vladimirov_kernel_wickEmbedN_osConcatPoint]
    have h_left :
        (fun i : Fin j => -alternatingMomentum (j + k) q (Fin.castAdd k (Fin.rev i))) =
          -alternatingMomentum j q := by
      ext i μ
      rw [alternatingMomentum_castAdd_rev, ite_eq_right hj_ne0]
      rfl
    have h_right :
        (fun i : Fin k => alternatingMomentum (j + k) q (Fin.natAdd j i)) =
          -alternatingMomentum k q := by
      ext i μ
      rw [alternatingMomentum_natAdd, ite_eq_right hj_ne0]
      rfl
    rw [h_left, h_right]

noncomputable def fourMomentumEvenConfigTerm (q : Fin 4 → ℝ) (A : OSConfig Unit) : ℂ :=
  if A.1 % 2 = 0 then
    vladimirov_kernel A.1 (wickEmbedN A.1 A.2.2.val) (alternatingMomentum A.1 q)
  else 0

noncomputable def fourMomentumOddConfigTerm (q : Fin 4 → ℝ) (A : OSConfig Unit) : ℂ :=
  if A.1 % 2 = 1 then
    vladimirov_kernel A.1 (wickEmbedN A.1 A.2.2.val) (-alternatingMomentum A.1 q)
  else 0

theorem osKernel_fourMomentumS_eq (q : Fin 4 → ℝ) (A B : OSConfig Unit) :
    osKernel trivialStarStructure (fourMomentumS q) A B =
      star (fourMomentumEvenConfigTerm q A) * fourMomentumEvenConfigTerm q B +
        star (fourMomentumOddConfigTerm q A) * fourMomentumOddConfigTerm q B := by
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  unfold osKernel fourMomentumEvenConfigTerm fourMomentumOddConfigTerm
  simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
    Finset.prod_const_one, one_mul]
  rw [fourMomentumS_osConcatPoint]
  by_cases hj0 : j % 2 = 0 <;> by_cases hk0 : k % 2 = 0
  · simp [hj0, hk0]
  · simp [hj0, hk0]
  · simp [hj0, hk0]
  · have hj1 : j % 2 = 1 := by omega
    have hk1 : k % 2 = 1 := by omega
    simp [hj1, hk1]

theorem fourMomentumOSReflectionPositive (q : Fin 4 → ℝ) :
    OSReflectionPositive trivialStarStructure (fourMomentumS q) := by
  intro Ψ
  unfold osPreInner Finsupp.sum
  simp_rw [osKernel_fourMomentumS_eq]
  let f_even : OSConfig Unit → ℂ := fun A => Ψ A * fourMomentumEvenConfigTerm q A
  let f_odd : OSConfig Unit → ℂ := fun A => Ψ A * fourMomentumOddConfigTerm q A
  have h_split : ∀ A B : OSConfig Unit,
      star (Ψ A) * Ψ B *
        (star (fourMomentumEvenConfigTerm q A) * fourMomentumEvenConfigTerm q B +
          star (fourMomentumOddConfigTerm q A) * fourMomentumOddConfigTerm q B) =
      (starRingEnd ℂ) (f_even A) * f_even B +
        (starRingEnd ℂ) (f_odd A) * f_odd B := by
    intro A B
    dsimp [f_even, f_odd]
    simp only [map_mul]
    ring
  simp_rw [h_split, Finset.sum_add_distrib,
      sum_star_mul_eq_normSq Ψ.support f_even,
      sum_star_mul_eq_normSq Ψ.support f_odd]
  have h_nonneg : 0 ≤
      Complex.normSq (∑ A ∈ Ψ.support, f_even A) +
        Complex.normSq (∑ A ∈ Ψ.support, f_odd A) :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  exact_mod_cast h_nonneg

noncomputable def fourMomentumOSData (q : Fin 4 → ℝ) :
    OSReflectionPositiveData trivialRep trivialStarStructure where
  𝒮 := fourMomentumS q
  hermiticity := fourMomentumOSHermiticity q
  positivity := fourMomentumOSReflectionPositive q

@[simp]
lemma fourMomentumOSData_S (q : Fin 4 → ℝ) :
    (fourMomentumOSData q).𝒮 = fourMomentumS q := rfl

lemma norm_fourMomentumEvenConfigTerm_le_one {q : Fin 4 → ℝ}
    (hq : q ∈ closure forward_light_cone) (A : OSConfig Unit) :
    ‖fourMomentumEvenConfigTerm q A‖ ≤ 1 := by
  unfold fourMomentumEvenConfigTerm
  by_cases h : A.1 % 2 = 0
  · rw [ite_eq_left h]
    exact vladimirov_kernel_norm_le_one_of_forwardConeSpectralRegion A.1
      (alternatingMomentum A.1 q)
      (alternatingMomentum_mem_forwardConeSpectralRegion A.1 h hq)
      (wickEmbedN A.1 A.2.2.val)
      (wickEmbedN_mem_forward_tube_n A.1 A.2.2.property.2)
  · rw [ite_eq_right h, norm_zero]
    exact zero_le_one

lemma sum_neg_alternatingMomentum_of_odd (n : ℕ) (hn : n % 2 = 1) (q : Fin 4 → ℝ) :
    ∑ i : Fin n, (-alternatingMomentum n q) i = -q := by
  change (∑ i : Fin n, -(if i.val % 2 = 0 then q else -q)) = -q
  rw [Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun j => if j % 2 = 0 then q else -q) n,
      sum_range_alternating n q]
  have hn_ne : n % 2 ≠ 0 := by omega
  rw [ite_eq_right hn_ne]

lemma vladimirov_kernel_shift_of_sum (n : ℕ) (p : Fin n → Fin 4 → ℝ)
    (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ) :
    vladimirov_kernel n (fun i => z i + a) p =
      vladimirov_kernel n z p *
        Complex.exp (-Complex.I * minkowskiInnerC (fun μ => ((∑ i : Fin n, p i) μ : ℂ)) a) := by
  unfold vladimirov_kernel
  rw [← Complex.exp_add]
  congr 1
  have h_add : ∀ k : Fin n,
      minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k + a) =
        minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k) +
          minkowskiInnerC (fun μ => (p k μ : ℂ)) a := by
    intro k
    dsimp [minkowskiInnerC]
    ring
  simp_rw [h_add, Finset.sum_add_distrib, mul_add]
  congr 1
  congr 1
  dsimp [minkowskiInnerC]
  simp only [Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_sub_distrib]

lemma minkowskiInnerC_neg_real_wickEmbed_euclidTimeVec (q : Fin 4 → ℝ) (τ : ℝ) :
    -Complex.I * minkowskiInnerC (fun μ => ((-q) μ : ℂ)) (wickEmbed (euclidTimeVec τ)) =
      ((-(τ * q 0) : ℝ) : ℂ) := by
  dsimp [minkowskiInnerC, wickEmbed, euclidTimeVec]
  simp only [Fin.isValue, Complex.ofReal_neg, Complex.ofReal_mul]
  linear_combination (q 0 : ℂ) * (τ : ℂ) * Complex.I_sq

theorem fourMomentumEvenConfigTerm_timeShift (q : Fin 4 → ℝ)
    (τ : ℝ) (hτ : 0 ≤ τ) (A : OSConfig Unit) :
    fourMomentumEvenConfigTerm q (osConfigTimeShift τ hτ A) =
      fourMomentumEvenConfigTerm q A := by
  rcases A with ⟨n, α, x, hx⟩
  unfold fourMomentumEvenConfigTerm osConfigTimeShift
  dsimp only
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, ite_eq_left hn]
    have h_wick : wickEmbedN n (fun i => x i + euclidTimeVec τ) =
        fun i => wickEmbedN n x i + wickEmbed (euclidTimeVec τ) := by
      ext i μ
      exact congrFun (wickEmbed_add (x i) (euclidTimeVec τ)) μ
    rw [h_wick]
    exact vladimirov_kernel_add_const_of_sum_eq_zero n
      (sum_alternatingMomentum_of_even n hn q) (wickEmbedN n x) (wickEmbed (euclidTimeVec τ))
  · simp [hn]

theorem fourMomentumOddConfigTerm_timeShift (q : Fin 4 → ℝ)
    (τ : ℝ) (hτ : 0 ≤ τ) (A : OSConfig Unit) :
    fourMomentumOddConfigTerm q (osConfigTimeShift τ hτ A) =
      fourMomentumOddConfigTerm q A * ((Real.exp (-(τ * q 0)) : ℝ) : ℂ) := by
  rcases A with ⟨n, α, x, hx⟩
  unfold fourMomentumOddConfigTerm osConfigTimeShift
  dsimp only
  by_cases hn : n % 2 = 1
  · rw [ite_eq_left hn, ite_eq_left hn]
    have h_wick : wickEmbedN n (fun i => x i + euclidTimeVec τ) =
        fun i => wickEmbedN n x i + wickEmbed (euclidTimeVec τ) := by
      ext i μ
      exact congrFun (wickEmbed_add (x i) (euclidTimeVec τ)) μ
    rw [h_wick, vladimirov_kernel_shift_of_sum,
        sum_neg_alternatingMomentum_of_odd n hn q,
        minkowskiInnerC_neg_real_wickEmbed_euclidTimeVec,
        Complex.ofReal_exp]
  · rw [ite_eq_right hn, ite_eq_right hn, zero_mul]

@[simp]
lemma fourMomentumEvenConfigTerm_vacuum (q : Fin 4 → ℝ) :
    fourMomentumEvenConfigTerm q (osVacuumConfig Unit) = 1 := by
  unfold fourMomentumEvenConfigTerm osVacuumConfig vladimirov_kernel
  simp

@[simp]
lemma fourMomentumOddConfigTerm_vacuum (q : Fin 4 → ℝ) :
    fourMomentumOddConfigTerm q (osVacuumConfig Unit) = 0 := by
  unfold fourMomentumOddConfigTerm osVacuumConfig
  simp

theorem osKernel_fourMomentumS_timeShift (q : Fin 4 → ℝ)
    (τ : ℝ) (hτ : 0 ≤ τ) (A B : OSConfig Unit) :
    osKernel trivialStarStructure (fourMomentumS q) A (osConfigTimeShift τ hτ B) =
      osKernel trivialStarStructure (fourMomentumS q) A (osVacuumConfig Unit) *
        osKernel trivialStarStructure (fourMomentumS q) (osVacuumConfig Unit) B +
      star (fourMomentumOddConfigTerm q A) * fourMomentumOddConfigTerm q B *
        ((Real.exp (-(τ * q 0)) : ℝ) : ℂ) := by
  rw [osKernel_fourMomentumS_eq q A (osConfigTimeShift τ hτ B),
      osKernel_fourMomentumS_eq q A (osVacuumConfig Unit),
      osKernel_fourMomentumS_eq q (osVacuumConfig Unit) B,
      fourMomentumEvenConfigTerm_timeShift,
      fourMomentumOddConfigTerm_timeShift,
      fourMomentumEvenConfigTerm_vacuum,
      fourMomentumOddConfigTerm_vacuum]
  simp only [mul_one, mul_zero, add_zero, star_one, star_zero, one_mul, zero_mul,
    mul_assoc]

theorem fourMomentumOSTimeCluster {q : Fin 4 → ℝ} (hq0 : 0 < q 0) :
    OSTimeClusterDecomposition (fourMomentumOSData q) := by
  intro A B
  let L : ℂ := osKernel trivialStarStructure (fourMomentumS q) A (osVacuumConfig Unit) *
    osKernel trivialStarStructure (fourMomentumS q) (osVacuumConfig Unit) B
  let C : ℂ := star (fourMomentumOddConfigTerm q A) * fourMomentumOddConfigTerm q B
  change Tendsto
    (fun τ : ℝ =>
      osKernel trivialStarStructure (fourMomentumS q) A
        (osConfigTimeShift (max τ 0) (le_max_right τ 0) B))
    atTop (𝓝 L)
  simp_rw [osKernel_fourMomentumS_timeShift]
  change Tendsto
    (fun τ : ℝ => L + C * ((Real.exp (-(max τ 0 * q 0)) : ℝ) : ℂ))
    atTop (𝓝 L)
  have h_ev : (fun τ : ℝ => ((Real.exp (-(max τ 0 * q 0)) : ℝ) : ℂ)) =ᶠ[atTop]
      (fun τ : ℝ => ((Real.exp (τ * (-q 0)) : ℝ) : ℂ)) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with τ hτ
    rw [max_eq_left hτ]
    congr 2
    ring
  have h_atBot : Tendsto (fun τ : ℝ => τ * (-q 0)) atTop atBot :=
    Filter.Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hq0) tendsto_id
  have h_exp : Tendsto (fun τ : ℝ => Real.exp (τ * (-q 0))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h_atBot
  have h_expC0 : Tendsto (fun τ : ℝ => ((Real.exp (τ * (-q 0)) : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h_exp
  have h_expC : Tendsto (fun τ : ℝ => ((Real.exp (-(max τ 0 * q 0)) : ℝ) : ℂ)) atTop (𝓝 0) :=
    Tendsto.congr' h_ev.symm h_expC0
  simpa using tendsto_const_nhds.add (Tendsto.const_mul C h_expC)

theorem fourMomentumOSDiagonalKernelBounded {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) :
    OSDiagonalKernelBounded trivialStarStructure (fourMomentumS q) := by
  intro A
  let cA : ℝ := ‖star (fourMomentumEvenConfigTerm q A) * fourMomentumEvenConfigTerm q A‖ +
    ‖star (fourMomentumOddConfigTerm q A) * fourMomentumOddConfigTerm q A‖
  refine ⟨cA, fun τ hτ => ?_⟩
  rw [osKernel_fourMomentumS_eq,
      fourMomentumEvenConfigTerm_timeShift,
      fourMomentumOddConfigTerm_timeShift]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  have h_assoc :
      star (fourMomentumOddConfigTerm q A * ((Real.exp (-(τ * q 0)) : ℝ) : ℂ)) *
        (fourMomentumOddConfigTerm q A * ((Real.exp (-(τ * q 0)) : ℝ) : ℂ)) =
      (star (fourMomentumOddConfigTerm q A) * fourMomentumOddConfigTerm q A) *
        (((Real.exp (-(τ * q 0)) : ℝ) : ℂ) * ((Real.exp (-(τ * q 0)) : ℝ) : ℂ)) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rw [h_assoc, norm_mul, norm_mul (a := ((Real.exp (-(τ * q 0)) : ℝ) : ℂ))]
  have h_norm_exp : ‖((Real.exp (-(τ * q 0)) : ℝ) : ℂ)‖ = Real.exp (-(τ * q 0)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [h_norm_exp]
  have h_exp_le : Real.exp (-(τ * q 0)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have h_prod_le : Real.exp (-(τ * q 0)) * Real.exp (-(τ * q 0)) ≤ 1 :=
    ((mul_le_mul_of_nonneg_left h_exp_le (Real.exp_pos _).le).trans_eq
      (mul_one _)).trans h_exp_le
  exact mul_le_of_le_one_right (norm_nonneg _) h_prod_le

theorem fourMomentumOSContraction {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) :
    OSContractionCondition (fourMomentumOSData q) :=
  osContractionCondition_of_diagonalKernelBounded (fourMomentumOSData q)
    (fourMomentumOSTranslationInvariant q) (fourMomentumOSDiagonalKernelBounded hq0)

theorem fourMomentumS_contDiffOn (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Unit) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fourMomentumS q n α) (orderedEuclidN n) :=
  schwingerFromTube_contDiffOn (fourMomentumTubeExtension q) n α

lemma minkowskiInnerC_neg_right (u : Fin 4 → ℝ) (w : Fin 4 → ℂ) :
    minkowskiInnerC (fun μ => (u μ : ℂ)) (fun μ => -w μ) =
      -minkowskiInnerC (fun μ => (u μ : ℂ)) w := by
  unfold minkowskiInnerC
  ring

theorem fourMomentumTubeWeakLocality_one (q : Fin 4 → ℝ) :
    TubeWeakLocality 1 (fourMomentumTubeExtension q) := by
  intro n α z _hz
  rw [one_pow, one_mul]
  change fourMomentumH q n α (-(z ∘ Fin.rev)) = fourMomentumH q n (α ∘ Fin.rev) z
  unfold fourMomentumH
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, ite_eq_left hn]
    unfold vladimirov_kernel
    congr 1
    rw [← Equiv.sum_comp Fin.revPerm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h_rev : Fin.revPerm i = Fin.rev i := rfl
    rw [h_rev, alternatingMomentum_rev_of_even n hn q i]
    have h_z : (-(z ∘ Fin.rev)) (Fin.rev i) = fun μ => -z i μ := by
      ext μ
      change -(z (Fin.rev (Fin.rev i)) μ) = -z i μ
      rw [Fin.rev_rev]
    rw [h_z, minkowskiInnerC_neg_real_left, minkowskiInnerC_neg_right, neg_neg]
  · simp [hn]

theorem fourMomentumOSSymmetric (q : Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n) :
    fourMomentumS q n α (-(x ∘ Fin.rev)) =
      (1 : ℂ) ^ (n * (n - 1) / 2) * fourMomentumS q n (α ∘ Fin.rev) x :=
  schwingerFromTube_weakLocality (fourMomentumTubeExtension q)
    (fourMomentumTubeWeakLocality_one q) n α x hx

theorem fourMomentumW_pct (q : Fin 4 → ℝ) :
    WightmanPCT 1 trivialRep (fourMomentumW q) :=
  wightman_pct_trivialRep_of_tube (fourMomentumTubeExtension q)
    (fourMomentumTubeTranslationInvariant q) (fourMomentumTubeWeakLocality_one q)

lemma norm_fourMomentumS_two_eq (q : Fin 4 → ℝ) (α : Fin 2 → Unit) (x : Fin 2 → Fin 4 → ℝ) :
    ‖fourMomentumS q 2 α x‖ = Real.exp (-(x 1 0 - x 0 0) * q 0) := by
  rw [fourMomentumS_two_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
  have h_re : (-Complex.I *
      (((x 1 1 - x 0 1) * q 1 +
        (x 1 2 - x 0 2) * q 2 +
        (x 1 3 - x 0 3) * q 3 : ℝ) : ℂ)).re = 0 := by
    simp
  rw [h_re, Real.exp_zero, mul_one]

lemma zero_apply_ne_zero_of_mem_closed_forward_light_cone
    {q : Fin 4 → ℝ} (hq : q ∈ closed_forward_light_cone) (hne : q ≠ 0) :
    q 0 ≠ 0 := by
  intro hq0
  have hqq : 0 ≤ minkowskiInner q q := hq.2
  rw [minkowskiInner_explicit, hq0] at hqq
  have h1 : q 1 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
  have h2 : q 2 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
  have h3 : q 3 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
  apply hne
  ext μ
  fin_cases μ
  · exact hq0
  · exact h1
  · exact h2
  · exact h3

lemma zero_apply_ne_zero_of_mem_closure_forward_light_cone
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) (hne : q ≠ 0) :
    q 0 ≠ 0 :=
  zero_apply_ne_zero_of_mem_closed_forward_light_cone
    (closure_forward_light_cone_subset hq) hne

theorem not_euclidRotCovariant_fourMomentumS_of_zero_apply_ne_zero
    {q : Fin 4 → ℝ} (hq0 : q 0 ≠ 0) :
    ¬ EuclidRotCovariant trivialRep (fourMomentumS q) := by
  intro h_euclid_rot
  let θ : ℝ := Real.pi / 3
  let x : Fin 2 → Fin 4 → ℝ := euclidOrderedBasePoint 2
  have hx : x ∈ orderedEuclidN 2 := euclidOrderedBasePoint_mem_orderedEuclidN 2
  have h_cos : Real.cos θ = 1 / 2 := Real.cos_pi_div_three
  have h_sin : Real.sin θ = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have h_rot_apply : ∀ i : Fin 2,
      euclidRotN 2 (boostHalfSU2 θ) (boostHalfSU2 θ) x i =
        ![1 / 2 * ((i.val : ℝ) + 1), 0, 0, Real.sqrt 3 / 2 * ((i.val : ℝ) + 1)] := by
    intro i
    change (euclidRotOfSU2 (boostHalfSU2 θ) (boostHalfSU2 θ)).mulVec (x i) = _
    rw [euclidRotOfSU2_mulVec, euclidRotApply_boostHalfSU2]
    dsimp [x, euclidOrderedBasePoint]
    rw [h_cos, h_sin]
    ext μ
    fin_cases μ <;> simp
  have hRx : euclidRotN 2 (boostHalfSU2 θ) (boostHalfSU2 θ) x ∈ orderedEuclidN 2 := by
    intro i hi
    rw [h_rot_apply ⟨i.val, i.isLt⟩, h_rot_apply ⟨i.val + 1, hi⟩]
    simp only [Matrix.cons_val_zero]
    have hlt : (i.val : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self i.val
    linarith
  let α₀ : Fin 2 → Unit := default
  have h_eq := h_euclid_rot 2 (boostHalfSU2 θ) (boostHalfSU2 θ) x hx hRx α₀
  have h_prod :
      (∏ i : Fin 2,
        trivialRep.σ (su2ToSL2C (boostHalfSU2 θ), su2ToSL2C (boostHalfSU2 θ))
          (α₀ i) (α₀ i)) = 1 :=
    Finset.prod_eq_one (fun i _ => rfl)
  rw [Fintype.sum_unique, h_prod, one_mul] at h_eq
  change fourMomentumS q 2 α₀ (euclidRotN 2 (boostHalfSU2 θ) (boostHalfSU2 θ) x) =
    fourMomentumS q 2 α₀ x at h_eq
  have h_norm := congrArg norm h_eq
  rw [norm_fourMomentumS_two_eq, norm_fourMomentumS_two_eq] at h_norm
  have h_time_x : x 1 0 - x 0 0 = 1 := euclidOrderedBasePoint_two_time_diff
  have h_time_rot :
      euclidRotN 2 (boostHalfSU2 θ) (boostHalfSU2 θ) x 1 0 -
        euclidRotN 2 (boostHalfSU2 θ) (boostHalfSU2 θ) x 0 0 = 1 / 2 := by
    rw [h_rot_apply 1, h_rot_apply 0]
    norm_num
  rw [h_time_x, h_time_rot] at h_norm
  have h_arg := Real.exp_injective h_norm
  apply hq0
  linarith

noncomputable def fourMomentumSpatialPhase (q : Fin 4 → ℝ) (a : Fin 3 → ℝ) : ℂ :=
  Complex.exp (-Complex.I *
    minkowskiInnerC (fun μ => ((-q) μ : ℂ)) (wickEmbed (euclidSpatialVec a)))

@[simp]
lemma fourMomentumSpatialPhase_zero (q : Fin 4 → ℝ) :
    fourMomentumSpatialPhase q 0 = 1 := by
  simp [fourMomentumSpatialPhase, euclidSpatialVec_zero, minkowskiInnerC]

@[simp]
lemma star_mul_fourMomentumSpatialPhase (q : Fin 4 → ℝ) (a : Fin 3 → ℝ) :
    star (fourMomentumSpatialPhase q a) * fourMomentumSpatialPhase q a = 1 := by
  unfold fourMomentumSpatialPhase
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h_arg :
      (starRingEnd ℂ)
          (-Complex.I * minkowskiInnerC (fun μ => ((-q) μ : ℂ))
            (wickEmbed (euclidSpatialVec a))) +
        (-Complex.I * minkowskiInnerC (fun μ => ((-q) μ : ℂ))
          (wickEmbed (euclidSpatialVec a))) = 0 := by
    dsimp [minkowskiInnerC, wickEmbed]
    simp only [Fin.isValue, Complex.ofReal_neg, zero_mul, mul_zero,
      map_mul, map_neg, map_zero, Complex.conj_I, map_sub, Complex.conj_ofReal]
    ring
  rw [h_arg, Complex.exp_zero]

@[simp]
lemma fourMomentumEvenConfigTerm_osBaseConfig_one (q : Fin 4 → ℝ) :
    fourMomentumEvenConfigTerm q (osBaseConfig 1) = 0 := by
  unfold fourMomentumEvenConfigTerm osBaseConfig
  simp

@[simp]
lemma fourMomentumOddConfigTerm_osBaseConfig_one (q : Fin 4 → ℝ) :
    fourMomentumOddConfigTerm q (osBaseConfig 1) = ((Real.exp (-q 0) : ℝ) : ℂ) := by
  unfold fourMomentumOddConfigTerm osBaseConfig vladimirov_kernel
  dsimp only
  rw [ite_eq_left rfl, Fin.sum_univ_one, Complex.ofReal_exp]
  congr 1
  dsimp [alternatingMomentum, wickEmbedN, wickEmbed, euclidOrderedBasePoint, minkowskiInnerC]
  simp only [Fin.isValue, Nat.cast_zero, zero_add,
    Complex.ofReal_neg, Complex.ofReal_one, mul_zero, sub_zero]
  linear_combination (q 0 : ℂ) * Complex.I_sq

theorem fourMomentumEvenConfigTerm_spatialShift (q : Fin 4 → ℝ)
    (a : Fin 3 → ℝ) (A : OSConfig Unit) :
    fourMomentumEvenConfigTerm q (osConfigSpatialShift a A) =
      fourMomentumEvenConfigTerm q A := by
  rcases A with ⟨n, α, x, hx⟩
  unfold fourMomentumEvenConfigTerm osConfigSpatialShift
  dsimp only
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, ite_eq_left hn]
    have h_wick : wickEmbedN n (fun i => x i + euclidSpatialVec a) =
        fun i => wickEmbedN n x i + wickEmbed (euclidSpatialVec a) := by
      ext i μ
      exact congrFun (wickEmbed_add (x i) (euclidSpatialVec a)) μ
    rw [h_wick]
    exact vladimirov_kernel_add_const_of_sum_eq_zero n
      (sum_alternatingMomentum_of_even n hn q) (wickEmbedN n x) (wickEmbed (euclidSpatialVec a))
  · simp [hn]

theorem fourMomentumOddConfigTerm_spatialShift (q : Fin 4 → ℝ)
    (a : Fin 3 → ℝ) (A : OSConfig Unit) :
    fourMomentumOddConfigTerm q (osConfigSpatialShift a A) =
      fourMomentumOddConfigTerm q A * fourMomentumSpatialPhase q a := by
  rcases A with ⟨n, α, x, hx⟩
  unfold fourMomentumOddConfigTerm osConfigSpatialShift fourMomentumSpatialPhase
  dsimp only
  by_cases hn : n % 2 = 1
  · rw [ite_eq_left hn, ite_eq_left hn]
    have h_wick : wickEmbedN n (fun i => x i + euclidSpatialVec a) =
        fun i => wickEmbedN n x i + wickEmbed (euclidSpatialVec a) := by
      ext i μ
      exact congrFun (wickEmbed_add (x i) (euclidSpatialVec a)) μ
    rw [h_wick, vladimirov_kernel_shift_of_sum,
        sum_neg_alternatingMomentum_of_odd n hn q]
  · rw [ite_eq_right hn, ite_eq_right hn, zero_mul]

noncomputable def fourMomentumOneParticlePre (q : Fin 4 → ℝ) :
    OSPreHilbertSpace (fourMomentumOSData q) :=
  ((Real.exp (q 0) : ℝ) : ℂ) • osBasisPre (fourMomentumOSData q) (osBaseConfig 1)

noncomputable def fourMomentumOneParticle (q : Fin 4 → ℝ) :
    OSHilbert (fourMomentumOSData q) :=
  toOSHilbert (fourMomentumOSData q) (fourMomentumOneParticlePre q)

lemma fourMomentumOneParticle_eq_smul_osBasis (q : Fin 4 → ℝ) :
    fourMomentumOneParticle q =
      ((Real.exp (q 0) : ℝ) : ℂ) • osBasis (fourMomentumOSData q) (osBaseConfig 1) :=
  (toOSHilbert (fourMomentumOSData q)).map_smul _ _

@[simp]
lemma inner_osBasisPre_fourMomentumOSData (q : Fin 4 → ℝ) (A B : OSConfig Unit) :
    ⟪osBasisPre (fourMomentumOSData q) A, osBasisPre (fourMomentumOSData q) B⟫_ℂ =
      star (fourMomentumEvenConfigTerm q A) * fourMomentumEvenConfigTerm q B +
        star (fourMomentumOddConfigTerm q A) * fourMomentumOddConfigTerm q B := by
  rw [inner_osBasisPre, fourMomentumOSData_S, osKernel_fourMomentumS_eq]

@[simp]
lemma inner_osVacuumPre_fourMomentumOSData_osBasisPre (q : Fin 4 → ℝ) (A : OSConfig Unit) :
    ⟪osVacuumPre (fourMomentumOSData q), osBasisPre (fourMomentumOSData q) A⟫_ℂ =
      fourMomentumEvenConfigTerm q A := by
  unfold osVacuumPre
  rw [inner_osBasisPre_fourMomentumOSData]
  simp

@[simp]
lemma inner_osBasisPre_osVacuumPre_fourMomentumOSData (q : Fin 4 → ℝ) (A : OSConfig Unit) :
    ⟪osBasisPre (fourMomentumOSData q) A, osVacuumPre (fourMomentumOSData q)⟫_ℂ =
      star (fourMomentumEvenConfigTerm q A) := by
  unfold osVacuumPre
  rw [inner_osBasisPre_fourMomentumOSData]
  simp

@[simp]
lemma inner_osVacuumPre_fourMomentumOSData_self (q : Fin 4 → ℝ) :
    ⟪osVacuumPre (fourMomentumOSData q), osVacuumPre (fourMomentumOSData q)⟫_ℂ = 1 := by
  change ⟪osVacuumPre (fourMomentumOSData q),
    osBasisPre (fourMomentumOSData q) (osVacuumConfig Unit)⟫_ℂ = 1
  rw [inner_osVacuumPre_fourMomentumOSData_osBasisPre]
  simp

@[simp]
lemma inner_fourMomentumOneParticlePre_osBasisPre (q : Fin 4 → ℝ) (A : OSConfig Unit) :
    ⟪fourMomentumOneParticlePre q, osBasisPre (fourMomentumOSData q) A⟫_ℂ =
      fourMomentumOddConfigTerm q A := by
  unfold fourMomentumOneParticlePre
  rw [inner_smul_left, inner_osBasisPre_fourMomentumOSData,
      fourMomentumEvenConfigTerm_osBaseConfig_one,
      fourMomentumOddConfigTerm_osBaseConfig_one]
  simp only [star_zero, zero_mul, zero_add, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]

@[simp]
lemma inner_osBasisPre_fourMomentumOneParticlePre (q : Fin 4 → ℝ) (A : OSConfig Unit) :
    ⟪osBasisPre (fourMomentumOSData q) A, fourMomentumOneParticlePre q⟫_ℂ =
      star (fourMomentumOddConfigTerm q A) := by
  rw [← inner_conj_symm, inner_fourMomentumOneParticlePre_osBasisPre, Complex.star_def]

@[simp]
lemma inner_osVacuumPre_fourMomentumOneParticlePre (q : Fin 4 → ℝ) :
    ⟪osVacuumPre (fourMomentumOSData q), fourMomentumOneParticlePre q⟫_ℂ = 0 := by
  unfold osVacuumPre
  rw [inner_osBasisPre_fourMomentumOneParticlePre]
  simp

@[simp]
lemma inner_fourMomentumOneParticlePre_osVacuumPre (q : Fin 4 → ℝ) :
    ⟪fourMomentumOneParticlePre q, osVacuumPre (fourMomentumOSData q)⟫_ℂ = 0 := by
  unfold osVacuumPre
  rw [inner_fourMomentumOneParticlePre_osBasisPre]
  simp

@[simp]
lemma inner_fourMomentumOneParticlePre_self (q : Fin 4 → ℝ) :
    ⟪fourMomentumOneParticlePre q, fourMomentumOneParticlePre q⟫_ℂ = 1 := by
  change ⟪fourMomentumOneParticlePre q,
    ((Real.exp (q 0) : ℝ) : ℂ) • osBasisPre (fourMomentumOSData q) (osBaseConfig 1)⟫_ℂ = 1
  rw [inner_smul_right, inner_fourMomentumOneParticlePre_osBasisPre,
      fourMomentumOddConfigTerm_osBaseConfig_one, ← Complex.ofReal_mul,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]

@[simp]
theorem inner_osVacuum_fourMomentumOSData_self (q : Fin 4 → ℝ) :
    ⟪osVacuum (fourMomentumOSData q), osVacuum (fourMomentumOSData q)⟫_ℂ = 1 :=
  inner_osVacuum_self_of_normalized (fourMomentumOSData q) (fourMomentumS_vacuumNormalized q)

@[simp]
theorem norm_osVacuum_fourMomentumOSData (q : Fin 4 → ℝ) :
    ‖osVacuum (fourMomentumOSData q)‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_osVacuum_fourMomentumOSData_self]
  simp

@[simp]
theorem inner_osVacuum_fourMomentumOSData_osBasis (q : Fin 4 → ℝ) (A : OSConfig Unit) :
    ⟪osVacuum (fourMomentumOSData q), osBasis (fourMomentumOSData q) A⟫_ℂ =
      fourMomentumEvenConfigTerm q A := by
  dsimp [osVacuum, osBasis]
  rw [inner_toOSHilbert, inner_osVacuumPre_fourMomentumOSData_osBasisPre]

@[simp]
theorem inner_fourMomentumOneParticle_osBasis (q : Fin 4 → ℝ) (A : OSConfig Unit) :
    ⟪fourMomentumOneParticle q, osBasis (fourMomentumOSData q) A⟫_ℂ =
      fourMomentumOddConfigTerm q A := by
  dsimp [fourMomentumOneParticle, osBasis]
  rw [inner_toOSHilbert, inner_fourMomentumOneParticlePre_osBasisPre]

@[simp]
theorem inner_osVacuum_fourMomentumOneParticle (q : Fin 4 → ℝ) :
    ⟪osVacuum (fourMomentumOSData q), fourMomentumOneParticle q⟫_ℂ = 0 := by
  dsimp [osVacuum, fourMomentumOneParticle]
  rw [inner_toOSHilbert, inner_osVacuumPre_fourMomentumOneParticlePre]

@[simp]
theorem inner_fourMomentumOneParticle_osVacuum (q : Fin 4 → ℝ) :
    ⟪fourMomentumOneParticle q, osVacuum (fourMomentumOSData q)⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_osVacuum_fourMomentumOneParticle, map_zero]

@[simp]
theorem inner_fourMomentumOneParticle_self (q : Fin 4 → ℝ) :
    ⟪fourMomentumOneParticle q, fourMomentumOneParticle q⟫_ℂ = 1 := by
  dsimp [fourMomentumOneParticle]
  rw [inner_toOSHilbert, inner_fourMomentumOneParticlePre_self]

@[simp]
theorem norm_fourMomentumOneParticle (q : Fin 4 → ℝ) :
    ‖fourMomentumOneParticle q‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_fourMomentumOneParticle_self]
  simp

theorem fourMomentumOneParticle_ne_zero (q : Fin 4 → ℝ) :
    fourMomentumOneParticle q ≠ 0 := by
  intro h
  have h1 := norm_fourMomentumOneParticle q
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem osBasis_fourMomentumOSData_eq (q : Fin 4 → ℝ) (A : OSConfig Unit) :
    osBasis (fourMomentumOSData q) A =
      fourMomentumEvenConfigTerm q A • osVacuum (fourMomentumOSData q) +
        fourMomentumOddConfigTerm q A • fourMomentumOneParticle q := by
  let V : OSPreHilbertSpace (fourMomentumOSData q) :=
    fourMomentumEvenConfigTerm q A • osVacuumPre (fourMomentumOSData q) +
      fourMomentumOddConfigTerm q A • fourMomentumOneParticlePre q
  have h_AV : ⟪osBasisPre (fourMomentumOSData q) A, V⟫_ℂ =
      ⟪osBasisPre (fourMomentumOSData q) A, osBasisPre (fourMomentumOSData q) A⟫_ℂ := by
    change ⟪osBasisPre (fourMomentumOSData q) A,
      fourMomentumEvenConfigTerm q A • osVacuumPre (fourMomentumOSData q) +
        fourMomentumOddConfigTerm q A • fourMomentumOneParticlePre q⟫_ℂ = _
    rw [inner_add_right, inner_smul_right, inner_smul_right,
        inner_osBasisPre_osVacuumPre_fourMomentumOSData,
        inner_osBasisPre_fourMomentumOneParticlePre,
        inner_osBasisPre_fourMomentumOSData, mul_comm (fourMomentumEvenConfigTerm q A),
        mul_comm (fourMomentumOddConfigTerm q A)]
  have h_VA : ⟪V, osBasisPre (fourMomentumOSData q) A⟫_ℂ =
      ⟪osBasisPre (fourMomentumOSData q) A, osBasisPre (fourMomentumOSData q) A⟫_ℂ := by
    change ⟪fourMomentumEvenConfigTerm q A • osVacuumPre (fourMomentumOSData q) +
        fourMomentumOddConfigTerm q A • fourMomentumOneParticlePre q,
      osBasisPre (fourMomentumOSData q) A⟫_ℂ = _
    rw [inner_add_left, inner_smul_left, inner_smul_left,
        inner_osVacuumPre_fourMomentumOSData_osBasisPre,
        inner_fourMomentumOneParticlePre_osBasisPre,
        inner_osBasisPre_fourMomentumOSData]
    rfl
  have h_VV : ⟪V, V⟫_ℂ =
      ⟪osBasisPre (fourMomentumOSData q) A, osBasisPre (fourMomentumOSData q) A⟫_ℂ := by
    change ⟪fourMomentumEvenConfigTerm q A • osVacuumPre (fourMomentumOSData q) +
        fourMomentumOddConfigTerm q A • fourMomentumOneParticlePre q,
      fourMomentumEvenConfigTerm q A • osVacuumPre (fourMomentumOSData q) +
        fourMomentumOddConfigTerm q A • fourMomentumOneParticlePre q⟫_ℂ = _
    rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_osVacuumPre_fourMomentumOSData_self,
        inner_osVacuumPre_fourMomentumOneParticlePre,
        inner_fourMomentumOneParticlePre_osVacuumPre,
        inner_fourMomentumOneParticlePre_self,
        inner_osBasisPre_fourMomentumOSData]
    simp only [mul_one, mul_zero, add_zero, zero_add]
    rfl
  have h_sub : ‖osBasisPre (fourMomentumOSData q) A - V‖ = 0 := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
        h_AV, h_VA, h_VV, sub_self, map_zero, Real.sqrt_zero]
  have h_toV : toOSHilbert (fourMomentumOSData q) V =
      fourMomentumEvenConfigTerm q A • osVacuum (fourMomentumOSData q) +
        fourMomentumOddConfigTerm q A • fourMomentumOneParticle q := by
    dsimp [V, osVacuum, fourMomentumOneParticle]
    rw [map_add, (toOSHilbert (fourMomentumOSData q)).map_smul,
        (toOSHilbert (fourMomentumOSData q)).map_smul]
  rw [← h_toV, ← sub_eq_zero, ← norm_eq_zero]
  change ‖toOSHilbert (fourMomentumOSData q) (osBasisPre (fourMomentumOSData q) A) -
    toOSHilbert (fourMomentumOSData q) V‖ = 0
  rw [← map_sub, norm_toOSHilbert]
  exact h_sub

theorem fourMomentumHilbert_eq_vacuum_add_oneParticle (q : Fin 4 → ℝ)
    (Φ : OSHilbert (fourMomentumOSData q)) :
    Φ = ⟪osVacuum (fourMomentumOSData q), Φ⟫_ℂ • osVacuum (fourMomentumOSData q) +
        ⟪fourMomentumOneParticle q, Φ⟫_ℂ • fourMomentumOneParticle q := by
  have h_basis : ∀ A : OSConfig Unit,
      osBasis (fourMomentumOSData q) A =
        ⟪osVacuum (fourMomentumOSData q), osBasis (fourMomentumOSData q) A⟫_ℂ •
          osVacuum (fourMomentumOSData q) +
        ⟪fourMomentumOneParticle q, osBasis (fourMomentumOSData q) A⟫_ℂ •
          fourMomentumOneParticle q := by
    intro A
    rw [inner_osVacuum_fourMomentumOSData_osBasis,
        inner_fourMomentumOneParticle_osBasis]
    exact osBasis_fourMomentumOSData_eq q A
  induction Φ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change toOSHilbert (fourMomentumOSData q) Ψ =
      ⟪osVacuum (fourMomentumOSData q), toOSHilbert (fourMomentumOSData q) Ψ⟫_ℂ •
        osVacuum (fourMomentumOSData q) +
      ⟪fourMomentumOneParticle q, toOSHilbert (fourMomentumOSData q) Ψ⟫_ℂ •
        fourMomentumOneParticle q
    have h_expand : toOSHilbert (fourMomentumOSData q) Ψ =
        ∑ A ∈ Ψ.toFinsupp.support, Ψ.toFinsupp A • osBasis (fourMomentumOSData q) A := by
      conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre (fourMomentumOSData q) Ψ]
      rw [map_finsuppSum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl (fun A _ => (toOSHilbert (fourMomentumOSData q)).map_smul _ _)
    rw [h_expand, inner_sum, inner_sum, Finset.sum_smul, Finset.sum_smul,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [inner_smul_right, inner_smul_right, mul_smul, mul_smul, ← smul_add, ← h_basis A]

noncomputable def fourMomentumHilbertLinearIsometryEquiv (q : Fin 4 → ℝ) :
    OSHilbert (fourMomentumOSData q) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  orthogonalTwoLinearIsometryEquiv
    (osVacuum (fourMomentumOSData q)) (fourMomentumOneParticle q)
    (inner_osVacuum_fourMomentumOSData_self q)
    (inner_osVacuum_fourMomentumOneParticle q)
    (inner_fourMomentumOneParticle_osVacuum q)
    (inner_fourMomentumOneParticle_self q)
    (norm_osVacuum_fourMomentumOSData q)
    (norm_fourMomentumOneParticle q)
    (fourMomentumHilbert_eq_vacuum_add_oneParticle q)

theorem osContractionSemigroup_fourMomentumOSData_osBasis
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) (τ : ℝ) (hτ : 0 ≤ τ) (A : OSConfig Unit) :
    osContractionSemigroup (fourMomentumOSData q) (fourMomentumOSContraction hq0) τ hτ
      (osBasis (fourMomentumOSData q) A) =
      fourMomentumEvenConfigTerm q A • osVacuum (fourMomentumOSData q) +
        (fourMomentumOddConfigTerm q A * laplaceExp (q 0) (τ : ℂ)) •
          fourMomentumOneParticle q := by
  have h_shift :
      osContractionSemigroup (fourMomentumOSData q) (fourMomentumOSContraction hq0) τ hτ
        (osBasis (fourMomentumOSData q) A) =
      osBasis (fourMomentumOSData q) (osConfigTimeShift τ hτ A) := by
    dsimp [osBasis]
    rw [osContractionSemigroup_toOSHilbert]
    unfold osTimeShiftLM
    rw [osLiftConfigMap_osBasisPre]
  rw [h_shift, osBasis_fourMomentumOSData_eq,
      fourMomentumEvenConfigTerm_timeShift,
      fourMomentumOddConfigTerm_timeShift,
      laplaceExp_ofReal]
  have h_exp : -τ * q 0 = -(τ * q 0) := by ring
  rw [h_exp]

@[simp]
theorem osContractionSemigroup_fourMomentumOneParticle
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) (τ : ℝ) (hτ : 0 ≤ τ) :
    osContractionSemigroup (fourMomentumOSData q) (fourMomentumOSContraction hq0) τ hτ
      (fourMomentumOneParticle q) =
      laplaceExp (q 0) (τ : ℂ) • fourMomentumOneParticle q := by
  conv_lhs => rw [fourMomentumOneParticle_eq_smul_osBasis q]
  rw [map_smul,
      osContractionSemigroup_fourMomentumOSData_osBasis hq0 τ hτ (osBaseConfig 1),
      fourMomentumEvenConfigTerm_osBaseConfig_one,
      fourMomentumOddConfigTerm_osBaseConfig_one,
      zero_smul, zero_add, smul_smul]
  congr 1
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]

theorem osContractionSemigroup_fourMomentumOSData_apply
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) (τ : ℝ) (hτ : 0 ≤ τ)
    (Φ : OSHilbert (fourMomentumOSData q)) :
    osContractionSemigroup (fourMomentumOSData q) (fourMomentumOSContraction hq0) τ hτ Φ =
      ⟪osVacuum (fourMomentumOSData q), Φ⟫_ℂ • osVacuum (fourMomentumOSData q) +
        laplaceExp (q 0) (τ : ℂ) •
          (⟪fourMomentumOneParticle q, Φ⟫_ℂ • fourMomentumOneParticle q) := by
  conv_lhs => rw [fourMomentumHilbert_eq_vacuum_add_oneParticle q Φ]
  rw [map_add, map_smul, map_smul, osContractionSemigroup_vacuum,
      osContractionSemigroup_fourMomentumOneParticle hq0 τ hτ, smul_smul,
      mul_comm ⟪fourMomentumOneParticle q, Φ⟫_ℂ, ← smul_smul]

theorem osSpatialTranslate_fourMomentumOSData_osBasis
    (q : Fin 4 → ℝ) (htrans : OSTranslationInvariant (fourMomentumOSData q).𝒮)
    (a : Fin 3 → ℝ) (A : OSConfig Unit) :
    osSpatialTranslate (fourMomentumOSData q) htrans a (osBasis (fourMomentumOSData q) A) =
      fourMomentumEvenConfigTerm q A • osVacuum (fourMomentumOSData q) +
        (fourMomentumOddConfigTerm q A * fourMomentumSpatialPhase q a) •
          fourMomentumOneParticle q := by
  have h_shift :
      osSpatialTranslate (fourMomentumOSData q) htrans a (osBasis (fourMomentumOSData q) A) =
      osBasis (fourMomentumOSData q) (osConfigSpatialShift a A) := by
    dsimp [osBasis]
    rw [osSpatialTranslate_toOSHilbert]
    unfold osSpatialTranslateLM
    rw [osLiftConfigMap_osBasisPre]
  rw [h_shift, osBasis_fourMomentumOSData_eq,
      fourMomentumEvenConfigTerm_spatialShift,
      fourMomentumOddConfigTerm_spatialShift]

@[simp]
theorem osSpatialTranslate_fourMomentumOneParticle
    (q : Fin 4 → ℝ) (htrans : OSTranslationInvariant (fourMomentumOSData q).𝒮)
    (a : Fin 3 → ℝ) :
    osSpatialTranslate (fourMomentumOSData q) htrans a (fourMomentumOneParticle q) =
      fourMomentumSpatialPhase q a • fourMomentumOneParticle q := by
  conv_lhs => rw [fourMomentumOneParticle_eq_smul_osBasis q]
  rw [map_smul,
      osSpatialTranslate_fourMomentumOSData_osBasis q htrans a (osBaseConfig 1),
      fourMomentumEvenConfigTerm_osBaseConfig_one,
      fourMomentumOddConfigTerm_osBaseConfig_one,
      zero_smul, zero_add, smul_smul]
  congr 1
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]

theorem osSpatialTranslate_fourMomentumOSData_apply
    (q : Fin 4 → ℝ) (htrans : OSTranslationInvariant (fourMomentumOSData q).𝒮)
    (a : Fin 3 → ℝ) (Φ : OSHilbert (fourMomentumOSData q)) :
    osSpatialTranslate (fourMomentumOSData q) htrans a Φ =
      ⟪osVacuum (fourMomentumOSData q), Φ⟫_ℂ • osVacuum (fourMomentumOSData q) +
        fourMomentumSpatialPhase q a •
          (⟪fourMomentumOneParticle q, Φ⟫_ℂ • fourMomentumOneParticle q) := by
  conv_lhs => rw [fourMomentumHilbert_eq_vacuum_add_oneParticle q Φ]
  rw [map_add, map_smul, map_smul, osSpatialTranslate_vacuum,
      osSpatialTranslate_fourMomentumOneParticle q htrans a, smul_smul,
      mul_comm ⟪fourMomentumOneParticle q, Φ⟫_ℂ, ← smul_smul]

@[simp]
theorem inner_osVacuum_osSpatialTranslate_fourMomentumOSData
    (q : Fin 4 → ℝ) (htrans : OSTranslationInvariant (fourMomentumOSData q).𝒮)
    (a : Fin 3 → ℝ) (Φ : OSHilbert (fourMomentumOSData q)) :
    ⟪osVacuum (fourMomentumOSData q),
      osSpatialTranslate (fourMomentumOSData q) htrans a Φ⟫_ℂ =
    ⟪osVacuum (fourMomentumOSData q), Φ⟫_ℂ := by
  rw [osSpatialTranslate_fourMomentumOSData_apply, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right,
      inner_osVacuum_fourMomentumOSData_self,
      inner_osVacuum_fourMomentumOneParticle]
  simp

@[simp]
theorem inner_fourMomentumOneParticle_osSpatialTranslate
    (q : Fin 4 → ℝ) (htrans : OSTranslationInvariant (fourMomentumOSData q).𝒮)
    (a : Fin 3 → ℝ) (Φ : OSHilbert (fourMomentumOSData q)) :
    ⟪fourMomentumOneParticle q,
      osSpatialTranslate (fourMomentumOSData q) htrans a Φ⟫_ℂ =
    fourMomentumSpatialPhase q a * ⟪fourMomentumOneParticle q, Φ⟫_ℂ := by
  rw [osSpatialTranslate_fourMomentumOSData_apply, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right,
      inner_fourMomentumOneParticle_osVacuum,
      inner_fourMomentumOneParticle_self]
  simp

noncomputable def fourMomentumOSSpectralDecomposition
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) :
    OSSpectralDecomposition (fourMomentumOSData q) (fourMomentumOSContraction hq0) 2 where
  E i := if i = 0 then 0 else q 0
  energy_nonneg i := by
    fin_cases i
    · exact le_rfl
    · exact hq0
  P i :=
    if i = 0 then
      rankOneProjCLM (osVacuum (fourMomentumOSData q))
    else
      rankOneProjCLM (fourMomentumOneParticle q)
  proj_selfAdjoint i x y := by
    fin_cases i <;> exact rankOneProjCLM_selfAdjoint _ x y
  proj_mul j k := by
    fin_cases j <;> fin_cases k
    · simp only [Fin.isValue, ↓reduceIte]
      exact rankOneProjCLM_comp_self (inner_osVacuum_fourMomentumOSData_self q)
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, ↓reduceIte, one_ne_zero]
      exact rankOneProjCLM_comp_eq_zero_of_orth (inner_osVacuum_fourMomentumOneParticle q)
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.zero_eta]
      exact rankOneProjCLM_comp_eq_zero_of_orth (inner_fourMomentumOneParticle_osVacuum q)
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte]
      exact rankOneProjCLM_comp_self (inner_fourMomentumOneParticle_self q)
  sum_proj x := by
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_left rfl, ite_eq_right h10, rankOneProjCLM_apply, rankOneProjCLM_apply]
    exact (fourMomentumHilbert_eq_vacuum_add_oneParticle q x).symm
  semigroup_eq τ hτ x := by
    rw [osContractionSemigroup_fourMomentumOSData_apply hq0 τ hτ x, Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h10, ite_eq_right h10,
        laplaceExp_zero_left, one_smul, rankOneProjCLM_apply, rankOneProjCLM_apply]
  vacuum_eq z := by
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h10, ite_eq_right h10,
        laplaceExp_zero_left, one_smul, rankOneProjCLM_apply, rankOneProjCLM_apply,
        inner_osVacuum_fourMomentumOSData_self, inner_fourMomentumOneParticle_osVacuum,
        one_smul, zero_smul, smul_zero, add_zero]
  comm_spatial htrans a i := by
    ext x
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, ContinuousLinearMap.comp_apply,
        rankOneProjCLM_apply, map_smul, osSpatialTranslate_vacuum,
        inner_osVacuum_osSpatialTranslate_fourMomentumOSData]
    · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte,
        ContinuousLinearMap.comp_apply, rankOneProjCLM_apply, map_smul,
        osSpatialTranslate_fourMomentumOneParticle,
        inner_fourMomentumOneParticle_osSpatialTranslate, smul_smul, mul_comm]

noncomputable def fourMomentumOSHolomorphicSemigroup
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) :
    OSHolomorphicSemigroup (fourMomentumOSData q) (fourMomentumOSContraction hq0) :=
  (fourMomentumOSSpectralDecomposition hq0).toOSHolomorphicSemigroup

noncomputable def fourMomentumOSSpectralMeasure
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) :
    OSSpectralMeasure (fourMomentumOSData q) (fourMomentumOSContraction hq0) (Fin 2) :=
  (fourMomentumOSSpectralDecomposition hq0).toOSSpectralMeasure

@[simp]
theorem fourMomentumOSSpectralMeasure_twoPointTubePropagator_eq
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0)
    (htrans : OSTranslationInvariant (fourMomentumOSData q).𝒮)
    (Ψ Φ : OSHilbert (fourMomentumOSData q))
    (b : Fin 3 → ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    (fourMomentumOSSpectralMeasure hq0).twoPointTubePropagator htrans Ψ Φ b z =
      (fourMomentumOSSpectralDecomposition hq0).twoPointTubePropagator htrans Ψ Φ b z :=
  (fourMomentumOSSpectralDecomposition hq0).toOSSpectralMeasure_twoPointTubePropagator
    htrans Ψ Φ b z

theorem fourMomentumOSSpectralMeasure_diag_zero_eq_discreteKallenLehmannTube
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0)
    (htrans : OSTranslationInvariant (fourMomentumOSData q).𝒮)
    (Ψ : OSHilbert (fourMomentumOSData q)) (z : Fin 2 → Fin 4 → ℂ) :
    (fourMomentumOSSpectralMeasure hq0).twoPointTubePropagator htrans Ψ Ψ 0 z =
      discreteKallenLehmannTube 2
        (fun a => ‖(fourMomentumOSSpectralMeasure hq0).P a Ψ‖ ^ 2)
        (fourMomentumOSSpectralMeasure hq0).E z := by
  rw [(fourMomentumOSSpectralMeasure
    hq0).twoPointTubePropagator_diag_zero_eq_measureKallenLehmannTube]
  exact measureKallenLehmannTube_count_eq_discreteKallenLehmannTube 2 _ _ z

theorem norm_fourMomentumOSSpectralMeasure_diag_zero_le_norm_sq
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0)
    (htrans : OSTranslationInvariant (fourMomentumOSData q).𝒮)
    (Ψ : OSHilbert (fourMomentumOSData q)) {z : Fin 2 → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n 2) :
    ‖(fourMomentumOSSpectralMeasure hq0).twoPointTubePropagator htrans Ψ Ψ 0 z‖ ≤ ‖Ψ‖ ^ 2 :=
  (fourMomentumOSSpectralMeasure hq0).norm_twoPointTubePropagator_diag_zero_le_norm_sq
    htrans Ψ hz

@[simp]
theorem fourMomentumOSSpectralDecomposition_twoPointTubePropagator_vacuum_eq_one
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0)
    (htrans : OSTranslationInvariant (fourMomentumOSData q).𝒮)
    (a : Fin 3 → ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    (fourMomentumOSSpectralDecomposition hq0).twoPointTubePropagator htrans
      (osVacuum (fourMomentumOSData q)) (osVacuum (fourMomentumOSData q)) a z = 1 := by
  rw [(fourMomentumOSSpectralDecomposition hq0).twoPointTubePropagator_eq_sum_spectralTwoPointTube,
      Fin.sum_univ_two, osSpatialTranslate_vacuum]
  dsimp [fourMomentumOSSpectralDecomposition]
  rw [inner_osVacuum_fourMomentumOSData_self, inner_fourMomentumOneParticle_osVacuum,
      one_smul, zero_smul, inner_osVacuum_fourMomentumOSData_self, inner_zero_right,
      mul_one, mul_zero, add_zero]
  unfold spectralTwoPointTube
  exact laplaceExp_zero_left _

theorem fourMomentumOSSpectralDecomposition_twoPointTubePropagator_oneParticle_eq
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0)
    (htrans : OSTranslationInvariant (fourMomentumOSData q).𝒮)
    (a : Fin 3 → ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    (fourMomentumOSSpectralDecomposition hq0).twoPointTubePropagator htrans
      (fourMomentumOneParticle q) (fourMomentumOneParticle q) a z =
      fourMomentumSpatialPhase q a * spectralTwoPointTube (q 0) z := by
  rw [(fourMomentumOSSpectralDecomposition hq0).twoPointTubePropagator_eq_sum_spectralTwoPointTube,
      Fin.sum_univ_two, osSpatialTranslate_fourMomentumOneParticle]
  dsimp [fourMomentumOSSpectralDecomposition]
  simp [inner_smul_right, mul_comm]

@[simp]
theorem fourMomentumOSSpectralDecomposition_twoPointTubePropagator_oneParticle_zero_eq
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0)
    (htrans : OSTranslationInvariant (fourMomentumOSData q).𝒮)
    (z : Fin 2 → Fin 4 → ℂ) :
    (fourMomentumOSSpectralDecomposition hq0).twoPointTubePropagator htrans
      (fourMomentumOneParticle q) (fourMomentumOneParticle q) 0 z =
      spectralTwoPointTube (q 0) z := by
  rw [fourMomentumOSSpectralDecomposition_twoPointTubePropagator_oneParticle_eq,
      fourMomentumSpatialPhase_zero, one_mul]

theorem fourMomentumOSSpectralDecomposition_twoPointTubePropagator_oneParticle_zero_eq_fourMomentumH
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0)
    (htrans : OSTranslationInvariant (fourMomentumOSData q).𝒮)
    (α : Fin 2 → Unit) (z : Fin 2 → Fin 4 → ℂ) :
    (fourMomentumOSSpectralDecomposition hq0).twoPointTubePropagator htrans
      (fourMomentumOneParticle q) (fourMomentumOneParticle q) 0 z =
      fourMomentumH (euclidTimeVec (q 0)) 2 α z := by
  rw [fourMomentumOSSpectralDecomposition_twoPointTubePropagator_oneParticle_zero_eq,
      fourMomentumH_two_euclidTimeVec]

lemma minkowskiInnerC_alternatingMomentum_euclidTimeVec
    (E : ℝ) (n : ℕ) (k : Fin n) (w : Fin 4 → ℂ) :
    minkowskiInnerC (fun μ => (alternatingMomentum n (euclidTimeVec E) k μ : ℂ)) w =
      (if k.val % 2 = 0 then (E : ℂ) else -(E : ℂ)) * w 0 := by
  dsimp [minkowskiInnerC, alternatingMomentum]
  by_cases hk : k.val % 2 = 0 <;> simp [euclidTimeVec, hk]

lemma minkowskiInnerC_neg_alternatingMomentum_euclidTimeVec
    (E : ℝ) (n : ℕ) (k : Fin n) (w : Fin 4 → ℂ) :
    minkowskiInnerC (fun μ => ((-alternatingMomentum n (euclidTimeVec E)) k μ : ℂ)) w =
      -(if k.val % 2 = 0 then (E : ℂ) else -(E : ℂ)) * w 0 := by
  dsimp [minkowskiInnerC, alternatingMomentum]
  by_cases hk : k.val % 2 = 0 <;> simp [euclidTimeVec, hk]

@[simp]
lemma wickEmbedN_euclidRotN_su2Conj_zero_coord
    (n : ℕ) (U : SU2) (x : Fin n → Fin 4 → ℝ) (k : Fin n) :
    wickEmbedN n (euclidRotN n U (su2Conj U) x) k 0 = wickEmbedN n x k 0 := by
  change ((euclidRotOfSU2 U (su2Conj U) *ᵥ x k) 0 : ℂ) * Complex.I =
    (x k 0 : ℂ) * Complex.I
  rw [euclidRotOfSU2_mulVec, euclidRotApply_su2Conj_time]

@[simp]
lemma vladimirov_kernel_wickEmbedN_euclidRotN_su2Conj_euclidTimeVec
    (E : ℝ) (n : ℕ) (U : SU2) (x : Fin n → Fin 4 → ℝ) :
    vladimirov_kernel n (wickEmbedN n (euclidRotN n U (su2Conj U) x))
      (alternatingMomentum n (euclidTimeVec E)) =
    vladimirov_kernel n (wickEmbedN n x)
      (alternatingMomentum n (euclidTimeVec E)) := by
  unfold vladimirov_kernel
  refine congrArg (fun s : ℂ => Complex.exp (-Complex.I * s)) (Finset.sum_congr rfl fun k _ => ?_)
  rw [minkowskiInnerC_alternatingMomentum_euclidTimeVec,
      minkowskiInnerC_alternatingMomentum_euclidTimeVec,
      wickEmbedN_euclidRotN_su2Conj_zero_coord]

@[simp]
lemma vladimirov_kernel_wickEmbedN_euclidRotN_su2Conj_neg_euclidTimeVec
    (E : ℝ) (n : ℕ) (U : SU2) (x : Fin n → Fin 4 → ℝ) :
    vladimirov_kernel n (wickEmbedN n (euclidRotN n U (su2Conj U) x))
      (-alternatingMomentum n (euclidTimeVec E)) =
    vladimirov_kernel n (wickEmbedN n x)
      (-alternatingMomentum n (euclidTimeVec E)) := by
  unfold vladimirov_kernel
  refine congrArg (fun s : ℂ => Complex.exp (-Complex.I * s)) (Finset.sum_congr rfl fun k _ => ?_)
  rw [minkowskiInnerC_neg_alternatingMomentum_euclidTimeVec,
      minkowskiInnerC_neg_alternatingMomentum_euclidTimeVec,
      wickEmbedN_euclidRotN_su2Conj_zero_coord]

@[simp]
theorem fourMomentumS_euclidTimeVec_euclidRotN_su2Conj
    (E : ℝ) (n : ℕ) (U : SU2) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ) :
    fourMomentumS (euclidTimeVec E) n α (euclidRotN n U (su2Conj U) x) =
      fourMomentumS (euclidTimeVec E) n α x := by
  rw [fourMomentumS_apply, fourMomentumS_apply, fourMomentumH, fourMomentumH]
  split_ifs with hn
  · exact vladimirov_kernel_wickEmbedN_euclidRotN_su2Conj_euclidTimeVec E n U x
  · rfl

theorem fourMomentumS_euclidTimeVec_scalarRotInvariant (E : ℝ) :
    OSScalarRotInvariant (fourMomentumS (euclidTimeVec E)) :=
  fun n U α x _hx => fourMomentumS_euclidTimeVec_euclidRotN_su2Conj E n U α x

theorem fourMomentumS_euclidTimeVec_spinorRotCovariant (E : ℝ) :
    OSSpinorRotCovariant trivialRep (fourMomentumS (euclidTimeVec E)) := by
  intro n U α x _hx
  have h_prod :
      (∏ i : Fin n, osSpinorRotMatrix trivialRep U (α i) (α i)) = 1 :=
    Finset.prod_eq_one (fun i _ => rfl)
  rw [Fintype.sum_unique, h_prod, one_mul]
  exact fourMomentumS_euclidTimeVec_euclidRotN_su2Conj E n U α x

@[simp]
theorem fourMomentumEvenConfigTerm_pointRot_euclidTimeVec
    (E : ℝ) (U : SU2) (A : OSConfig Unit) :
    fourMomentumEvenConfigTerm (euclidTimeVec E) (osConfigPointRot U A) =
      fourMomentumEvenConfigTerm (euclidTimeVec E) A := by
  unfold fourMomentumEvenConfigTerm osConfigPointRot
  dsimp only
  split_ifs with hn
  · exact vladimirov_kernel_wickEmbedN_euclidRotN_su2Conj_euclidTimeVec E A.1 U A.2.2.val
  · rfl

@[simp]
theorem fourMomentumOddConfigTerm_pointRot_euclidTimeVec
    (E : ℝ) (U : SU2) (A : OSConfig Unit) :
    fourMomentumOddConfigTerm (euclidTimeVec E) (osConfigPointRot U A) =
      fourMomentumOddConfigTerm (euclidTimeVec E) A := by
  unfold fourMomentumOddConfigTerm osConfigPointRot
  dsimp only
  split_ifs with hn
  · exact vladimirov_kernel_wickEmbedN_euclidRotN_su2Conj_neg_euclidTimeVec E A.1 U A.2.2.val
  · rfl

@[simp]
theorem osBasis_pointRot_fourMomentumOSData_euclidTimeVec
    (E : ℝ) (U : SU2) (A : OSConfig Unit) :
    osBasis (fourMomentumOSData (euclidTimeVec E)) (osConfigPointRot U A) =
      osBasis (fourMomentumOSData (euclidTimeVec E)) A := by
  rw [osBasis_fourMomentumOSData_eq, osBasis_fourMomentumOSData_eq,
      fourMomentumEvenConfigTerm_pointRot_euclidTimeVec,
      fourMomentumOddConfigTerm_pointRot_euclidTimeVec]

@[simp]
theorem osSpatialRot_fourMomentumOSData_euclidTimeVec_eq_id
    (E : ℝ) (hrot : OSScalarRotInvariant (fourMomentumOSData (euclidTimeVec E)).𝒮)
    (U : SU2) :
    osSpatialRot (fourMomentumOSData (euclidTimeVec E)) hrot U =
      ContinuousLinearMap.id ℂ (OSHilbert (fourMomentumOSData (euclidTimeVec E))) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osSpatialRot (fourMomentumOSData (euclidTimeVec E)) hrot U
      (toOSHilbert (fourMomentumOSData (euclidTimeVec E)) Ψ) =
      toOSHilbert (fourMomentumOSData (euclidTimeVec E)) Ψ
    rw [osSpatialRot_toOSHilbert]
    conv_lhs =>
      rw [osPreHilbert_eq_finsupp_sum_osBasisPre (fourMomentumOSData (euclidTimeVec E)) Ψ]
    conv_rhs =>
      rw [osPreHilbert_eq_finsupp_sum_osBasisPre (fourMomentumOSData (euclidTimeVec E)) Ψ]
    rw [map_finsuppSum, map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr (fun A _ => ?_)
    rw [LinearMap.map_smul,
        (toOSHilbert (fourMomentumOSData (euclidTimeVec E))).map_smul,
        (toOSHilbert (fourMomentumOSData (euclidTimeVec E))).map_smul]
    congr 1
    unfold osSpatialRotLM
    rw [osLiftConfigMap_osBasisPre]
    exact osBasis_pointRot_fourMomentumOSData_euclidTimeVec E U A

@[simp]
theorem osSpinorRot_fourMomentumOSData_euclidTimeVec_eq_id
    (E : ℝ)
    (hrot : OSSpinorRotCovariant trivialRep (fourMomentumOSData (euclidTimeVec E)).𝒮)
    (U : SU2) :
    osSpinorRot (fourMomentumOSData (euclidTimeVec E)) hrot U =
      ContinuousLinearMap.id ℂ (OSHilbert (fourMomentumOSData (euclidTimeVec E))) := by
  have hU : osSpinorRotMatrix trivialRep U⁻¹ = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  rw [osSpinorRot_eq_osSpatialRot_of_matrix_eq_one (fourMomentumOSData (euclidTimeVec E))
      hrot (fourMomentumS_euclidTimeVec_scalarRotInvariant E) U hU]
  exact osSpatialRot_fourMomentumOSData_euclidTimeVec_eq_id E
    (fourMomentumS_euclidTimeVec_scalarRotInvariant E) U

def diagImagSU2 : SU2 :=
  ⟨diagImagMatrix, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by unfold diagImagMatrix; rw [Matrix.det_fin_two_of]; simp⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagImagMatrix, Matrix.mul_apply, Fin.sum_univ_two]⟩

def symplecticSU2 : SU2 :=
  ⟨symplecticMatrix, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by unfold symplecticMatrix; rw [Matrix.det_fin_two_of]; ring⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma vec_to_spinor_injective : Function.Injective vec_to_spinor :=
  Function.LeftInverse.injective spinor_to_vec_left_inv

lemma euclidRotApply_diagImagSU2 (y : Fin 4 → ℝ) :
    euclidRotApply diagImagSU2 (su2Conj diagImagSU2) y = ![y 0, -y 1, -y 2, y 3] := by
  apply wickEmbed_injective
  rw [wickEmbed_euclidRotApply]
  apply vec_to_spinor_injective
  change vec_to_spinor
    (spinorPhi_matrix (su2ToSL2C diagImagSU2) (su2ToSL2C (su2Conj diagImagSU2)) *ᵥ
      wickEmbed y) = _
  rw [spinorPhi_matrix_mulVec]
  simp only [spinor_action, vec_to_spinor_right_inv, su2ToSL2C, su2Conj_val_transpose]
  have hinv : (diagImagSU2⁻¹).val = -diagImagMatrix := by
    change star diagImagMatrix = -diagImagMatrix
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagImagMatrix]
  change diagImagMatrix * vec_to_spinor (wickEmbed y) * (diagImagSU2⁻¹).val = _
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [diagImagMatrix, vec_to_spinor, wickEmbed, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring_nf
      simp
      ring

lemma euclidRotApply_symplecticSU2 (y : Fin 4 → ℝ) :
    euclidRotApply symplecticSU2 (su2Conj symplecticSU2) y = ![y 0, -y 1, y 2, -y 3] := by
  apply wickEmbed_injective
  rw [wickEmbed_euclidRotApply]
  apply vec_to_spinor_injective
  change vec_to_spinor
    (spinorPhi_matrix (su2ToSL2C symplecticSU2) (su2ToSL2C (su2Conj symplecticSU2)) *ᵥ
      wickEmbed y) = _
  rw [spinorPhi_matrix_mulVec]
  simp only [spinor_action, vec_to_spinor_right_inv, su2ToSL2C, su2Conj_val_transpose]
  have hinv : (symplecticSU2⁻¹).val = -symplecticMatrix := by
    change star symplecticMatrix = -symplecticMatrix
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symplecticMatrix]
  change symplecticMatrix * vec_to_spinor (wickEmbed y) * (symplecticSU2⁻¹).val = _
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symplecticMatrix, vec_to_spinor, wickEmbed, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, add_comm]

def euclidTwoPointSpatial (v : Fin 3 → ℝ) : Fin 2 → Fin 4 → ℝ :=
  fun i => if i = 0 then 0 else ![1, v 0, v 1, v 2]

lemma euclidTwoPointSpatial_mem_orderedEuclidN (v : Fin 3 → ℝ) :
    euclidTwoPointSpatial v ∈ orderedEuclidN 2 := by
  intro i hi
  have hi0 : i = 0 := Fin.ext (by omega)
  subst hi0
  simp [euclidTwoPointSpatial]

lemma euclidRotN_diagImagSU2_euclidTwoPointSpatial (v : Fin 3 → ℝ) :
    euclidRotN 2 diagImagSU2 (su2Conj diagImagSU2) (euclidTwoPointSpatial v) =
      euclidTwoPointSpatial ![-v 0, -v 1, v 2] := by
  ext i μ
  change (euclidRotOfSU2 diagImagSU2 (su2Conj diagImagSU2) *ᵥ euclidTwoPointSpatial v i) μ =
    euclidTwoPointSpatial ![-v 0, -v 1, v 2] i μ
  rw [euclidRotOfSU2_mulVec, euclidRotApply_diagImagSU2]
  fin_cases i <;> fin_cases μ <;> simp [euclidTwoPointSpatial]

lemma euclidRotN_symplecticSU2_euclidTwoPointSpatial (v : Fin 3 → ℝ) :
    euclidRotN 2 symplecticSU2 (su2Conj symplecticSU2) (euclidTwoPointSpatial v) =
      euclidTwoPointSpatial ![-v 0, v 1, -v 2] := by
  ext i μ
  change (euclidRotOfSU2 symplecticSU2 (su2Conj symplecticSU2) *ᵥ euclidTwoPointSpatial v i) μ =
    euclidTwoPointSpatial ![-v 0, v 1, -v 2] i μ
  rw [euclidRotOfSU2_mulVec, euclidRotApply_symplecticSU2]
  fin_cases i <;> fin_cases μ <;> simp [euclidTwoPointSpatial]


end

end QFT
