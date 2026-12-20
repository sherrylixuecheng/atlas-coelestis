import QFT.Wightman.BHW
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.LinearMapCompletion
import QFT.OS.Reconstruction.SpectralMeasure

namespace QFT
open Geometry Geometry.PolarDecomposition MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Geometry.MatrixAnalysis

namespace OSReconstructionData

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}
  {hOS : OSAxioms R S η 𝒮}
  {hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData}

noncomputable def toOSHolomorphicSemigroup
    (G : OSReconstructionData hOS hcluster) :
    OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster) :=
  G.spec.toOSHolomorphicSemigroup

noncomputable def toForwardConeOSEuclideanTubeBridge
    (G : OSReconstructionData hOS hcluster) :
    ForwardConeOSEuclideanTubeBridge R S η 𝒮 :=
  G.F.toForwardConeOSEuclideanTubeBridge R S η 𝒮
    G.schwinger_eq G.tube_covariant G.tube_pct
    G.poincare G.weakLocality G.positivity

noncomputable def toForwardConeOSReconstructedWightman
    (G : OSReconstructionData hOS hcluster) :
    ForwardConeOSReconstructedWightman R S η 𝒮 :=
  forwardConeOSReconstructedWightmanOfTimeCluster R S η 𝒮
    hOS hcluster G.toOSHolomorphicSemigroup G.toForwardConeOSEuclideanTubeBridge

@[simp]
theorem toForwardConeOSReconstructedWightman_W
    (G : OSReconstructionData hOS hcluster) :
    G.toForwardConeOSReconstructedWightman.W = G.F.toWightmanFamily := rfl

@[simp]
theorem toForwardConeOSReconstructedWightman_E
    (G : OSReconstructionData hOS hcluster) :
    G.toForwardConeOSReconstructedWightman.E = G.F.toTubeExtension := rfl

@[simp]
theorem toForwardConeOSReconstructedWightman_semigroup
    (G : OSReconstructionData hOS hcluster) :
    G.toForwardConeOSReconstructedWightman.semigroup = G.toOSHolomorphicSemigroup := rfl

def ofPosOrderedEuclid
    (m_spec : ℕ)
    (spec : OSSpectralDecomposition hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster)
      m_spec)
    (F : ForwardConeSpectralFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = F.toSchwingerFamily n α x)
    (h_euclid_cov : ∀ (n : ℕ) (A : SL2C) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (spinorPhi (A, sl2c_conj A) • wickEmbedN n x) =
        ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * 𝒮 n β x)
    (h_euclid_loc : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (wickEmbedN n (-(x ∘ Fin.rev))) =
        η ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * 𝒮 n (β ∘ Fin.rev) x)
    (h_poinc : PoincareCovariant R F.toWightmanFamily)
    (h_loc : WeakLocality η F.toWightmanFamily)
    (h_pos : Positivity S F.toWightmanFamily) :
    OSReconstructionData hOS hcluster where
  m_spec := m_spec
  spec := spec
  F := F
  schwinger_eq := h_schw
  tube_covariant := F.tubeCovariant_of_posOrderedEuclidN R (fun n A α x hx => by
    have hx' := posOrderedEuclidN_subset_orderedEuclidN n hx
    rw [h_euclid_cov n A α x hx]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [h_schw n β x hx'])
  tube_pct := F.tubePCT_of_posOrderedEuclidN R (fun n α x hx => by
    have hx' := posOrderedEuclidN_subset_orderedEuclidN n hx
    rw [h_euclid_loc n α x hx]
    congr 1
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [h_schw n (β ∘ Fin.rev) x hx'])
  poincare := h_poinc
  weakLocality := h_loc
  positivity := h_pos

def ofOSHilbertWavepacket
    (m_spec : ℕ)
    (spec : OSSpectralDecomposition hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster)
      m_spec)
    (F : ForwardConeSpectralFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = F.toSchwingerFamily n α x)
    (h_euclid_cov : ∀ (n : ℕ) (A : SL2C) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (spinorPhi (A, sl2c_conj A) • wickEmbedN n x) =
        ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * 𝒮 n β x)
    (h_euclid_loc : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (wickEmbedN n (-(x ∘ Fin.rev))) =
        η ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * 𝒮 n (β ∘ Fin.rev) x)
    (h_poinc : PoincareCovariant R F.toWightmanFamily)
    (h_loc : WeakLocality η F.toWightmanFamily)
    (Φ : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ →
      OSHilbert hOS.toReflectionPositiveData)
    (h_inner : ∀ (j k : ℕ) (α : Fin j → ι) (α' : Fin k → ι)
      (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ),
      (∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
        (∑ r : Fin (F.m (j + k)),
          F.c (j + k) (Fin.append (β ∘ Fin.rev) α') r *
            (star (minkowskiFourier f
              (fun i => -F.p (j + k) (Fin.append (β ∘ Fin.rev) α') r
                (Fin.castAdd k (Fin.rev i)))) *
              minkowskiFourier g
                (fun i => F.p (j + k) (Fin.append (β ∘ Fin.rev) α') r (Fin.natAdd j i))))) =
        ⟪Φ j α f, Φ k α' g⟫_ℂ) :
    OSReconstructionData hOS hcluster :=
  ofPosOrderedEuclid m_spec spec F h_schw h_euclid_cov h_euclid_loc h_poinc h_loc
    (F.positivity_of_osHilbertWavepacket hOS.toReflectionPositiveData Φ h_inner)

def ofEuclideanPosOrdered
    (m_spec : ℕ)
    (spec : OSSpectralDecomposition hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster)
      m_spec)
    (F : ForwardConeSpectralFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = F.toSchwingerFamily n α x)
    (h_euclid_cov : ∀ (n : ℕ) (A : SL2C) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (spinorPhi (A, sl2c_conj A) • wickEmbedN n x) =
        ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * 𝒮 n β x)
    (h_euclid_loc : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (wickEmbedN n (-(x ∘ Fin.rev))) =
        η ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * 𝒮 n (β ∘ Fin.rev) x)
    (h_pos : Positivity S F.toWightmanFamily) :
    OSReconstructionData hOS hcluster :=
  let h_tcov : TubeCovariant R F.toTubeExtension :=
    F.tubeCovariant_of_posOrderedEuclidN R (fun n A α x hx => by
      have hx' := posOrderedEuclidN_subset_orderedEuclidN n hx
      rw [h_euclid_cov n A α x hx]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [h_schw n β x hx'])
  let h_tpct : TubePCT η R F.toTubeExtension :=
    F.tubePCT_of_posOrderedEuclidN R (fun n α x hx => by
      have hx' := posOrderedEuclidN_subset_orderedEuclidN n hx
      rw [h_euclid_loc n α x hx]
      congr 1
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [h_schw n (β ∘ Fin.rev) x hx'])
  { m_spec := m_spec
    spec := spec
    F := F
    schwinger_eq := h_schw
    tube_covariant := h_tcov
    tube_pct := h_tpct
    poincare := F.poincareCovariant_of_tubeCovariant R h_tcov
    weakLocality := F.weakLocality_of_tubePCT R h_tcov h_tpct
    positivity := h_pos }

def ofEuclideanOSHilbertWavepacket
    (m_spec : ℕ)
    (spec : OSSpectralDecomposition hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster)
      m_spec)
    (F : ForwardConeSpectralFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = F.toSchwingerFamily n α x)
    (h_euclid_cov : ∀ (n : ℕ) (A : SL2C) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (spinorPhi (A, sl2c_conj A) • wickEmbedN n x) =
        ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * 𝒮 n β x)
    (h_euclid_loc : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (wickEmbedN n (-(x ∘ Fin.rev))) =
        η ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * 𝒮 n (β ∘ Fin.rev) x)
    (Φ : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ →
      OSHilbert hOS.toReflectionPositiveData)
    (h_inner : ∀ (j k : ℕ) (α : Fin j → ι) (α' : Fin k → ι)
      (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ),
      (∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
        (∑ r : Fin (F.m (j + k)),
          F.c (j + k) (Fin.append (β ∘ Fin.rev) α') r *
            (star (minkowskiFourier f
              (fun i => -F.p (j + k) (Fin.append (β ∘ Fin.rev) α') r
                (Fin.castAdd k (Fin.rev i)))) *
              minkowskiFourier g
                (fun i => F.p (j + k) (Fin.append (β ∘ Fin.rev) α') r (Fin.natAdd j i))))) =
        ⟪Φ j α f, Φ k α' g⟫_ℂ) :
    OSReconstructionData hOS hcluster :=
  ofEuclideanPosOrdered m_spec spec F h_schw h_euclid_cov h_euclid_loc
    (F.positivity_of_osHilbertWavepacket hOS.toReflectionPositiveData Φ h_inner)

end OSReconstructionData

theorem osterwalder_schrader_reconstruction_of_data
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdata : OSReconstructionData hOS hcluster) :
    let P := hdata.toForwardConeOSReconstructedWightman
    (∀ a b : Fin 4 → ℝ,
      P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (a + b) =
        (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation a).comp
          (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation b)) ∧
    (∀ a : Fin 4 → ℝ,
      P.semigroup.spacetimeTranslate P.osAxioms.os1_translation a P.vacuum = P.vacuum) ∧
    (∀ Ψ : P.Hilbert,
      (∀ (τ : ℝ) (hτ : 0 ≤ τ), P.timeContraction τ hτ Ψ = Ψ) →
      Ψ = ⟪P.vacuum, Ψ⟫_ℂ • P.vacuum) ∧
    TubeTranslationInvariant P.E ∧
    ComplexCovariant R P.E ∧
    WightmanPCT η R P.W ∧
    (∀ P' : ForwardConeOSReconstructedWightman R S η 𝒮,
      P'.W = P.W ∧
      ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
        z ∈ forward_tube_n n → P'.E.H n α z = P.E.H n α z) := by
  intro P
  exact ⟨P.semigroup.spacetimeTranslate_add P.osAxioms.os1_translation,
    P.semigroup.spacetimeTranslate_vacuum P.osAxioms.os1_translation,
    fun _ hfixed => P.vacuum_unique_of_timeCluster hcluster hfixed,
    P.tube_translationInvariant,
    P.complexCovariant,
    P.wightman_pct,
    fun P' => ⟨P'.wightman_unique_unconditional P, P'.tube_H_unique P⟩⟩

theorem poincareCovariant_of_tubeCovariant_and_translation
    (R : HolomorphicLorentzRep ι) {W : WightmanFamily ι} (E : TubeExtension W)
    (hcov : TubeCovariant R E) (htrans : TubeTranslationInvariant E) :
    PoincareCovariant R W :=
  poincareCovariant_of_tubeCovariant_general R W E hcov htrans

omit [Fintype ι] [DecidableEq ι] in
theorem tubeTranslationInvariant_of_schwinger_eq_and_osTranslation
    {W : WightmanFamily ι} (E : TubeExtension W) (𝒮 : SchwingerFamily ι)
    (htrans : OSTranslationInvariant 𝒮)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x) :
    TubeTranslationInvariant E := by
  apply tubeTranslationInvariant_of_osTranslationInvariant E
  intro n α x hx a
  have hxa : (fun i => x i + a) ∈ orderedEuclidN n := shift_mem_orderedEuclidN n hx a
  rw [← h_schw n α (fun i => x i + a) hxa, ← h_schw n α x hx]
  exact htrans n α x hx a

theorem poincareCovariant_of_tube_and_osTranslation
    (R : HolomorphicLorentzRep ι) {W : WightmanFamily ι} (E : TubeExtension W)
    (𝒮 : SchwingerFamily ι) (htrans : OSTranslationInvariant 𝒮)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x)
    (hcov : TubeCovariant R E) :
    PoincareCovariant R W :=
  poincareCovariant_of_tubeCovariant_and_translation R E hcov
    (tubeTranslationInvariant_of_schwinger_eq_and_osTranslation E 𝒮 htrans h_schw)

omit [Fintype ι] [DecidableEq ι] in
theorem analyticOn_tube_neg_rev {W : WightmanFamily ι} (E : TubeExtension W)
    (n : ℕ) (α : Fin n → ι) :
    AnalyticOn ℂ (fun w : Fin n → Fin 4 → ℂ => E.H n α (-(w ∘ Fin.rev)))
      (forward_tube_n n) := by
  refine AnalyticOnNhd.analyticOn (fun z hz => ?_)
  have h_nr : -(z ∘ Fin.rev) ∈ forward_tube_n n := neg_rev_mem_forward_tube_n n z hz
  have hH_an : AnalyticAt ℂ (E.H n α) (ForwardConeSpectralFamily.negCompRevCLM n z) :=
    (E.analytic n α).analyticAt ((forward_tube_n_isOpen n).mem_nhds h_nr)
  exact hH_an.comp ((ForwardConeSpectralFamily.negCompRevCLM n).analyticAt z)

omit [Fintype ι] [DecidableEq ι] in
theorem tubeWeakLocality_of_schwinger_eq_and_osSymmetry
    {W : WightmanFamily ι} {η : ℂ} (E : TubeExtension W) (𝒮 : SchwingerFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x)
    (h_sym : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n →
      𝒮 n α (-(x ∘ Fin.rev)) = η ^ (n * (n - 1) / 2) * 𝒮 n (α ∘ Fin.rev) x) :
    TubeWeakLocality η E := by
  intro n α z hz
  refine analyticOn_forward_tube_eq_of_posOrderedEuclidN_eq n
    (analyticOn_tube_neg_rev E n α)
    (analyticOn_const.mul (E.analytic n (α ∘ Fin.rev)))
    (fun x hx => ?_) hz
  have hx_ord := posOrderedEuclidN_subset_orderedEuclidN n hx
  have hx_nr_ord := neg_rev_mem_orderedEuclidN n hx_ord
  change E.H n α (-(wickEmbedN n x ∘ Fin.rev)) =
    η ^ (n * (n - 1) / 2) * E.H n (α ∘ Fin.rev) (wickEmbedN n x)
  rw [← ForwardConeSpectralFamily.wickEmbedN_neg_comp_rev n x]
  change schwingerFromTube E n α (-(x ∘ Fin.rev)) =
    η ^ (n * (n - 1) / 2) * schwingerFromTube E n (α ∘ Fin.rev) x
  rw [← h_schw n α (-(x ∘ Fin.rev)) hx_nr_ord, ← h_schw n (α ∘ Fin.rev) x hx_ord]
  exact h_sym n α x hx_ord

theorem tubePCT_of_schwinger_eq_and_osPCTSymmetry
    (R : HolomorphicLorentzRep ι) {W : WightmanFamily ι} {η : ℂ}
    (E : TubeExtension W) (𝒮 : SchwingerFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x)
    (h_sym : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n →
      𝒮 n α (-(x ∘ Fin.rev)) =
        η ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * 𝒮 n (β ∘ Fin.rev) x) :
    TubePCT η R E := by
  intro n α z hz
  have h_rhs_an : AnalyticOn ℂ
      (fun w : Fin n → Fin 4 → ℂ =>
        η ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * E.H n (β ∘ Fin.rev) w)
      (forward_tube_n n) := by
    refine AnalyticOnNhd.analyticOn (fun w hw => analyticAt_const.mul ?_)
    refine analyticAt_finset_sum_normed Finset.univ (fun β _ => analyticAt_const.mul ?_)
    exact (E.analytic n (β ∘ Fin.rev)).analyticAt ((forward_tube_n_isOpen n).mem_nhds hw)
  refine analyticOn_forward_tube_eq_of_posOrderedEuclidN_eq n
    (analyticOn_tube_neg_rev E n α) h_rhs_an (fun x hx => ?_) hz
  have hx_ord := posOrderedEuclidN_subset_orderedEuclidN n hx
  have hx_nr_ord := neg_rev_mem_orderedEuclidN n hx_ord
  change E.H n α (-(wickEmbedN n x ∘ Fin.rev)) =
    η ^ (n * (n - 1) / 2) *
      ∑ β : Fin n → ι,
        (∏ i, R.σ (-1, 1) (α i) (β i)) * E.H n (β ∘ Fin.rev) (wickEmbedN n x)
  rw [← ForwardConeSpectralFamily.wickEmbedN_neg_comp_rev n x]
  change schwingerFromTube E n α (-(x ∘ Fin.rev)) =
    η ^ (n * (n - 1) / 2) *
      ∑ β : Fin n → ι,
        (∏ i, R.σ (-1, 1) (α i) (β i)) * schwingerFromTube E n (β ∘ Fin.rev) x
  rw [← h_schw n α (-(x ∘ Fin.rev)) hx_nr_ord]
  simp_rw [← h_schw n _ x hx_ord]
  exact h_sym n α x hx_ord

namespace ForwardConeOSEuclideanTubeBridge

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

def ofTube
    (htrans : OSTranslationInvariant 𝒮)
    (W : WightmanFamily ι) (E : TubeExtension W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x)
    (h_tcov : TubeCovariant R E)
    (h_tpct : TubePCT η R E)
    (h_spec : ForwardConeSpectrumCondition W)
    (h_loc : WeakLocality η W)
    (h_pos : Positivity S W) :
    ForwardConeOSEuclideanTubeBridge R S η 𝒮 where
  W := W
  E := E
  schwinger_eq := h_schw
  tube_covariant := h_tcov
  tube_pct := h_tpct
  spectrum := h_spec
  poincare := poincareCovariant_of_tube_and_osTranslation R E 𝒮 htrans h_schw h_tcov
  weakLocality := h_loc
  positivity := h_pos

def ofOSAxiomsTube
    (hOS : OSAxioms R S η 𝒮)
    (W : WightmanFamily ι) (E : TubeExtension W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x)
    (h_tcov : TubeCovariant R E)
    (h_spec : ForwardConeSpectrumCondition W)
    (h_loc : WeakLocality η W)
    (h_pos : Positivity S W) :
    ForwardConeOSEuclideanTubeBridge R S η 𝒮 :=
  ofTube hOS.os1_translation W E h_schw h_tcov
    (tubePCT_of_schwinger_eq_and_osPCTSymmetry R E 𝒮 h_schw hOS.os3_symmetry)
    h_spec h_loc h_pos

noncomputable def H_ext (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮) :
    ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ :=
  spinor_H_ext R B.W B.E

theorem H_ext_analytic (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮)
    (n : ℕ) (α : Fin n → ι) :
    AnalyticOn ℂ (B.H_ext n α) (extended_tube_n n) :=
  spinor_H_ext_analytic R B.W B.E B.tube_covariant n α

theorem H_ext_complexCovariant (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮)
    (n : ℕ) (g : SL2C × SL2C) (z : Fin n → Fin 4 → ℂ) (α : Fin n → ι) :
    B.H_ext n α (spinorPhi g • z) =
      ∑ β : Fin n → ι, (∏ i, R.σ g (α i) (β i)) * B.H_ext n β z :=
  spinor_H_ext_complexCovariant R B.W B.E B.tube_covariant n g z α

theorem H_ext_eq_on_forward_tube (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮)
    (n : ℕ) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    B.H_ext n α z = B.E.H n α z :=
  spinor_H_ext_eq_on_forward_tube R B.W B.E B.tube_covariant n α hz

theorem extendedTubeWeakLocality (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮) :
    ExtendedTubeWeakLocality η B.H_ext :=
  extendedTubeWeakLocality_of_weakLocality R B.W B.E B.tube_covariant B.weakLocality

theorem tubePCT (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮) :
    TubePCT η R B.E :=
  tubePCT_of_weakLocality R B.W B.E B.tube_covariant B.weakLocality

theorem spin_statistics (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (h_nondeg : ∃ β : Fin 2 → ι, B.W 2 β ≠ 0) :
    η = ε :=
  spin_statistics_of_spectrumCondition S B.W B.spectrum B.poincare
    B.positivity hε B.weakLocality h_nondeg

end ForwardConeOSEuclideanTubeBridge

namespace ForwardConeOSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

def ofTubeTimeCluster
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (ℰ : OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster))
    (W : WightmanFamily ι) (E : TubeExtension W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x)
    (h_tcov : TubeCovariant R E)
    (h_spec : ForwardConeSpectrumCondition W)
    (h_loc : WeakLocality η W)
    (h_pos : Positivity S W) :
    ForwardConeOSReconstructedWightman R S η 𝒮 :=
  forwardConeOSReconstructedWightmanOfTimeCluster R S η 𝒮 hOS hcluster ℰ
    (ForwardConeOSEuclideanTubeBridge.ofOSAxiomsTube hOS W E
      h_schw h_tcov h_spec h_loc h_pos)

def ofTubeDiagonalBounded
    (hOS : OSAxioms R S η 𝒮)
    (hdiag : OSDiagonalKernelBounded S 𝒮)
    (ℰ : OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_diagonalKernelBounded hOS.toReflectionPositiveData
        hOS.os1_translation hdiag))
    (W : WightmanFamily ι) (E : TubeExtension W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x)
    (h_tcov : TubeCovariant R E)
    (h_spec : ForwardConeSpectrumCondition W)
    (h_loc : WeakLocality η W)
    (h_pos : Positivity S W) :
    ForwardConeOSReconstructedWightman R S η 𝒮 :=
  forwardConeOSReconstructedWightmanOfDiagonalBounded R S η 𝒮 hOS hdiag ℰ
    (ForwardConeOSEuclideanTubeBridge.ofOSAxiomsTube hOS W E
      h_schw h_tcov h_spec h_loc h_pos)

noncomputable def H_ext (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ :=
  spinor_H_ext R P.W P.E

theorem H_ext_analytic (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (n : ℕ) (α : Fin n → ι) :
    AnalyticOn ℂ (P.H_ext n α) (extended_tube_n n) :=
  spinor_H_ext_analytic R P.W P.E P.tube_covariant n α

theorem H_ext_complexCovariant (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (n : ℕ) (g : SL2C × SL2C) (z : Fin n → Fin 4 → ℂ) (α : Fin n → ι) :
    P.H_ext n α (spinorPhi g • z) =
      ∑ β : Fin n → ι, (∏ i, R.σ g (α i) (β i)) * P.H_ext n β z :=
  spinor_H_ext_complexCovariant R P.W P.E P.tube_covariant n g z α

theorem H_ext_eq_on_forward_tube (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (n : ℕ) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    P.H_ext n α z = P.E.H n α z :=
  spinor_H_ext_eq_on_forward_tube R P.W P.E P.tube_covariant n α hz

theorem extendedTubeWeakLocality (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    ExtendedTubeWeakLocality η P.H_ext :=
  extendedTubeWeakLocality_of_weakLocality R P.W P.E P.tube_covariant P.weakLocality

theorem tubePCT (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    TubePCT η R P.E :=
  tubePCT_of_weakLocality R P.W P.E P.tube_covariant P.weakLocality

theorem spin_statistics (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (h_nondeg : ∃ β : Fin 2 → ι, P.W 2 β ≠ 0) :
    η = ε :=
  spin_statistics_of_spectrumCondition S P.W P.spectrum P.poincare
    P.positivity hε P.weakLocality h_nondeg

end ForwardConeOSReconstructedWightman

def nonCoincidentEuclidN (n : ℕ) : Set (Fin n → Fin 4 → ℝ) :=
  {x | ∀ i j : Fin n, i ≠ j → x i ≠ x j}

theorem isOpen_nonCoincidentEuclidN (n : ℕ) : IsOpen (nonCoincidentEuclidN n) := by
  have h_eq : nonCoincidentEuclidN n =
      ⋂ i : Fin n, ⋂ j : Fin n, {x : Fin n → Fin 4 → ℝ | i ≠ j → x i ≠ x j} := by
    ext x
    simp [nonCoincidentEuclidN]
  rw [h_eq]
  refine isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun j => ?_))
  by_cases hij : i = j
  · subst hij
    simp
  · have h_set : {x : Fin n → Fin 4 → ℝ | i ≠ j → x i ≠ x j} = {x | x i ≠ x j} := by
      ext x
      simp [hij]
    rw [h_set]
    exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)

lemma nonCoincidentEuclidN_comp_perm {n : ℕ} {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ nonCoincidentEuclidN n) (π : Equiv.Perm (Fin n)) :
    (x ∘ π) ∈ nonCoincidentEuclidN n :=
  fun i j hij heq => hx (π i) (π j) (π.injective.ne hij) heq

lemma nonCoincidentEuclidN_add_const {n : ℕ} {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ nonCoincidentEuclidN n) (a : Fin 4 → ℝ) :
    (fun i => x i + a) ∈ nonCoincidentEuclidN n :=
  fun i j hij heq => hx i j hij (add_right_cancel heq)

lemma nonCoincidentEuclidN_euclidRotN {n : ℕ} {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ nonCoincidentEuclidN n) (U V : SU2) :
    euclidRotN n U V x ∈ nonCoincidentEuclidN n := by
  intro i j hij heq
  apply hx i j hij
  have h1 : euclidRotApply U V (x i) = euclidRotApply U V (x j) := by
    rw [← euclidRotOfSU2_mulVec, ← euclidRotOfSU2_mulVec]
    exact heq
  have h2 := congrArg (euclidRotApply U⁻¹ V⁻¹) h1
  rwa [euclidRotApply_inv_self, euclidRotApply_inv_self] at h2

private lemma alignPosTimeMatrix_mem_su2 {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    (-(Complex.I / (Real.sqrt (euclidInner v v) : ℂ))) • vec_to_spinor (wickEmbed v) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  let r : ℝ := Real.sqrt (euclidInner v v)
  have hv_pos : 0 < euclidInner v v :=
    lt_of_le_of_ne (euclidInner_self_nonneg v)
      (Ne.symm ((euclidInner_self_eq_zero_iff v).not.mpr hv))
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv_pos).ne'
  have hr_sq : ((r : ℂ) ^ 2) = (euclidInner v v : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (euclidInner_self_nonneg v)
  let c : ℂ := -(Complex.I / (r : ℂ))
  have hc_sq : c ^ 2 = -((r : ℂ) ^ 2)⁻¹ := by
    dsimp [c]
    rw [neg_sq, div_pow, Complex.I_sq, neg_div, one_div]
  have hc_star : star c = -c := by
    change (starRingEnd ℂ) (-(Complex.I / (r : ℂ))) = -(-(Complex.I / (r : ℂ)))
    rw [map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  refine ⟨?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, hc_star,
        vec_to_spinor_wickEmbed_conjTranspose, smul_neg, neg_smul, neg_neg,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.adjugate_mul, det_vec_to_spinor_wickEmbed, smul_smul]
    have h_one : c * c * -(euclidInner v v : ℂ) = 1 := by
      rw [← sq, hc_sq, ← hr_sq, neg_mul_neg, inv_mul_cancel₀ (pow_ne_zero 2 hr_ne)]
    rw [h_one, one_smul]
  · rw [Matrix.det_smul, Fintype.card_fin, hc_sq, det_vec_to_spinor_wickEmbed,
        ← hr_sq, neg_mul_neg, inv_mul_cancel₀ (pow_ne_zero 2 hr_ne)]

noncomputable def alignPosTimeSU2 (v : Fin 4 → ℝ) : SU2 :=
  if hv : v = 0 then 1
  else (⟨(-(Complex.I / (Real.sqrt (euclidInner v v) : ℂ))) • vec_to_spinor (wickEmbed v),
    alignPosTimeMatrix_mem_su2 hv⟩ : SU2)⁻¹

theorem euclidRotApply_alignPosTimeSU2 (v : Fin 4 → ℝ) :
    euclidRotApply (alignPosTimeSU2 v) 1 v = ![Real.sqrt (euclidInner v v), 0, 0, 0] := by
  by_cases hv : v = 0
  · subst hv
    have h0 : (![(0 : ℝ), 0, 0, 0] : Fin 4 → ℝ) = 0 := by
      ext μ
      fin_cases μ <;> rfl
    simp [alignPosTimeSU2, h0]
  · let r : ℝ := Real.sqrt (euclidInner v v)
    have hv_pos : 0 < euclidInner v v :=
      lt_of_le_of_ne (euclidInner_self_nonneg v)
        (Ne.symm ((euclidInner_self_eq_zero_iff v).not.mpr hv))
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv_pos).ne'
    let W : SU2 := ⟨(-(Complex.I / (r : ℂ))) • vec_to_spinor (wickEmbed v),
      alignPosTimeMatrix_mem_su2 hv⟩
    have hU : alignPosTimeSU2 v = W⁻¹ := dite_eq_right hv
    apply wickEmbed_injective
    rw [wickEmbed_euclidRotApply, hU]
    have h_act :
        vec_to_spinor (spinorPhi (su2ToSL2C W⁻¹, su2ToSL2C 1) • wickEmbed v) =
          (W⁻¹).val * vec_to_spinor (wickEmbed v) * (1 : SU2).valᵀ := by
      change vec_to_spinor (spinorPhi_matrix (su2ToSL2C W⁻¹) (su2ToSL2C 1) *ᵥ wickEmbed v) = _
      rw [spinorPhi_matrix_mulVec]
      simp [spinor_action, vec_to_spinor_right_inv, su2ToSL2C]
    have h_v : vec_to_spinor (wickEmbed v) = ((r : ℂ) * Complex.I) • W.val := by
      change vec_to_spinor (wickEmbed v) =
        ((r : ℂ) * Complex.I) • ((-(Complex.I / (r : ℂ))) • vec_to_spinor (wickEmbed v))
      rw [smul_smul]
      have hc1 : ((r : ℂ) * Complex.I) * -(Complex.I / (r : ℂ)) = 1 := by
        calc ((r : ℂ) * Complex.I) * -(Complex.I / (r : ℂ))
            = -(Complex.I * Complex.I) * ((r : ℂ) / (r : ℂ)) := by ring
          _ = 1 := by rw [Complex.I_mul_I, div_self hr_ne]; ring
      rw [hc1, one_smul]
    have h_inv_mul : (W⁻¹).val * W.val = 1 := congrArg Subtype.val (inv_mul_cancel W)
    have h_one_t : (1 : SU2).valᵀ = 1 := Matrix.transpose_one
    have h_rhs : vec_to_spinor (wickEmbed ![r, 0, 0, 0]) = ((r : ℂ) * Complex.I) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [vec_to_spinor, wickEmbed, sigma_0, sigma_1, sigma_2, sigma_3]
    have h_eq :
        vec_to_spinor (spinorPhi (su2ToSL2C W⁻¹, su2ToSL2C 1) • wickEmbed v) =
          vec_to_spinor (wickEmbed ![r, 0, 0, 0]) := by
      rw [h_act, h_v, h_one_t, Matrix.mul_one, Matrix.mul_smul, h_inv_mul, h_rhs]
    simpa only [spinor_to_vec_left_inv] using congrArg spinor_to_vec h_eq

theorem wickEmbedN_mem_extended_tube_two_of_ne {x : Fin 2 → Fin 4 → ℝ}
    (hx : x ∈ nonCoincidentEuclidN 2) :
    wickEmbedN 2 x ∈ extended_tube_n 2 := by
  have h01 : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (hx 1 0 (by decide))
  have hv_pos : 0 < euclidInner (x 1 - x 0) (x 1 - x 0) :=
    lt_of_le_of_ne (euclidInner_self_nonneg _)
      (Ne.symm ((euclidInner_self_eq_zero_iff _).not.mpr h01))
  let U : SU2 := alignPosTimeSU2 (x 1 - x 0)
  let y : Fin 2 → Fin 4 → ℝ := euclidRotN 2 U 1 x
  have hy_ord : y ∈ orderedEuclidN 2 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    change y 0 0 < y 1 0
    have h_diff : y 1 0 - y 0 0 = Real.sqrt (euclidInner (x 1 - x 0) (x 1 - x 0)) := by
      have h1 : y 1 - y 0 = euclidRotApply U 1 (x 1 - x 0) := by
        change (euclidRotOfSU2 U 1).mulVec (x 1) - (euclidRotOfSU2 U 1).mulVec (x 0) = _
        rw [euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec]
        exact (map_sub (euclidRotLM U 1) (x 1) (x 0)).symm
      have h2 := congrFun (h1.trans (euclidRotApply_alignPosTimeSU2 (x 1 - x 0))) 0
      simpa using h2
    linarith [Real.sqrt_pos.mpr hv_pos]
  have hx_eq : x = euclidRotN 2 U⁻¹ 1 y := by
    ext i μ
    change x i μ = ((euclidRotOfSU2 U⁻¹ 1).mulVec ((euclidRotOfSU2 U 1).mulVec (x i))) μ
    rw [euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec]
    have h_inv : euclidRotApply U⁻¹ 1 (euclidRotApply U 1 (x i)) = x i := by
      simpa using euclidRotApply_inv_self U 1 (x i)
    rw [h_inv]
  rw [hx_eq, wickEmbedN_euclidRotN]
  dsimp [extended_tube_n]
  rw [Set.mem_iUnion]
  exact ⟨spinorPhi (su2ToSL2C U⁻¹, su2ToSL2C 1), wickEmbedN 2 y,
    wickEmbedN_mem_forward_tube_n 2 hy_ord, rfl⟩

private lemma exists_euclidInner_ne_zero_finset (S : Finset (Fin 4 → ℝ))
    (hS : ∀ d ∈ S, d ≠ 0) :
    ∃ u : Fin 4 → ℝ, u ≠ 0 ∧ ∀ d ∈ S, euclidInner u d ≠ 0 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨![1, 0, 0, 0], ?_, fun _ hd => False.elim (Finset.notMem_empty _ hd)⟩
    intro h0
    have h1 := congrFun h0 0
    norm_num at h1
  | insert d₀ S _ ih =>
    have hS' : ∀ d ∈ S, d ≠ 0 := fun d hd => hS d (Finset.mem_insert_of_mem hd)
    have hd₀_ne : d₀ ≠ 0 := hS d₀ (Finset.mem_insert_self d₀ S)
    rcases ih hS' with ⟨u, hu_ne, hu⟩
    by_cases hud₀ : euclidInner u d₀ = 0
    · let B : Finset ℝ := S.image (fun d => -euclidInner u d / euclidInner d₀ d)
      let t : ℝ := 1 + ∑ b ∈ B, |b|
      have ht_pos : 0 < t := by
        have hnn : 0 ≤ ∑ b ∈ B, |b| := Finset.sum_nonneg (fun b _ => abs_nonneg b)
        linarith
      have ht_notMem : t ∉ B := by
        intro ht
        have hle := Finset.single_le_sum (fun b _ => abs_nonneg b) ht
        linarith [le_abs_self t]
      have hd₀_pos : 0 < euclidInner d₀ d₀ :=
        lt_of_le_of_ne (euclidInner_self_nonneg d₀)
          (Ne.symm ((euclidInner_self_eq_zero_iff d₀).not.mpr hd₀_ne))
      have h_d₀ : euclidInner (u + t • d₀) d₀ ≠ 0 := by
        rw [euclidInner_add_left, hud₀, zero_add, euclidInner_smul_left]
        exact mul_ne_zero ht_pos.ne' hd₀_pos.ne'
      refine ⟨u + t • d₀, fun h0 => h_d₀ (by rw [h0, euclidInner_zero_left]), fun d hd => ?_⟩
      rcases Finset.mem_insert.mp hd with rfl | hdS
      · exact h_d₀
      · rw [euclidInner_add_left, euclidInner_smul_left]
        intro h_zero
        have hud_ne : euclidInner u d ≠ 0 := hu d hdS
        have hd₀d_ne : euclidInner d₀ d ≠ 0 := by
          intro hz
          rw [hz, mul_zero, add_zero] at h_zero
          exact hud_ne h_zero
        have ht_eq : t = -euclidInner u d / euclidInner d₀ d := by
          apply eq_div_of_mul_eq hd₀d_ne
          linarith
        exact ht_notMem (Finset.mem_image.mpr ⟨d, hdS, ht_eq.symm⟩)
    · refine ⟨u, hu_ne, fun d hd => ?_⟩
      rcases Finset.mem_insert.mp hd with rfl | hdS
      · exact hud₀
      · exact hu d hdS

theorem exists_euclidRot_perm_mem_orderedEuclidN {n : ℕ} {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ nonCoincidentEuclidN n) :
    ∃ (U : SU2) (π : Equiv.Perm (Fin n)), euclidRotN n U 1 (x ∘ π) ∈ orderedEuclidN n := by
  let S : Finset (Fin 4 → ℝ) :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 ≠ ij.2)).image
      (fun ij => x ij.1 - x ij.2)
  have hS : ∀ d ∈ S, d ≠ 0 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨i, j⟩, hij_mem, rfl⟩
    have hij : i ≠ j := (Finset.mem_filter.mp hij_mem).2
    exact sub_ne_zero.mpr (hx i j hij)
  rcases exists_euclidInner_ne_zero_finset S hS with ⟨u, -, hu_sep⟩
  let r : ℝ := Real.sqrt (euclidInner u u)
  let U : SU2 := alignPosTimeSU2 u
  let τ : Fin n → ℝ := fun i => (euclidRotN n U 1 x) i 0
  have hτ_inj : Function.Injective τ := by
    intro i j hij_eq
    by_contra hij_ne
    have hd_mem : x i - x j ∈ S :=
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij_ne⟩, rfl⟩
    have h_in : euclidInner u (x i - x j) = r * (τ i - τ j) := by
      have h1 := (euclidInner_euclidRotApply U 1 u (x i - x j)).symm
      rw [euclidRotApply_alignPosTimeSU2 u] at h1
      have h2 : euclidRotApply U 1 (x i - x j) =
          euclidRotN n U 1 x i - euclidRotN n U 1 x j := by
        change euclidRotLM U 1 (x i - x j) =
          (euclidRotOfSU2 U 1).mulVec (x i) - (euclidRotOfSU2 U 1).mulVec (x j)
        rw [map_sub, euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec]
        rfl
      have h_zero :
          euclidInner ![r, 0, 0, 0] (euclidRotN n U 1 x i - euclidRotN n U 1 x j) =
            r * (τ i - τ j) := by
        simp [euclidInner_explicit, τ]
      rw [h2, h_zero] at h1
      exact h1
    rw [hij_eq, sub_self, mul_zero] at h_in
    exact hu_sep (x i - x j) hd_mem h_in
  let π : Equiv.Perm (Fin n) := Tuple.sort τ
  have h_strict : StrictMono (τ ∘ π) :=
    (Tuple.monotone_sort τ).strictMono_of_injective (hτ_inj.comp π.injective)
  refine ⟨U, π, fun i hi => ?_⟩
  have hlt : i < ⟨i.val + 1, hi⟩ := Fin.lt_def.mpr (by dsimp; omega)
  exact h_strict hlt

def permuted_extended_tube_n (n : ℕ) : Set (Fin n → Fin 4 → ℂ) :=
  { z | ∃ π : Equiv.Perm (Fin n), (z ∘ π) ∈ extended_tube_n n }

theorem wickEmbedN_mem_permuted_extended_tube_n {n : ℕ} {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ nonCoincidentEuclidN n) :
    wickEmbedN n x ∈ permuted_extended_tube_n n := by
  rcases exists_euclidRot_perm_mem_orderedEuclidN hx with ⟨U, π, hy_ord⟩
  refine ⟨π, ?_⟩
  have h_comp : (wickEmbedN n x) ∘ π = wickEmbedN n (x ∘ π) := rfl
  have hx_eq : x ∘ π = euclidRotN n U⁻¹ 1 (euclidRotN n U 1 (x ∘ π)) := by
    ext i μ
    change x (π i) μ =
      ((euclidRotOfSU2 U⁻¹ 1).mulVec ((euclidRotOfSU2 U 1).mulVec (x (π i)))) μ
    rw [euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec]
    have h_inv : euclidRotApply U⁻¹ 1 (euclidRotApply U 1 (x (π i))) = x (π i) := by
      simpa using euclidRotApply_inv_self U 1 (x (π i))
    rw [h_inv]
  rw [h_comp, hx_eq, wickEmbedN_euclidRotN]
  dsimp [extended_tube_n]
  rw [Set.mem_iUnion]
  exact ⟨spinorPhi (su2ToSL2C U⁻¹, su2ToSL2C 1), wickEmbedN n (euclidRotN n U 1 (x ∘ π)),
    wickEmbedN_mem_forward_tube_n n hy_ord, rfl⟩

lemma orderedEuclidN_lt_time {n : ℕ} {x : Fin n → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN n) :
    ∀ ⦃i j : Fin n⦄, i.val < j.val → x i 0 < x j 0 := by
  intro i j hij
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  dsimp at hij
  have hstep : ∀ k : ℕ, iv < k → ∀ hk : k < n, x ⟨iv, hiv⟩ 0 < x ⟨k, hk⟩ 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkn
      have h_last := hx ⟨k, by omega⟩ hkn
      by_cases heq : iv = k
      · subst heq
        exact h_last
      · have hlt : iv < k := by omega
        exact (ih hlt (by omega)).trans h_last
  exact hstep jv hij hjv

lemma orderedEuclidN_subset_nonCoincidentEuclidN (n : ℕ) :
    orderedEuclidN n ⊆ nonCoincidentEuclidN n := by
  intro x hx i j hij heq
  rcases lt_trichotomy i.val j.val with hlt | heqv | hgt
  · have h1 := orderedEuclidN_lt_time hx hlt
    rw [heq] at h1
    exact lt_irrefl _ h1
  · exact hij (Fin.ext heqv)
  · have h1 := orderedEuclidN_lt_time hx hgt
    rw [heq] at h1
    exact lt_irrefl _ h1

def OSPermutationSymmetry (η : ℂ) (𝒮 : SchwingerFamily ι) : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ nonCoincidentEuclidN n →
    𝒮 n (α ∘ π) (x ∘ π) = η ^ permInversions π * 𝒮 n α x

def FullEuclidTranslationInvariant (𝒮 : SchwingerFamily ι) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ nonCoincidentEuclidN n → ∀ a : Fin 4 → ℝ, 𝒮 n α (fun i => x i + a) = 𝒮 n α x

def FullEuclidRotCovariant (R : HolomorphicLorentzRep ι) (𝒮 : SchwingerFamily ι) : Prop :=
  ∀ (n : ℕ) (A B : SU2) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ nonCoincidentEuclidN n →
    𝒮 n α (euclidRotN n A B x) =
      ∑ β : Fin n → ι, (∏ i, R.σ (su2ToSL2C A, su2ToSL2C B) (α i) (β i)) * 𝒮 n β x

structure FullEuclidOSAxioms (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (η : ℂ) (𝒮 : SchwingerFamily ι) : Prop where
  os0_smooth : ∀ (n : ℕ) (α : Fin n → ι),
    ContDiffOn ℝ (⊤ : ℕ∞) (𝒮 n α) (nonCoincidentEuclidN n)
  os1_translation : FullEuclidTranslationInvariant 𝒮
  os1_rotation : FullEuclidRotCovariant R 𝒮
  os2_hermiticity : OSHermiticity S 𝒮
  os2_positivity : OSReflectionPositive S 𝒮
  os3_permutation : OSPermutationSymmetry η 𝒮

theorem FullEuclidOSAxioms.toOSAxioms
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι} (hOS : FullEuclidOSAxioms R S η 𝒮) :
    OSAxioms R S η 𝒮 where
  os0_smooth := fun n α =>
    (hOS.os0_smooth n α).mono (orderedEuclidN_subset_nonCoincidentEuclidN n)
  os1_translation := fun n α x hx a =>
    hOS.os1_translation n α x (orderedEuclidN_subset_nonCoincidentEuclidN n hx) a
  os1_rotation := fun n U V x hx _ α =>
    hOS.os1_rotation n U V α x (orderedEuclidN_subset_nonCoincidentEuclidN n hx)
  os2_hermiticity := hOS.os2_hermiticity
  os2_positivity := hOS.os2_positivity
  os3_symmetry := by
    intro n α x hx
    have hx_nc : x ∈ nonCoincidentEuclidN n :=
      orderedEuclidN_subset_nonCoincidentEuclidN n hx
    have hx_rev_nc : (x ∘ finRevPerm n) ∈ nonCoincidentEuclidN n :=
      nonCoincidentEuclidN_comp_perm hx_nc (finRevPerm n)
    have h_neg_eq : (-(x ∘ Fin.rev)) = euclidRotN n negOneSU2 1 (x ∘ finRevPerm n) := by
      ext i μ
      change -(x (Fin.rev i) μ) =
        ((euclidRotOfSU2 negOneSU2 1).mulVec (x (finRevPerm n i))) μ
      rw [euclidRotOfSU2_mulVec, euclidRotApply_negOne_one]
      rfl
    rw [h_neg_eq, hOS.os1_rotation n negOneSU2 1 α (x ∘ finRevPerm n) hx_rev_nc]
    rw [su2ToSL2C_negOneSU2, su2ToSL2C_one, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    have h_comp : (β ∘ finRevPerm n) ∘ finRevPerm n = β := by
      ext i
      change β (Fin.rev (Fin.rev i)) = β i
      rw [Fin.rev_rev]
    have h_perm := hOS.os3_permutation n (finRevPerm n) (β ∘ finRevPerm n) x hx_nc
    rw [h_comp, permInversions_finRevPerm n] at h_perm
    rw [h_perm]
    have hrev : (β ∘ finRevPerm n) = (β ∘ Fin.rev) := rfl
    rw [hrev]
    ring

theorem fullEuclid_eval_eq_of_orderedEuclidN {R : HolomorphicLorentzRep ι}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hrot : FullEuclidRotCovariant R 𝒮) (hperm : OSPermutationSymmetry η 𝒮)
    {n : ℕ} (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ} (hx : x ∈ nonCoincidentEuclidN n)
    (U : SU2) (π : Equiv.Perm (Fin n)) :
    𝒮 n α x =
      η ^ permInversions π.symm *
        ∑ β : Fin n → ι,
          (∏ i : Fin n, R.σ (su2ToSL2C U⁻¹, su2ToSL2C 1) (α (π i)) (β i)) *
            𝒮 n β (euclidRotN n U 1 (x ∘ π)) := by
  let y : Fin n → Fin 4 → ℝ := euclidRotN n U 1 (x ∘ π)
  have hx_pi : (x ∘ π) ∈ nonCoincidentEuclidN n := nonCoincidentEuclidN_comp_perm hx π
  have hy_nc : y ∈ nonCoincidentEuclidN n := nonCoincidentEuclidN_euclidRotN hx_pi U 1
  have h_alpha : (α ∘ π) ∘ π.symm = α := by
    ext i
    simp
  have h_x : (x ∘ π) ∘ π.symm = x := by
    ext i
    simp
  have h_rot_y : euclidRotN n U⁻¹ 1 y = x ∘ π := by
    ext i μ
    change ((euclidRotOfSU2 U⁻¹ 1).mulVec ((euclidRotOfSU2 U 1).mulVec (x (π i)))) μ = x (π i) μ
    rw [euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec]
    have h_inv : euclidRotApply U⁻¹ 1 (euclidRotApply U 1 (x (π i))) = x (π i) := by
      simpa using euclidRotApply_inv_self U 1 (x (π i))
    rw [h_inv]
  have hp := hperm n π.symm (α ∘ π) (x ∘ π) hx_pi
  rw [h_alpha, h_x] at hp
  have h_rot := hrot n U⁻¹ 1 (α ∘ π) y hy_nc
  rw [h_rot_y] at h_rot
  rw [hp, h_rot]
  rfl

theorem fullEuclid_eq_of_eq_on_orderedEuclidN {R : HolomorphicLorentzRep ι}
    {η : ℂ} {𝒮₁ 𝒮₂ : SchwingerFamily ι}
    (hrot₁ : FullEuclidRotCovariant R 𝒮₁) (hperm₁ : OSPermutationSymmetry η 𝒮₁)
    (hrot₂ : FullEuclidRotCovariant R 𝒮₂) (hperm₂ : OSPermutationSymmetry η 𝒮₂)
    {n : ℕ}
    (h_ord : ∀ (β : Fin n → ι) (y : Fin n → Fin 4 → ℝ),
      y ∈ orderedEuclidN n → 𝒮₁ n β y = 𝒮₂ n β y)
    (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ} (hx : x ∈ nonCoincidentEuclidN n) :
    𝒮₁ n α x = 𝒮₂ n α x := by
  rcases exists_euclidRot_perm_mem_orderedEuclidN hx with ⟨U, π, hy_ord⟩
  rw [fullEuclid_eval_eq_of_orderedEuclidN hrot₁ hperm₁ α hx U π,
      fullEuclid_eval_eq_of_orderedEuclidN hrot₂ hperm₂ α hx U π]
  congr 1
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [h_ord β _ hy_ord]

theorem fullEuclid_eq_zero_of_eq_zero_on_orderedEuclidN {R : HolomorphicLorentzRep ι}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hrot : FullEuclidRotCovariant R 𝒮) (hperm : OSPermutationSymmetry η 𝒮)
    {n : ℕ}
    (h_zero : ∀ (β : Fin n → ι) (y : Fin n → Fin 4 → ℝ),
      y ∈ orderedEuclidN n → 𝒮 n β y = 0)
    (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ} (hx : x ∈ nonCoincidentEuclidN n) :
    𝒮 n α x = 0 := by
  rcases exists_euclidRot_perm_mem_orderedEuclidN hx with ⟨U, π, hy_ord⟩
  rw [fullEuclid_eval_eq_of_orderedEuclidN hrot hperm α hx U π]
  simp_rw [h_zero _ _ hy_ord, mul_zero, Finset.sum_const_zero, mul_zero]

theorem fullEuclidOSAxioms_wrong_statistics_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η ε : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : FullEuclidOSAxioms R S η 𝒮) (hε : R.HasSpinParity ε) (h_wrong : η ≠ ε)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ nonCoincidentEuclidN n) :
    𝒮 n α x = 0 :=
  fullEuclid_eq_zero_of_eq_zero_on_orderedEuclidN hOS.os1_rotation hOS.os3_permutation
    (fun β _y hy => osAxioms_wrong_statistics_schwinger_eq_zero hOS.toOSAxioms hε h_wrong n hn β hy)
    α hx

theorem fullEuclidOSAxioms_spin_statistics
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η ε : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : FullEuclidOSAxioms R S η 𝒮) (hε : R.HasSpinParity ε)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ nonCoincidentEuclidN n ∧ 𝒮 n α x ≠ 0) :
    η = ε := by
  by_contra h_wrong
  rcases h_nondeg with ⟨n, hn, α, x, hx, hne⟩
  exact hne (fullEuclidOSAxioms_wrong_statistics_eq_zero hOS hε h_wrong n hn α hx)

theorem osKernel_congr_of_eq_on_orderedEuclidN {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) {𝒮₁ 𝒮₂ : SchwingerFamily ι}
    (h_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮₁ n α x = 𝒮₂ n α x)
    (A B : OSConfig ι) :
    osKernel S 𝒮₁ A B = osKernel S 𝒮₂ A B := by
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  unfold osKernel
  dsimp only
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [h_eq (j + k) (osConcatIdx j k β α') (osConcatPoint j k x y)
    (osConcatPoint_mem_orderedEuclidN j k hx hy)]

theorem osPreInner_congr_of_eq_on_orderedEuclidN {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) {𝒮₁ 𝒮₂ : SchwingerFamily ι}
    (h_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮₁ n α x = 𝒮₂ n α x)
    (Ψ Φ : OSConfig ι →₀ ℂ) :
    osPreInner S 𝒮₁ Ψ Φ = osPreInner S 𝒮₂ Ψ Φ := by
  unfold osPreInner
  refine Finsupp.sum_congr (fun A _ => Finsupp.sum_congr (fun B _ => ?_))
  rw [osKernel_congr_of_eq_on_orderedEuclidN S h_eq A B]

theorem osReflectionPositive_congr_of_eq_on_orderedEuclidN {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) {𝒮₁ 𝒮₂ : SchwingerFamily ι}
    (h_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮₁ n α x = 𝒮₂ n α x) :
    OSReflectionPositive S 𝒮₁ ↔ OSReflectionPositive S 𝒮₂ := by
  constructor <;> intro hpos Ψ
  · rw [← osPreInner_congr_of_eq_on_orderedEuclidN S h_eq Ψ Ψ]
    exact hpos Ψ
  · rw [osPreInner_congr_of_eq_on_orderedEuclidN S h_eq Ψ Ψ]
    exact hpos Ψ

theorem osHermiticity_congr_of_eq_on_orderedEuclidN {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) {𝒮₁ 𝒮₂ : SchwingerFamily ι}
    (h_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮₁ n α x = 𝒮₂ n α x) :
    OSHermiticity S 𝒮₁ ↔ OSHermiticity S 𝒮₂ := by
  constructor <;> intro hherm n α x hx
  · rw [← h_eq n α x hx, hherm n α x hx]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [h_eq n (β ∘ Fin.rev) (euclidTimeReflectRev n x)
      (euclidTimeReflectRev_mem_orderedEuclidN n hx)]
  · rw [h_eq n α x hx, hherm n α x hx]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [← h_eq n (β ∘ Fin.rev) (euclidTimeReflectRev n x)
      (euclidTimeReflectRev_mem_orderedEuclidN n hx)]

theorem osTimeClusterDecomposition_congr_of_eq_on_orderedEuclidN
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D₁ D₂ : OSReflectionPositiveData R S}
    (h_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D₁.𝒮 n α x = D₂.𝒮 n α x) :
    OSTimeClusterDecomposition D₁ ↔ OSTimeClusterDecomposition D₂ := by
  constructor <;> intro hcl A B
  · simp_rw [← osKernel_congr_of_eq_on_orderedEuclidN S h_eq]
    exact hcl A B
  · simp_rw [osKernel_congr_of_eq_on_orderedEuclidN S h_eq]
    exact hcl A B

theorem spinor_H_ext_translation_invariant (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (htrans : TubeTranslationInvariant E)
    (n : ℕ) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ extended_tube_n n) (a : Fin 4 → ℂ) :
    spinor_H_ext R W E n α (fun i => z i + a) = spinor_H_ext R W E n α z := by
  dsimp [extended_tube_n] at hz
  rw [Set.mem_iUnion] at hz
  rcases hz with ⟨Λ₀, w, hw, hw_eq⟩
  dsimp at hw_eq
  obtain ⟨g₀, rfl⟩ := spinorPhi_surjective Λ₀
  have hz_eq : z = spinorPhi g₀ • w := hw_eq.symm
  let b : Fin 4 → ℂ := ((spinorPhi g₀)⁻¹.val.val).mulVec a
  have hw_shift : (fun i => w i + b) ∈ forward_tube_n n := by
    intro i hi
    have hdiff : (w i + b) - (w ⟨i.val + 1, hi⟩ + b) = w i - w ⟨i.val + 1, hi⟩ := by
      ext μ
      simp
    change (fun k => -(((w i + b) - (w ⟨i.val + 1, hi⟩ + b)) k).im) ∈ forward_light_cone
    rw [hdiff]
    exact hw i hi
  have hz_shift_eq : (fun i => z i + a) = spinorPhi g₀ • (fun i => w i + b) := by
    ext i μ
    change z i μ + a μ = ((spinorPhi g₀).val.val.mulVec (w i + b)) μ
    have hzi : z i = (spinorPhi g₀).val.val.mulVec (w i) := congrFun hz_eq i
    have hmul : (spinorPhi g₀).val.val.mulVec b = a := by
      change (spinorPhi g₀).val.val.mulVec (((spinorPhi g₀)⁻¹.val.val).mulVec a) = a
      rw [Matrix.mulVec_mulVec]
      have h1 : (spinorPhi g₀).val.val * (spinorPhi g₀)⁻¹.val.val = 1 :=
        congrArg (fun M : SpecialSpecialComplexLorentzGroup => M.val.val)
          (mul_inv_cancel (spinorPhi g₀))
      rw [h1, Matrix.one_mulVec]
    rw [hzi, Matrix.mulVec_add, hmul, Pi.add_apply]
  rw [hz_shift_eq, hz_eq,
      spinor_H_ext_complexCovariant R W E h_cov n g₀ (fun i => w i + b) α,
      spinor_H_ext_complexCovariant R W E h_cov n g₀ w α]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [spinor_H_ext_eq_on_forward_tube R W E h_cov n γ hw_shift,
      spinor_H_ext_eq_on_forward_tube R W E h_cov n γ hw,
      htrans n γ w b hw]

noncomputable def twoPointFullEuclidS (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) (E : TubeExtension W)
    (α : Fin 2 → ι) (x : Fin 2 → Fin 4 → ℝ) : ℂ :=
  spinor_H_ext R W E 2 α (wickEmbedN 2 x)

theorem twoPointFullEuclidS_eq_schwingerFromTube_on_orderedEuclidN
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (α : Fin 2 → ι) {x : Fin 2 → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN 2) :
    twoPointFullEuclidS R W E α x = schwingerFromTube E 2 α x :=
  spinor_H_ext_eq_on_forward_tube R W E h_cov 2 α (wickEmbedN_mem_forward_tube_n 2 hx)

theorem twoPointFullEuclidS_contDiffOn (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (α : Fin 2 → ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (twoPointFullEuclidS R W E α) (nonCoincidentEuclidN 2) := by
  have h_holo : ContDiffOn ℂ (⊤ : ℕ∞) (spinor_H_ext R W E 2 α) (extended_tube_n 2) :=
    (spinor_H_ext_analytic R W E h_cov 2 α).contDiffOn (extended_tube_is_open 2).uniqueDiffOn
  exact (h_holo.restrict_scalars ℝ).comp (wickEmbedNCLM 2).contDiff.contDiffOn
    (fun _ hx => wickEmbedN_mem_extended_tube_two_of_ne hx)

theorem twoPointFullEuclidS_translation_invariant (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (htrans : TubeTranslationInvariant E)
    (α : Fin 2 → ι) {x : Fin 2 → Fin 4 → ℝ} (hx : x ∈ nonCoincidentEuclidN 2)
    (a : Fin 4 → ℝ) :
    twoPointFullEuclidS R W E α (fun i => x i + a) = twoPointFullEuclidS R W E α x := by
  dsimp [twoPointFullEuclidS]
  have h_add : wickEmbedN 2 (fun i => x i + a) = fun i => wickEmbedN 2 x i + wickEmbed a := by
    ext i μ
    exact congrFun (wickEmbed_add (x i) a) μ
  rw [h_add]
  exact spinor_H_ext_translation_invariant R W E h_cov htrans 2 α
    (wickEmbedN_mem_extended_tube_two_of_ne hx) (wickEmbed a)

theorem twoPointFullEuclidS_euclidRotN (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (U V : SU2) (α : Fin 2 → ι) (x : Fin 2 → Fin 4 → ℝ) :
    twoPointFullEuclidS R W E α (euclidRotN 2 U V x) =
      ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R.σ (su2ToSL2C U, su2ToSL2C V) (α i) (β i)) *
          twoPointFullEuclidS R W E β x := by
  dsimp [twoPointFullEuclidS]
  rw [wickEmbedN_euclidRotN]
  exact spinor_H_ext_complexCovariant R W E h_cov 2 (su2ToSL2C U, su2ToSL2C V) (wickEmbedN 2 x) α

theorem twoPointFullEuclidS_swap (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (hpct : TubePCT η R E)
    (α : Fin 2 → ι) {x : Fin 2 → Fin 4 → ℝ} (hx : x ∈ nonCoincidentEuclidN 2) :
    twoPointFullEuclidS R W E (α ∘ Equiv.swap 0 1) (x ∘ Equiv.swap 0 1) =
      η * twoPointFullEuclidS R W E α x := by
  have h_ext := (tubePCT_iff_extendedTubeWeakLocality R W E h_cov).mp hpct
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hz_s : wickEmbedN 2 (x ∘ s) ∈ extended_tube_n 2 :=
    wickEmbedN_mem_extended_tube_two_of_ne (nonCoincidentEuclidN_comp_perm hx s)
  have h_eval := h_ext 2 (α ∘ s) (wickEmbedN 2 (x ∘ s)) hz_s
  have h_alpha : (α ∘ s) ∘ Fin.rev = α := by
    ext i
    fin_cases i <;> rfl
  have h_z : (wickEmbedN 2 (x ∘ s)) ∘ Fin.rev = wickEmbedN 2 x := by
    ext i μ
    fin_cases i <;> rfl
  have h_pow : η ^ (2 * (2 - 1) / 2) = η := by norm_num
  rw [h_alpha, h_z, h_pow] at h_eval
  exact h_eval

theorem twoPointFullEuclidS_pair_swap (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (hpct : TubePCT η R E)
    (a₁ a₂ : ι) {y₁ y₂ : Fin 4 → ℝ} (hne : y₁ ≠ y₂) :
    twoPointFullEuclidS R W E ![a₁, a₂] ![y₁, y₂] =
      η * twoPointFullEuclidS R W E ![a₂, a₁] ![y₂, y₁] := by
  have hx : (![y₂, y₁] : Fin 2 → Fin 4 → ℝ) ∈ nonCoincidentEuclidN 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hne.symm
    · exact hne
    · exact False.elim (hij rfl)
  have ha : (![a₂, a₁] : Fin 2 → ι) ∘ Equiv.swap 0 1 = ![a₁, a₂] := by
    ext i
    fin_cases i <;> rfl
  have hy : (![y₂, y₁] : Fin 2 → Fin 4 → ℝ) ∘ Equiv.swap 0 1 = ![y₁, y₂] := by
    ext i μ
    fin_cases i <;> rfl
  rw [← ha, ← hy]
  exact twoPointFullEuclidS_swap R W E h_cov hpct ![a₂, a₁] hx

private lemma os_zpow_neg_one_permInversions {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((-1 : ℤ) ^ permInversions σ) = (Equiv.Perm.sign σ : ℤ) := by
  have h_ind : ∀ (m : ℕ) (τ : Equiv.Perm (Fin n)),
      permInversions τ = m → ((-1 : ℤ) ^ m) = (Equiv.Perm.sign τ : ℤ) := by
    intro m
    induction m with
    | zero =>
      intro τ h0
      have hτ : τ = 1 := perm_eq_one_of_permInversions_zero h0
      subst hτ
      simp
    | succ k ih =>
      intro τ hk
      have hpos : 0 < permInversions τ := by omega
      rcases exists_adjacent_inversion_of_pos hpos with ⟨i, hi, hinv⟩
      let i' : Fin n := ⟨i.val + 1, hi⟩
      let s : Equiv.Perm (Fin n) := Equiv.swap i i'
      have hs_eq := permInversions_mul_adjacent_swap τ i hi hinv
      have hk' : permInversions (τ * s) = k := by
        dsimp [s, i'] at hs_eq ⊢
        omega
      have ih_val := ih (τ * s) hk'
      have hne : i ≠ i' := fun h_eq => by
        have hv := congrArg Fin.val h_eq
        dsimp [i'] at hv
        omega
      have hsign_s : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hne
      have h_tau : τ = (τ * s) * s := by
        ext x
        simp [s]
      rw [h_tau, map_mul, hsign_s]
      push_cast
      rw [← ih_val, pow_succ]
  exact h_ind (permInversions σ) σ rfl

private lemma os_eta_pow_permInversions_mul {η : ℂ} (hη : η = 1 ∨ η = -1)
    {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    η ^ permInversions (σ * τ) = η ^ permInversions σ * η ^ permInversions τ := by
  rcases hη with rfl | rfl
  · simp
  · have hc : ∀ π : Equiv.Perm (Fin n),
        ((-1 : ℂ) ^ permInversions π) = ((Equiv.Perm.sign π : ℤ) : ℂ) := by
      intro π
      simpa using congrArg (Int.cast (R := ℂ)) (os_zpow_neg_one_permInversions π)
    rw [hc, hc, hc, map_mul]
    push_cast
    rfl

private lemma os_eta_pow_self_mul {η : ℂ} (hη : η = 1 ∨ η = -1) (m : ℕ) :
    η ^ m * η ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  rcases hη with rfl | rfl <;> norm_num

private lemma os_eta_pow_permInversions_inv {η : ℂ} (hη : η = 1 ∨ η = -1)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    η ^ permInversions σ⁻¹ = η ^ permInversions σ := by
  have h1 := os_eta_pow_permInversions_mul hη σ σ⁻¹
  rw [mul_inv_cancel, permInversions_one, pow_zero] at h1
  have h2 := os_eta_pow_self_mul hη (permInversions σ)
  have hnz : η ^ permInversions σ ≠ 0 := by
    apply pow_ne_zero
    rcases hη with rfl | rfl <;> norm_num
  exact mul_left_cancel₀ hnz (h1.symm.trans h2.symm)

lemma permInversions_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permInversions σ⁻¹ = permInversions σ := by
  dsimp [permInversions]
  refine Finset.card_bij (fun (ab : Fin n × Fin n) _ => (σ⁻¹ ab.2, σ⁻¹ ab.1))
    (fun ab hab => ?_) (fun ab₁ _ ab₂ _ h => ?_) (fun ij hij => ?_)
  · rw [Finset.mem_filter] at hab ⊢
    refine ⟨Finset.mem_univ _, hab.2.2, ?_⟩
    simpa using hab.2.1
  · have h1 : σ⁻¹ ab₁.2 = σ⁻¹ ab₂.2 := congrArg Prod.fst h
    have h2 : σ⁻¹ ab₁.1 = σ⁻¹ ab₂.1 := congrArg Prod.snd h
    exact Prod.ext (σ⁻¹.injective h2) (σ⁻¹.injective h1)
  · rw [Finset.mem_filter] at hij
    refine ⟨(σ ij.2, σ ij.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.2.2, ?_⟩, ?_⟩
    · simpa using hij.2.1
    · ext <;> simp

theorem wickEmbedN_mem_extended_tube_iff_exists_euclidSep
    (n : ℕ) (y : Fin n → Fin 4 → ℝ) :
    wickEmbedN n y ∈ extended_tube_n n ↔
      ∃ u : Fin 4 → ℝ, u ≠ 0 ∧
        ∀ (i : Fin n) (hi : i.val + 1 < n), 0 < euclidInner u (y ⟨i.val + 1, hi⟩ - y i) := by
  constructor
  · intro hy_ext
    by_cases hn : n ≤ 1
    · refine ⟨![1, 0, 0, 0], ?_, fun i hi => by omega⟩
      intro h0
      have h1 := congrFun h0 0
      norm_num at h1
    · have hn1 : (0 : ℕ) + 1 < n := by omega
      dsimp [extended_tube_n] at hy_ext
      rw [Set.mem_iUnion] at hy_ext
      rcases hy_ext with ⟨Λ, w, hw, hw_eq⟩
      dsimp at hw_eq
      have hw_inv : ∀ k : Fin n, w k = (Λ⁻¹.val.val).mulVec (wickEmbed (y k)) := by
        intro k
        have hk : (Λ.val.val).mulVec (w k) = wickEmbed (y k) := congrFun hw_eq k
        rw [← hk, Matrix.mulVec_mulVec]
        have h1 : Λ⁻¹.val.val * Λ.val.val = 1 :=
          congrArg (fun M : SpecialSpecialComplexLorentzGroup => M.val.val) (inv_mul_cancel Λ)
        rw [h1, Matrix.one_mulVec]
      let Φ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
        { toFun := fun d μ => -(((Λ⁻¹.val.val).mulVec (wickEmbed d)) μ).im
          map_add' := fun d₁ d₂ => by
            ext μ
            rw [wickEmbed_add, Matrix.mulVec_add, Pi.add_apply, Complex.add_im]
            simp only [Pi.add_apply]
            ring
          map_smul' := fun c d => by
            ext μ
            simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
            rw [wickEmbed_smul, Matrix.mulVec_smul]
            change -(((c : ℂ) * ((Λ⁻¹.val.val).mulVec (wickEmbed d) μ)).im) = _
            simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            ring }
      have h_diff_cone : jost_differences_n n y ⊆ Φ ⁻¹' forward_light_cone := by
        rintro d ⟨i, hi, rfl⟩
        change Φ (y i - y ⟨i.val + 1, hi⟩) ∈ forward_light_cone
        have h_eq : Φ (y i - y ⟨i.val + 1, hi⟩) =
            fun μ => -((w i - w ⟨i.val + 1, hi⟩) μ).im := by
          have hsub : y i - y ⟨i.val + 1, hi⟩ = y i + (-1 : ℝ) • y ⟨i.val + 1, hi⟩ := by
            ext μ; simp [sub_eq_add_neg]
          rw [hsub, map_add, map_smul]
          ext μ
          simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Pi.sub_apply, Complex.sub_im]
          rw [hw_inv i, hw_inv ⟨i.val + 1, hi⟩]
          ring
        rw [h_eq]
        exact hw i hi
      have h_hull_cone : jost_convex_hull n y ⊆ Φ ⁻¹' forward_light_cone :=
        convexHull_min h_diff_cone (forward_light_cone_convex.linear_preimage Φ)
      have h0_notMem : (0 : Fin 4 → ℝ) ∉ jost_convex_hull n y := by
        intro h0
        have h_cone : Φ 0 ∈ forward_light_cone := h_hull_cone h0
        rw [map_zero] at h_cone
        exact lt_irrefl 0 h_cone.1
      have hK_ne : (jost_convex_hull n y).Nonempty :=
        ⟨y ⟨0, by omega⟩ - y ⟨1, hn1⟩, subset_convexHull ℝ _ ⟨⟨0, by omega⟩, hn1, rfl⟩⟩
      let q : (Fin 4 → ℝ) → ℝ := fun v => euclidInner v v
      have hq_cont : Continuous q := by
        have hq_eq : q = fun v => v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 := by
          ext v; exact euclidInner_explicit v v
        rw [hq_eq]
        fun_prop
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
        (jost_convex_hull_compact n y).exists_isMinOn hK_ne hq_cont.continuousOn
      have hu₀_ne : u₀ ≠ 0 := fun h0 => h0_notMem (h0 ▸ hu₀_mem)
      have hu₀_pos : 0 < euclidInner u₀ u₀ :=
        lt_of_le_of_ne (euclidInner_self_nonneg u₀)
          (Ne.symm ((euclidInner_self_eq_zero_iff u₀).not.mpr hu₀_ne))
      have hu₀_le_all : ∀ d ∈ jost_convex_hull n y, euclidInner u₀ u₀ ≤ euclidInner u₀ d := by
        intro d hd
        by_contra h_lt
        push Not at h_lt
        let δ : ℝ := euclidInner u₀ u₀ - euclidInner u₀ d
        have hδ_pos : 0 < δ := sub_pos.mpr h_lt
        let M : ℝ := euclidInner (d - u₀) (d - u₀) + 1
        have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (euclidInner_self_nonneg _) zero_lt_one
        let t : ℝ := min (1 / 2) (δ / M)
        have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos hM_pos)
        have ht_half : t ≤ 1 / 2 := min_le_left _ _
        have ht_div : t ≤ δ / M := min_le_right _ _
        let v_t : Fin 4 → ℝ := (1 - t) • u₀ + t • d
        have hvt_mem : v_t ∈ jost_convex_hull n y :=
          (jost_convex_hull_convex n y) hu₀_mem hd (by linarith) ht_pos.le (by ring)
        have h_min_vt : q u₀ ≤ q v_t := hu₀_min hvt_mem
        have h_ident : q v_t - q u₀ =
            t * (t * euclidInner (d - u₀) (d - u₀) - 2 * δ) := by
          dsimp [q, v_t, δ]
          simp only [euclidInner_explicit, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        have htM : t * M ≤ δ := by
          calc t * M ≤ (δ / M) * M := mul_le_mul_of_nonneg_right ht_div hM_pos.le
            _ = δ := div_mul_cancel₀ δ hM_pos.ne'
        have h_strict : t * euclidInner (d - u₀) (d - u₀) < 2 * δ := by
          have h_le : t * euclidInner (d - u₀) (d - u₀) ≤ t * M := by
            dsimp [M]
            linarith [ht_pos]
          linarith
        have h_neg : q v_t - q u₀ < 0 := by
          rw [h_ident]
          exact mul_neg_of_pos_of_neg ht_pos (sub_neg.mpr h_strict)
        linarith
      refine ⟨-u₀, neg_ne_zero.mpr hu₀_ne, fun i hi => ?_⟩
      have hd_mem : y i - y ⟨i.val + 1, hi⟩ ∈ jost_convex_hull n y :=
        subset_convexHull ℝ _ ⟨i, hi, rfl⟩
      have h_eq : euclidInner (-u₀) (y ⟨i.val + 1, hi⟩ - y i) =
          euclidInner u₀ (y i - y ⟨i.val + 1, hi⟩) := by
        simp only [euclidInner_explicit, Pi.neg_apply, Pi.sub_apply]
        ring
      rw [h_eq]
      exact lt_of_lt_of_le hu₀_pos (hu₀_le_all _ hd_mem)
  · rintro ⟨u, hu_ne, hu_sep⟩
    have hv_pos : 0 < euclidInner u u :=
      lt_of_le_of_ne (euclidInner_self_nonneg u)
        (Ne.symm ((euclidInner_self_eq_zero_iff u).not.mpr hu_ne))
    let r : ℝ := Real.sqrt (euclidInner u u)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_pos
    obtain ⟨U, hU⟩ : ∃ U : SU2, euclidRotApply U 1 u =
        ![Real.sqrt (euclidInner u u), 0, 0, 0] :=
      ⟨alignPosTimeSU2 u, euclidRotApply_alignPosTimeSU2 u⟩
    let y' : Fin n → Fin 4 → ℝ := euclidRotN n U 1 y
    have hy'_ord : y' ∈ orderedEuclidN n := by
      intro i hi
      have h_in : euclidInner u (y ⟨i.val + 1, hi⟩ - y i) =
          r * (y' ⟨i.val + 1, hi⟩ 0 - y' i 0) := by
        have h1 := (euclidInner_euclidRotApply U 1 u (y ⟨i.val + 1, hi⟩ - y i)).symm
        rw [hU] at h1
        have h2 : euclidRotApply U 1 (y ⟨i.val + 1, hi⟩ - y i) =
            y' ⟨i.val + 1, hi⟩ - y' i := by
          change euclidRotLM U 1 (y ⟨i.val + 1, hi⟩ - y i) =
            (euclidRotOfSU2 U 1).mulVec (y ⟨i.val + 1, hi⟩) -
              (euclidRotOfSU2 U 1).mulVec (y i)
          rw [map_sub, euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec]
          rfl
        have h_zero : euclidInner ![r, 0, 0, 0] (y' ⟨i.val + 1, hi⟩ - y' i) =
            r * (y' ⟨i.val + 1, hi⟩ 0 - y' i 0) := by
          simp [euclidInner_explicit]
        rw [h2, h_zero] at h1
        exact h1
      have h_pos := hu_sep i hi
      rw [h_in] at h_pos
      have h_sub_pos : 0 < y' ⟨i.val + 1, hi⟩ 0 - y' i 0 :=
        pos_of_mul_pos_right h_pos hr_pos.le
      linarith
    have hy_eq : y = euclidRotN n U⁻¹ 1 y' := by
      ext i μ
      change y i μ = ((euclidRotOfSU2 U⁻¹ 1).mulVec ((euclidRotOfSU2 U 1).mulVec (y i))) μ
      rw [euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec]
      have h_inv : euclidRotApply U⁻¹ 1 (euclidRotApply U 1 (y i)) = y i := by
        simpa using euclidRotApply_inv_self U 1 (y i)
      rw [h_inv]
    rw [hy_eq, wickEmbedN_euclidRotN]
    dsimp [extended_tube_n]
    rw [Set.mem_iUnion]
    refine ⟨spinorPhi (su2ToSL2C U⁻¹, su2ToSL2C 1), ?_⟩
    exact ⟨wickEmbedN n y', wickEmbedN_mem_forward_tube_n n hy'_ord, rfl⟩

def ExtendedTubePermLocality (η : ℂ)
    (H_ext : ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ) : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
    z ∈ extended_tube_n n → (z ∘ π) ∈ extended_tube_n n →
    H_ext n (α ∘ π) (z ∘ π) = η ^ permInversions π * H_ext n α z

def EuclidExtendedTubePermLocality (η : ℂ)
    (H_ext : ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ) : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    wickEmbedN n x ∈ extended_tube_n n →
    wickEmbedN n (x ∘ π) ∈ extended_tube_n n →
    H_ext n (α ∘ π) (wickEmbedN n (x ∘ π)) =
      η ^ permInversions π * H_ext n α (wickEmbedN n x)

omit [Fintype ι] [DecidableEq ι] in
theorem ExtendedTubePermLocality.toEuclidExtendedTubePermLocality {η : ℂ}
    {H_ext : ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h : ExtendedTubePermLocality η H_ext) :
    EuclidExtendedTubePermLocality η H_ext :=
  fun n π α x hx hxπ => h n π α (wickEmbedN n x) hx hxπ

private lemma euclid_normalize_unit {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    let r := Real.sqrt (euclidInner v v)
    0 < r ∧ euclidInner ((1 / r) • v) ((1 / r) • v) = 1 ∧ v = r • ((1 / r) • v) := by
  have hv_pos : 0 < euclidInner v v :=
    lt_of_le_of_ne (euclidInner_self_nonneg v)
      (Ne.symm ((euclidInner_self_eq_zero_iff v).not.mpr hv))
  let r := Real.sqrt (euclidInner v v)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_pos
  refine ⟨hr_pos, ?_, ?_⟩
  · rw [euclidInner_smul_left, euclidInner_smul_right]
    have hr_sq : r * r = euclidInner v v := Real.mul_self_sqrt hv_pos.le
    calc (1 / r) * ((1 / r) * euclidInner v v)
        = (1 / (r * r)) * euclidInner v v := by ring
      _ = (1 / euclidInner v v) * euclidInner v v := by rw [hr_sq]
      _ = 1 := one_div_mul_cancel hv_pos.ne'
  · rw [smul_smul, mul_one_div_cancel hr_pos.ne', one_smul]

private lemma exists_unit_orthog_single {e₁ : Fin 4 → ℝ} (he₁ : euclidInner e₁ e₁ = 1) :
    ∃ e₂ : Fin 4 → ℝ, euclidInner e₂ e₂ = 1 ∧ euclidInner e₁ e₂ = 0 := by
  let P : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => x - euclidInner e₁ x • e₁
  have hP_orth : ∀ x, euclidInner e₁ (P x) = 0 := by
    intro x
    dsimp [P]
    simp only [sub_eq_add_neg, euclidInner_add_right, euclidInner_neg_right,
      euclidInner_smul_right, he₁, mul_one, add_neg_cancel]
  have hP_norm : ∀ x, euclidInner (P x) (P x) = euclidInner x x - (euclidInner e₁ x) ^ 2 := by
    intro x
    have h1 : P x = x + (-euclidInner e₁ x) • e₁ := by ext μ; simp [P, sub_eq_add_neg]
    rw [h1, euclidInner_add_left, euclidInner_add_right, euclidInner_add_right,
      euclidInner_smul_left, euclidInner_smul_right, euclidInner_smul_left,
      euclidInner_smul_right, euclidInner_comm x e₁, he₁]
    ring
  have h_sum : ∑ k : Fin 4, euclidInner (P (Pi.single k 1)) (P (Pi.single k 1)) = 3 := by
    simp_rw [hP_norm]
    rw [Fin.sum_univ_four]
    have h_s : ∀ k : Fin 4, euclidInner (Pi.single k (1 : ℝ)) (Pi.single k 1) = 1 ∧
        euclidInner e₁ (Pi.single k 1) = e₁ k := by
      intro k
      fin_cases k <;> simp [euclidInner_explicit]
    rw [(h_s 0).1, (h_s 0).2, (h_s 1).1, (h_s 1).2, (h_s 2).1, (h_s 2).2,
      (h_s 3).1, (h_s 3).2]
    have he₁_exp := euclidInner_explicit e₁ e₁
    rw [he₁] at he₁_exp
    linear_combination he₁_exp
  have h_ex : ∃ k : Fin 4, P (Pi.single k 1) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    have h0 : ∑ k : Fin 4, euclidInner (P (Pi.single k 1)) (P (Pi.single k 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [h_all k, euclidInner_zero_left]
    linarith
  rcases h_ex with ⟨k, hk⟩
  obtain ⟨hr_pos, he₂_unit, _⟩ := euclid_normalize_unit hk
  refine ⟨(1 / Real.sqrt (euclidInner (P (Pi.single k 1)) (P (Pi.single k 1)))) •
    P (Pi.single k 1), he₂_unit, ?_⟩
  rw [euclidInner_smul_right, hP_orth, mul_zero]

private lemma exists_nonzero_orthog_two_unit {e₁ e₂ : Fin 4 → ℝ}
    (he₁ : euclidInner e₁ e₁ = 1) (he₂ : euclidInner e₂ e₂ = 1)
    (he₁₂ : euclidInner e₁ e₂ = 0) :
    ∃ w : Fin 4 → ℝ, w ≠ 0 ∧ euclidInner w e₁ = 0 ∧ euclidInner w e₂ = 0 := by
  let P : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
    fun x => x - euclidInner e₁ x • e₁ - euclidInner e₂ x • e₂
  have hP_e₁ : ∀ x, euclidInner (P x) e₁ = 0 := by
    intro x
    have h1 : P x = x + (-euclidInner e₁ x) • e₁ + (-euclidInner e₂ x) • e₂ := by
      ext μ; simp [P, sub_eq_add_neg]
    rw [h1, euclidInner_add_left, euclidInner_add_left, euclidInner_smul_left,
      euclidInner_smul_left, euclidInner_comm x e₁, euclidInner_comm e₂ e₁, he₁, he₁₂]
    ring
  have hP_e₂ : ∀ x, euclidInner (P x) e₂ = 0 := by
    intro x
    have h1 : P x = x + (-euclidInner e₁ x) • e₁ + (-euclidInner e₂ x) • e₂ := by
      ext μ; simp [P, sub_eq_add_neg]
    rw [h1, euclidInner_add_left, euclidInner_add_left, euclidInner_smul_left,
      euclidInner_smul_left, euclidInner_comm x e₂, he₁₂, he₂]
    ring
  have hP_norm : ∀ x, euclidInner (P x) (P x) =
      euclidInner x x - (euclidInner e₁ x) ^ 2 - (euclidInner e₂ x) ^ 2 := by
    intro x
    have h1 : x = P x + euclidInner e₁ x • e₁ + euclidInner e₂ x • e₂ := by
      ext μ; simp [P]; ring
    have hexp : euclidInner x x = euclidInner (P x + euclidInner e₁ x • e₁ +
        euclidInner e₂ x • e₂) (P x + euclidInner e₁ x • e₁ + euclidInner e₂ x • e₂) := by
      rw [← h1]
    rw [euclidInner_add_left, euclidInner_add_left] at hexp
    simp only [euclidInner_add_right, euclidInner_smul_left, euclidInner_smul_right,
      hP_e₁ x, hP_e₂ x, euclidInner_comm e₁ (P x), euclidInner_comm e₂ (P x),
      euclidInner_comm e₂ e₁, he₁, he₂, he₁₂] at hexp
    linarith
  have h_sum : ∑ k : Fin 4, euclidInner (P (Pi.single k 1)) (P (Pi.single k 1)) = 2 := by
    simp_rw [hP_norm]
    rw [Fin.sum_univ_four]
    have h_s : ∀ k : Fin 4, euclidInner (Pi.single k (1 : ℝ)) (Pi.single k 1) = 1 ∧
        euclidInner e₁ (Pi.single k 1) = e₁ k ∧ euclidInner e₂ (Pi.single k 1) = e₂ k := by
      intro k
      fin_cases k <;> simp [euclidInner_explicit]
    rw [(h_s 0).1, (h_s 0).2.1, (h_s 0).2.2, (h_s 1).1, (h_s 1).2.1, (h_s 1).2.2,
      (h_s 2).1, (h_s 2).2.1, (h_s 2).2.2, (h_s 3).1, (h_s 3).2.1, (h_s 3).2.2]
    have he₁_exp := euclidInner_explicit e₁ e₁
    have he₂_exp := euclidInner_explicit e₂ e₂
    rw [he₁] at he₁_exp
    rw [he₂] at he₂_exp
    linear_combination he₁_exp + he₂_exp
  have h_ex : ∃ k : Fin 4, P (Pi.single k 1) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    have h0 : ∑ k : Fin 4, euclidInner (P (Pi.single k 1)) (P (Pi.single k 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [h_all k, euclidInner_zero_left]
    linarith
  rcases h_ex with ⟨k, hk⟩
  exact ⟨P (Pi.single k 1), hk, hP_e₁ _, hP_e₂ _⟩

lemma exists_euclidInner_eq_zero_pair (u₁ u₂ : Fin 4 → ℝ) :
    ∃ w : Fin 4 → ℝ, w ≠ 0 ∧ euclidInner w u₁ = 0 ∧ euclidInner w u₂ = 0 := by
  have h_span₁ : ∃ (e₁ : Fin 4 → ℝ) (c₁ : ℝ), euclidInner e₁ e₁ = 1 ∧ u₁ = c₁ • e₁ := by
    by_cases hu₁ : u₁ = 0
    · refine ⟨![1, 0, 0, 0], 0, ?_, by simp [hu₁]⟩
      simp [euclidInner_explicit]
    · obtain ⟨_, he₁_unit, hu₁_eq⟩ := euclid_normalize_unit hu₁
      exact ⟨_, _, he₁_unit, hu₁_eq⟩
  rcases h_span₁ with ⟨e₁, c₁, he₁, hu₁_eq⟩
  let v₂ : Fin 4 → ℝ := u₂ - euclidInner e₁ u₂ • e₁
  have h_span₂ : ∃ (e₂ : Fin 4 → ℝ) (a₂ b₂ : ℝ),
      euclidInner e₂ e₂ = 1 ∧ euclidInner e₁ e₂ = 0 ∧ u₂ = a₂ • e₁ + b₂ • e₂ := by
    by_cases hv₂ : v₂ = 0
    · obtain ⟨e₂, he₂, he₁₂⟩ := exists_unit_orthog_single he₁
      refine ⟨e₂, euclidInner e₁ u₂, 0, he₂, he₁₂, ?_⟩
      rw [zero_smul, add_zero]
      exact sub_eq_zero.mp hv₂
    · obtain ⟨_, he₂_unit, hv₂_eq⟩ := euclid_normalize_unit hv₂
      let r₂ := Real.sqrt (euclidInner v₂ v₂)
      let e₂ := (1 / r₂) • v₂
      have he₁_v₂ : euclidInner e₁ v₂ = 0 := by
        dsimp [v₂]
        simp only [sub_eq_add_neg, euclidInner_add_right, euclidInner_neg_right,
          euclidInner_smul_right, he₁, mul_one, add_neg_cancel]
      have he₁₂ : euclidInner e₁ e₂ = 0 := by
        dsimp [e₂]
        rw [euclidInner_smul_right, he₁_v₂, mul_zero]
      refine ⟨e₂, euclidInner e₁ u₂, r₂, he₂_unit, he₁₂, ?_⟩
      ext μ
      have h_sub : v₂ μ = u₂ μ - (euclidInner e₁ u₂ • e₁) μ := rfl
      have h_r₂ : v₂ μ = (r₂ • e₂) μ := congrFun hv₂_eq μ
      have h_add : (euclidInner e₁ u₂ • e₁ + r₂ • e₂) μ =
          (euclidInner e₁ u₂ • e₁) μ + (r₂ • e₂) μ := rfl
      linarith [h_sub, h_r₂, h_add]
  rcases h_span₂ with ⟨e₂, a₂, b₂, he₂, he₁₂, hu₂_eq⟩
  obtain ⟨w, hw_ne, hwe₁, hwe₂⟩ := exists_nonzero_orthog_two_unit he₁ he₂ he₁₂
  refine ⟨w, hw_ne, ?_, ?_⟩
  · rw [hu₁_eq, euclidInner_smul_right, hwe₁, mul_zero]
  · rw [hu₂_eq, euclidInner_add_right, euclidInner_smul_right, euclidInner_smul_right,
      hwe₁, hwe₂, mul_zero, mul_zero, add_zero]

def complexSpatialSwapMatRing {K : Type*} [CommRing K]
    (c a b d : K) : Matrix (Fin 4) (Fin 4) K := !![
  0, c * a, c * b, c * d;
  c * a, 1 - a ^ 2, -a * b, -a * d;
  c * b, -b * a, 1 - b ^ 2, -b * d;
  c * d, -d * a, -d * b, 1 - d ^ 2
]

private lemma complexSpatialSwapMatRing_mul_inv {K : Type*} [CommRing K]
    {c a b d : K} (hc : c ^ 2 = -1) (hu : a ^ 2 + b ^ 2 + d ^ 2 = 1) :
    complexSpatialSwapMatRing c a b d * complexSpatialSwapMatRing (-c) a b d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [Matrix.mul_apply, complexSpatialSwapMatRing, Fin.sum_univ_four]
  · linear_combination -(a ^ 2 + b ^ 2 + d ^ 2) * hc + hu
  · linear_combination -(c * a) * hu
  · linear_combination -(c * b) * hu
  · linear_combination -(c * d) * hu
  · linear_combination (c * a) * hu
  · linear_combination -(a ^ 2) * hc + a ^ 2 * hu
  · linear_combination -(a * b) * hc + a * b * hu
  · linear_combination -(a * d) * hc + a * d * hu
  · linear_combination (c * b) * hu
  · linear_combination -(a * b) * hc + a * b * hu
  · linear_combination -(b ^ 2) * hc + b ^ 2 * hu
  · linear_combination -(b * d) * hc + b * d * hu
  · linear_combination (c * d) * hu
  · linear_combination -(a * d) * hc + a * d * hu
  · linear_combination -(b * d) * hc + b * d * hu
  · linear_combination -(d ^ 2) * hc + d ^ 2 * hu

private lemma complexSpatialSwapMatRing_inv_mul {K : Type*} [CommRing K]
    {c a b d : K} (hc : c ^ 2 = -1) (hu : a ^ 2 + b ^ 2 + d ^ 2 = 1) :
    complexSpatialSwapMatRing (-c) a b d * complexSpatialSwapMatRing c a b d = 1 := by
  have hc' : (-c) ^ 2 = -1 := by rw [neg_sq]; exact hc
  simpa using complexSpatialSwapMatRing_mul_inv hc' hu

private lemma complexSpatialSwapMatRing_lorentz {K : Type*} [CommRing K]
    {c a b d : K} (hc : c ^ 2 = -1) (hu : a ^ 2 + b ^ 2 + d ^ 2 = 1) :
    let eta : Matrix (Fin 4) (Fin 4) K := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
    (complexSpatialSwapMatRing c a b d)ᵀ * eta * complexSpatialSwapMatRing c a b d = eta := by
  intro eta
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [Matrix.mul_apply, complexSpatialSwapMatRing, eta, Fin.sum_univ_four]
  · linear_combination -(a ^ 2 + b ^ 2 + d ^ 2) * hc + hu
  · linear_combination (c * a) * hu
  · linear_combination (c * b) * hu
  · linear_combination (c * d) * hu
  · linear_combination (c * a) * hu
  · linear_combination a ^ 2 * hc - a ^ 2 * hu
  · linear_combination a * b * hc - a * b * hu
  · linear_combination a * d * hc - a * d * hu
  · linear_combination (c * b) * hu
  · linear_combination a * b * hc - a * b * hu
  · linear_combination b ^ 2 * hc - b ^ 2 * hu
  · linear_combination b * d * hc - b * d * hu
  · linear_combination (c * d) * hu
  · linear_combination a * d * hc - a * d * hu
  · linear_combination b * d * hc - b * d * hu
  · linear_combination d ^ 2 * hc - d ^ 2 * hu

private lemma complexSpatialSwapMatRing_det {K : Type*} [CommRing K]
    (c a b d : K) :
    (complexSpatialSwapMatRing c a b d).det = -c ^ 2 * (a ^ 2 + b ^ 2 + d ^ 2) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove, complexSpatialSwapMatRing]
  ring

private lemma complexSpatialSwapMatRing_mulVec {K : Type*} [CommRing K]
    (c a b d x₀ x₁ x₂ x₃ : K) :
    (complexSpatialSwapMatRing c a b d).mulVec ![x₀, x₁, x₂, x₃] =
      ![c * (a * x₁ + b * x₂ + d * x₃),
        c * a * x₀ + x₁ - a * (a * x₁ + b * x₂ + d * x₃),
        c * b * x₀ + x₂ - b * (a * x₁ + b * x₂ + d * x₃),
        c * d * x₀ + x₃ - d * (a * x₁ + b * x₂ + d * x₃)] := by
  ext k
  fin_cases k <;> (
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, complexSpatialSwapMatRing]
    ring
  )

def complexSpatialSwapMat (c : ℂ) (e₁ e₂ e₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  complexSpatialSwapMatRing c (e₁ : ℂ) (e₂ : ℂ) (e₃ : ℂ)

private lemma complexSpatialSwapMat_mul_inv {e₁ e₂ e₃ : ℝ}
    (he : e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 = 1) :
    complexSpatialSwapMat Complex.I e₁ e₂ e₃ *
      complexSpatialSwapMat (-Complex.I) e₁ e₂ e₃ = 1 :=
  complexSpatialSwapMatRing_mul_inv Complex.I_sq (by exact_mod_cast he)

private lemma complexSpatialSwapMat_inv_mul {e₁ e₂ e₃ : ℝ}
    (he : e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 = 1) :
    complexSpatialSwapMat (-Complex.I) e₁ e₂ e₃ *
      complexSpatialSwapMat Complex.I e₁ e₂ e₃ = 1 :=
  complexSpatialSwapMatRing_inv_mul Complex.I_sq (by exact_mod_cast he)

private lemma complexSpatialSwapMat_lorentz {e₁ e₂ e₃ : ℝ}
    (he : e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 = 1) :
    (complexSpatialSwapMat Complex.I e₁ e₂ e₃)ᵀ * minkowskiMetric *
      complexSpatialSwapMat Complex.I e₁ e₂ e₃ = minkowskiMetric := by
  have h_eta : minkowskiMetric = !![(1 : ℂ), 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h_eta]
  exact complexSpatialSwapMatRing_lorentz Complex.I_sq (by exact_mod_cast he)

private lemma complexSpatialSwapMat_det {e₁ e₂ e₃ : ℝ}
    (he : e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 = 1) :
    (complexSpatialSwapMat Complex.I e₁ e₂ e₃).det = 1 := by
  have heC : (e₁ : ℂ) ^ 2 + (e₂ : ℂ) ^ 2 + (e₃ : ℂ) ^ 2 = 1 := by exact_mod_cast he
  dsimp [complexSpatialSwapMat]
  rw [complexSpatialSwapMatRing_det, Complex.I_sq, heC]
  ring

noncomputable def complexSpatialSwap {e₁ e₂ e₃ : ℝ}
    (he : e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 = 1) : SpecialSpecialComplexLorentzGroup :=
  ⟨⟨complexSpatialSwapMat Complex.I e₁ e₂ e₃,
    complexSpatialSwapMat (-Complex.I) e₁ e₂ e₃,
    complexSpatialSwapMat_mul_inv he,
    complexSpatialSwapMat_inv_mul he⟩,
   ⟨complexSpatialSwapMat_lorentz he, complexSpatialSwapMat_det he⟩⟩

def spatialTimeCurve (n : ℕ) (y : Fin n → Fin 4 → ℝ) (ζ : ℂ) : Fin n → Fin 4 → ℂ :=
  fun i μ => if μ = 0 then (y i 0 : ℂ) * ζ else (y i μ : ℂ)

lemma spatialTimeCurve_at_I (n : ℕ) (y : Fin n → Fin 4 → ℝ) :
    spatialTimeCurve n y Complex.I = wickEmbedN n y := rfl

lemma spatialTimeCurve_comp_perm (n : ℕ) (y : Fin n → Fin 4 → ℝ)
    (π : Equiv.Perm (Fin n)) (ζ : ℂ) :
    (spatialTimeCurve n y ζ) ∘ π = spatialTimeCurve n (y ∘ π) ζ := rfl

lemma differentiable_spatialTimeCurve (n : ℕ) (y : Fin n → Fin 4 → ℝ) :
    Differentiable ℂ (spatialTimeCurve n y) := by
  rw [differentiable_pi]
  intro i
  rw [differentiable_pi]
  intro μ
  fin_cases μ <;> dsimp [spatialTimeCurve]
  · exact differentiable_id.const_mul (y i 0 : ℂ)
  · exact differentiable_const _
  · exact differentiable_const _
  · exact differentiable_const _

private lemma spatialTimeCurve_mem_extended_tube_strip
    (n : ℕ) (y : Fin n → Fin 4 → ℝ) (u : Fin 4 → ℝ)
    (hu_ne : u ≠ 0) (hu0 : u 0 = 0)
    (hu_sep : ∀ (i : Fin n) (hi : i.val + 1 < n), 0 < euclidInner u (y ⟨i.val + 1, hi⟩ - y i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ζ : ℂ, |ζ.re| < δ → spatialTimeCurve n y ζ ∈ extended_tube_n n := by
  by_cases hn : n ≤ 1
  · refine ⟨1, zero_lt_one, fun ζ _ => ?_⟩
    have h_ft : spatialTimeCurve n y ζ ∈ forward_tube_n n := fun i hi => by omega
    dsimp [extended_tube_n]
    rw [Set.mem_iUnion]
    exact ⟨1, spatialTimeCurve n y ζ, h_ft, one_smul _ _⟩
  · have hn1 : (0 : ℕ) + 1 < n := by omega
    have hu_pos : 0 < u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
      have h1 : 0 < euclidInner u u :=
        lt_of_le_of_ne (euclidInner_self_nonneg u)
          (Ne.symm ((euclidInner_self_eq_zero_iff u).not.mpr hu_ne))
      rw [euclidInner_explicit, hu0] at h1
      nlinarith
    let r : ℝ := Real.sqrt (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
    have hr_sq : r ^ 2 = u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := Real.sq_sqrt hu_pos.le
    let e₁ : ℝ := u 1 / r
    let e₂ : ℝ := u 2 / r
    let e₃ : ℝ := u 3 / r
    have he_unit : e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 = 1 := by
      dsimp [e₁, e₂, e₃]
      calc (u 1 / r) ^ 2 + (u 2 / r) ^ 2 + (u 3 / r) ^ 2
          = (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) / r ^ 2 := by ring
        _ = r ^ 2 / r ^ 2 := by rw [hr_sq]
        _ = 1 := div_self (pow_ne_zero 2 hr_pos.ne')
    let Λ₀ : SpecialSpecialComplexLorentzGroup := complexSpatialSwap he_unit
    let Idx := { i : Fin n // i.val + 1 < n }
    have : Nonempty Idx := ⟨⟨⟨0, by omega⟩, hn1⟩⟩
    let margin_i : Idx → ℝ := fun j =>
      (euclidInner u (y ⟨j.1.val + 1, j.2⟩ - y j.1) / r) /
        (|y j.1 0 - y ⟨j.1.val + 1, j.2⟩ 0| + 1)
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty margin_i
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro j _
      dsimp [margin_i]
      exact div_pos (div_pos (hu_sep j.1 j.2) hr_pos) (by positivity)
    refine ⟨δ, hδ_pos, fun ζ hζ => ?_⟩
    have hw_ft : Λ₀ • spatialTimeCurve n y ζ ∈ forward_tube_n n := by
      intro i hi
      have h_diff_eq : (Λ₀ • spatialTimeCurve n y ζ) i -
          (Λ₀ • spatialTimeCurve n y ζ) ⟨i.val + 1, hi⟩ =
          (complexSpatialSwapMat Complex.I e₁ e₂ e₃).mulVec
            (spatialTimeCurve n y ζ i - spatialTimeCurve n y ζ ⟨i.val + 1, hi⟩) := by
        change (complexSpatialSwapMat Complex.I e₁ e₂ e₃).mulVec (spatialTimeCurve n y ζ i) -
          (complexSpatialSwapMat Complex.I e₁ e₂ e₃).mulVec
            (spatialTimeCurve n y ζ ⟨i.val + 1, hi⟩) = _
        exact (Matrix.mulVec_sub _ _ _).symm
      let t_i : ℝ := y i 0 - y ⟨i.val + 1, hi⟩ 0
      let d₁ : ℝ := y i 1 - y ⟨i.val + 1, hi⟩ 1
      let d₂ : ℝ := y i 2 - y ⟨i.val + 1, hi⟩ 2
      let d₃ : ℝ := y i 3 - y ⟨i.val + 1, hi⟩ 3
      let s_i : ℝ := e₁ * d₁ + e₂ * d₂ + e₃ * d₃
      have hs_neg : -s_i = euclidInner u (y ⟨i.val + 1, hi⟩ - y i) / r := by
        dsimp [s_i, e₁, e₂, e₃, d₁, d₂, d₃]
        rw [euclidInner_explicit, hu0]
        simp only [Pi.sub_apply]
        ring
      have hs_pos : 0 < -s_i := by
        rw [hs_neg]
        exact div_pos (hu_sep i hi) hr_pos
      let v : Fin 4 → ℝ := ![-s_i, -e₁ * t_i * ζ.re, -e₂ * t_i * ζ.re, -e₃ * t_i * ζ.re]
      have h_z_diff : spatialTimeCurve n y ζ i - spatialTimeCurve n y ζ ⟨i.val + 1, hi⟩ =
          ![(t_i : ℂ) * ζ, (d₁ : ℂ), (d₂ : ℂ), (d₃ : ℂ)] := by
        ext μ
        fin_cases μ <;> simp [spatialTimeCurve, t_i, d₁, d₂, d₃, sub_mul]
      have h_mv : (complexSpatialSwapMat Complex.I e₁ e₂ e₃).mulVec
          (spatialTimeCurve n y ζ i - spatialTimeCurve n y ζ ⟨i.val + 1, hi⟩) =
          ![Complex.I * (s_i : ℂ),
            Complex.I * (e₁ : ℂ) * ((t_i : ℂ) * ζ) + ((d₁ - e₁ * s_i : ℝ) : ℂ),
            Complex.I * (e₂ : ℂ) * ((t_i : ℂ) * ζ) + ((d₂ - e₂ * s_i : ℝ) : ℂ),
            Complex.I * (e₃ : ℂ) * ((t_i : ℂ) * ζ) + ((d₃ - e₃ * s_i : ℝ) : ℂ)] := by
        rw [h_z_diff]
        dsimp [complexSpatialSwapMat]
        rw [complexSpatialSwapMatRing_mulVec]
        dsimp [s_i]
        push_cast
        ext k
        fin_cases k
        all_goals simp
        all_goals ring
      have h_im_eq : (fun k => -(((Λ₀ • spatialTimeCurve n y ζ) i -
          (Λ₀ • spatialTimeCurve n y ζ) ⟨i.val + 1, hi⟩) k).im) = v := by
        rw [h_diff_eq, h_mv]
        ext k
        fin_cases k
        all_goals dsimp [v]
        all_goals simp [Complex.mul_im, Complex.mul_re]
        all_goals ring
      change (fun k => -(((Λ₀ • spatialTimeCurve n y ζ) i -
        (Λ₀ • spatialTimeCurve n y ζ) ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone
      rw [h_im_eq]
      have hδ_le_i : δ ≤ margin_i ⟨i, hi⟩ :=
        Finset.inf'_le margin_i (Finset.mem_univ (⟨i, hi⟩ : Idx))
      have h_lt_margin : |ζ.re| < (-s_i) / (|t_i| + 1) := by
        have h1 := lt_of_lt_of_le hζ hδ_le_i
        dsimp [margin_i, t_i] at h1
        rwa [← hs_neg] at h1
      have h_prod_lt : |ζ.re * t_i| < -s_i := by
        have h_den : 0 < |t_i| + 1 := by positivity
        have h1 : |ζ.re| * (|t_i| + 1) < -s_i := (lt_div_iff₀ h_den).mp h_lt_margin
        rw [abs_mul]
        nlinarith [abs_nonneg ζ.re, abs_nonneg t_i]
      refine ⟨hs_pos, ?_⟩
      dsimp [v]
      rw [minkowskiInner_explicit]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h_sp : (-e₁ * t_i * ζ.re) ^ 2 + (-e₂ * t_i * ζ.re) ^ 2 + (-e₃ * t_i * ζ.re) ^ 2 =
          (ζ.re * t_i) ^ 2 := by
        calc (-e₁ * t_i * ζ.re) ^ 2 + (-e₂ * t_i * ζ.re) ^ 2 + (-e₃ * t_i * ζ.re) ^ 2
            = (e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2) * (ζ.re * t_i) ^ 2 := by ring
          _ = 1 * (ζ.re * t_i) ^ 2 := by rw [he_unit]
          _ = (ζ.re * t_i) ^ 2 := one_mul _
      have h_sq_lt : (ζ.re * t_i) ^ 2 < (-s_i) ^ 2 := by
        have h_abs_s : |-s_i| = -s_i := abs_of_pos hs_pos
        exact sq_lt_sq.mpr (h_abs_s.symm ▸ h_prod_lt)
      linarith
    dsimp [extended_tube_n]
    rw [Set.mem_iUnion]
    exact ⟨Λ₀⁻¹, Λ₀ • spatialTimeCurve n y ζ, hw_ft, inv_smul_smul Λ₀ _⟩

private lemma spatialProjection_mem_jost_points
    (n : ℕ) (y : Fin n → Fin 4 → ℝ) (u : Fin 4 → ℝ) (hu0 : u 0 = 0)
    (hu_sep : ∀ (i : Fin n) (hi : i.val + 1 < n), 0 < euclidInner u (y ⟨i.val + 1, hi⟩ - y i)) :
    (fun i μ => if μ = 0 then (0 : ℝ) else y i μ) ∈ jost_points_n n := by
  let x_sp : Fin n → Fin 4 → ℝ := fun i μ => if μ = 0 then 0 else y i μ
  let H : Set (Fin 4 → ℝ) := { w | w 0 = 0 ∧ euclidInner u w < 0 }
  have hH_conv : Convex ℝ H := by
    rintro w₁ ⟨h₁0, h₁u⟩ w₂ ⟨h₂0, h₂u⟩ a b ha hb hab
    refine ⟨by simp [h₁0, h₂0], ?_⟩
    rw [euclidInner_add_right, euclidInner_smul_right, euclidInner_smul_right]
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * euclidInner u w₁ < 0 := mul_neg_of_pos_of_neg ha_pos h₁u
      have h2 : b * euclidInner u w₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb h₂u.le
      linarith
  have h_sub : jost_differences_n n x_sp ⊆ H := by
    rintro w ⟨i, hi, rfl⟩
    refine ⟨by simp [x_sp], ?_⟩
    have h_eq : euclidInner u (x_sp i - x_sp ⟨i.val + 1, hi⟩) =
        -euclidInner u (y ⟨i.val + 1, hi⟩ - y i) := by
      rw [euclidInner_explicit, euclidInner_explicit, hu0]
      simp [x_sp]
      ring
    rw [h_eq]
    exact neg_lt_zero.mpr (hu_sep i hi)
  intro w hw
  obtain ⟨hw0, hwu⟩ := convexHull_min h_sub hH_conv hw
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, euclidInner_zero_right] at hwu
    exact lt_irrefl 0 hwu
  have hw_pos : 0 < euclidInner w w :=
    lt_of_le_of_ne (euclidInner_self_nonneg w)
      (Ne.symm ((euclidInner_self_eq_zero_iff w).not.mpr hw_ne))
  rw [euclidInner_explicit, hw0] at hw_pos
  dsimp [is_spacelike]
  rw [minkowskiInner_explicit, hw0]
  linarith

theorem euclidExtendedTubePermLocality_of_localCommutativity
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ}
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (hloc : LocalCommutativity η W) :
    EuclidExtendedTubePermLocality η (spinor_H_ext R W E) := by
  intro n π α x hx hxπ
  obtain ⟨u₁, hu₁_ne, hu₁_sep⟩ :=
    (wickEmbedN_mem_extended_tube_iff_exists_euclidSep n x).mp hx
  obtain ⟨u₂, hu₂_ne, hu₂_sep⟩ :=
    (wickEmbedN_mem_extended_tube_iff_exists_euclidSep n (x ∘ π)).mp hxπ
  obtain ⟨w₀, hw₀_ne, hw₀_u₁, hw₀_u₂⟩ := exists_euclidInner_eq_zero_pair u₁ u₂
  obtain ⟨U, hU⟩ : ∃ U : SU2, euclidRotApply U 1 w₀ =
      ![Real.sqrt (euclidInner w₀ w₀), 0, 0, 0] :=
    ⟨alignPosTimeSU2 w₀, euclidRotApply_alignPosTimeSU2 w₀⟩
  obtain ⟨y', hy'_def⟩ : ∃ y' : Fin n → Fin 4 → ℝ, y' = euclidRotN n U 1 x := ⟨_, rfl⟩
  let u₁' : Fin 4 → ℝ := euclidRotApply U 1 u₁
  let u₂' : Fin 4 → ℝ := euclidRotApply U 1 u₂
  have hr₀_pos : 0 < Real.sqrt (euclidInner w₀ w₀) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (euclidInner_self_nonneg w₀)
      (Ne.symm ((euclidInner_self_eq_zero_iff w₀).not.mpr hw₀_ne)))
  have hu₁'_ne : u₁' ≠ 0 := by
    intro h0
    dsimp [u₁'] at h0
    have h1 := euclidInner_euclidRotApply U 1 u₁ u₁
    rw [h0, euclidInner_zero_left] at h1
    exact hu₁_ne ((euclidInner_self_eq_zero_iff u₁).mp h1.symm)
  have hu₂'_ne : u₂' ≠ 0 := by
    intro h0
    dsimp [u₂'] at h0
    have h1 := euclidInner_euclidRotApply U 1 u₂ u₂
    rw [h0, euclidInner_zero_left] at h1
    exact hu₂_ne ((euclidInner_self_eq_zero_iff u₂).mp h1.symm)
  have hu₁'0 : u₁' 0 = 0 := by
    have h1 := euclidInner_euclidRotApply U 1 w₀ u₁
    rw [hU, hw₀_u₁, euclidInner_explicit] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hr₀_pos.ne'
  have hu₂'0 : u₂' 0 = 0 := by
    have h1 := euclidInner_euclidRotApply U 1 w₀ u₂
    rw [hU, hw₀_u₂, euclidInner_explicit] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
      add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hr₀_pos.ne'
  have hu₁'_sep : ∀ (i : Fin n) (hi : i.val + 1 < n),
      0 < euclidInner u₁' (y' ⟨i.val + 1, hi⟩ - y' i) := by
    intro i hi
    have hsub : y' ⟨i.val + 1, hi⟩ - y' i = euclidRotApply U 1 (x ⟨i.val + 1, hi⟩ - x i) := by
      rw [hy'_def]
      change (euclidRotOfSU2 U 1).mulVec (x ⟨i.val + 1, hi⟩) -
          (euclidRotOfSU2 U 1).mulVec (x i) = euclidRotLM U 1 (x ⟨i.val + 1, hi⟩ - x i)
      rw [map_sub, euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec]
      rfl
    rw [hsub, euclidInner_euclidRotApply]
    exact hu₁_sep i hi
  have hu₂'_sep : ∀ (i : Fin n) (hi : i.val + 1 < n),
      0 < euclidInner u₂' ((y' ∘ π) ⟨i.val + 1, hi⟩ - (y' ∘ π) i) := by
    intro i hi
    have hsub : (y' ∘ π) ⟨i.val + 1, hi⟩ - (y' ∘ π) i =
        euclidRotApply U 1 ((x ∘ π) ⟨i.val + 1, hi⟩ - (x ∘ π) i) := by
      rw [hy'_def]
      change (euclidRotOfSU2 U 1).mulVec (x (π ⟨i.val + 1, hi⟩)) -
          (euclidRotOfSU2 U 1).mulVec (x (π i)) =
        euclidRotLM U 1 (x (π ⟨i.val + 1, hi⟩) - x (π i))
      rw [map_sub, euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec]
      rfl
    rw [hsub, euclidInner_euclidRotApply]
    exact hu₂_sep i hi
  obtain ⟨δ₁, hδ₁_pos, hZ₁⟩ :=
    spatialTimeCurve_mem_extended_tube_strip n y' u₁' hu₁'_ne hu₁'0 hu₁'_sep
  obtain ⟨δ₂, hδ₂_pos, hZ₂⟩ :=
    spatialTimeCurve_mem_extended_tube_strip n (y' ∘ π) u₂' hu₂'_ne hu₂'0 hu₂'_sep
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let S_strip : Set ℂ := { ζ : ℂ | |ζ.re| < δ }
  have hS_open : IsOpen S_strip :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hS_conv : Convex ℝ S_strip := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab
    change |(a • ζ₁ + b • ζ₂).re| < δ
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have h_tri := abs_add_le (a * ζ₁.re) (b * ζ₂.re)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h_tri
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      have h2 : |ζ₂.re| < δ := hζ₂
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * |ζ₁.re| < a * δ := mul_lt_mul_of_pos_left hζ₁ ha_pos
      have h2 : b * |ζ₂.re| ≤ b * δ := mul_le_mul_of_nonneg_left (le_of_lt hζ₂) hb
      have h_abδ : a * δ + b * δ = δ := by linear_combination δ * hab
      linarith
  have h0_S : (0 : ℂ) ∈ S_strip := by
    change |(0 : ℂ).re| < δ
    simpa using hδ_pos
  have hI_S : Complex.I ∈ S_strip := by
    change |Complex.I.re| < δ
    simpa using hδ_pos
  let x_real : ℝ → Fin n → Fin 4 → ℝ :=
    fun t i μ => if μ = 0 then y' i 0 * t else y' i μ
  have hx_real_cont : Continuous x_real := by
    refine continuous_pi fun i => continuous_pi fun μ => ?_
    fin_cases μ <;> dsimp [x_real]
    · exact continuous_const.mul continuous_id
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have hx0_jost₁ : x_real 0 ∈ jost_points_n n := by
    have h0_eq : x_real 0 = fun i μ => if μ = 0 then (0 : ℝ) else y' i μ := by
      ext i μ; dsimp [x_real]; split_ifs <;> ring
    rw [h0_eq]
    exact spatialProjection_mem_jost_points n y' u₁' hu₁'0 hu₁'_sep
  have hx0_jost₂ : (x_real 0) ∘ π ∈ jost_points_n n := by
    have h0_eq : (x_real 0) ∘ π = fun i μ => if μ = 0 then (0 : ℝ) else (y' ∘ π) i μ := by
      ext i μ; dsimp [x_real]; split_ifs <;> ring
    rw [h0_eq]
    exact spatialProjection_mem_jost_points n (y' ∘ π) u₂' hu₂'0 hu₂'_sep
  have h_real_open : IsOpen { t : ℝ | x_real t ∈ jost_points_n n ∧
      (x_real t) ∘ π ∈ jost_points_n n } :=
    ((isOpen_jost_points_n n).preimage hx_real_cont).inter
      ((isOpen_jost_points_n n).preimage ((permCoordCLE n π).continuous.comp hx_real_cont))
  obtain ⟨δ', hδ'_pos, hδ'_jost⟩ :=
    Metric.isOpen_iff.mp h_real_open 0 ⟨hx0_jost₁, hx0_jost₂⟩
  have hy'_loc : ∀ β : Fin n → ι,
      spinor_H_ext R W E n (β ∘ π) (wickEmbedN n (y' ∘ π)) =
        η ^ permInversions π * spinor_H_ext R W E n β (wickEmbedN n y') := by
    intro β
    let g_diff : ℂ → ℂ := fun ζ =>
      spinor_H_ext R W E n (β ∘ π) (spatialTimeCurve n (y' ∘ π) ζ) -
        η ^ permInversions π * spinor_H_ext R W E n β (spatialTimeCurve n y' ζ)
    have hg_diff : DifferentiableOn ℂ g_diff S_strip := by
      have h1 : DifferentiableOn ℂ
          (fun ζ => spinor_H_ext R W E n (β ∘ π) (spatialTimeCurve n (y' ∘ π) ζ)) S_strip :=
        (spinor_H_ext_analytic R W E h_cov n (β ∘ π)).differentiableOn.comp
          (differentiable_spatialTimeCurve n (y' ∘ π)).differentiableOn
          (fun ζ hζ => hZ₂ ζ (lt_of_lt_of_le hζ (min_le_right _ _)))
      have h2 : DifferentiableOn ℂ
          (fun ζ => spinor_H_ext R W E n β (spatialTimeCurve n y' ζ)) S_strip :=
        (spinor_H_ext_analytic R W E h_cov n β).differentiableOn.comp
          (differentiable_spatialTimeCurve n y').differentiableOn
          (fun ζ hζ => hZ₁ ζ (lt_of_lt_of_le hζ (min_le_left _ _)))
      exact h1.sub (h2.const_mul _)
    have hg_an : AnalyticOnNhd ℂ g_diff S_strip := hg_diff.analyticOnNhd hS_open
    have hg_freq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), g_diff ζ = 0 := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      rcases hV with ⟨O, hO_open, h0O, hOV⟩
      rcases Metric.isOpen_iff.mp hO_open (0 : ℂ) h0O with ⟨r_O, hrO_pos, hrO⟩
      let ε : ℝ := min (δ / 2) (min (δ' / 2) (r_O / 2))
      have hε_pos : 0 < ε :=
        lt_min (half_pos hδ_pos) (lt_min (half_pos hδ'_pos) (half_pos hrO_pos))
      have hε_O : (ε : ℂ) ∈ O := by
        apply hrO
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε_pos]
        exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hrO_pos)
      have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
      have hε_jost : x_real ε ∈ jost_points_n n ∧ (x_real ε) ∘ π ∈ jost_points_n n := by
        apply hδ'_jost
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hε_pos]
        exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ'_pos)
      refine ⟨(ε : ℂ), hOV ⟨hε_O, hε_ne⟩, ?_⟩
      have h_curve_real : spatialTimeCurve n y' (ε : ℂ) = coeReal n (x_real ε) := by
        ext i μ
        fin_cases μ <;> simp [spatialTimeCurve, coeReal, x_real]
      have h_curve_perm : spatialTimeCurve n (y' ∘ π) (ε : ℂ) = coeReal n ((x_real ε) ∘ π) := by
        ext i μ
        fin_cases μ <;> simp [spatialTimeCurve, coeReal, x_real]
      have h_x_inv : ((x_real ε) ∘ π) ∘ (π⁻¹ : Equiv.Perm (Fin n)) = x_real ε := by
        ext i μ
        change x_real ε (π (π⁻¹ i)) μ = x_real ε i μ
        simp
      have h_β_inv : (β ∘ π) ∘ (π⁻¹ : Equiv.Perm (Fin n)) = β := by
        ext i
        change β (π (π⁻¹ i)) = β i
        simp
      have h_jost_eq := spinor_H_ext_perm_eq_on_jost_inter R W E h_cov hloc n π⁻¹
        (β ∘ π) hε_jost.2 (by rw [h_x_inv]; exact hε_jost.1)
      rw [h_β_inv, h_x_inv, permInversions_inv] at h_jost_eq
      dsimp [g_diff]
      rw [h_curve_perm, h_curve_real, h_jost_eq, sub_self]
    have hg_zero := hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      hS_conv.isPreconnected h0_S hg_freq hI_S
    exact sub_eq_zero.mp hg_zero
  have hx_eq : x = euclidRotN n U⁻¹ 1 y' := by
    rw [hy'_def]
    ext i μ
    change x i μ = ((euclidRotOfSU2 U⁻¹ 1).mulVec ((euclidRotOfSU2 U 1).mulVec (x i))) μ
    rw [euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec]
    have h_inv : euclidRotApply U⁻¹ 1 (euclidRotApply U 1 (x i)) = x i := by
      simpa using euclidRotApply_inv_self U 1 (x i)
    rw [h_inv]
  have hxπ_eq : x ∘ π = euclidRotN n U⁻¹ 1 (y' ∘ π) := by
    ext i μ
    exact congrFun (congrFun hx_eq (π i)) μ
  let g_rot : SL2C × SL2C := (su2ToSL2C U⁻¹, su2ToSL2C 1)
  conv_lhs => rw [hxπ_eq, wickEmbedN_euclidRotN]
  conv_rhs => rw [hx_eq, wickEmbedN_euclidRotN]
  rw [spinor_H_ext_complexCovariant R W E h_cov n g_rot (wickEmbedN n (y' ∘ π)) (α ∘ π),
      spinor_H_ext_complexCovariant R W E h_cov n g_rot (wickEmbedN n y') α,
      ← (Equiv.arrowCongr π.symm (Equiv.refl ι)).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  have h_app : (Equiv.arrowCongr π.symm (Equiv.refl ι)) β = β ∘ π := by
    ext i
    change β (π.symm.symm i) = β (π i)
    simp
  rw [h_app]
  have h_prod :
      (∏ i : Fin n, R.σ g_rot ((α ∘ π) i) ((β ∘ π) i)) =
        ∏ j : Fin n, R.σ g_rot (α j) (β j) :=
    Fintype.prod_equiv π
      (fun i => R.σ g_rot ((α ∘ π) i) ((β ∘ π) i))
      (fun j => R.σ g_rot (α j) (β j))
      (fun _ => rfl)
  rw [h_prod, hy'_loc β]
  ring

open Classical in
noncomputable def schwingerFromPermutedTube (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) (η : ℂ) (E : TubeExtension W) : SchwingerFamily ι :=
  fun n α x =>
    if hx : ∃ π : Equiv.Perm (Fin n), wickEmbedN n (x ∘ π) ∈ extended_tube_n n then
      let π := Classical.choose hx
      η ^ permInversions π * spinor_H_ext R W E n (α ∘ π) (wickEmbedN n (x ∘ π))
    else 0

theorem schwingerFromPermutedTube_eq_of_mem_extended_tube_euclid
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (hperm_ext : EuclidExtendedTubePermLocality η (spinor_H_ext R W E))
    {n : ℕ} (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (σ : Equiv.Perm (Fin n))
    (hσ : wickEmbedN n (x ∘ σ) ∈ extended_tube_n n) :
    schwingerFromPermutedTube R W η E n α x =
      η ^ permInversions σ * spinor_H_ext R W E n (α ∘ σ) (wickEmbedN n (x ∘ σ)) := by
  have hx : ∃ π : Equiv.Perm (Fin n), wickEmbedN n (x ∘ π) ∈ extended_tube_n n := ⟨σ, hσ⟩
  simp only [schwingerFromPermutedTube, dite_eq_left hx]
  let π := Classical.choose hx
  have hπ : wickEmbedN n (x ∘ π) ∈ extended_tube_n n := Classical.choose_spec hx
  change η ^ permInversions π * spinor_H_ext R W E n (α ∘ π) (wickEmbedN n (x ∘ π)) = _
  have h_x_comp : (x ∘ π) ∘ (π⁻¹ * σ) = x ∘ σ := by
    ext i μ
    change x (π (π⁻¹ (σ i))) μ = x (σ i) μ
    simp
  have h_a_comp : (α ∘ π) ∘ (π⁻¹ * σ) = α ∘ σ := by
    ext i
    change α (π (π⁻¹ (σ i))) = α (σ i)
    simp
  have h_loc := hperm_ext n (π⁻¹ * σ) (α ∘ π) (x ∘ π) hπ (by rwa [h_x_comp])
  rw [h_a_comp, h_x_comp] at h_loc
  rw [h_loc, ← mul_assoc, os_eta_pow_permInversions_mul hη π⁻¹ σ,
      os_eta_pow_permInversions_inv hη π]
  exact (calc (η ^ permInversions σ * (η ^ permInversions π * η ^ permInversions σ)) *
        spinor_H_ext R W E n (α ∘ π) (wickEmbedN n (x ∘ π))
      = ((η ^ permInversions σ * η ^ permInversions σ) * η ^ permInversions π) *
        spinor_H_ext R W E n (α ∘ π) (wickEmbedN n (x ∘ π)) := by ring
    _ = η ^ permInversions π * spinor_H_ext R W E n (α ∘ π) (wickEmbedN n (x ∘ π)) := by
      rw [os_eta_pow_self_mul hη, one_mul]).symm

theorem schwingerFromPermutedTube_eq_of_mem_extended_tube
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (hperm_ext : ExtendedTubePermLocality η (spinor_H_ext R W E))
    {n : ℕ} (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (σ : Equiv.Perm (Fin n))
    (hσ : wickEmbedN n (x ∘ σ) ∈ extended_tube_n n) :
    schwingerFromPermutedTube R W η E n α x =
      η ^ permInversions σ * spinor_H_ext R W E n (α ∘ σ) (wickEmbedN n (x ∘ σ)) :=
  schwingerFromPermutedTube_eq_of_mem_extended_tube_euclid R W hη E
    hperm_ext.toEuclidExtendedTubePermLocality α x σ hσ

theorem schwingerFromPermutedTube_eq_of_mem_extended_tube_of_localCommutativity
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (hloc : LocalCommutativity η W)
    {n : ℕ} (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (σ : Equiv.Perm (Fin n))
    (hσ : wickEmbedN n (x ∘ σ) ∈ extended_tube_n n) :
    schwingerFromPermutedTube R W η E n α x =
      η ^ permInversions σ * spinor_H_ext R W E n (α ∘ σ) (wickEmbedN n (x ∘ σ)) :=
  schwingerFromPermutedTube_eq_of_mem_extended_tube_euclid R W hη E
    (euclidExtendedTubePermLocality_of_localCommutativity R W E h_cov hloc) α x σ hσ

theorem schwingerFromPermutedTube_eq_schwingerFromTube_on_orderedEuclidN_euclid
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (hperm_ext : EuclidExtendedTubePermLocality η (spinor_H_ext R W E))
    (n : ℕ) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN n) :
    schwingerFromPermutedTube R W η E n α x = schwingerFromTube E n α x := by
  have hx1 : wickEmbedN n (x ∘ (1 : Equiv.Perm (Fin n))) ∈ extended_tube_n n :=
    wickEmbedN_mem_extended_tube_n n hx
  rw [schwingerFromPermutedTube_eq_of_mem_extended_tube_euclid R W hη E hperm_ext α x 1 hx1,
      permInversions_one, pow_zero, one_mul]
  exact spinor_H_ext_eq_on_forward_tube R W E h_cov n α (wickEmbedN_mem_forward_tube_n n hx)

theorem schwingerFromPermutedTube_eq_schwingerFromTube_on_orderedEuclidN
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (hperm_ext : ExtendedTubePermLocality η (spinor_H_ext R W E))
    (n : ℕ) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN n) :
    schwingerFromPermutedTube R W η E n α x = schwingerFromTube E n α x :=
  schwingerFromPermutedTube_eq_schwingerFromTube_on_orderedEuclidN_euclid R W hη E h_cov
    hperm_ext.toEuclidExtendedTubePermLocality n α hx

theorem schwingerFromPermutedTube_eq_schwingerFromTube_on_orderedEuclidN_of_localCommutativity
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (hloc : LocalCommutativity η W)
    (n : ℕ) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN n) :
    schwingerFromPermutedTube R W η E n α x = schwingerFromTube E n α x :=
  schwingerFromPermutedTube_eq_schwingerFromTube_on_orderedEuclidN_euclid R W hη E h_cov
    (euclidExtendedTubePermLocality_of_localCommutativity R W E h_cov hloc) n α hx

theorem schwingerFromPermutedTube_contDiffOn_euclid
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (hperm_ext : EuclidExtendedTubePermLocality η (spinor_H_ext R W E))
    (n : ℕ) (α : Fin n → ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (schwingerFromPermutedTube R W η E n α) (nonCoincidentEuclidN n) := by
  intro x₀ hx₀
  rcases wickEmbedN_mem_permuted_extended_tube_n hx₀ with ⟨σ, hσ₀⟩
  let L : (Fin n → Fin 4 → ℝ) →L[ℝ] (Fin n → Fin 4 → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => wickEmbedN n (x ∘ σ)
        map_add' := fun x y => wickEmbedN_add n (x ∘ σ) (y ∘ σ)
        map_smul' := fun c x => by
          simp only [RingHom.id_apply]
          exact wickEmbedN_smul n c (x ∘ σ) }
  have hLx₀ : L x₀ ∈ extended_tube_n n := hσ₀
  have h_holo : ContDiffOn ℂ (⊤ : ℕ∞) (spinor_H_ext R W E n (α ∘ σ)) (extended_tube_n n) :=
    (spinor_H_ext_analytic R W E h_cov n (α ∘ σ)).contDiffOn (extended_tube_is_open n).uniqueDiffOn
  have h_at : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun x => η ^ permInversions σ * spinor_H_ext R W E n (α ∘ σ) (L x)) x₀ :=
    contDiffAt_const.mul (((h_holo.restrict_scalars ℝ).contDiffAt
      ((extended_tube_is_open n).mem_nhds hLx₀)).comp x₀ L.contDiff.contDiffAt)
  have h_nhds : L ⁻¹' (extended_tube_n n) ∈ 𝓝 x₀ :=
    L.continuous.continuousAt.preimage_mem_nhds ((extended_tube_is_open n).mem_nhds hLx₀)
  have h_ev : schwingerFromPermutedTube R W η E n α =ᶠ[𝓝 x₀]
      fun x => η ^ permInversions σ * spinor_H_ext R W E n (α ∘ σ) (L x) := by
    filter_upwards [h_nhds] with x hx
    exact schwingerFromPermutedTube_eq_of_mem_extended_tube_euclid R W hη E hperm_ext α x σ hx
  exact (h_at.congr_of_eventuallyEq h_ev).contDiffWithinAt

theorem schwingerFromPermutedTube_contDiffOn
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (hperm_ext : ExtendedTubePermLocality η (spinor_H_ext R W E))
    (n : ℕ) (α : Fin n → ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (schwingerFromPermutedTube R W η E n α) (nonCoincidentEuclidN n) :=
  schwingerFromPermutedTube_contDiffOn_euclid R W hη E h_cov
    hperm_ext.toEuclidExtendedTubePermLocality n α

theorem schwingerFromPermutedTube_contDiffOn_of_localCommutativity
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (hloc : LocalCommutativity η W)
    (n : ℕ) (α : Fin n → ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (schwingerFromPermutedTube R W η E n α) (nonCoincidentEuclidN n) :=
  schwingerFromPermutedTube_contDiffOn_euclid R W hη E h_cov
    (euclidExtendedTubePermLocality_of_localCommutativity R W E h_cov hloc) n α

theorem schwingerFromPermutedTube_translation_invariant_euclid
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (htrans : TubeTranslationInvariant E)
    (hperm_ext : EuclidExtendedTubePermLocality η (spinor_H_ext R W E)) :
    FullEuclidTranslationInvariant (schwingerFromPermutedTube R W η E) := by
  intro n α x hx a
  rcases wickEmbedN_mem_permuted_extended_tube_n hx with ⟨σ, hσ⟩
  have h_add : wickEmbedN n ((fun i => x i + a) ∘ σ) =
      fun i => wickEmbedN n (x ∘ σ) i + wickEmbed a := by
    ext i μ
    exact congrFun (wickEmbed_add (x (σ i)) a) μ
  have hσ_shift : wickEmbedN n ((fun i => x i + a) ∘ σ) ∈ extended_tube_n n := by
    rw [h_add]
    dsimp [extended_tube_n] at hσ ⊢
    rw [Set.mem_iUnion] at hσ ⊢
    rcases hσ with ⟨Λ₀, w, hw, hw_eq⟩
    dsimp at hw_eq
    let b : Fin 4 → ℂ := (Λ₀⁻¹.val.val).mulVec (wickEmbed a)
    have hw_shift : (fun i => w i + b) ∈ forward_tube_n n := by
      intro i hi
      have hdiff : (w i + b) - (w ⟨i.val + 1, hi⟩ + b) = w i - w ⟨i.val + 1, hi⟩ := by
        ext μ
        simp
      change (fun k => -(((w i + b) - (w ⟨i.val + 1, hi⟩ + b)) k).im) ∈ forward_light_cone
      rw [hdiff]
      exact hw i hi
    refine ⟨Λ₀, fun i => w i + b, hw_shift, ?_⟩
    ext i μ
    change ((Λ₀.val.val).mulVec (w i + b)) μ = wickEmbedN n (x ∘ σ) i μ + wickEmbed a μ
    have hwi : (Λ₀.val.val).mulVec (w i) = wickEmbedN n (x ∘ σ) i := congrFun hw_eq i
    have hmul : (Λ₀.val.val).mulVec b = wickEmbed a := by
      change (Λ₀.val.val).mulVec ((Λ₀⁻¹.val.val).mulVec (wickEmbed a)) = wickEmbed a
      rw [Matrix.mulVec_mulVec]
      have h1 : Λ₀.val.val * Λ₀⁻¹.val.val = 1 :=
        congrArg (fun M : SpecialSpecialComplexLorentzGroup => M.val.val) (mul_inv_cancel Λ₀)
      rw [h1, Matrix.one_mulVec]
    rw [Matrix.mulVec_add, hwi, hmul, Pi.add_apply]
  have hσ' : wickEmbedN n (x ∘ σ) ∈ extended_tube_n n := hσ
  rw [schwingerFromPermutedTube_eq_of_mem_extended_tube_euclid R W hη E hperm_ext α _ σ hσ_shift,
      schwingerFromPermutedTube_eq_of_mem_extended_tube_euclid R W hη E hperm_ext α x σ hσ',
      h_add, spinor_H_ext_translation_invariant R W E h_cov htrans n (α ∘ σ) hσ' (wickEmbed a)]

theorem schwingerFromPermutedTube_translation_invariant
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (htrans : TubeTranslationInvariant E)
    (hperm_ext : ExtendedTubePermLocality η (spinor_H_ext R W E)) :
    FullEuclidTranslationInvariant (schwingerFromPermutedTube R W η E) :=
  schwingerFromPermutedTube_translation_invariant_euclid R W hη E h_cov htrans
    hperm_ext.toEuclidExtendedTubePermLocality

theorem schwingerFromPermutedTube_translation_invariant_of_localCommutativity
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (htrans : TubeTranslationInvariant E)
    (hloc : LocalCommutativity η W) :
    FullEuclidTranslationInvariant (schwingerFromPermutedTube R W η E) :=
  schwingerFromPermutedTube_translation_invariant_euclid R W hη E h_cov htrans
    (euclidExtendedTubePermLocality_of_localCommutativity R W E h_cov hloc)

theorem schwingerFromPermutedTube_rotCovariant_euclid
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (hperm_ext : EuclidExtendedTubePermLocality η (spinor_H_ext R W E)) :
    FullEuclidRotCovariant R (schwingerFromPermutedTube R W η E) := by
  intro n A B α x hx
  rcases wickEmbedN_mem_permuted_extended_tube_n hx with ⟨σ, hσ⟩
  have hσ' : wickEmbedN n (x ∘ σ) ∈ extended_tube_n n := hσ
  have h_rot_comp : (euclidRotN n A B x) ∘ σ = euclidRotN n A B (x ∘ σ) := rfl
  have hσ_rot : wickEmbedN n ((euclidRotN n A B x) ∘ σ) ∈ extended_tube_n n := by
    rw [h_rot_comp, wickEmbedN_euclidRotN]
    exact (extended_tube_n_smul_iff n (spinorPhi (su2ToSL2C A, su2ToSL2C B)) _).mpr hσ'
  rw [schwingerFromPermutedTube_eq_of_mem_extended_tube_euclid R W hη E hperm_ext α _ σ hσ_rot,
      h_rot_comp, wickEmbedN_euclidRotN,
      spinor_H_ext_complexCovariant R W E h_cov n (su2ToSL2C A, su2ToSL2C B) _ (α ∘ σ),
      ← (Equiv.arrowCongr σ.symm (Equiv.refl ι)).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  have h_app : (Equiv.arrowCongr σ.symm (Equiv.refl ι)) β = β ∘ σ := by
    ext i
    change β (σ.symm.symm i) = β (σ i)
    simp
  rw [h_app]
  have h_prod :
      (∏ i : Fin n, R.σ (su2ToSL2C A, su2ToSL2C B) ((α ∘ σ) i) ((β ∘ σ) i)) =
        ∏ j : Fin n, R.σ (su2ToSL2C A, su2ToSL2C B) (α j) (β j) :=
    Fintype.prod_equiv σ
      (fun i => R.σ (su2ToSL2C A, su2ToSL2C B) ((α ∘ σ) i) ((β ∘ σ) i))
      (fun j => R.σ (su2ToSL2C A, su2ToSL2C B) (α j) (β j))
      (fun _ => rfl)
  rw [h_prod, ← mul_assoc,
      mul_comm (η ^ permInversions σ)
        (∏ j : Fin n, R.σ (su2ToSL2C A, su2ToSL2C B) (α j) (β j)),
      mul_assoc,
      ← schwingerFromPermutedTube_eq_of_mem_extended_tube_euclid R W hη E hperm_ext β x σ hσ']

theorem schwingerFromPermutedTube_rotCovariant
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (hperm_ext : ExtendedTubePermLocality η (spinor_H_ext R W E)) :
    FullEuclidRotCovariant R (schwingerFromPermutedTube R W η E) :=
  schwingerFromPermutedTube_rotCovariant_euclid R W hη E h_cov
    hperm_ext.toEuclidExtendedTubePermLocality

theorem schwingerFromPermutedTube_rotCovariant_of_localCommutativity
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (hloc : LocalCommutativity η W) :
    FullEuclidRotCovariant R (schwingerFromPermutedTube R W η E) :=
  schwingerFromPermutedTube_rotCovariant_euclid R W hη E h_cov
    (euclidExtendedTubePermLocality_of_localCommutativity R W E h_cov hloc)

theorem schwingerFromPermutedTube_permutation_euclid
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (hperm_ext : EuclidExtendedTubePermLocality η (spinor_H_ext R W E)) :
    OSPermutationSymmetry η (schwingerFromPermutedTube R W η E) := by
  intro n π α x hx
  rcases wickEmbedN_mem_permuted_extended_tube_n (nonCoincidentEuclidN_comp_perm hx π) with
    ⟨σ, hσ⟩
  let τ : Equiv.Perm (Fin n) := π * σ
  have hσ' : wickEmbedN n ((x ∘ π) ∘ σ) ∈ extended_tube_n n := hσ
  have h_x_comp : (x ∘ π) ∘ σ = x ∘ τ := rfl
  have h_a_comp : (α ∘ π) ∘ σ = α ∘ τ := rfl
  have hτ : wickEmbedN n (x ∘ τ) ∈ extended_tube_n n := hσ'
  rw [schwingerFromPermutedTube_eq_of_mem_extended_tube_euclid
        R W hη E hperm_ext (α ∘ π) (x ∘ π) σ hσ',
      schwingerFromPermutedTube_eq_of_mem_extended_tube_euclid R W hη E hperm_ext α x τ hτ,
      h_a_comp, h_x_comp, ← mul_assoc, os_eta_pow_permInversions_mul hη π σ,
      ← mul_assoc (η ^ permInversions π), os_eta_pow_self_mul hη, one_mul]

theorem schwingerFromPermutedTube_permutation
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (hperm_ext : ExtendedTubePermLocality η (spinor_H_ext R W E)) :
    OSPermutationSymmetry η (schwingerFromPermutedTube R W η E) :=
  schwingerFromPermutedTube_permutation_euclid R W hη E
    hperm_ext.toEuclidExtendedTubePermLocality

theorem schwingerFromPermutedTube_permutation_of_localCommutativity
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (hloc : LocalCommutativity η W) :
    OSPermutationSymmetry η (schwingerFromPermutedTube R W η E) :=
  schwingerFromPermutedTube_permutation_euclid R W hη E
    (euclidExtendedTubePermLocality_of_localCommutativity R W E h_cov hloc)

theorem schwingerFromPermutedTube_fullEuclidOSAxioms_euclid
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (W : WightmanFamily ι)
    {η : ℂ} (hη : η = 1 ∨ η = -1) (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (htrans : TubeTranslationInvariant E)
    (hherm : TubeWickHermiticity S E)
    (hpos : OSReflectionPositive S (schwingerFromTube E))
    (hperm_ext : EuclidExtendedTubePermLocality η (spinor_H_ext R W E)) :
    FullEuclidOSAxioms R S η (schwingerFromPermutedTube R W η E) :=
  let h_ord : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n →
      schwingerFromPermutedTube R W η E n α x = schwingerFromTube E n α x :=
    fun n α _ hx =>
      schwingerFromPermutedTube_eq_schwingerFromTube_on_orderedEuclidN_euclid
        R W hη E h_cov hperm_ext n α hx
  { os0_smooth := schwingerFromPermutedTube_contDiffOn_euclid R W hη E h_cov hperm_ext
    os1_translation :=
      schwingerFromPermutedTube_translation_invariant_euclid R W hη E h_cov htrans hperm_ext
    os1_rotation := schwingerFromPermutedTube_rotCovariant_euclid R W hη E h_cov hperm_ext
    os2_hermiticity :=
      (osHermiticity_congr_of_eq_on_orderedEuclidN S h_ord).mpr
        (schwingerFromTube_os_hermiticity S E hherm)
    os2_positivity :=
      (osReflectionPositive_congr_of_eq_on_orderedEuclidN S h_ord).mpr hpos
    os3_permutation := schwingerFromPermutedTube_permutation_euclid R W hη E hperm_ext }

theorem schwingerFromPermutedTube_fullEuclidOSAxioms
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (W : WightmanFamily ι)
    {η : ℂ} (hη : η = 1 ∨ η = -1) (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (htrans : TubeTranslationInvariant E)
    (hherm : TubeWickHermiticity S E)
    (hpos : OSReflectionPositive S (schwingerFromTube E))
    (hperm_ext : ExtendedTubePermLocality η (spinor_H_ext R W E)) :
    FullEuclidOSAxioms R S η (schwingerFromPermutedTube R W η E) :=
  schwingerFromPermutedTube_fullEuclidOSAxioms_euclid R S W hη E h_cov htrans hherm hpos
    hperm_ext.toEuclidExtendedTubePermLocality

theorem schwingerFromPermutedTube_fullEuclidOSAxioms_of_localCommutativity
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (W : WightmanFamily ι)
    {η : ℂ} (hη : η = 1 ∨ η = -1) (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (htrans : TubeTranslationInvariant E)
    (hherm : TubeWickHermiticity S E)
    (hpos : OSReflectionPositive S (schwingerFromTube E))
    (hloc : LocalCommutativity η W) :
    FullEuclidOSAxioms R S η (schwingerFromPermutedTube R W η E) :=
  schwingerFromPermutedTube_fullEuclidOSAxioms_euclid R S W hη E h_cov htrans hherm hpos
    (euclidExtendedTubePermLocality_of_localCommutativity R W E h_cov hloc)

omit [Fintype ι] [DecidableEq ι] in
theorem minkowskiInner_nonneg_of_mem_closure {q v : Fin 4 → ℝ}
    (hq : q ∈ closure forward_light_cone) (hv : v ∈ closure forward_light_cone) :
    0 ≤ minkowskiInner q v := by
  have hq' := closure_forward_light_cone_subset hq
  have hv' := closure_forward_light_cone_subset hv
  have hq0 : 0 ≤ q 0 := hq'.1
  have hv0 : 0 ≤ v 0 := hv'.1
  have hq_m : 0 ≤ minkowskiInner q q := hq'.2
  have hv_m : 0 ≤ minkowskiInner v v := hv'.2
  rw [minkowskiInner_explicit] at hq_m hv_m ⊢
  have h_cs :
      (q 1 * v 1 + q 2 * v 2 + q 3 * v 3) ^ 2 ≤
        ((q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2) * ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) := by
    nlinarith [sq_nonneg (q 1 * v 2 - q 2 * v 1),
      sq_nonneg (q 1 * v 3 - q 3 * v 1), sq_nonneg (q 2 * v 3 - q 3 * v 2)]
  have h_prod :
      ((q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2) * ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) ≤
        (q 0 * v 0) ^ 2 := by
    have hq_sp : (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 ≤ (q 0) ^ 2 := by nlinarith
    have hv_sp : (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 ≤ (v 0) ^ 2 := by nlinarith
    have h_nn : 0 ≤ (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 := by positivity
    have h_step := mul_le_mul hq_sp hv_sp (by positivity) (sq_nonneg (q 0))
    have h_sq_mul : (q 0) ^ 2 * (v 0) ^ 2 = (q 0 * v 0) ^ 2 := by ring
    linarith [h_sq_mul]
  have h_qv0 : 0 ≤ q 0 * v 0 := mul_nonneg hq0 hv0
  nlinarith [sq_nonneg (q 0 * v 0 + (q 1 * v 1 + q 2 * v 2 + q 3 * v 3))]

def closed_forward_tube_n (n : ℕ) : Set (Fin n → Fin 4 → ℂ) :=
  { z | ∀ (i : Fin n) (hi : i.val + 1 < n), diff_im n z i hi ∈ closure forward_light_cone }

theorem forward_tube_n_subset_closed_forward_tube_n (n : ℕ) :
    forward_tube_n n ⊆ closed_forward_tube_n n :=
  fun z hz i hi => subset_closure (diff_im_mem_forward_cone n z hz i hi)

theorem coeReal_mem_closed_forward_tube_n (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    coeReal n x ∈ closed_forward_tube_n n := by
  intro i hi
  have h0 : diff_im n (coeReal n x) i hi = 0 := by
    ext k
    simp [diff_im, diff_z, coeReal]
  rw [h0]
  exact zero_mem_closure_forward_light_cone

theorem smul_mem_closure_forward_light_cone {v : Fin 4 → ℝ}
    (hv : v ∈ closure forward_light_cone) {t : ℝ} (ht : 0 ≤ t) :
    t • v ∈ closure forward_light_cone := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_smul]
    exact zero_mem_closure_forward_light_cone
  · rw [Metric.mem_closure_iff] at hv ⊢
    intro ε hε
    rcases hv (ε / t) (div_pos hε ht_pos) with ⟨u, hu_mem, hu_dist⟩
    refine ⟨t • u, ?_, ?_⟩
    · dsimp [forward_light_cone] at hu_mem ⊢
      rw [minkowskiInner_explicit] at hu_mem ⊢
      simp only [Pi.smul_apply, smul_eq_mul]
      refine ⟨mul_pos ht_pos hu_mem.1, ?_⟩
      have h_scale :
          t * u 0 * (t * u 0) - t * u 1 * (t * u 1) -
            t * u 2 * (t * u 2) - t * u 3 * (t * u 3) =
          t ^ 2 * (u 0 * u 0 - u 1 * u 1 - u 2 * u 2 - u 3 * u 3) := by ring
      rw [h_scale]
      exact mul_pos (sq_pos_of_pos ht_pos) hu_mem.2
    · rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      rw [dist_eq_norm] at hu_dist
      exact (mul_lt_mul_of_pos_left hu_dist ht_pos).trans_eq (mul_div_cancel₀ ε ht_pos.ne')

theorem tubeBoundaryLine_mem_closed_forward_tube_n (n : ℕ) (x : Fin n → Fin 4 → ℝ)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone) {t : ℝ} (ht : 0 ≤ t) :
    tubeBoundaryLine n x v t ∈ closed_forward_tube_n n := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have h0 : tubeBoundaryLine n x v 0 = coeReal n x := by
      ext i k
      simp [tubeBoundaryLine, coeReal]
    rw [h0]
    exact coeReal_mem_closed_forward_tube_n n x
  · exact forward_tube_n_subset_closed_forward_tube_n n
      (tubeBoundaryLine_mem_forward_tube n x v hv ht_pos)

theorem totalConePairing_nonneg_of_closed_forward_tube_n (n : ℕ)
    {p : Fin n → Fin 4 → ℝ} (hp : p ∈ forwardConeSpectralRegion n)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ closed_forward_tube_n n) :
    0 ≤ totalConePairing n p z := by
  dsimp [totalConePairing]
  refine Finset.sum_nonneg (fun i _ => ?_)
  split_ifs with hi
  · exact minkowskiInner_nonneg_of_mem_closure (hp.2 i) (hz i hi)
  · exact le_rfl

theorem vladimirov_kernel_norm_le_one_of_closed_forward_tube_n (n : ℕ)
    {p : Fin n → Fin 4 → ℝ} (hp : p ∈ forwardConeSpectralRegion n)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ closed_forward_tube_n n) :
    ‖vladimirov_kernel n z p‖ ≤ 1 := by
  rw [vladimirov_kernel_norm, sum_minkowskiInner_im_eq_neg_totalConePairing n p z hp.1]
  have h_pair := totalConePairing_nonneg_of_closed_forward_tube_n n hp hz
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem norm_minkowskiFourier_le_seminorm (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    ‖minkowskiFourier f p‖ ≤
      SchwartzMap.seminorm ℂ 0 0 (minkowskiFourierSchwartzCLM n f) := by
  rw [minkowskiFourier_eq_minkowskiFourierSchwartzCLM n f p]
  exact SchwartzMap.norm_le_seminorm ℂ (minkowskiFourierSchwartzCLM n f)
    (momentumToEuclidCLMN n p)

theorem continuous_minkowskiFourier (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    Continuous (fun p : Fin n → Fin 4 → ℝ => minkowskiFourier f p) := by
  have h_eq : (fun p : Fin n → Fin 4 → ℝ => minkowskiFourier f p) =
      fun p => (minkowskiFourierSchwartzCLM n f) (momentumToEuclidCLMN n p) := by
    ext p
    exact minkowskiFourier_eq_minkowskiFourierSchwartzCLM n f p
  rw [h_eq]
  exact (minkowskiFourierSchwartzCLM n f).continuous.comp (momentumToEuclidCLMN n).continuous

theorem sum_k_minkowskiInner_le_zero_of_forwardConeSpectralRegion (n : ℕ)
    {p : Fin n → Fin 4 → ℝ} (hp : p ∈ forwardConeSpectralRegion n)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone) :
    ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v ≤ 0 := by
  have h_sum0 : (∑ k : Fin n, minkowskiInner (p k) v) = 0 := by
    rw [← minkowskiInner_sum_left, hp.1, minkowskiInner_zero_left]
  rw [sum_k_mul_eq_neg_sum_partial n (fun k => minkowskiInner (p k) v) h_sum0]
  have h_nonneg : 0 ≤ ∑ j : Fin n,
      (∑ k ∈ Finset.univ.filter (fun k => k ≤ j), minkowskiInner (p k) v) := by
    refine Finset.sum_nonneg (fun j _ => ?_)
    have h_q : (∑ k ∈ Finset.univ.filter (fun k => k ≤ j), minkowskiInner (p k) v) =
        minkowskiInner (partial_sum_p n p j) v := by
      dsimp [partial_sum_p]
      rw [minkowskiInner_sum_left]
    rw [h_q]
    exact minkowskiInner_nonneg_of_mem_closure (hp.2 j) (subset_closure hv)
  linarith

noncomputable def partialSumEnergy (n : ℕ) (p : Fin n → Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin n, if i.val + 1 < n then (partial_sum_p n p i) 0 else 0

theorem partialSumEnergy_nonneg (n : ℕ) {p : Fin n → Fin 4 → ℝ}
    (hp : p ∈ forwardConeSpectralRegion n) :
    0 ≤ partialSumEnergy n p := by
  dsimp [partialSumEnergy]
  refine Finset.sum_nonneg (fun i _ => ?_)
  split_ifs with hi
  · exact (closure_forward_light_cone_subset (hp.2 i)).1
  · exact le_rfl

theorem totalConePairing_ge_mul_partialSumEnergy (n : ℕ)
    {p : Fin n → Fin 4 → ℝ} (hp : p ∈ forwardConeSpectralRegion n)
    {z : Fin n → Fin 4 → ℂ} {c : ℝ}
    (hc : ∀ (i : Fin n) (hi : i.val + 1 < n), c ≤ coneGap (diff_im n z i hi)) :
    c * partialSumEnergy n p ≤ totalConePairing n p z := by
  dsimp [partialSumEnergy, totalConePairing]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  split_ifs with hi
  · have hq0 : 0 ≤ (partial_sum_p n p i) 0 := (closure_forward_light_cone_subset (hp.2 i)).1
    exact (mul_le_mul_of_nonneg_right (hc i hi) hq0).trans
      (minkowskiInner_ge_coneGap_closure (diff_im n z i hi) (partial_sum_p n p i) (hp.2 i))
  · simp

theorem abs_coord_le_zero_of_mem_closure_forward_light_cone {q : Fin 4 → ℝ}
    (hq : q ∈ closure forward_light_cone) (μ : Fin 4) :
    |q μ| ≤ q 0 := by
  have hq' := closure_forward_light_cone_subset hq
  have hq0 : 0 ≤ q 0 := hq'.1
  have hq_m : 0 ≤ minkowskiInner q q := hq'.2
  rw [minkowskiInner_explicit] at hq_m
  fin_cases μ
  · dsimp
    exact (abs_of_nonneg hq0).le
  · dsimp
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]
  · dsimp
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (q 1), sq_nonneg (q 3)]
  · dsimp
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]

theorem partial_sum_p_term_le_partialSumEnergy (n : ℕ)
    {p : Fin n → Fin 4 → ℝ} (hp : p ∈ forwardConeSpectralRegion n)
    (i : Fin n) (hi : i.val + 1 < n) :
    (partial_sum_p n p i) 0 ≤ partialSumEnergy n p := by
  dsimp [partialSumEnergy]
  have h_le : (if i.val + 1 < n then (partial_sum_p n p i) 0 else 0) ≤
      ∑ j : Fin n, if j.val + 1 < n then (partial_sum_p n p j) 0 else 0 := by
    refine Finset.single_le_sum
      (f := fun j : Fin n => if j.val + 1 < n then (partial_sum_p n p j) 0 else 0)
      (fun j _ => ?_) (Finset.mem_univ i)
    split_ifs
    · exact (closure_forward_light_cone_subset (hp.2 j)).1
    · exact le_rfl
  rwa [ite_eq_left hi] at h_le

theorem abs_coord_le_two_mul_partialSumEnergy {n : ℕ} (hn : 2 ≤ n)
    {p : Fin n → Fin 4 → ℝ} (hp : p ∈ forwardConeSpectralRegion n)
    (k : Fin n) (μ : Fin 4) :
    |p k μ| ≤ 2 * partialSumEnergy n p := by
  have hS_nn : 0 ≤ partialSumEnergy n p := partialSumEnergy_nonneg n hp
  by_cases hk0 : k.val = 0
  · have hk_lt : k.val + 1 < n := by omega
    have h_eq : partial_sum_p n p k = p k := by
      dsimp [partial_sum_p]
      have h_filt : Finset.univ.filter (· ≤ k) = {k} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hr
          exact Fin.ext (by have := Fin.le_def.mp hr; omega)
        · rintro rfl
          exact le_rfl
      rw [h_filt, Finset.sum_singleton]
    have hpk : partial_sum_p n p k ∈ closure forward_light_cone := hp.2 k
    have h1 : |p k μ| ≤ (partial_sum_p n p k) 0 := by
      rw [← h_eq]
      exact abs_coord_le_zero_of_mem_closure_forward_light_cone hpk μ
    have h2 := partial_sum_p_term_le_partialSumEnergy n hp k hk_lt
    linarith
  · let k' : Fin n := ⟨k.val - 1, by omega⟩
    have hk'_val : k'.val = k.val - 1 := rfl
    have hk'_lt : k'.val + 1 < n := by
      rw [hk'_val]
      exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0) |>.trans_lt k.isLt
    have h_diff : p k = partial_sum_p n p k - partial_sum_p n p k' := by
      dsimp [partial_sum_p]
      have h_ins : Finset.univ.filter (· ≤ k) =
          Insert.insert k (Finset.univ.filter (· ≤ k')) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hr
          have hr' : r.val ≤ k.val := Fin.le_def.mp hr
          rcases eq_or_lt_of_le hr' with h_eq | h_lt
          · exact Or.inl (Fin.ext h_eq)
          · exact Or.inr (Fin.le_def.mpr (by rw [hk'_val]; omega))
        · rintro (rfl | hr)
          · exact le_rfl
          · have hr' : r.val ≤ k.val - 1 := by
              rw [← hk'_val]
              exact Fin.le_def.mp hr
            exact Fin.le_def.mpr (by omega)
      have hk_not : k ∉ Finset.univ.filter (· ≤ k') := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, hk'_val]
        omega
      rw [h_ins, Finset.sum_insert hk_not, add_sub_cancel_right]
    by_cases hk_last : k.val + 1 < n
    · have hpk : partial_sum_p n p k ∈ closure forward_light_cone := hp.2 k
      have hpk' : partial_sum_p n p k' ∈ closure forward_light_cone := hp.2 k'
      have h1 := abs_coord_le_zero_of_mem_closure_forward_light_cone hpk μ
      have h2 := abs_coord_le_zero_of_mem_closure_forward_light_cone hpk' μ
      have h3 := partial_sum_p_term_le_partialSumEnergy n hp k hk_last
      have h4 := partial_sum_p_term_le_partialSumEnergy n hp k' hk'_lt
      have h_tri : |p k μ| ≤ |partial_sum_p n p k μ| + |partial_sum_p n p k' μ| := by
        rw [congr_fun h_diff μ, Pi.sub_apply]
        exact abs_sub _ _
      linarith
    · have h_top : partial_sum_p n p k = 0 := by
        dsimp [partial_sum_p]
        have h_all : Finset.univ.filter (· ≤ k) = Finset.univ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
          omega
        rw [h_all, hp.1]
      have h_neg : p k μ = - partial_sum_p n p k' μ := by
        rw [congr_fun h_diff μ, h_top, Pi.sub_apply, Pi.zero_apply, zero_sub]
      rw [h_neg, abs_neg]
      have hpk' : partial_sum_p n p k' ∈ closure forward_light_cone := hp.2 k'
      have h2 := abs_coord_le_zero_of_mem_closure_forward_light_cone hpk' μ
      have h4 := partial_sum_p_term_le_partialSumEnergy n hp k' hk'_lt
      linarith

theorem norm_vladimirov_phase_z_basis_le {n : ℕ} (hn : 2 ≤ n)
    {p : Fin n → Fin 4 → ℝ} (hp : p ∈ forwardConeSpectralRegion n)
    (idx : Fin n × Fin 4) :
    ‖vladimirov_phase_z_CLM n p (vladimirov_basis n idx)‖ ≤ 2 * partialSumEnergy n p := by
  change ‖-Complex.I * ∑ k : Fin n,
      minkowskiInnerC (fun μ => (p k μ : ℂ)) (vladimirov_basis n idx k)‖ ≤
    2 * partialSumEnergy n p
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  have h_sum : (∑ k : Fin n,
      minkowskiInnerC (fun μ => (p k μ : ℂ)) (vladimirov_basis n idx k)) =
      minkowskiInnerC (fun μ => (p idx.1 μ : ℂ)) (vladimirov_basis n idx idx.1) := by
    refine Finset.sum_eq_single idx.1 (fun k _ hk => ?_)
      (fun h => False.elim (h (Finset.mem_univ _)))
    have h0 : vladimirov_basis n idx k = 0 := by
      ext μ
      simp [vladimirov_basis, hk]
    rw [h0]
    simp [minkowskiInnerC]
  rw [h_sum]
  rcases idx with ⟨k, μ⟩
  have h_norm :
      ‖minkowskiInnerC (fun ν => (p k ν : ℂ)) (vladimirov_basis n (k, μ) k)‖ = |p k μ| := by
    fin_cases μ <;>
      simp [minkowskiInnerC, vladimirov_basis, Complex.norm_real, Real.norm_eq_abs]
  rw [h_norm]
  exact abs_coord_le_two_mul_partialSumEnergy hn hp k μ

theorem norm_vladimirov_phase_z_le {n : ℕ} (hn : 2 ≤ n)
    {p : Fin n → Fin 4 → ℝ} (hp : p ∈ forwardConeSpectralRegion n)
    (y : Fin n → Fin 4 → ℂ) :
    ‖vladimirov_phase_z_CLM n p y‖ ≤ (8 * (n : ℝ)) * partialSumEnergy n p * ‖y‖ := by
  rw [vladimirov_phase_basis_expansion n p y]
  refine (norm_sum_le Finset.univ _).trans ?_
  have h_term : ∀ idx : Fin n × Fin 4,
      ‖y idx.1 idx.2 * vladimirov_phase_z_CLM n p (vladimirov_basis n idx)‖ ≤
        2 * partialSumEnergy n p * ‖y‖ := by
    intro idx
    rw [norm_mul]
    have hy1 : ‖y idx.1 idx.2‖ ≤ ‖y idx.1‖ := norm_le_pi_norm (y idx.1) idx.2
    have hy2 : ‖y idx.1‖ ≤ ‖y‖ := norm_le_pi_norm y idx.1
    have hy : ‖y idx.1 idx.2‖ ≤ ‖y‖ := hy1.trans hy2
    have hp_b := norm_vladimirov_phase_z_basis_le hn hp idx
    have hS_nn : 0 ≤ 2 * partialSumEnergy n p := by
      linarith [partialSumEnergy_nonneg n hp]
    calc ‖y idx.1 idx.2‖ * ‖vladimirov_phase_z_CLM n p (vladimirov_basis n idx)‖
        ≤ ‖y‖ * (2 * partialSumEnergy n p) :=
          mul_le_mul hy hp_b (norm_nonneg _) (norm_nonneg y)
      _ = 2 * partialSumEnergy n p * ‖y‖ := mul_comm _ _
  calc ∑ idx : Fin n × Fin 4,
        ‖y idx.1 idx.2 * vladimirov_phase_z_CLM n p (vladimirov_basis n idx)‖
      ≤ ∑ _idx : Fin n × Fin 4, (2 * partialSumEnergy n p * ‖y‖) :=
        Finset.sum_le_sum (fun idx _ => h_term idx)
    _ = ((Fintype.card (Fin n × Fin 4) : ℕ) : ℝ) * (2 * partialSumEnergy n p * ‖y‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (8 * (n : ℝ)) * partialSumEnergy n p * ‖y‖ := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        push_cast
        ring

theorem eq_zero_of_continuous_of_schwartz_integral_eq_zero (n : ℕ)
    {g : (Fin n → Fin 4 → ℝ) → ℂ} (hg : Continuous g)
    (h_int : ∀ f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      (∫ x : Fin n → Fin 4 → ℝ, g x * f x) = 0) :
    ∀ x : Fin n → Fin 4 → ℝ, g x = 0 := by
  have hg_loc : LocallyIntegrableOn g Set.univ volume :=
    hg.continuousOn.locallyIntegrableOn isOpen_univ.measurableSet
  have h_ae : ∀ᵐ x ∂volume, x ∈ (Set.univ : Set (Fin n → Fin 4 → ℝ)) → g x = 0 := by
    refine isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg_loc ?_
    intro ψ hψ_diff hψ_comp _hψ_supp
    let f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
      (hψ_comp.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hψ_diff)
    have h_eq : (∫ x, ψ x • g x) = ∫ x, g x * f x := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      change ψ x • g x = g x * (ψ x : ℂ)
      rw [Complex.real_smul, mul_comm]
    rw [h_eq]
    exact h_int f
  have h_ae' : g =ᶠ[ae volume] 0 := by
    filter_upwards [h_ae] with x hx
    exact hx (Set.mem_univ x)
  exact congr_fun ( Continuous.ae_eq_iff_eq volume hg continuous_const |>.mp h_ae' )

theorem eq_zero_on_upperHalfPlane_of_real_zero
    {g : ℂ → ℂ}
    (hg_cont : ContinuousOn g {w : ℂ | 0 ≤ w.im})
    (hg_ana : AnalyticOn ℂ g Analysis.upperHalfPlane)
    (hg_real : ∀ t : ℝ, g (t : ℂ) = 0) :
    ∀ w : ℂ, 0 ≤ w.im → g w = 0 := by
  let f : ℂ → ℂ := fun w => if 0 ≤ w.im then g w else 0
  have h_slit : Analysis.slitDomain (Set.univ : Set ℝ) = Set.univ := by
    ext w
    simp [Analysis.slitDomain]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro w₀
    by_cases hw_pos : 0 < w₀.im
    · have h_mem : {w : ℂ | 0 < w.im} ∈ 𝓝 w₀ :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw_pos
      have h_sub : {w : ℂ | 0 < w.im} ⊆ {w : ℂ | 0 ≤ w.im} :=
        fun w (hw : 0 < w.im) => (le_of_lt hw : 0 ≤ w.im)
      have h_eq : f =ᶠ[𝓝 w₀] g := by
        filter_upwards [h_mem] with w hw
        exact ite_eq_left (le_of_lt hw)
      exact (hg_cont.continuousAt (Filter.mem_of_superset h_mem h_sub)).congr h_eq.symm
    · by_cases hw_neg : w₀.im < 0
      · have h_mem : {w : ℂ | w.im < 0} ∈ 𝓝 w₀ :=
          (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hw_neg
        have h_eq : f =ᶠ[𝓝 w₀] (fun _ => (0 : ℂ)) := by
          filter_upwards [h_mem] with w hw
          exact ite_eq_right (not_le_of_gt hw)
        exact continuousAt_const.congr h_eq.symm
      · have hw0 : w₀.im = 0 := le_antisymm (not_lt.mp hw_pos) (not_lt.mp hw_neg)
        have hw₀_re : ((w₀.re : ℝ) : ℂ) = w₀ := by
          apply Complex.ext <;> simp [hw0]
        have h_zero_w₀ : g w₀ = 0 := by
          rw [← hw₀_re]
          exact hg_real w₀.re
        have hf_w₀ : f w₀ = 0 := by
          dsimp [f]
          rw [ite_eq_left (le_of_eq hw0.symm), h_zero_w₀]
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hw₀_nn : 0 ≤ w₀.im := by linarith
        have hg_within := Metric.continuousWithinAt_iff.mp
          (hg_cont w₀ hw₀_nn) ε hε
        rcases hg_within with ⟨δ, hδ_pos, hδ⟩
        refine ⟨δ, hδ_pos, fun w hw_dist => ?_⟩
        rw [hf_w₀]
        dsimp [f]
        split_ifs with hw_im
        · have h_step := hδ hw_im hw_dist
          rwa [h_zero_w₀] at h_step
        · simpa using hε
  have hf_ana_pos : AnalyticOn ℂ f Analysis.upperHalfPlane :=
    hg_ana.congr (fun _ hw => ite_eq_left (le_of_lt hw))
  have hf_ana_neg : AnalyticOn ℂ f Analysis.lowerHalfPlane := by
    have h_open_lhp : IsOpen Analysis.lowerHalfPlane :=
      isOpen_lt Complex.continuous_im continuous_const
    refine DifferentiableOn.analyticOn ?_ h_open_lhp
    exact (differentiableOn_const (0 : ℂ)).congr
      (fun w hw => ite_eq_right (not_le_of_gt hw))
  have hf_ana_univ : AnalyticOnNhd ℂ f Set.univ := by
    have h_on : AnalyticOn ℂ f (Analysis.slitDomain (Set.univ : Set ℝ)) :=
      Analysis.eow_1d_continuous Set.univ isOpen_univ f
        hf_cont.continuousOn hf_ana_pos hf_ana_neg
    rw [h_slit] at h_on
    exact isOpen_univ.analyticOn_iff_analyticOnNhd.mp h_on
  have hf_ev_zero : f =ᶠ[𝓝 (-Complex.I)] 0 := by
    have h_mem : Analysis.lowerHalfPlane ∈ 𝓝 (-Complex.I) :=
      (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by simp)
    filter_upwards [h_mem] with w hw
    exact ite_eq_right (not_le_of_gt hw)
  have hf_all_zero : Set.EqOn f 0 Set.univ :=
    hf_ana_univ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (-Complex.I)) hf_ev_zero
  intro w hw
  have h_eval : f w = 0 := hf_all_zero (Set.mem_univ w)
  dsimp [f] at h_eval
  rwa [ite_eq_left hw] at h_eval

structure ForwardConeSpectralMeasureFamily (ι : Type*) where
  A : ℕ → Type
  instMeas : ∀ n : ℕ, MeasurableSpace (A n)
  μ : ∀ n : ℕ, @MeasureTheory.Measure (A n) (instMeas n)
  instSFinite : ∀ n : ℕ, @MeasureTheory.SFinite (A n) (instMeas n) (μ n)
  ρ : ∀ n : ℕ, (Fin n → ι) → A n → ℂ
  integrable_ρ : ∀ (n : ℕ) (α : Fin n → ι),
    @MeasureTheory.Integrable _ _ _ _ (instMeas n) (ρ n α) (μ n)
  p : ∀ n : ℕ, (Fin n → ι) → A n → Fin n → Fin 4 → ℝ
  measurable_p : ∀ (n : ℕ) (α : Fin n → ι),
    @Measurable (A n) (Fin n → Fin 4 → ℝ) (instMeas n) _ (p n α)
  mem_forwardCone : ∀ (n : ℕ) (α : Fin n → ι) (a : A n),
    p n α a ∈ forwardConeSpectralRegion n


end

end QFT
