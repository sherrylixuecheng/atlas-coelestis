import QFT.Wightman.BHW
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.LinearMapCompletion
import QFT.OS.Reconstruction.SpectralDecomposition

namespace QFT
open Geometry Geometry.PolarDecomposition MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Geometry.MatrixAnalysis

namespace ForwardConeOSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

def osData (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    OSReflectionPositiveData R S :=
  P.osAxioms.toReflectionPositiveData

abbrev Hilbert (P : ForwardConeOSReconstructedWightman R S η 𝒮) : Type _ :=
  OSHilbert P.osData

def vacuum (P : ForwardConeOSReconstructedWightman R S η 𝒮) : P.Hilbert :=
  osVacuum P.osData

def spatialTranslate (P : ForwardConeOSReconstructedWightman R S η 𝒮) (a : Fin 3 → ℝ) :
    P.Hilbert →L[ℂ] P.Hilbert :=
  osSpatialTranslate P.osData P.osAxioms.os1_translation a

def timeContraction (P : ForwardConeOSReconstructedWightman R S η 𝒮) (τ : ℝ) (hτ : 0 ≤ τ) :
    P.Hilbert →L[ℂ] P.Hilbert :=
  osContractionSemigroup P.osData P.contraction τ hτ

theorem norm_vacuum_of_normalized (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (hnorm : OSVacuumNormalized 𝒮) :
    ‖P.vacuum‖ = 1 :=
  norm_osVacuum_of_normalized P.osData hnorm

theorem vacuum_unique_of_timeCluster (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition P.osData)
    {Ψ : P.Hilbert}
    (hfixed : ∀ (τ : ℝ) (hτ : 0 ≤ τ), P.timeContraction τ hτ Ψ = Ψ) :
    Ψ = ⟪P.vacuum, Ψ⟫_ℂ • P.vacuum :=
  eq_smul_osVacuum_of_osContractionSemigroup_fixed P.osData P.contraction hcluster hfixed

theorem vacuum_unique_of_spatialCluster (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    {a : Fin 3 → ℝ} (hcluster : OSSpatialClusterAlong P.osData a)
    {Ψ : P.Hilbert}
    (hfixed : ∀ t : ℝ, P.spatialTranslate (t • a) Ψ = Ψ) :
    Ψ = ⟪P.vacuum, Ψ⟫_ℂ • P.vacuum :=
  eq_smul_osVacuum_of_osSpatialTranslate_fixed P.osData P.osAxioms.os1_translation hcluster hfixed

theorem osTranslationInvariant_schwingerFromTube
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    OSTranslationInvariant (schwingerFromTube P.E) := by
  intro n α x hx a
  have hxa : (fun i => x i + a) ∈ orderedEuclidN n :=
    shift_mem_orderedEuclidN n hx a
  rw [← P.schwinger_eq n α (fun i => x i + a) hxa,
      ← P.schwinger_eq n α x hx]
  exact P.osAxioms.os1_translation n α x hx a

theorem tube_translationInvariant (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    TubeTranslationInvariant P.E :=
  tubeTranslationInvariant_of_osTranslationInvariant P.E
    P.osTranslationInvariant_schwingerFromTube

theorem tube_H_shift (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n n) :
    P.E.H n α (fun i => z i + a) = P.E.H n α z :=
  P.tube_translationInvariant n α z a hz

theorem tube_H_sub_point (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (k : Fin n) :
    P.E.H n α z = P.E.H n α (fun i => z i - z k) :=
  tube_eq_sub_point_of_tubeTranslationInvariant P.E P.tube_translationInvariant n α z hz k

theorem tube_onePoint_eq_zero_eval (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (α : Fin 1 → ι) (z : Fin 1 → Fin 4 → ℂ) :
    P.E.H 1 α z = P.E.H 1 α 0 :=
  tube_onePoint_eq_zero_eval_of_tubeTranslationInvariant P.E P.tube_translationInvariant α z

theorem tube_neg_rev_two (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (α : Fin 2 → ι) (z : Fin 2 → Fin 4 → ℂ) (hz : z ∈ forward_tube_n 2) :
    P.E.H 2 α (-(z ∘ Fin.rev)) = P.E.H 2 α z :=
  tubeTranslationInvariant_neg_rev_two P.E P.tube_translationInvariant α z hz

theorem complexCovariant (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    ComplexCovariant R P.E :=
  complex_covariance_of_real R P.W P.E P.tube_covariant

theorem wightman_pct (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    WightmanPCT η R P.W :=
  wightman_pct_of_weakLocality_general R P.W P.E P.tube_covariant
    P.tube_translationInvariant P.weakLocality

theorem wightman_pct_scalar (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (hpt : R.HasPTScalar 1)
    (n : ℕ) (α : Fin n → ι) (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => -x (Fin.rev i)) = f x) :
    P.W n α f = η ^ (n * (n - 1) / 2) * P.W n (α ∘ Fin.rev) f' := by
  have h := P.wightman_pct n α f f' hf'
  rwa [sum_prod_sigma_pt_eq_of_smul_one hpt n α (fun β => P.W n (β ∘ Fin.rev) f'),
    one_pow, one_mul] at h

theorem wightman_translationInvariant (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (n : ℕ) (α : Fin n → ι) (a : Fin 4 → ℝ)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x i + a) = f x) :
    P.W n α f' = P.W n α f :=
  wightman_translationInvariant_of_tubeTranslationInvariant P.E P.tube_translationInvariant
    n α a f f' hf'

theorem tube_H_unique (P₁ P₂ : ForwardConeOSReconstructedWightman R S η 𝒮)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    P₁.E.H n α z = P₂.E.H n α z := by
  apply tubeExtension_eq_of_schwingerFromTube_eq P₁.E P₂.E _ n α z hz
  intro m β x hx
  rw [← P₁.schwinger_eq m β x hx, ← P₂.schwinger_eq m β x hx]

theorem wightman_unique_unconditional
    (P₁ P₂ : ForwardConeOSReconstructedWightman R S η 𝒮) :
    P₁.W = P₂.W := by
  apply wightman_eq_of_schwingerFromTube_eq_unconditional P₁.E P₂.E
  intro n α x hx
  rw [← P₁.schwinger_eq n α x hx, ← P₂.schwinger_eq n α x hx]

theorem schwinger_spin_parity_selection (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (n : ℕ) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n) (α : Fin n → ι) :
    𝒮 n α x = ε ^ n * 𝒮 n α x := by
  rw [P.schwinger_eq n α x hx]
  exact schwingerFromTube_spin_parity_selection R P.W P.E P.tube_covariant hε n x hx α

theorem schwinger_eq_zero_of_odd_fermion (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (hε : R.HasSpinParity (-1))
    (n : ℕ) (hn : Odd n) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n)
    (α : Fin n → ι) :
    𝒮 n α x = 0 := by
  rw [P.schwinger_eq n α x hx]
  exact schwingerFromTube_eq_zero_of_odd_fermion R P.W P.E P.tube_covariant hε n hn x hx α

theorem wightman_eq_zero_of_odd_fermion (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (hε : R.HasSpinParity (-1))
    (n : ℕ) (hn : Odd n) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    P.W n α f = 0 :=
  _root_.QFT.wightman_eq_zero_of_odd_fermion R P.W P.E P.tube_covariant hε n hn α f

theorem spin_statistics_from_schwinger (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (h_nondeg : ∃ (α : Fin 2 → ι) (x : Fin 2 → Fin 4 → ℝ),
      x ∈ orderedEuclidN 2 ∧ 𝒮 2 α x ≠ 0) :
    η = ε := by
  rcases h_nondeg with ⟨α, x, hx, hne⟩
  exact osAxioms_spin_statistics P.osAxioms hε ⟨2, by omega, α, x, hx, hne⟩

theorem schwinger_eq_zero_of_twoPoint_eq_zero
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → 𝒮 2 β y = 0)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) :
    𝒮 n α x = 0 :=
  _root_.QFT.schwinger_eq_zero_of_twoPoint_eq_zero P.osData P.osAxioms.os1_translation
    h2 n hn α hx

theorem tube_eq_zero_of_twoPoint_eq_zero
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → 𝒮 2 β y = 0)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → ι) :
    ∀ w ∈ forward_tube_n n, P.E.H n α w = 0 := by
  intro w hw
  refine analyticOn_forward_tube_eq_zero_of_posOrderedEuclidN_eq_zero n
    (P.E.analytic n α) (fun x hx => ?_) w hw
  have hx' := posOrderedEuclidN_subset_orderedEuclidN n hx
  change schwingerFromTube P.E n α x = 0
  rw [← P.schwinger_eq n α x hx']
  exact P.schwinger_eq_zero_of_twoPoint_eq_zero h2 n hn α hx'

theorem wightman_eq_zero_of_twoPoint_eq_zero
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → 𝒮 2 β y = 0)
    (n : ℕ) (hn : 1 ≤ n) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    P.W n α f = 0 :=
  wightman_eq_zero_of_tube_eq_zero P.E n α
    (fun w hw => P.tube_eq_zero_of_twoPoint_eq_zero h2 n hn α w hw) f

theorem wrong_statistics_all_nPoint_eq_zero
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (h_wrong : η ≠ ε) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → P.E.H n α z = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      P.W n α f = 0) ∧
    (OSVacuumNormalized 𝒮 → ∀ Φ : P.Hilbert, Φ = ⟪P.vacuum, Φ⟫_ℂ • P.vacuum) := by
  have h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → 𝒮 2 β y = 0 :=
    fun β _y hy => osAxioms_wrong_statistics_schwinger_eq_zero P.osAxioms hε h_wrong 2 (by omega)
      β hy
  refine ⟨fun n hn α x hx => P.schwinger_eq_zero_of_twoPoint_eq_zero h2 n hn α hx,
    fun n hn α z hz => P.tube_eq_zero_of_twoPoint_eq_zero h2 n hn α z hz,
    fun n hn α f => P.wightman_eq_zero_of_twoPoint_eq_zero h2 n hn α f,
    fun hnorm Φ => eq_smul_osVacuum_of_twoPoint_eq_zero P.osData P.osAxioms.os1_translation
      hnorm h2 Φ⟩

theorem spin_statistics_of_any_schwinger_ne_zero
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n ∧ 𝒮 n α x ≠ 0) :
    η = ε :=
  osAxioms_spin_statistics P.osAxioms hε h_nondeg

theorem spin_statistics_of_any_wightman_ne_zero
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), P.W n α f ≠ 0) :
    η = ε := by
  by_contra h_wrong
  rcases h_nondeg with ⟨n, hn, α, f, hf⟩
  exact hf ((P.wrong_statistics_all_nPoint_eq_zero hε h_wrong).2.2.1 n hn α f)

theorem spin_statistics_of_twoPoint_ne_zero
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (h_nondeg : ∃ (α : Fin 2 → ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ), P.W 2 α f ≠ 0) :
    η = ε := by
  rcases h_nondeg with ⟨α, f, hf⟩
  exact P.spin_statistics_of_any_wightman_ne_zero hε ⟨2, by omega, α, f, hf⟩

theorem schwinger_twoPoint_diag_eq_zero_of_eta_ne_one
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (hpt : R.HasDiagInvolutivePT) (hη : η ≠ 1)
    (c : ι) {y : Fin 2 → Fin 4 → ℝ} (hy : y ∈ orderedEuclidN 2) :
    𝒮 2 (fun _ => c) y = 0 := by
  rw [P.schwinger_eq 2 (fun _ => c) y hy]
  have hz : wickEmbedN 2 y ∈ forward_tube_n 2 := wickEmbedN_mem_forward_tube_n 2 hy
  have h1 := P.tube_neg_rev_two (fun _ => c) (wickEmbedN 2 y) hz
  have h2 := tubePCT_two_diag_of_hasDiagInvolutivePT R hpt P.E P.tube_pct c (wickEmbedN 2 y) hz
  have h : (1 - η) * P.E.H 2 (fun _ => c) (wickEmbedN 2 y) = 0 := by
    linear_combination h1.symm.trans h2
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hη.symm)

theorem all_nPoint_eq_zero_of_diagonalStarStructure_of_eta_ne_one
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (hpt : R.HasDiagInvolutivePT) (hdiag : DiagonalStarStructure S) (hη : η ≠ 1) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → P.E.H n α z = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      P.W n α f = 0) ∧
    (OSVacuumNormalized 𝒮 → ∀ Φ : P.Hilbert, Φ = ⟪P.vacuum, Φ⟫_ℂ • P.vacuum) := by
  have h2 : ∀ (β : Fin 2 → ι) (y : Fin 2 → Fin 4 → ℝ),
      y ∈ orderedEuclidN 2 → 𝒮 2 β y = 0 :=
    fun β _y hy => schwinger_eq_zero_of_diag_twoPoint_eq_zero P.osData
      P.osAxioms.os1_translation hdiag
      (fun c _z hz => P.schwinger_twoPoint_diag_eq_zero_of_eta_ne_one hpt hη c hz)
      2 (by omega) β hy
  refine ⟨fun n hn α x hx => P.schwinger_eq_zero_of_twoPoint_eq_zero h2 n hn α hx,
    fun n hn α z hz => P.tube_eq_zero_of_twoPoint_eq_zero h2 n hn α z hz,
    fun n hn α f => P.wightman_eq_zero_of_twoPoint_eq_zero h2 n hn α f,
    fun hnorm Φ => eq_smul_osVacuum_of_twoPoint_eq_zero P.osData P.osAxioms.os1_translation
      hnorm h2 Φ⟩

theorem spin_statistics_of_diagonalStarStructure_any_wightman_ne_zero
    (P : ForwardConeOSReconstructedWightman R S η 𝒮)
    (hpt : R.HasDiagInvolutivePT) (hdiag : DiagonalStarStructure S)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), P.W n α f ≠ 0) :
    η = 1 := by
  by_contra hη
  rcases h_nondeg with ⟨n, hn, α, f, hf⟩
  exact hf
    ((P.all_nPoint_eq_zero_of_diagonalStarStructure_of_eta_ne_one hpt hdiag hη).2.2.1 n hn α f)

end ForwardConeOSReconstructedWightman

theorem scalar_forwardCone_os_spin_statistics_any_nPoint
    {η : ℂ} {𝒮 : SchwingerFamily Unit}
    (P : ForwardConeOSReconstructedWightman trivialRep trivialStarStructure η 𝒮)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → Unit)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), P.W n α f ≠ 0) :
    η = 1 :=
  P.spin_statistics_of_diagonalStarStructure_any_wightman_ne_zero
    trivialRep_hasDiagInvolutivePT diagonalStarStructure_trivialStarStructure h_nondeg

theorem vector_forwardCone_os_spin_statistics_any_nPoint
    {η : ℂ} {𝒮 : SchwingerFamily (Fin 4)}
    (P : ForwardConeOSReconstructedWightman stdRep stdStarStructure η 𝒮)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → Fin 4)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), P.W n α f ≠ 0) :
    η = 1 :=
  P.spin_statistics_of_any_wightman_ne_zero stdRep_spinParity h_nondeg

theorem dirac_forwardCone_os_spin_statistics_any_nPoint
    {η : ℂ} {𝒮 : SchwingerFamily (Fin 2 ⊕ Fin 2)}
    (P : ForwardConeOSReconstructedWightman diracRep diracStarStructure η 𝒮)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → Fin 2 ⊕ Fin 2)
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), P.W n α f ≠ 0) :
    η = -1 :=
  P.spin_statistics_of_any_wightman_ne_zero diracRep_spinParity h_nondeg

theorem spinorTensorBispinor_forwardCone_os_spin_statistics_any_nPoint
    (m₁ m₂ : ℕ) {η : ℂ}
    {𝒮 : SchwingerFamily (((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
      ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)))}
    (P : ForwardConeOSReconstructedWightman
      (directSumRep (spinorTensorRep m₁ m₂) (chiralSwapRep (spinorTensorRep m₁ m₂)))
      (spinorTensorBispinorStarStructure m₁ m₂) η 𝒮)
    (h_nondeg : ∃ (n : ℕ) (_ : 1 ≤ n)
      (α : Fin n → ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) ⊕
        ((Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)))
      (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ), P.W n α f ≠ 0) :
    η = (-1 : ℂ) ^ (m₁ + m₂) :=
  P.spin_statistics_of_any_wightman_ne_zero
    (directSumRep_spinParity (spinorTensorRep_spinParity m₁ m₂)
      (chiralSwapRep_spinParity (spinorTensorRep_spinParity m₁ m₂)))
    h_nondeg

theorem forwardCone_osterwalder_schrader_complete_master_theorem
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    (∀ a b : Fin 4 → ℝ,
      P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (a + b) =
        (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation a).comp
          (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation b)) ∧
    (∀ a : Fin 4 → ℝ,
      P.semigroup.spacetimeTranslate P.osAxioms.os1_translation a P.vacuum = P.vacuum) ∧
    TubeTranslationInvariant P.E ∧
    ComplexCovariant R P.E ∧
    WightmanPCT η R P.W ∧
    (∀ P' : ForwardConeOSReconstructedWightman R S η 𝒮,
      P'.W = P.W ∧
      ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
        z ∈ forward_tube_n n → P'.E.H n α z = P.E.H n α z) :=
  ⟨P.semigroup.spacetimeTranslate_add P.osAxioms.os1_translation,
   P.semigroup.spacetimeTranslate_vacuum P.osAxioms.os1_translation,
   P.tube_translationInvariant,
   P.complexCovariant,
   P.wightman_pct,
   fun P' => ⟨P'.wightman_unique_unconditional P, P'.tube_H_unique P⟩⟩

theorem norm_euclidSpectralTwoPoint_osConcatPoint_one_one
    (E : ℝ) (x y : Fin 1 → Fin 4 → ℝ) :
    ‖euclidSpectralTwoPoint E (osConcatPoint 1 1 x y)‖ =
      Real.exp (-(x 0 0 + y 0 0) * E) := by
  have h := norm_euclidSpectralTwoPoint_timeShift_right E 0 x y
  have hy0 : (fun i : Fin 1 => y i + euclidTimeVec 0) = y := by
    ext i μ
    simp [euclidTimeVec_zero]
  rw [hy0, add_zero] at h
  exact h

theorem norm_euclidSpectralTwoPoint_osConcatPoint_one_one_le_one
    {E : ℝ} (hE : 0 ≤ E) {x y : Fin 1 → Fin 4 → ℝ}
    (hx : x ∈ posOrderedEuclidN 1) (hy : y ∈ posOrderedEuclidN 1) :
    ‖euclidSpectralTwoPoint E (osConcatPoint 1 1 x y)‖ ≤ 1 := by
  rw [norm_euclidSpectralTwoPoint_osConcatPoint_one_one, Real.exp_le_one_iff]
  have hx0 : 0 < x 0 0 := hx.1 0
  have hy0 : 0 < y 0 0 := hy.1 0
  nlinarith

theorem norm_measureKallenLehmannEuclid_osConcatPoint_integrand_le
    {A : Type*} {w E : A → ℝ} {a : A} (hw : 0 ≤ w a) (hE : 0 ≤ E a)
    {x y : Fin 1 → Fin 4 → ℝ}
    (hx : x ∈ posOrderedEuclidN 1) (hy : y ∈ posOrderedEuclidN 1) :
    ‖(w a : ℂ) * euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 x y)‖ ≤ w a := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  have h_le := norm_euclidSpectralTwoPoint_osConcatPoint_one_one_le_one hE hx hy
  nlinarith

theorem norm_measureKallenLehmannEuclid_osConcatPoint_le_integral
    {A : Type*} [MeasurableSpace A] (μ : Measure A) {w E : A → ℝ}
    (hw_int : Integrable w μ)
    (hw : ∀ a : A, 0 ≤ w a) (hE : ∀ a : A, 0 ≤ E a)
    {x y : Fin 1 → Fin 4 → ℝ}
    (hx : x ∈ posOrderedEuclidN 1) (hy : y ∈ posOrderedEuclidN 1) :
    ‖measureKallenLehmannEuclid μ w E (osConcatPoint 1 1 x y)‖ ≤
      ∫ a : A, w a ∂μ := by
  by_cases h_int :
      Integrable (fun a : A =>
        (w a : ℂ) * euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 x y)) μ
  · refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_mono h_int.norm hw_int (fun a =>
      norm_measureKallenLehmannEuclid_osConcatPoint_integrand_le (hw a) (hE a) hx hy)
  · unfold measureKallenLehmannEuclid
    rw [integral_undef h_int, norm_zero]
    exact integral_nonneg hw

theorem continuous_euclidSpectralTwoPoint_param (x : Fin 2 → Fin 4 → ℝ) :
    Continuous (fun E : ℝ => euclidSpectralTwoPoint E x) := by
  have h_eq : (fun E : ℝ => euclidSpectralTwoPoint E x) =
      fun E : ℝ => ((Real.exp (-(x 1 0 - x 0 0) * E) : ℝ) : ℂ) := by
    ext E
    exact euclidSpectralTwoPoint_eq_ofReal_exp E x
  rw [h_eq]
  fun_prop

theorem integrable_measureKallenLehmannEuclid_osConcatPoint_of_integrable
    {A : Type*} [MeasurableSpace A] (μ : Measure A) {w E : A → ℝ}
    (hw_int : Integrable w μ)
    (hw : ∀ a : A, 0 ≤ w a) (hE : ∀ a : A, 0 ≤ E a)
    (hE_meas : Measurable E)
    {x y : Fin 1 → Fin 4 → ℝ}
    (hx : x ∈ posOrderedEuclidN 1) (hy : y ∈ posOrderedEuclidN 1) :
    Integrable (fun a : A =>
      (w a : ℂ) * euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 x y)) μ := by
  have h_w_meas : AEStronglyMeasurable (fun a : A => (w a : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hw_int.aestronglyMeasurable
  have h_exp_meas :
      AEStronglyMeasurable (fun a : A =>
        euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 x y)) μ :=
    ((continuous_euclidSpectralTwoPoint_param (osConcatPoint 1 1 x y)).measurable.comp
      hE_meas).aestronglyMeasurable
  refine hw_int.mono' (h_w_meas.mul h_exp_meas)
    (Filter.Eventually.of_forall (fun a =>
      norm_measureKallenLehmannEuclid_osConcatPoint_integrand_le (hw a) (hE a) hx hy))

theorem measureKallenLehmannEuclid_sesquilinear_eq_integral_of_integrable
    {A : Type*} [MeasurableSpace A] (μ : Measure A) {w E : A → ℝ}
    (hw_int : Integrable w μ)
    (hw : ∀ a : A, 0 ≤ w a) (hE : ∀ a : A, 0 ≤ E a)
    (hE_meas : Measurable E)
    (m : ℕ) (c : Fin m → ℂ) (x : Fin m → posOrderedEuclidN 1) :
    (∑ j : Fin m, ∑ k : Fin m,
      star (c j) * c k *
        measureKallenLehmannEuclid μ w E
          (osConcatPoint 1 1 (x j).val (x k).val)) =
      ∫ a : A, (w a : ℂ) *
        (‖∑ k : Fin m, c k * laplaceExp (E a) ((x k).val 0 0 : ℂ)‖ ^ 2 : ℂ) ∂μ :=
  measureKallenLehmannEuclid_sesquilinear_eq_integral μ w E m c (fun k => (x k).val)
    (fun j k => integrable_measureKallenLehmannEuclid_osConcatPoint_of_integrable
      μ hw_int hw hE hE_meas (x j).property (x k).property)

theorem measureKallenLehmannEuclid_reflectionPositive_of_integrable
    {A : Type*} [MeasurableSpace A] (μ : Measure A) {w E : A → ℝ}
    (hw_int : Integrable w μ)
    (hw : ∀ a : A, 0 ≤ w a) (hE : ∀ a : A, 0 ≤ E a)
    (hE_meas : Measurable E)
    (m : ℕ) (c : Fin m → ℂ) (x : Fin m → posOrderedEuclidN 1) :
    0 ≤ RCLike.re (∑ j : Fin m, ∑ k : Fin m,
      star (c j) * c k *
        measureKallenLehmannEuclid μ w E
          (osConcatPoint 1 1 (x j).val (x k).val)) :=
  measureKallenLehmannEuclid_reflectionPositive μ hw E m c (fun k => (x k).val)
    (fun j k => integrable_measureKallenLehmannEuclid_osConcatPoint_of_integrable
      μ hw_int hw hE hE_meas (x j).property (x k).property)

omit [Fintype ι] [DecidableEq ι] in
noncomputable def minkowskiFourierSchwartzCLM (n : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ]
      SchwartzMap (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ :=
  (SchwartzMap.fourierTransformCLM ℂ).comp
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piSpaceEquiv n).symm).comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (minkowskiFlipEquiv n)))

omit [Fintype ι] [DecidableEq ι] in
noncomputable def posScaledMomentumCLMN (n : ℕ) :
    (Fin n → Fin 4 → ℝ) →L[ℝ] (Fin n → Fin 4 → ℝ) :=
  (2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (Fin n → Fin 4 → ℝ)

omit [Fintype ι] [DecidableEq ι] in
noncomputable def momentumToEuclidCLMN (n : ℕ) :
    (Fin n → Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin 4) :=
  (piSpaceEquiv n).toContinuousLinearMap.comp (posScaledMomentumCLMN n)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma momentumToEuclidCLMN_apply (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    momentumToEuclidCLMN n p = piSpaceEquiv n (posScaledMomentumN n p) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem minkowskiFourier_eq_minkowskiFourierSchwartzCLM (n : ℕ)
    (g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier g p = (minkowskiFourierSchwartzCLM n g) (momentumToEuclidCLMN n p) := by
  have h_meas := measurePreserving_minkowskiFlip_piSpace_n n
  have h_emb := measurableEmbedding_minkowskiFlip_piSpace_n n
  have h_fourier_coe :
      ((minkowskiFourierSchwartzCLM n g) : EuclideanSpace ℝ (Fin n × Fin 4) → ℂ) =
      𝓕 (((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piSpaceEquiv n).symm)
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (minkowskiFlipEquiv n)) g)) :
          EuclideanSpace ℝ (Fin n × Fin 4) → ℂ) :=
    SchwartzMap.fourier_coe _
  have h_rhs : (minkowskiFourierSchwartzCLM n g) (momentumToEuclidCLMN n p) =
      𝓕 (((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piSpaceEquiv n).symm)
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (minkowskiFlipEquiv n)) g)) :
          EuclideanSpace ℝ (Fin n × Fin 4) → ℂ) (momentumToEuclidCLMN n p) := by
    rw [← h_fourier_coe]
  rw [h_rhs, Real.fourier_eq]
  dsimp [minkowskiFourier]
  have h_comp := (MeasurePreserving.integral_comp h_meas h_emb
    (fun u : EuclideanSpace ℝ (Fin n × Fin 4) =>
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piSpaceEquiv n).symm)
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (minkowskiFlipEquiv n)) g)) u *
        Real.fourierChar (- inner ℝ u (piSpaceEquiv n (posScaledMomentumN n p))))).symm
  have h_integrand : (fun x : Fin n → Fin 4 → ℝ =>
      g x * Complex.exp (-(Complex.I * ((∑ k : Fin n, minkowskiInner (p k) (x k) : ℝ) : ℂ)))) =
      (fun x =>
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (piSpaceEquiv n).symm)
          ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (minkowskiFlipEquiv n)) g))
            (piSpaceEquiv n (minkowskiFlipFun n x)) *
          Real.fourierChar (- inner ℝ (piSpaceEquiv n (minkowskiFlipFun n x))
            (piSpaceEquiv n (posScaledMomentumN n p)))) := by
    ext x
    congr 1
    · simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact congrArg g (minkowskiFlipFun_involutive n x).symm
    · have h_phase := fourier_phase_eq_n n p x
      simp only [Real.fourierChar_apply]
      have h_eq : -(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ)) =
          (((-2 * Real.pi * inner ℝ (piSpaceEquiv n (minkowskiFlipFun n x))
            (piSpaceEquiv n (posScaledMomentumN n p)) : ℝ) : ℂ) * Complex.I) := by
        rw [h_phase]
        push_cast
        ring
      rw [h_eq]
      congr 1
      push_cast
      ring
  rw [h_integrand, ← h_comp]
  dsimp [momentumToEuclidCLMN, posScaledMomentumCLMN, SchwartzMap.compCLMOfContinuousLinearEquiv]
  congr 1
  ext v
  rw [mul_comm]
  rfl

omit [Fintype ι] [DecidableEq ι] in
noncomputable def minkowskiFourierEvalTD (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    TemperedDistribution (Fin n → Fin 4 → ℝ) ℂ :=
  PointwiseConvergenceCLM.precomp ℂ (minkowskiFourierSchwartzCLM n)
    (TemperedDistribution.delta (momentumToEuclidCLMN n p))

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem minkowskiFourierEvalTD_apply (n : ℕ) (p : Fin n → Fin 4 → ℝ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    minkowskiFourierEvalTD n p f = minkowskiFourier f p :=
  (minkowskiFourier_eq_minkowskiFourierSchwartzCLM n f p).symm

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_kernel_analyticOnNhd (n : ℕ) (p : Fin n → Fin 4 → ℝ)
    (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOnNhd ℂ (fun z : Fin n → Fin 4 → ℂ => vladimirov_kernel n z p) s :=
  fun z _ => vladimirov_kernel_analyticAt n p z

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_kernel_analyticOn (n : ℕ) (p : Fin n → Fin 4 → ℝ)
    (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOn ℂ (fun z : Fin n → Fin 4 → ℂ => vladimirov_kernel n z p) s :=
  (vladimirov_kernel_analyticOnNhd n p s).analyticOn

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_kernel_add_const_of_sum_eq_zero (n : ℕ)
    {p : Fin n → Fin 4 → ℝ} (hp : ∑ i : Fin n, p i = 0)
    (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ) :
    vladimirov_kernel n (fun i => z i + a) p = vladimirov_kernel n z p := by
  dsimp [vladimirov_kernel]
  have h_add : (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k + a)) =
      (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)) +
      (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp [minkowskiInnerC]
    ring
  have h_zero : (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) a) = 0 := by
    have h0 := congr_fun hp 0
    have h1 := congr_fun hp 1
    have h2 := congr_fun hp 2
    have h3 := congr_fun hp 3
    simp only [Finset.sum_apply, Pi.zero_apply] at h0 h1 h2 h3
    have h0c : (∑ k : Fin n, (p k 0 : ℂ)) = 0 := by exact_mod_cast h0
    have h1c : (∑ k : Fin n, (p k 1 : ℂ)) = 0 := by exact_mod_cast h1
    have h2c : (∑ k : Fin n, (p k 2 : ℂ)) = 0 := by exact_mod_cast h2
    have h3c : (∑ k : Fin n, (p k 3 : ℂ)) = 0 := by exact_mod_cast h3
    have h_expand : (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) a) =
        (∑ k : Fin n, (p k 0 : ℂ)) * a 0 - (∑ k : Fin n, (p k 1 : ℂ)) * a 1 -
        (∑ k : Fin n, (p k 2 : ℂ)) * a 2 - (∑ k : Fin n, (p k 3 : ℂ)) * a 3 := by
      simp only [minkowskiInnerC, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [h_expand, h0c, h1c, h2c, h3c]
    ring
  rw [h_add, h_zero, add_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_kernel_add_const_of_forwardConeSpectralRegion (n : ℕ)
    {p : Fin n → Fin 4 → ℝ} (hp : p ∈ forwardConeSpectralRegion n)
    (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ) :
    vladimirov_kernel n (fun i => z i + a) p = vladimirov_kernel n z p :=
  vladimirov_kernel_add_const_of_sum_eq_zero n hp.1 z a

omit [Fintype ι] [DecidableEq ι] in
theorem integral_vladimirov_kernel_line_mul_f (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) (t : ℝ) :
    (∫ x : Fin n → Fin 4 → ℝ,
      vladimirov_kernel n (tubeBoundaryLine n x v t) p * f x) =
      Complex.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) *
        minkowskiFourier f p := by
  have h_comm :
      (fun x : Fin n → Fin 4 → ℝ =>
        vladimirov_kernel n (tubeBoundaryLine n x v t) p * f x) =
      (fun x : Fin n → Fin 4 → ℝ =>
        f x * vladimirov_kernel n (tubeBoundaryLine n x v t) p) := by
    ext x
    exact mul_comm _ _
  rw [h_comm]
  exact integral_f_mul_vladimirov_kernel_line n f p v t

omit [Fintype ι] [DecidableEq ι] in
theorem integrable_vladimirov_kernel_line_mul_f (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) (t : ℝ) :
    Integrable (fun x : Fin n → Fin 4 → ℝ =>
      vladimirov_kernel n (tubeBoundaryLine n x v t) p * f x) volume := by
  have h_eq : (fun x : Fin n → Fin 4 → ℝ =>
      vladimirov_kernel n (tubeBoundaryLine n x v t) p * f x) =
      (fun x : Fin n → Fin 4 → ℝ =>
        Complex.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (p k) v : ℂ) *
          (f x * Complex.exp
            (-(Complex.I * ((∑ k : Fin n, minkowskiInner (p k) (x k) : ℝ) : ℂ))))) := by
    ext x
    have h_sum_cast : (∑ k : Fin n, (minkowskiInner (p k) (x k) : ℂ)) =
        ((∑ k : Fin n, minkowskiInner (p k) (x k) : ℝ) : ℂ) := by
      push_cast
      rfl
    change vladimirov_kernel n
        (fun i k => (x i k : ℂ) + Complex.I * ((t * ((i : ℕ) : ℝ) * v k : ℝ) : ℂ)) p * f x = _
    rw [vladimirov_kernel_line_factor, h_sum_cast]
    ring
  rw [h_eq]
  refine (integrable_f_mul_exp_phase n f p).const_mul _

omit [Fintype ι] [DecidableEq ι] in
theorem tendsto_integral_vladimirov_kernel_line_mul_f (n : ℕ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (p : Fin n → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_kernel n (tubeBoundaryLine n x v t) p * f x)
      (𝓝[>] 0)
      (𝓝 (minkowskiFourier f p)) := by
  have h_comm : (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_kernel n (tubeBoundaryLine n x v t) p * f x) =
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        f x * vladimirov_kernel n (tubeBoundaryLine n x v t) p) := by
    ext t
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => mul_comm _ _))
  rw [h_comm]
  exact tendsto_integral_f_mul_vladimirov_kernel_line n f p v

structure ForwardConeSpectralFamily (ι : Type*) where
  m : ℕ → ℕ
  c : ∀ n : ℕ, (Fin n → ι) → Fin (m n) → ℂ
  p : ∀ n : ℕ, (Fin n → ι) → Fin (m n) → Fin n → Fin 4 → ℝ
  mem_forwardCone : ∀ (n : ℕ) (α : Fin n → ι) (k : Fin (m n)),
    p n α k ∈ forwardConeSpectralRegion n

namespace ForwardConeSpectralFamily

variable {ι : Type*}

noncomputable def toWightmanFamily (F : ForwardConeSpectralFamily ι) :
    WightmanFamily ι :=
  fun n α => ∑ k : Fin (F.m n), F.c n α k • minkowskiFourierEvalTD n (F.p n α k)

@[simp]
theorem toWightmanFamily_apply (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    F.toWightmanFamily n α f =
      ∑ k : Fin (F.m n), F.c n α k * minkowskiFourier f (F.p n α k) := by
  dsimp [toWightmanFamily]
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [_root_.smul_apply, minkowskiFourierEvalTD_apply, smul_eq_mul]

noncomputable def H (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) : ℂ :=
  ∑ k : Fin (F.m n), F.c n α k * vladimirov_kernel n z (F.p n α k)

theorem analyticAt_H (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    AnalyticAt ℂ (F.H n α) z := by
  unfold H
  refine analyticAt_finset_sum_normed Finset.univ (fun k _ => ?_)
  exact analyticAt_const.mul (vladimirov_kernel_analyticAt n (F.p n α k) z)

theorem analyticOnNhd_H (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOnNhd ℂ (F.H n α) s :=
  fun z _ => F.analyticAt_H n α z

theorem analyticOn_H (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOn ℂ (F.H n α) s :=
  (F.analyticOnNhd_H n α s).analyticOn

theorem integral_H_line_mul_f (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (v : Fin 4 → ℝ) (t : ℝ) :
    (∫ x : Fin n → Fin 4 → ℝ,
      F.H n α (tubeBoundaryLine n x v t) * f x) =
      ∑ k : Fin (F.m n), F.c n α k *
        (∫ x : Fin n → Fin 4 → ℝ,
          vladimirov_kernel n (tubeBoundaryLine n x v t) (F.p n α k) * f x) := by
  have h_expand : (fun x : Fin n → Fin 4 → ℝ => F.H n α (tubeBoundaryLine n x v t) * f x) =
      (fun x : Fin n → Fin 4 → ℝ =>
        ∑ k : Fin (F.m n), F.c n α k *
          (vladimirov_kernel n (tubeBoundaryLine n x v t) (F.p n α k) * f x)) := by
    ext x
    dsimp [H]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => mul_assoc _ _ _)
  rw [h_expand, integral_finsetSum]
  · refine Finset.sum_congr rfl (fun k _ => integral_const_mul (F.c n α k) _)
  · intro k _
    exact (integrable_vladimirov_kernel_line_mul_f n f (F.p n α k) v t).const_mul (F.c n α k)

theorem tendsto_integral_H_line_mul_f (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (v : Fin 4 → ℝ) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        F.H n α (tubeBoundaryLine n x v t) * f x)
      (𝓝[>] 0)
      (𝓝 (F.toWightmanFamily n α f)) := by
  have h_eq : (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        F.H n α (tubeBoundaryLine n x v t) * f x) =
      (fun t : ℝ => ∑ k : Fin (F.m n), F.c n α k *
        (∫ x : Fin n → Fin 4 → ℝ,
          vladimirov_kernel n (tubeBoundaryLine n x v t) (F.p n α k) * f x)) := by
    ext t
    exact F.integral_H_line_mul_f n α f v t
  rw [h_eq, F.toWightmanFamily_apply n α f]
  refine tendsto_finsetSum Finset.univ (fun k _ => ?_)
  exact (tendsto_integral_vladimirov_kernel_line_mul_f n f (F.p n α k) v).const_mul (F.c n α k)

noncomputable def toTubeExtension (F : ForwardConeSpectralFamily ι) :
    TubeExtension F.toWightmanFamily where
  H := F.H
  analytic n α := F.analyticOn_H n α (forward_tube_n n)
  boundary n α f v _hv := F.tendsto_integral_H_line_mul_f n α f v

@[simp]
theorem toTubeExtension_H (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    F.toTubeExtension.H n α z = F.H n α z := rfl

theorem forwardConeSpectrumCondition (F : ForwardConeSpectralFamily ι) :
    ForwardConeSpectrumCondition F.toWightmanFamily := by
  intro n α f ⟨U, _hU_open, hU_sub, hU_zero⟩
  rw [F.toWightmanFamily_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [hU_zero (F.p n α k) (hU_sub (F.mem_forwardCone n α k)), mul_zero]

theorem H_add_const (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ) :
    F.H n α (fun i => z i + a) = F.H n α z := by
  unfold H
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [vladimirov_kernel_add_const_of_forwardConeSpectralRegion n (F.mem_forwardCone n α k) z a]

theorem tubeTranslationInvariant (F : ForwardConeSpectralFamily ι) :
    TubeTranslationInvariant F.toTubeExtension := by
  intro n α z a _hz
  exact F.H_add_const n α z a

theorem wightman_translationInvariant (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (a : Fin 4 → ℝ)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x i + a) = f x) :
    F.toWightmanFamily n α f' = F.toWightmanFamily n α f :=
  wightman_translationInvariant_of_tubeTranslationInvariant F.toTubeExtension
    F.tubeTranslationInvariant n α a f f' hf'

theorem norm_H_le (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    ‖F.H n α z‖ ≤ ∑ k : Fin (F.m n), ‖F.c n α k‖ := by
  unfold H
  refine (norm_sum_le Finset.univ _).trans ?_
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [norm_mul]
  have h_ker := vladimirov_kernel_norm_le_one_of_forwardConeSpectralRegion n
    (F.p n α k) (F.mem_forwardCone n α k) z hz
  exact mul_le_of_le_one_right (norm_nonneg (F.c n α k)) h_ker

end ForwardConeSpectralFamily

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_slice_differentiable_all (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    Differentiable ℂ (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y))) := by
  intro t
  have h_eq : (fun s : ℂ => T (vladimirov_psi_schwartz n R hR (z + s • y))) =
      fun s : ℂ => T (vladimirov_iter_psi_schwartz n R hR (z + s • y) y 0) := by
    ext s
    rw [vladimirov_iter_psi_schwartz_zero]
  rw [h_eq]
  exact (vladimirov_iter_psi_slice_hasDerivAt n R hR z y T 0 t).differentiableAt

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_slice_hasFPowerSeriesOnBall_all (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    HasFPowerSeriesOnBall (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y)))
      (cauchyPowerSeries (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y)))
        (0 : ℂ) (1 : ℝ))
      0 ⊤ :=
  (vladimirov_slice_differentiable_all n R hR z y T).hasFPowerSeriesOnBall
    (0 : ℂ) (R := (1 : NNReal)) zero_lt_one

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_slice_eval_eq_sum_all (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    T (vladimirov_psi_schwartz n R hR (z + y)) =
      (cauchyPowerSeries (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y)))
        (0 : ℂ) (1 : ℝ)).sum 1 := by
  have hP := vladimirov_slice_hasFPowerSeriesOnBall_all n R hR z y T
  have h1 : (1 : ℂ) ∈ Metric.eball (0 : ℂ) ⊤ := by
    rw [Metric.eball_top]
    trivial
  have h_sum := hP.sum h1
  change (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y))) (0 + 1) = _ at h_sum
  rw [zero_add] at h_sum
  dsimp only at h_sum
  rw [one_smul] at h_sum
  exact h_sum

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_slice_iteratedDeriv_zero_all (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y))) 0 =
      T (vladimirov_iter_psi_schwartz n R hR z y k) := by
  have h_zero : (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y))) =
      fun t : ℂ => T (vladimirov_iter_psi_schwartz n R hR (z + t • y) y 0) := by
    ext t
    rw [vladimirov_iter_psi_schwartz_zero]
  rw [h_zero]
  have h_iter := vladimirov_iter_psi_slice_iteratedDeriv n R hR z y T k 0
  rw [zero_add] at h_iter
  exact h_iter

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_cauchy_coeff_eq_taylor_coeff_all (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z y : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) (k : ℕ) :
    (cauchyPowerSeries (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y))) 0 1)
        k (fun _ => 1) =
      (vladimirov_formal_series n R hR z T) k (fun _ => y) := by
  let g := fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y))
  have hg : Differentiable ℂ g := vladimirov_slice_differentiable_all n R hR z y T
  rw [cauchyPowerSeries_one_eq_iteratedDeriv g hg k, vladimirov_formal_series_apply]
  dsimp [vladimirov_taylor_coeff]
  congr 1
  exact vladimirov_slice_iteratedDeriv_zero_all n R hR z y T k

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_formal_series_hasSum_all (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ)
    (r : ENNReal) (hr_le : r ≤ (vladimirov_formal_series n R hR z T).radius)
    {y : Fin n → Fin 4 → ℂ} (hy : y ∈ Metric.eball (0 : Fin n → Fin 4 → ℂ) r) :
    HasSum (fun k => (vladimirov_formal_series n R hR z T) k (fun _ => y))
      (T (vladimirov_psi_schwartz n R hR (z + y))) := by
  let p := vladimirov_formal_series n R hR z T
  have hy_p : y ∈ Metric.eball (0 : Fin n → Fin 4 → ℂ) p.radius :=
    Metric.eball_subset_eball hr_le hy
  have h_sum := p.hasSum hy_p
  have h_eq : p.sum y = T (vladimirov_psi_schwartz n R hR (z + y)) := by
    rw [vladimirov_slice_eval_eq_sum_all n R hR z y T]
    have h_coeff : ∀ k,
        (cauchyPowerSeries (fun t : ℂ => T (vladimirov_psi_schwartz n R hR (z + t • y))) 0 1)
          k (fun _ => 1) = p k (fun _ => y) :=
      fun k => vladimirov_cauchy_coeff_eq_taylor_coeff_all n R hR z y T k
    dsimp [FormalMultilinearSeries.sum]
    refine tsum_congr (fun k => (h_coeff k).symm)
  rw [← h_eq]
  exact h_sum

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_psi_schwartz_analyticAt_all (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) (T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ) :
    AnalyticAt ℂ (fun w => T (vladimirov_psi_schwartz n R hR w)) z := by
  let p := vladimirov_formal_series n R hR z T
  have h_pos := vladimirov_formal_series_radius_pos n R hR z T
  use p
  use p.radius
  refine ⟨le_rfl, h_pos, ?_⟩
  intro y hy
  exact vladimirov_formal_series_hasSum_all n R hR z T p.radius le_rfl hy

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_psi_schwartz_family_analyticAt_all (n : ℕ) (R : ℝ) (hR : 0 < R)
    (z : Fin n → Fin 4 → ℂ) :
    SchwartzFamilyAnalyticAt n R hR z :=
  fun T => vladimirov_psi_schwartz_analyticAt_all n R hR z T

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem vladimirov_H_cutoff_one_eq_vladimirov_H (W : WightmanFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    vladimirov_H_cutoff W n 1 Real.zero_lt_one α z = vladimirov_H W n α z := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_H_cutoff_analyticAt_all (W : WightmanFamily ι)
    (n : ℕ) (R : ℝ) (hR : 0 < R) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    AnalyticAt ℂ (vladimirov_H_cutoff W n R hR α) z := by
  let T : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
    (W n α).comp (invMinkowskiFourierCLM n)
  exact vladimirov_psi_schwartz_analyticAt_all n R hR z T

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_H_cutoff_analyticOnNhd_all (W : WightmanFamily ι)
    (n : ℕ) (R : ℝ) (hR : 0 < R) (α : Fin n → ι) (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOnNhd ℂ (vladimirov_H_cutoff W n R hR α) s :=
  fun z _ => vladimirov_H_cutoff_analyticAt_all W n R hR α z

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_H_cutoff_analyticOn_all (W : WightmanFamily ι)
    (n : ℕ) (R : ℝ) (hR : 0 < R) (α : Fin n → ι) (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOn ℂ (vladimirov_H_cutoff W n R hR α) s :=
  (vladimirov_H_cutoff_analyticOnNhd_all W n R hR α s).analyticOn

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_H_analyticAt_all_unconditional (W : WightmanFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    AnalyticAt ℂ (vladimirov_H W n α) z :=
  vladimirov_H_cutoff_analyticAt_all W n 1 Real.zero_lt_one α z

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirov_H_analyticOn_all_unconditional (W : WightmanFamily ι)
    (n : ℕ) (α : Fin n → ι) (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOn ℂ (vladimirov_H W n α) s :=
  vladimirov_H_cutoff_analyticOn_all W n 1 Real.zero_lt_one α s

namespace ForwardConeSpectralFamily

variable {ι : Type*}

noncomputable def toSchwingerFamily (F : ForwardConeSpectralFamily ι) :
    SchwingerFamily ι :=
  schwingerFromTube F.toTubeExtension

@[simp]
theorem toSchwingerFamily_apply (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) :
    F.toSchwingerFamily n α x = F.H n α (wickEmbedN n x) := rfl

theorem H_eq_of_schwinger_eq (F₁ F₂ : ForwardConeSpectralFamily ι)
    (h_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n → F₁.toSchwingerFamily n α x = F₂.toSchwingerFamily n α x)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    F₁.H n α z = F₂.H n α z :=
  tubeExtension_eq_of_posOrdered_schwingerFromTube_eq F₁.toTubeExtension F₂.toTubeExtension
    h_eq n α z hz

theorem wightman_eq_of_schwinger_eq (F₁ F₂ : ForwardConeSpectralFamily ι)
    (h_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n → F₁.toSchwingerFamily n α x = F₂.toSchwingerFamily n α x) :
    F₁.toWightmanFamily = F₂.toWightmanFamily :=
  wightman_eq_of_posOrdered_schwingerFromTube_eq F₁.toTubeExtension F₂.toTubeExtension h_eq

def toForwardConeOSEuclideanTubeBridge [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι)
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = F.toSchwingerFamily n α x)
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (h_tpct : TubePCT η R F.toTubeExtension)
    (h_poinc : PoincareCovariant R F.toWightmanFamily)
    (h_loc : WeakLocality η F.toWightmanFamily)
    (h_pos : Positivity S F.toWightmanFamily) :
    ForwardConeOSEuclideanTubeBridge R S η 𝒮 where
  W := F.toWightmanFamily
  E := F.toTubeExtension
  schwinger_eq := h_schw
  tube_covariant := h_tcov
  tube_pct := h_tpct
  spectrum := F.forwardConeSpectrumCondition
  poincare := h_poinc
  weakLocality := h_loc
  positivity := h_pos

def toForwardConeOSReconstructedWightmanOfTimeCluster [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι)
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (ℰ : OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster))
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = F.toSchwingerFamily n α x)
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (h_tpct : TubePCT η R F.toTubeExtension)
    (h_poinc : PoincareCovariant R F.toWightmanFamily)
    (h_loc : WeakLocality η F.toWightmanFamily)
    (h_pos : Positivity S F.toWightmanFamily) :
    ForwardConeOSReconstructedWightman R S η 𝒮 :=
  forwardConeOSReconstructedWightmanOfTimeCluster R S η 𝒮 hOS hcluster ℰ
    (F.toForwardConeOSEuclideanTubeBridge R S η 𝒮 h_schw h_tcov h_tpct h_poinc h_loc h_pos)

theorem toSchwingerFamily_contDiffOn (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (F.toSchwingerFamily n α) (orderedEuclidN n) :=
  schwingerFromTube_contDiffOn F.toTubeExtension n α

theorem toSchwingerFamily_translation_invariant (F : ForwardConeSpectralFamily ι) :
    OSTranslationInvariant F.toSchwingerFamily :=
  schwingerFromTube_translation_invariant F.toTubeExtension F.tubeTranslationInvariant

theorem wightman_pct_scalar_of_tubeWeakLocality_self (F : ForwardConeSpectralFamily ι) {η : ℂ}
    (hloc : TubeWeakLocality η F.toTubeExtension)
    (n : ℕ) (α : Fin n → ι) (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => -x (Fin.rev i)) = f x) :
    F.toWightmanFamily n α f =
      η ^ (n * (n - 1) / 2) * F.toWightmanFamily n (α ∘ Fin.rev) f' :=
  wightman_pct_scalar_of_tubeWeakLocality F.toTubeExtension
    F.tubeTranslationInvariant hloc n α f f' hf'

theorem toSchwingerFamily_osAxioms [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι)
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ)
    (hcov : TubeCovariant R F.toTubeExtension)
    (hherm : TubeWickHermiticity S F.toTubeExtension)
    (hpct : TubePCT η R F.toTubeExtension)
    (hpos : OSReflectionPositive S F.toSchwingerFamily) :
    OSAxioms R S η F.toSchwingerFamily :=
  schwingerFromTube_osAxioms R S F.toWightmanFamily F.toTubeExtension
    F.tubeTranslationInvariant hcov hherm hpct hpos

noncomputable def toForwardConeOSEuclideanTubeBridgeSelf [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι)
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ)
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (h_tpct : TubePCT η R F.toTubeExtension)
    (h_poinc : PoincareCovariant R F.toWightmanFamily)
    (h_loc : WeakLocality η F.toWightmanFamily)
    (h_pos : Positivity S F.toWightmanFamily) :
    ForwardConeOSEuclideanTubeBridge R S η F.toSchwingerFamily :=
  F.toForwardConeOSEuclideanTubeBridge R S η F.toSchwingerFamily
    (fun _ _ _ _ => rfl) h_tcov h_tpct h_poinc h_loc h_pos

noncomputable def toForwardConeOSReconstructedWightmanSelfOfTimeCluster
    [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι)
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ)
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (h_herm : TubeWickHermiticity S F.toTubeExtension)
    (h_tpct : TubePCT η R F.toTubeExtension)
    (h_os_pos : OSReflectionPositive S F.toSchwingerFamily)
    (hcluster : OSTimeClusterDecomposition
      (F.toSchwingerFamily_osAxioms R S η h_tcov h_herm h_tpct h_os_pos).toReflectionPositiveData)
    (ℰ : OSHolomorphicSemigroup
      (F.toSchwingerFamily_osAxioms R S η h_tcov h_herm h_tpct h_os_pos).toReflectionPositiveData
      (osContractionCondition_of_timeCluster
        (F.toSchwingerFamily_osAxioms R S η h_tcov h_herm h_tpct h_os_pos).toReflectionPositiveData
        F.toSchwingerFamily_translation_invariant hcluster))
    (h_poinc : PoincareCovariant R F.toWightmanFamily)
    (h_loc : WeakLocality η F.toWightmanFamily)
    (h_pos : Positivity S F.toWightmanFamily) :
    ForwardConeOSReconstructedWightman R S η F.toSchwingerFamily :=
  F.toForwardConeOSReconstructedWightmanOfTimeCluster R S η F.toSchwingerFamily
    (F.toSchwingerFamily_osAxioms R S η h_tcov h_herm h_tpct h_os_pos)
    hcluster ℰ (fun _ _ _ _ => rfl) h_tcov h_tpct h_poinc h_loc h_pos

end ForwardConeSpectralFamily

def twoPointMomentum (q : Fin 4 → ℝ) : Fin 2 → Fin 4 → ℝ :=
  fun i => if i = 0 then q else -q

@[simp]
lemma twoPointMomentum_zero (q : Fin 4 → ℝ) :
    twoPointMomentum q 0 = q := rfl

@[simp]
lemma twoPointMomentum_one (q : Fin 4 → ℝ) :
    twoPointMomentum q 1 = -q := by
  simp [twoPointMomentum]

lemma sum_twoPointMomentum (q : Fin 4 → ℝ) :
    ∑ i : Fin 2, twoPointMomentum q i = 0 := by
  rw [Fin.sum_univ_two, twoPointMomentum_zero, twoPointMomentum_one, add_neg_cancel]

lemma euclidTimeVec_eq_smul_one (E : ℝ) :
    euclidTimeVec E = E • euclidTimeVec 1 := by
  ext μ
  dsimp [euclidTimeVec]
  split_ifs <;> ring

lemma euclidTimeVec_mem_forward_light_cone {E : ℝ} (hE : 0 < E) :
    euclidTimeVec E ∈ forward_light_cone := by
  rw [euclidTimeVec_eq_smul_one]
  exact forward_light_cone_smul E hE (euclidTimeVec 1) timeUnitVec_mem_forward_light_cone

lemma euclidTimeVec_mem_closure_forward_light_cone {E : ℝ} (hE : 0 ≤ E) :
    euclidTimeVec E ∈ closure forward_light_cone := by
  rcases lt_or_eq_of_le hE with hlt | rfl
  · exact subset_closure (euclidTimeVec_mem_forward_light_cone hlt)
  · rw [euclidTimeVec_zero]
    exact zero_mem_closure_forward_light_cone

lemma partial_sum_twoPointMomentum (q : Fin 4 → ℝ) (k : Fin 2) :
    (∑ i ∈ Finset.univ.filter (· ≤ k), twoPointMomentum q i) =
      if k = 0 then q else 0 := by
  have h_eq := partial_sum_p_eq 2 (twoPointMomentum q) k
    (fun j => if j = 0 then q else -q)
    (fun j => by fin_cases j <;> rfl)
  dsimp [partial_sum_p] at h_eq
  rw [h_eq]
  fin_cases k
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp

lemma twoPointMomentum_mem_forwardConeSpectralRegion
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    twoPointMomentum q ∈ forwardConeSpectralRegion 2 := by
  refine ⟨sum_twoPointMomentum q, fun k => ?_⟩
  rw [partial_sum_twoPointMomentum]
  split_ifs
  · exact hq
  · exact zero_mem_closure_forward_light_cone

lemma twoPointTimeMomentum_mem_forwardConeSpectralRegion {E : ℝ} (hE : 0 ≤ E) :
    twoPointMomentum (euclidTimeVec E) ∈ forwardConeSpectralRegion 2 :=
  twoPointMomentum_mem_forwardConeSpectralRegion (euclidTimeVec_mem_closure_forward_light_cone hE)

lemma minkowskiInnerC_euclidTimeVec_left (E : ℝ) (w : Fin 4 → ℂ) :
    minkowskiInnerC (fun μ => (euclidTimeVec E μ : ℂ)) w = (E : ℂ) * w 0 := by
  dsimp [minkowskiInnerC, euclidTimeVec]
  simp only [Fin.isValue, zero_mul, sub_zero]

lemma minkowskiInnerC_neg_euclidTimeVec_left (E : ℝ) (w : Fin 4 → ℂ) :
    minkowskiInnerC (fun μ => ((-euclidTimeVec E) μ : ℂ)) w = -(E : ℂ) * w 0 := by
  dsimp [minkowskiInnerC, euclidTimeVec]
  simp only [Fin.isValue, neg_zero, Complex.ofReal_neg, Complex.ofReal_zero,
    zero_mul, sub_zero, neg_mul]

theorem vladimirov_kernel_twoPointMomentum_euclidTimeVec_eq_spectralTwoPointTube
    (E : ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    vladimirov_kernel 2 z (twoPointMomentum (euclidTimeVec E)) =
      spectralTwoPointTube E z := by
  unfold vladimirov_kernel spectralTwoPointTube laplaceExp tubeWickTimeDiff
  rw [Fin.sum_univ_two, twoPointMomentum_zero, twoPointMomentum_one,
      minkowskiInnerC_euclidTimeVec_left, minkowskiInnerC_neg_euclidTimeVec_left]
  congr 1
  change -Complex.I * ((E : ℂ) * z 0 0 + -(E : ℂ) * z 1 0) =
    -(-Complex.I * (z 1 0 - z 0 0)) * (E : ℂ)
  ring

theorem tendsto_integral_spectralTwoPointTube_line_mul_f (E : ℝ)
    (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) :
    Tendsto (fun t : ℝ => ∫ x : Fin 2 → Fin 4 → ℝ,
        spectralTwoPointTube E (tubeBoundaryLine 2 x v t) * f x)
      (𝓝[>] 0)
      (𝓝 (minkowskiFourierEvalTD 2 (twoPointMomentum (euclidTimeVec E)) f)) := by
  have h_eq : (fun t : ℝ => ∫ x : Fin 2 → Fin 4 → ℝ,
        spectralTwoPointTube E (tubeBoundaryLine 2 x v t) * f x) =
      (fun t : ℝ => ∫ x : Fin 2 → Fin 4 → ℝ,
        vladimirov_kernel 2 (tubeBoundaryLine 2 x v t)
          (twoPointMomentum (euclidTimeVec E)) * f x) := by
    ext t
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    rw [vladimirov_kernel_twoPointMomentum_euclidTimeVec_eq_spectralTwoPointTube]
  rw [h_eq, minkowskiFourierEvalTD_apply]
  exact tendsto_integral_vladimirov_kernel_line_mul_f 2 f
    (twoPointMomentum (euclidTimeVec E)) v

theorem integrable_spectralTwoPointTube_line_mul_f (E : ℝ)
    (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) (t : ℝ) :
    Integrable (fun x : Fin 2 → Fin 4 → ℝ =>
      spectralTwoPointTube E (tubeBoundaryLine 2 x v t) * f x) volume := by
  have h_eq : (fun x : Fin 2 → Fin 4 → ℝ =>
      spectralTwoPointTube E (tubeBoundaryLine 2 x v t) * f x) =
      (fun x : Fin 2 → Fin 4 → ℝ =>
        vladimirov_kernel 2 (tubeBoundaryLine 2 x v t)
          (twoPointMomentum (euclidTimeVec E)) * f x) := by
    ext x
    rw [vladimirov_kernel_twoPointMomentum_euclidTimeVec_eq_spectralTwoPointTube]
  rw [h_eq]
  exact integrable_vladimirov_kernel_line_mul_f 2 f (twoPointMomentum (euclidTimeVec E)) v t

noncomputable def measureKallenLehmannWightmanFun {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (w E : A → ℝ) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) : ℂ :=
  ∫ a : A, (w a : ℂ) * minkowskiFourier f (twoPointMomentum (euclidTimeVec (E a))) ∂μ

theorem measureKallenLehmannWightmanFun_forwardConeSpectrumCondition
    {A : Type*} [MeasurableSpace A] (μ : Measure A) (w : A → ℝ) {E : A → ℝ}
    (hE : ∀ a : A, 0 ≤ E a) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ)
    (hU : ∃ U : Set (Fin 2 → Fin 4 → ℝ), IsOpen U ∧ forwardConeSpectralRegion 2 ⊆ U ∧
      ∀ p ∈ U, minkowskiFourier f p = 0) :
    measureKallenLehmannWightmanFun μ w E f = 0 := by
  rcases hU with ⟨U, _hU_open, hU_sub, hU_zero⟩
  unfold measureKallenLehmannWightmanFun
  have h_zero : (fun a : A =>
      (w a : ℂ) * minkowskiFourier f (twoPointMomentum (euclidTimeVec (E a)))) =
      fun _ : A => (0 : ℂ) := by
    ext a
    have hp : twoPointMomentum (euclidTimeVec (E a)) ∈ forwardConeSpectralRegion 2 :=
      twoPointTimeMomentum_mem_forwardConeSpectralRegion (hE a)
    simp [hU_zero _ (hU_sub hp)]
  rw [h_zero, integral_zero]

namespace OSSpectralMeasure

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
  {A : Type*} [MeasurableSpace A]

noncomputable def twoPointWightmanFun (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (b : Fin 3 → ℝ)
    (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) : ℂ :=
  ∫ a : A,
    ⟪Ψ, M.P a (osSpatialTranslate D htrans b Φ)⟫_ℂ *
      minkowskiFourier f (twoPointMomentum (euclidTimeVec (M.E a))) ∂M.μ

theorem twoPointWightmanFun_diag_zero_eq_measureKallenLehmannWightmanFun
    (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ : OSHilbert D)
    (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) :
    M.twoPointWightmanFun htrans Ψ Ψ 0 f =
      measureKallenLehmannWightmanFun M.μ (fun a => ‖M.P a Ψ‖ ^ 2) M.E f := by
  unfold twoPointWightmanFun measureKallenLehmannWightmanFun
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp
  rw [osSpatialTranslate_zero, ContinuousLinearMap.id_apply,
      M.inner_proj_self_eq_norm_sq a Ψ, ← Complex.ofReal_pow]

theorem twoPointWightmanFun_forwardConeSpectrumCondition
    (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (b : Fin 3 → ℝ)
    (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ)
    (hU : ∃ U : Set (Fin 2 → Fin 4 → ℝ), IsOpen U ∧ forwardConeSpectralRegion 2 ⊆ U ∧
      ∀ p ∈ U, minkowskiFourier f p = 0) :
    M.twoPointWightmanFun htrans Ψ Φ b f = 0 := by
  rcases hU with ⟨U, _hU_open, hU_sub, hU_zero⟩
  unfold twoPointWightmanFun
  have h_zero : (fun a : A =>
      ⟪Ψ, M.P a (osSpatialTranslate D htrans b Φ)⟫_ℂ *
        minkowskiFourier f (twoPointMomentum (euclidTimeVec (M.E a)))) =
      fun _ : A => (0 : ℂ) := by
    ext a
    have hp : twoPointMomentum (euclidTimeVec (M.E a)) ∈ forwardConeSpectralRegion 2 :=
      twoPointTimeMomentum_mem_forwardConeSpectralRegion (M.energy_nonneg a)
    simp [hU_zero _ (hU_sub hp)]
  rw [h_zero, integral_zero]

end OSSpectralMeasure

namespace OSSpectralDecomposition

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D} {m : ℕ}

noncomputable def twoPointWightmanTD (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (a : Fin 3 → ℝ) :
    TemperedDistribution (Fin 2 → Fin 4 → ℝ) ℂ :=
  ∑ k : Fin m,
    ⟪Ψ, spec.P k (osSpatialTranslate D htrans a Φ)⟫_ℂ •
      minkowskiFourierEvalTD 2 (twoPointMomentum (euclidTimeVec (spec.E k)))

@[simp]
theorem twoPointWightmanTD_apply (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (a : Fin 3 → ℝ)
    (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) :
    spec.twoPointWightmanTD htrans Ψ Φ a f =
      ∑ k : Fin m,
        ⟪Ψ, spec.P k (osSpatialTranslate D htrans a Φ)⟫_ℂ *
          minkowskiFourier f (twoPointMomentum (euclidTimeVec (spec.E k))) := by
  dsimp [twoPointWightmanTD]
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [_root_.smul_apply, minkowskiFourierEvalTD_apply, smul_eq_mul]

@[simp]
theorem toOSSpectralMeasure_twoPointWightmanFun (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (a : Fin 3 → ℝ)
    (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) :
    spec.toOSSpectralMeasure.twoPointWightmanFun htrans Ψ Φ a f =
      spec.twoPointWightmanTD htrans Ψ Φ a f := by
  unfold OSSpectralMeasure.twoPointWightmanFun
  change (∫ k : Fin m,
      ⟪Ψ, spec.P k (osSpatialTranslate D htrans a Φ)⟫_ℂ *
        minkowskiFourier f (twoPointMomentum (euclidTimeVec (spec.E k))) ∂Measure.count) =
    spec.twoPointWightmanTD htrans Ψ Φ a f
  rw [integral_fintype_count, spec.twoPointWightmanTD_apply]

@[simp]
theorem toOSSpectralMeasure_bochnerZ (spec : OSSpectralDecomposition D hcontr m)
    (z : ℂ) (x : OSHilbert D) :
    spec.toOSSpectralMeasure.bochnerZ z x = spec.entireZ z x := by
  rw [spec.toOSSpectralMeasure.bochnerZ_eq_sum_of_fintype rfl z x]
  exact (spec.entireZ_apply z x).symm

theorem twoPointWightmanTD_forwardConeSpectrumCondition
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (a : Fin 3 → ℝ)
    (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ)
    (hU : ∃ U : Set (Fin 2 → Fin 4 → ℝ), IsOpen U ∧ forwardConeSpectralRegion 2 ⊆ U ∧
      ∀ p ∈ U, minkowskiFourier f p = 0) :
    spec.twoPointWightmanTD htrans Ψ Φ a f = 0 := by
  rcases hU with ⟨U, _hU_open, hU_sub, hU_zero⟩
  rw [spec.twoPointWightmanTD_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  have hp : twoPointMomentum (euclidTimeVec (spec.E k)) ∈ forwardConeSpectralRegion 2 :=
    twoPointTimeMomentum_mem_forwardConeSpectralRegion (spec.energy_nonneg k)
  rw [hU_zero _ (hU_sub hp), mul_zero]

theorem tendsto_integral_twoPointTubePropagator_line_mul_f
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (a : Fin 3 → ℝ)
    (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) :
    Tendsto (fun t : ℝ => ∫ x : Fin 2 → Fin 4 → ℝ,
        spec.twoPointTubePropagator htrans Ψ Φ a (tubeBoundaryLine 2 x v t) * f x)
      (𝓝[>] 0)
      (𝓝 (spec.twoPointWightmanTD htrans Ψ Φ a f)) := by
  have h_eq : (fun t : ℝ => ∫ x : Fin 2 → Fin 4 → ℝ,
        spec.twoPointTubePropagator htrans Ψ Φ a (tubeBoundaryLine 2 x v t) * f x) =
      (fun t : ℝ => ∑ k : Fin m,
        ⟪Ψ, spec.P k (osSpatialTranslate D htrans a Φ)⟫_ℂ *
          (∫ x : Fin 2 → Fin 4 → ℝ,
            spectralTwoPointTube (spec.E k) (tubeBoundaryLine 2 x v t) * f x)) := by
    ext t
    have h_integrand :
        (fun x : Fin 2 → Fin 4 → ℝ =>
          spec.twoPointTubePropagator htrans Ψ Φ a (tubeBoundaryLine 2 x v t) * f x) =
        (fun x : Fin 2 → Fin 4 → ℝ =>
          ∑ k : Fin m,
            ⟪Ψ, spec.P k (osSpatialTranslate D htrans a Φ)⟫_ℂ *
              (spectralTwoPointTube (spec.E k) (tubeBoundaryLine 2 x v t) * f x)) := by
      ext x
      rw [spec.twoPointTubePropagator_eq_sum_spectralTwoPointTube, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [h_integrand, integral_finsetSum]
    · refine Finset.sum_congr rfl (fun k _ => integral_const_mul _ _)
    · intro k _
      exact (integrable_spectralTwoPointTube_line_mul_f (spec.E k) f v t).const_mul _
  rw [h_eq, spec.twoPointWightmanTD_apply]
  refine tendsto_finsetSum Finset.univ (fun k _ => ?_)
  have h_tend := tendsto_integral_spectralTwoPointTube_line_mul_f (spec.E k) f v
  rw [minkowskiFourierEvalTD_apply] at h_tend
  exact h_tend.const_mul _

noncomputable def toTwoPointSpectralFamily (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (a : Fin 3 → ℝ) :
    ForwardConeSpectralFamily Unit where
  m n := if n = 2 then m else 0
  c n _ k :=
    if hn : n = 2 then
      ⟪Ψ, spec.P (Fin.cast (ite_eq_left hn) k) (osSpatialTranslate D htrans a Φ)⟫_ℂ
    else 0
  p n _ k :=
    if hn : n = 2 then
      hn ▸ twoPointMomentum (euclidTimeVec (spec.E (Fin.cast (ite_eq_left hn) k)))
    else 0
  mem_forwardCone n _ k := by
    by_cases hn : n = 2
    · subst hn
      dsimp
      exact twoPointTimeMomentum_mem_forwardConeSpectralRegion (spec.energy_nonneg k)
    · exact False.elim (Fin.elim0 (Fin.cast (ite_eq_right hn) k))

@[simp]
theorem toTwoPointSpectralFamily_H_two (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (a : Fin 3 → ℝ)
    (α : Fin 2 → Unit) (z : Fin 2 → Fin 4 → ℂ) :
    (spec.toTwoPointSpectralFamily htrans Ψ Φ a).H 2 α z =
      spec.twoPointTubePropagator htrans Ψ Φ a z := by
  unfold ForwardConeSpectralFamily.H toTwoPointSpectralFamily
  dsimp
  rw [spec.twoPointTubePropagator_eq_sum_spectralTwoPointTube]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [vladimirov_kernel_twoPointMomentum_euclidTimeVec_eq_spectralTwoPointTube, mul_comm]

@[simp]
theorem toTwoPointSpectralFamily_W_two (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (a : Fin 3 → ℝ)
    (α : Fin 2 → Unit) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) :
    (spec.toTwoPointSpectralFamily htrans Ψ Φ a).toWightmanFamily 2 α f =
      spec.twoPointWightmanTD htrans Ψ Φ a f := by
  rw [ForwardConeSpectralFamily.toWightmanFamily_apply, spec.twoPointWightmanTD_apply]
  unfold toTwoPointSpectralFamily
  rfl

end OSSpectralDecomposition

lemma zero_mem_forwardConeSpectralRegion (n : ℕ) :
    (0 : Fin n → Fin 4 → ℝ) ∈ forwardConeSpectralRegion n := by
  refine ⟨Finset.sum_const_zero, fun k => ?_⟩
  change (∑ i ∈ Finset.univ.filter (· ≤ k), (0 : Fin 4 → ℝ)) ∈ closure forward_light_cone
  rw [Finset.sum_const_zero]
  exact zero_mem_closure_forward_light_cone

theorem schwinger_onePoint_eq_inner_osVacuum_osOneParticleState
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (α : Fin 1 → ι) (x : Fin 1 → Fin 4 → ℝ) :
    D.𝒮 1 α x =
      ⟪osVacuum D, osOneParticleState D (α 0) (euclidTimeVec 1) zero_lt_one⟫_ℂ := by
  have hα : α = fun _ : Fin 1 => α 0 := by
    ext i
    fin_cases i
    rfl
  calc D.𝒮 1 α x
      = D.𝒮 1 α 0 := osTranslationInvariant_onePoint_eq_zero_eval htrans α x
    _ = D.𝒮 1 (fun _ : Fin 1 => α 0) 0 := by rw [hα]
    _ = D.𝒮 1 (fun _ : Fin 1 => α 0) (fun _ : Fin 1 => euclidTimeVec 1) :=
        (osTranslationInvariant_onePoint_eq_zero_eval htrans
          (fun _ : Fin 1 => α 0) (fun _ : Fin 1 => euclidTimeVec 1)).symm
    _ = ⟪osVacuum D, osOneParticleState D (α 0) (euclidTimeVec 1) zero_lt_one⟫_ℂ :=
        (inner_osVacuum_osOneParticleState D (α 0) (euclidTimeVec 1) zero_lt_one).symm

namespace OSSpectralDecomposition

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D} {m : ℕ}

noncomputable def toLowPointSpectralFamily (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : ι → OSHilbert D) (a : Fin 3 → ℝ) :
    ForwardConeSpectralFamily ι where
  m n := if n = 0 then 1 else if n = 1 then 1 else if n = 2 then m else 0
  c n α k :=
    if hn0 : n = 0 then D.𝒮 0 (hn0 ▸ α) 0
    else if hn1 : n = 1 then D.𝒮 1 (hn1 ▸ α) 0
    else if hn2 : n = 2 then
      have hm :
          (if n = 0 then 1 else if n = 1 then 1 else if n = 2 then m else 0) = m := by
        rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_left hn2]
      ⟪Ψ ((hn2 ▸ α) 0),
        spec.P (Fin.cast hm k) (osSpatialTranslate D htrans a (Φ ((hn2 ▸ α) 1)))⟫_ℂ
    else 0
  p n _ k :=
    if hn0 : n = 0 then 0
    else if hn1 : n = 1 then 0
    else if hn2 : n = 2 then
      have hm :
          (if n = 0 then 1 else if n = 1 then 1 else if n = 2 then m else 0) = m := by
        rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_left hn2]
      hn2 ▸ twoPointMomentum (euclidTimeVec (spec.E (Fin.cast hm k)))
    else 0
  mem_forwardCone n _ k := by
    by_cases hn0 : n = 0
    · subst hn0
      dsimp
      exact zero_mem_forwardConeSpectralRegion 0
    · by_cases hn1 : n = 1
      · subst hn1
        dsimp
        exact zero_mem_forwardConeSpectralRegion 1
      · by_cases hn2 : n = 2
        · subst hn2
          dsimp
          exact twoPointTimeMomentum_mem_forwardConeSpectralRegion (spec.energy_nonneg k)
        · have hm0 :
              (if n = 0 then 1 else if n = 1 then 1 else if n = 2 then m else 0) = 0 := by
            rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hn2]
          exact False.elim (Fin.elim0 (Fin.cast hm0 k))

@[simp]
theorem toLowPointSpectralFamily_H_zero (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : ι → OSHilbert D) (a : Fin 3 → ℝ)
    (α : Fin 0 → ι) (z : Fin 0 → Fin 4 → ℂ) :
    (spec.toLowPointSpectralFamily htrans Ψ Φ a).H 0 α z = D.𝒮 0 α 0 := by
  change ∑ _k : Fin 1, D.𝒮 0 α 0 * vladimirov_kernel 0 z 0 = D.𝒮 0 α 0
  rw [Fin.sum_univ_one, vladimirov_kernel_zero_p_n, mul_one]

@[simp]
theorem toLowPointSpectralFamily_toSchwingerFamily_zero
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : ι → OSHilbert D) (a : Fin 3 → ℝ)
    (α : Fin 0 → ι) (x : Fin 0 → Fin 4 → ℝ) :
    (spec.toLowPointSpectralFamily htrans Ψ Φ a).toSchwingerFamily 0 α x = D.𝒮 0 α x := by
  rw [ForwardConeSpectralFamily.toSchwingerFamily_apply, toLowPointSpectralFamily_H_zero]
  have hx : x = 0 := Subsingleton.elim x 0
  rw [hx]

@[simp]
theorem toLowPointSpectralFamily_H_one (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : ι → OSHilbert D) (a : Fin 3 → ℝ)
    (α : Fin 1 → ι) (z : Fin 1 → Fin 4 → ℂ) :
    (spec.toLowPointSpectralFamily htrans Ψ Φ a).H 1 α z = D.𝒮 1 α 0 := by
  change ∑ _k : Fin 1, D.𝒮 1 α 0 * vladimirov_kernel 1 z 0 = D.𝒮 1 α 0
  rw [Fin.sum_univ_one, vladimirov_kernel_zero_p_n, mul_one]

@[simp]
theorem toLowPointSpectralFamily_toSchwingerFamily_one
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : ι → OSHilbert D) (a : Fin 3 → ℝ)
    (α : Fin 1 → ι) (x : Fin 1 → Fin 4 → ℝ) :
    (spec.toLowPointSpectralFamily htrans Ψ Φ a).toSchwingerFamily 1 α x = D.𝒮 1 α x := by
  rw [ForwardConeSpectralFamily.toSchwingerFamily_apply, toLowPointSpectralFamily_H_one]
  exact (osTranslationInvariant_onePoint_eq_zero_eval htrans α x).symm

@[simp]
theorem toLowPointSpectralFamily_H_two (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : ι → OSHilbert D) (a : Fin 3 → ℝ)
    (α : Fin 2 → ι) (z : Fin 2 → Fin 4 → ℂ) :
    (spec.toLowPointSpectralFamily htrans Ψ Φ a).H 2 α z =
      spec.twoPointTubePropagator htrans (Ψ (α 0)) (Φ (α 1)) a z := by
  unfold ForwardConeSpectralFamily.H toLowPointSpectralFamily
  dsimp
  rw [spec.twoPointTubePropagator_eq_sum_spectralTwoPointTube]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [vladimirov_kernel_twoPointMomentum_euclidTimeVec_eq_spectralTwoPointTube, mul_comm]

@[simp]
theorem toLowPointSpectralFamily_W_two (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : ι → OSHilbert D) (a : Fin 3 → ℝ)
    (α : Fin 2 → ι) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) :
    (spec.toLowPointSpectralFamily htrans Ψ Φ a).toWightmanFamily 2 α f =
      spec.twoPointWightmanTD htrans (Ψ (α 0)) (Φ (α 1)) a f := by
  rw [ForwardConeSpectralFamily.toWightmanFamily_apply, spec.twoPointWightmanTD_apply]
  unfold toLowPointSpectralFamily
  rfl

theorem toLowPointSpectralFamily_forwardConeSpectrumCondition
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : ι → OSHilbert D) (a : Fin 3 → ℝ) :
    ForwardConeSpectrumCondition
      (spec.toLowPointSpectralFamily htrans Ψ Φ a).toWightmanFamily :=
  (spec.toLowPointSpectralFamily htrans Ψ Φ a).forwardConeSpectrumCondition

theorem norm_toLowPointSpectralFamily_H_two_le
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : ι → OSHilbert D) (a : Fin 3 → ℝ)
    (α : Fin 2 → ι) {z : Fin 2 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 2) :
    ‖(spec.toLowPointSpectralFamily htrans Ψ Φ a).H 2 α z‖ ≤
      ‖Ψ (α 0)‖ * ‖Φ (α 1)‖ := by
  rw [spec.toLowPointSpectralFamily_H_two htrans Ψ Φ a α z]
  exact spec.norm_twoPointTubePropagator_le htrans (Ψ (α 0)) (Φ (α 1)) a hz

noncomputable def osCanonicalOneParticle
    (D : OSReflectionPositiveData R S) (α : ι) : OSHilbert D :=
  osOneParticleState D α (euclidTimeVec 1) zero_lt_one

theorem toLowPointSpectralFamily_toSchwingerFamily_two_oneParticle
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮)
    (x₀ y₀ : ι → Fin 4 → ℝ) (hx₀ : ∀ c, 0 < x₀ c 0) (hy₀ : ∀ c, 0 < y₀ c 0)
    (a : Fin 3 → ℝ) (α : Fin 2 → ι) {x : Fin 2 → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN 2) :
    (spec.toLowPointSpectralFamily htrans
      (fun c => osOneParticleState D c (x₀ c) (hx₀ c))
      (fun c => osOneParticleState D c (y₀ c) (hy₀ c))
      a).toSchwingerFamily 2 α x =
      ∑ β₀ : ι, S.C (α 0) β₀ *
        D.𝒮 2 (osConcatIdx 1 1 (fun _ => β₀) (fun _ => α 1))
          (osConcatPoint 1 1 (fun _ => x₀ (α 0))
            (fun _ => y₀ (α 1) + euclidSpatialVec a + euclidTimeVec (x 1 0 - x 0 0))) := by
  rw [ForwardConeSpectralFamily.toSchwingerFamily_apply,
      spec.toLowPointSpectralFamily_H_two]
  exact spec.twoPointTubePropagator_oneParticle_wickEmbedN_eq_schwinger htrans
    (α 0) (α 1) (x₀ (α 0)) (y₀ (α 1)) (hx₀ (α 0)) (hy₀ (α 1)) a hx

theorem toLowPointSpectralFamily_toSchwingerFamily_two_oneParticle_diag
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮)
    (hdiag : DiagonalStarStructure S)
    (x₀ y₀ : ι → Fin 4 → ℝ) (hx₀ : ∀ c, 0 < x₀ c 0) (hy₀ : ∀ c, 0 < y₀ c 0)
    (a : Fin 3 → ℝ) (c : ι) {x : Fin 2 → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN 2) :
    (spec.toLowPointSpectralFamily htrans
      (fun d => osOneParticleState D d (x₀ d) (hx₀ d))
      (fun d => osOneParticleState D d (y₀ d) (hy₀ d))
      a).toSchwingerFamily 2 (fun _ => c) x =
      S.C c c *
        D.𝒮 2 (fun _ => c)
          (osConcatPoint 1 1 (fun _ => x₀ c)
            (fun _ => y₀ c + euclidSpatialVec a + euclidTimeVec (x 1 0 - x 0 0))) := by
  rw [ForwardConeSpectralFamily.toSchwingerFamily_apply,
      spec.toLowPointSpectralFamily_H_two,
      spec.twoPointTubePropagator_wickEmbedN_eq_osComplexPropagator htrans _ _ a hx]
  exact osComplexPropagator_real_oneParticle_diag_eq
    spec.toOSHolomorphicSemigroup htrans hdiag c (x₀ c) (y₀ c) (hx₀ c) (hy₀ c)
    (x 1 0 - x 0 0) (sub_nonneg.mpr (le_of_lt (hx 0 (by decide)))) a

theorem lowPoint_reconstruction_master
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮)
    (x₀ y₀ : ι → Fin 4 → ℝ) (hx₀ : ∀ c, 0 < x₀ c 0) (hy₀ : ∀ c, 0 < y₀ c 0)
    (a : Fin 3 → ℝ) :
    let Ψ : ι → OSHilbert D := fun c => osOneParticleState D c (x₀ c) (hx₀ c)
    let Φ : ι → OSHilbert D := fun c => osOneParticleState D c (y₀ c) (hy₀ c)
    let F := spec.toLowPointSpectralFamily htrans Ψ Φ a
    (∀ (α : Fin 0 → ι) (x : Fin 0 → Fin 4 → ℝ),
      F.toSchwingerFamily 0 α x = D.𝒮 0 α x) ∧
    (∀ (α : Fin 1 → ι) (x : Fin 1 → Fin 4 → ℝ),
      F.toSchwingerFamily 1 α x = D.𝒮 1 α x) ∧
    (∀ (α : Fin 2 → ι) (x : Fin 2 → Fin 4 → ℝ),
      x ∈ orderedEuclidN 2 →
      F.toSchwingerFamily 2 α x =
        ∑ β₀ : ι, S.C (α 0) β₀ *
          D.𝒮 2 (osConcatIdx 1 1 (fun _ => β₀) (fun _ => α 1))
            (osConcatPoint 1 1 (fun _ => x₀ (α 0))
              (fun _ => y₀ (α 1) + euclidSpatialVec a + euclidTimeVec (x 1 0 - x 0 0)))) ∧
    ForwardConeSpectrumCondition F.toWightmanFamily ∧
    TubeTranslationInvariant F.toTubeExtension ∧
    (∀ (α : Fin 2 → ι) (z : Fin 2 → Fin 4 → ℂ),
      z ∈ forward_tube_n 2 → ‖F.H 2 α z‖ ≤ ‖Ψ (α 0)‖ * ‖Φ (α 1)‖) := by
  intro Ψ Φ F
  refine ⟨spec.toLowPointSpectralFamily_toSchwingerFamily_zero htrans Ψ Φ a,
    spec.toLowPointSpectralFamily_toSchwingerFamily_one htrans Ψ Φ a,
    fun α x hx =>
      spec.toLowPointSpectralFamily_toSchwingerFamily_two_oneParticle htrans x₀ y₀ hx₀ hy₀ a α hx,
    spec.toLowPointSpectralFamily_forwardConeSpectrumCondition htrans Ψ Φ a,
    F.tubeTranslationInvariant,
    fun α z hz => spec.norm_toLowPointSpectralFamily_H_two_le htrans Ψ Φ a α hz⟩

end OSSpectralDecomposition

noncomputable def multiPointTimeMomentum (n : ℕ) (E : Fin (n - 1) → ℝ) :
    Fin n → Fin 4 → ℝ :=
  fun i =>
    (if hi : i.val < n - 1 then euclidTimeVec (E ⟨i.val, hi⟩) else 0) -
    (if hi0 : 0 < i.val then
      euclidTimeVec (E ⟨i.val - 1, Nat.sub_lt_sub_right hi0 i.isLt⟩)
    else 0)

@[simp]
lemma multiPointTimeMomentum_zero (E : Fin 0 → ℝ) :
    multiPointTimeMomentum 0 E = 0 :=
  Subsingleton.elim _ _

@[simp]
lemma multiPointTimeMomentum_one (E : Fin 0 → ℝ) :
    multiPointTimeMomentum 1 E = 0 := by
  ext i μ
  fin_cases i
  simp [multiPointTimeMomentum]

lemma partial_sum_multiPointTimeMomentum_range (n : ℕ) (E : Fin (n - 1) → ℝ)
    (m : ℕ) (hm : m ≤ n) :
    (∑ j ∈ Finset.range m,
      ((if hj : j < n - 1 then euclidTimeVec (E ⟨j, hj⟩) else 0) -
       (if hj0 : j - 1 < n - 1 ∧ 0 < j then
         euclidTimeVec (E ⟨j - 1, hj0.1⟩)
       else 0))) =
      if _ : m = 0 then 0
      else if hm_lt : m - 1 < n - 1 then euclidTimeVec (E ⟨m - 1, hm_lt⟩) else 0 := by
  induction m with
  | zero =>
    simp
  | succ r ih =>
    have hr_le : r ≤ n := Nat.le_of_succ_le hm
    rw [Finset.sum_range_succ, ih hr_le]
    by_cases hr0 : r = 0
    · subst hr0
      simp
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hr_lt : r - 1 < n - 1 := by omega
      have h_cond : r - 1 < n - 1 ∧ 0 < r := ⟨hr_lt, hr_pos⟩
      rw [dite_eq_right hr0, dite_eq_left hr_lt, dite_eq_left h_cond,
        dite_eq_right (Nat.succ_ne_zero r)]
      simp only [Nat.add_sub_cancel, add_sub_cancel]

lemma partial_sum_multiPointTimeMomentum (n : ℕ) (E : Fin (n - 1) → ℝ) (k : Fin n) :
    (∑ i ∈ Finset.univ.filter (· ≤ k), multiPointTimeMomentum n E i) =
      if hk : k.val < n - 1 then euclidTimeVec (E ⟨k.val, hk⟩) else 0 := by
  have h_eq := partial_sum_p_eq n (multiPointTimeMomentum n E) k
    (fun j =>
      (if hj : j < n - 1 then euclidTimeVec (E ⟨j, hj⟩) else 0) -
      (if hj0 : j - 1 < n - 1 ∧ 0 < j then
        euclidTimeVec (E ⟨j - 1, hj0.1⟩)
      else 0))
    (fun i => by
      dsimp [multiPointTimeMomentum]
      congr 1
      by_cases hi0 : 0 < i.val
      · have hi_lt : i.val - 1 < n - 1 := Nat.sub_lt_sub_right hi0 i.isLt
        rw [dite_eq_left hi0, dite_eq_left ⟨hi_lt, hi0⟩]
      · have h_not : ¬(i.val - 1 < n - 1 ∧ 0 < i.val) := fun h => hi0 h.2
        rw [dite_eq_right hi0, dite_eq_right h_not])
  dsimp [partial_sum_p] at h_eq
  rw [h_eq, partial_sum_multiPointTimeMomentum_range n E (k.val + 1) k.isLt]
  simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]

lemma sum_multiPointTimeMomentum (n : ℕ) (E : Fin (n - 1) → ℝ) :
    ∑ i : Fin n, multiPointTimeMomentum n E i = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have h_univ : (Finset.univ : Finset (Fin (m + 1))) =
        Finset.univ.filter (· ≤ ⟨m, Nat.lt_succ_self m⟩) := by
      ext i
      simp [Fin.le_iff_val_le_val, Nat.le_of_lt_succ i.isLt]
    rw [h_univ, partial_sum_multiPointTimeMomentum (m + 1) E ⟨m, Nat.lt_succ_self m⟩]
    simp

theorem multiPointTimeMomentum_mem_forwardConeSpectralRegion {n : ℕ}
    {E : Fin (n - 1) → ℝ} (hE : ∀ i : Fin (n - 1), 0 ≤ E i) :
    multiPointTimeMomentum n E ∈ forwardConeSpectralRegion n := by
  refine ⟨sum_multiPointTimeMomentum n E, fun k => ?_⟩
  rw [partial_sum_multiPointTimeMomentum]
  split_ifs with hk
  · exact euclidTimeVec_mem_closure_forward_light_cone (hE ⟨k.val, hk⟩)
  · exact zero_mem_closure_forward_light_cone

lemma minkowskiInnerC_multiPointTimeMomentum_sum (n : ℕ) (E : Fin (n - 1) → ℝ)
    (z : Fin n → Fin 4 → ℂ) :
    (∑ k : Fin n, minkowskiInnerC (fun μ => (multiPointTimeMomentum n E k μ : ℂ)) (z k)) =
      ∑ i : Fin (n - 1),
        (E i : ℂ) * (z ⟨i.val, fin_sub_one_lt i⟩ 0 -
          z ⟨i.val + 1, fin_sub_one_add_one_lt i⟩ 0) := by
  have h_term : ∀ k : Fin n,
      minkowskiInnerC (fun μ => (multiPointTimeMomentum n E k μ : ℂ)) (z k) =
        (if hk : k.val < n - 1 then (E ⟨k.val, hk⟩ : ℂ) * z k 0 else 0) -
        (if hk0 : 0 < k.val then
          (E ⟨k.val - 1, Nat.sub_lt_sub_right hk0 k.isLt⟩ : ℂ) * z k 0
        else 0) := by
    intro k
    have h0 :
        multiPointTimeMomentum n E k 0 =
          (if hk : k.val < n - 1 then E ⟨k.val, hk⟩ else 0) -
          (if hk0 : 0 < k.val then
            E ⟨k.val - 1, Nat.sub_lt_sub_right hk0 k.isLt⟩
          else 0) := by
      dsimp [multiPointTimeMomentum, euclidTimeVec]
      congr 1 <;> split_ifs <;> rfl
    have h_sp : ∀ (μ : Fin 4), μ ≠ 0 → multiPointTimeMomentum n E k μ = 0 := by
      intro μ hμ
      dsimp [multiPointTimeMomentum]
      have ha :
          (if hi : k.val < n - 1 then euclidTimeVec (E ⟨k.val, hi⟩) else 0) μ = 0 := by
        split_ifs
        · exact ite_eq_right hμ
        · rfl
      have hb :
          (if hi0 : 0 < k.val then
            euclidTimeVec (E ⟨k.val - 1, Nat.sub_lt_sub_right hi0 k.isLt⟩)
          else 0) μ = 0 := by
        split_ifs
        · exact ite_eq_right hμ
        · rfl
      rw [ha, hb, sub_self]
    dsimp [minkowskiInnerC]
    rw [h0, h_sp 1 (by decide), h_sp 2 (by decide), h_sp 3 (by decide)]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_sub, sub_mul]
    congr 1 <;> split_ifs <;> simp
  simp_rw [h_term, Finset.sum_sub_distrib]
  cases n with
  | zero => simp
  | succ m =>
    have h_lhs1 :
        (∑ k : Fin (m + 1),
          if hk : k.val < m then (E ⟨k.val, hk⟩ : ℂ) * z k 0 else 0) =
        ∑ i : Fin m, (E i : ℂ) * z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta, Fin.val_last,
        lt_self_iff_false, add_zero]
      rfl
    have h_lhs2 :
        (∑ k : Fin (m + 1),
          if hk0 : 0 < k.val then
            (E ⟨k.val - 1, Nat.sub_lt_sub_right hk0 k.isLt⟩ : ℂ) * z k 0
          else 0) =
        ∑ i : Fin m, (E i : ℂ) * z ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Fin.val_succ,
        Nat.succ_pos, Nat.add_sub_cancel, zero_add]
      rfl
    change (∑ k : Fin (m + 1),
        if hk : k.val < m then (E ⟨k.val, hk⟩ : ℂ) * z k 0 else 0) -
      (∑ k : Fin (m + 1),
        if hk0 : 0 < k.val then
          (E ⟨k.val - 1, Nat.sub_lt_sub_right hk0 k.isLt⟩ : ℂ) * z k 0
        else 0) =
      ∑ i : Fin m,
        (E i : ℂ) * (z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ 0 -
          z ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ 0)
    rw [h_lhs1, h_lhs2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring

theorem vladimirov_kernel_multiPointTimeMomentum_eq_spectralMultiPointTube
    (n : ℕ) (E : Fin (n - 1) → ℝ) (z : Fin n → Fin 4 → ℂ) :
    vladimirov_kernel n z (multiPointTimeMomentum n E) =
      spectralMultiPointTube n E z := by
  unfold vladimirov_kernel spectralMultiPointTube laplaceExp tubeWickTimeDiff
  rw [minkowskiInnerC_multiPointTimeMomentum_sum, ← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change -Complex.I *
      ((E i : ℂ) * (z ⟨i.val, fin_sub_one_lt i⟩ 0 -
        z ⟨i.val + 1, fin_sub_one_add_one_lt i⟩ 0)) =
    -(-Complex.I * (z ⟨i.val + 1, fin_sub_one_succ_lt i⟩ 0 -
      z ⟨i.val, fin_sub_one_lt i⟩ 0)) * (E i : ℂ)
  ring

theorem tendsto_integral_spectralMultiPointTube_line_mul_f (n : ℕ) (E : Fin (n - 1) → ℝ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        spectralMultiPointTube n E (tubeBoundaryLine n x v t) * f x)
      (𝓝[>] 0)
      (𝓝 (minkowskiFourierEvalTD n (multiPointTimeMomentum n E) f)) := by
  have h_eq : (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        spectralMultiPointTube n E (tubeBoundaryLine n x v t) * f x) =
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        vladimirov_kernel n (tubeBoundaryLine n x v t)
          (multiPointTimeMomentum n E) * f x) := by
    ext t
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    rw [vladimirov_kernel_multiPointTimeMomentum_eq_spectralMultiPointTube]
  rw [h_eq, minkowskiFourierEvalTD_apply]
  exact tendsto_integral_vladimirov_kernel_line_mul_f n f
    (multiPointTimeMomentum n E) v

theorem integrable_spectralMultiPointTube_line_mul_f (n : ℕ) (E : Fin (n - 1) → ℝ)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ) (t : ℝ) :
    Integrable (fun x : Fin n → Fin 4 → ℝ =>
      spectralMultiPointTube n E (tubeBoundaryLine n x v t) * f x) volume := by
  have h_eq : (fun x : Fin n → Fin 4 → ℝ =>
      spectralMultiPointTube n E (tubeBoundaryLine n x v t) * f x) =
      (fun x : Fin n → Fin 4 → ℝ =>
        vladimirov_kernel n (tubeBoundaryLine n x v t)
          (multiPointTimeMomentum n E) * f x) := by
    ext x
    rw [vladimirov_kernel_multiPointTimeMomentum_eq_spectralMultiPointTube]
  rw [h_eq]
  exact integrable_vladimirov_kernel_line_mul_f n f (multiPointTimeMomentum n E) v t

structure OSReconstructionData {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData) where
  m_spec : ℕ
  spec : OSSpectralDecomposition hOS.toReflectionPositiveData
    (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
      hOS.os1_translation hcluster)
    m_spec
  F : ForwardConeSpectralFamily ι
  schwinger_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ orderedEuclidN n → 𝒮 n α x = F.toSchwingerFamily n α x
  tube_covariant : TubeCovariant R F.toTubeExtension
  tube_pct : TubePCT η R F.toTubeExtension
  poincare : PoincareCovariant R F.toWightmanFamily
  weakLocality : WeakLocality η F.toWightmanFamily
  positivity : Positivity S F.toWightmanFamily

namespace ForwardConeSpectralFamily

variable {ι : Type*}

noncomputable def negCompRevCLM (n : ℕ) :
    (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => -(z ∘ Fin.rev)
      map_add' := fun x y => by ext i μ; simp [add_comm]
      map_smul' := fun c x => by ext i μ; simp }

@[simp]
lemma negCompRevCLM_apply (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    negCompRevCLM n z = -(z ∘ Fin.rev) := rfl

lemma wickEmbedN_neg_comp_rev (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    wickEmbedN n (-(x ∘ Fin.rev)) = -(wickEmbedN n x ∘ Fin.rev) := by
  rw [wickEmbedN_neg, wickEmbedN_comp_rev]

theorem analyticAt_H_neg_rev (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    AnalyticAt ℂ (fun w : Fin n → Fin 4 → ℂ => F.H n α (-(w ∘ Fin.rev))) z := by
  have h_eq : (fun w : Fin n → Fin 4 → ℂ => F.H n α (-(w ∘ Fin.rev))) =
      (F.H n α) ∘ (negCompRevCLM n) := rfl
  rw [h_eq]
  exact (F.analyticAt_H n α (negCompRevCLM n z)).comp ((negCompRevCLM n).analyticAt z)

theorem analyticOnNhd_H_neg_rev (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOnNhd ℂ (fun w : Fin n → Fin 4 → ℂ => F.H n α (-(w ∘ Fin.rev))) s :=
  fun z _ => F.analyticAt_H_neg_rev n α z

theorem analyticOn_H_neg_rev (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOn ℂ (fun w : Fin n → Fin 4 → ℂ => F.H n α (-(w ∘ Fin.rev))) s :=
  (F.analyticOnNhd_H_neg_rev n α s).analyticOn

theorem tubeWeakLocality_of_posOrderedEuclidN (F : ForwardConeSpectralFamily ι) {η : ℂ}
    (h_euclid : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (wickEmbedN n (-(x ∘ Fin.rev))) =
        η ^ (n * (n - 1) / 2) * F.toSchwingerFamily n (α ∘ Fin.rev) x) :
    TubeWeakLocality η F.toTubeExtension := by
  intro n α z hz
  refine analyticOn_forward_tube_eq_of_posOrderedEuclidN_eq n
    (F.analyticOn_H_neg_rev n α (forward_tube_n n))
    (analyticOn_const.mul (F.analyticOn_H n (α ∘ Fin.rev) (forward_tube_n n)))
    (fun x hx => ?_) hz
  change F.H n α (-(wickEmbedN n x ∘ Fin.rev)) =
    η ^ (n * (n - 1) / 2) * F.toSchwingerFamily n (α ∘ Fin.rev) x
  rw [← wickEmbedN_neg_comp_rev n x]
  exact h_euclid n α x hx

noncomputable def spinorPhiRealCLM (n : ℕ) (A : SL2C) :
    (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => spinorPhi (A, sl2c_conj A) • z
      map_add' := fun x y => by
        ext i μ
        change ((spinorPhi (A, sl2c_conj A)).val.val.mulVec (x i + y i)) μ =
          ((spinorPhi (A, sl2c_conj A)).val.val.mulVec (x i)) μ +
          ((spinorPhi (A, sl2c_conj A)).val.val.mulVec (y i)) μ
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c x => by
        ext i μ
        change ((spinorPhi (A, sl2c_conj A)).val.val.mulVec (c • x i)) μ =
          c * ((spinorPhi (A, sl2c_conj A)).val.val.mulVec (x i)) μ
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }

@[simp]
lemma spinorPhiRealCLM_apply (n : ℕ) (A : SL2C) (z : Fin n → Fin 4 → ℂ) :
    spinorPhiRealCLM n A z = spinorPhi (A, sl2c_conj A) • z := rfl

theorem analyticAt_H_spinorPhi (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (A : SL2C) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    AnalyticAt ℂ
      (fun w : Fin n → Fin 4 → ℂ => F.H n α (spinorPhi (A, sl2c_conj A) • w)) z := by
  have h_eq :
      (fun w : Fin n → Fin 4 → ℂ => F.H n α (spinorPhi (A, sl2c_conj A) • w)) =
      (F.H n α) ∘ (spinorPhiRealCLM n A) := rfl
  rw [h_eq]
  exact (F.analyticAt_H n α (spinorPhiRealCLM n A z)).comp
    ((spinorPhiRealCLM n A).analyticAt z)

theorem analyticOnNhd_H_spinorPhi (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (A : SL2C) (α : Fin n → ι) (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOnNhd ℂ
      (fun w : Fin n → Fin 4 → ℂ => F.H n α (spinorPhi (A, sl2c_conj A) • w)) s :=
  fun z _ => F.analyticAt_H_spinorPhi n A α z

theorem analyticOn_H_spinorPhi (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (A : SL2C) (α : Fin n → ι) (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOn ℂ
      (fun w : Fin n → Fin 4 → ℂ => F.H n α (spinorPhi (A, sl2c_conj A) • w)) s :=
  (F.analyticOnNhd_H_spinorPhi n A α s).analyticOn

theorem tubeCovariant_of_posOrderedEuclidN [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι)
    (R : HolomorphicLorentzRep ι)
    (h_euclid : ∀ (n : ℕ) (A : SL2C) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (spinorPhi (A, sl2c_conj A) • wickEmbedN n x) =
        ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.toSchwingerFamily n β x) :
    TubeCovariant R F.toTubeExtension := by
  intro n A z hz _hAz α
  have h_rhs_analytic :
      AnalyticOn ℂ
        (fun w : Fin n → Fin 4 → ℂ =>
          ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β w)
        (forward_tube_n n) := by
    refine AnalyticOnNhd.analyticOn (fun w _ => ?_)
    refine analyticAt_finset_sum_normed Finset.univ (fun β _ => ?_)
    exact analyticAt_const.mul (F.analyticAt_H n β w)
  refine analyticOn_forward_tube_eq_of_posOrderedEuclidN_eq n
    (F.analyticOn_H_spinorPhi n A α (forward_tube_n n))
    h_rhs_analytic
    (fun x hx => h_euclid n A α x hx) hz

theorem integrable_H_real_mul_f (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    Integrable (fun x : Fin n → Fin 4 → ℝ => F.H n α (coeReal n x) * f x) volume := by
  have h_eq : (fun x : Fin n → Fin 4 → ℝ => F.H n α (coeReal n x) * f x) =
      fun x : Fin n → Fin 4 → ℝ =>
        ∑ k : Fin (F.m n), F.c n α k *
          (vladimirov_kernel n (tubeBoundaryLine n x 0 0) (F.p n α k) * f x) := by
    ext x
    have h0 : tubeBoundaryLine n x 0 0 = coeReal n x := by
      ext i μ
      simp [tubeBoundaryLine, coeReal]
    rw [← h0]
    dsimp [H]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => mul_assoc _ _ _)
  rw [h_eq]
  exact integrable_finsetSum Finset.univ (fun k _ =>
    (integrable_vladimirov_kernel_line_mul_f n f (F.p n α k) 0 0).const_mul (F.c n α k))

theorem toWightmanFamily_eq_integral_H_real (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    F.toWightmanFamily n α f =
      ∫ x : Fin n → Fin 4 → ℝ, F.H n α (coeReal n x) * f x := by
  have h_line0 : ∀ x : Fin n → Fin 4 → ℝ, tubeBoundaryLine n x 0 0 = coeReal n x := by
    intro x
    ext i k
    simp [tubeBoundaryLine, coeReal]
  have h_lhs :
      (∫ x : Fin n → Fin 4 → ℝ, F.H n α (coeReal n x) * f x) =
        ∫ x : Fin n → Fin 4 → ℝ, F.H n α (tubeBoundaryLine n x 0 0) * f x := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    rw [h_line0 x]
  rw [F.toWightmanFamily_apply, h_lhs, F.integral_H_line_mul_f n α f 0 0]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_vladimirov_kernel_line_mul_f n f (F.p n α k) 0 0]
  simp

theorem H_rev_of_weakLocality (F : ForwardConeSpectralFamily ι) {η : ℂ}
    (hloc : WeakLocality η F.toWightmanFamily)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    F.H n α z = η ^ (n * (n - 1) / 2) * F.H n (α ∘ Fin.rev) (z ∘ Fin.rev) :=
  entire_H_rev_of_weakLocality F.toTubeExtension F.analyticAt_H hloc n α z

theorem global_weakLocality_of_H_rev (F : ForwardConeSpectralFamily ι) {η : ℂ}
    (h_rev : ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
      F.H n α z = η ^ (n * (n - 1) / 2) * F.H n (α ∘ Fin.rev) (z ∘ Fin.rev))
    (n : ℕ) (α : Fin n → ι) (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x (Fin.rev i)) = f x) :
    F.toWightmanFamily n α f =
      η ^ (n * (n - 1) / 2) * F.toWightmanFamily n (α ∘ Fin.rev) f' := by
  rw [F.toWightmanFamily_eq_integral_H_real, F.toWightmanFamily_eq_integral_H_real,
      ← MeasureTheory.integral_const_mul,
      ← integral_comp_rev n (fun x : Fin n → Fin 4 → ℝ =>
        η ^ (n * (n - 1) / 2) * (F.H n (α ∘ Fin.rev) (coeReal n x) * f' x))]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  dsimp only
  have h_coe : coeReal n (fun i => x (Fin.rev i)) = coeReal n x ∘ Fin.rev := rfl
  rw [h_rev n α (coeReal n x), h_coe, hf' x, mul_assoc]

theorem weakLocality_of_H_rev (F : ForwardConeSpectralFamily ι) {η : ℂ}
    (h_rev : ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
      F.H n α z = η ^ (n * (n - 1) / 2) * F.H n (α ∘ Fin.rev) (z ∘ Fin.rev)) :
    WeakLocality η F.toWightmanFamily :=
  fun n α f f' _hf_supp hf' => F.global_weakLocality_of_H_rev h_rev n α f f' hf'

theorem weakLocality_iff_H_rev (F : ForwardConeSpectralFamily ι) {η : ℂ} :
    WeakLocality η F.toWightmanFamily ↔
      ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
        F.H n α z = η ^ (n * (n - 1) / 2) * F.H n (α ∘ Fin.rev) (z ∘ Fin.rev) :=
  ⟨F.H_rev_of_weakLocality, F.weakLocality_of_H_rev⟩

theorem poincareCovariant_of_tubeCovariant [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι) (R : HolomorphicLorentzRep ι)
    (h_tcov : TubeCovariant R F.toTubeExtension) :
    PoincareCovariant R F.toWightmanFamily :=
  poincareCovariant_of_tubeCovariant_general R F.toWightmanFamily F.toTubeExtension
    h_tcov F.tubeTranslationInvariant

theorem tubeCovariant_of_poincareCovariant [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι) (R : HolomorphicLorentzRep ι)
    (h_poinc : PoincareCovariant R F.toWightmanFamily) :
    TubeCovariant R F.toTubeExtension := by
  intro n A z _hz _hAz α
  have hG₁ : AnalyticOnNhd ℂ
      (fun w : Fin n → Fin 4 → ℂ => F.H n α (spinorPhi (A, sl2c_conj A) • w)) Set.univ :=
    F.analyticOnNhd_H_spinorPhi n A α Set.univ
  have hG₂ : AnalyticOnNhd ℂ
      (fun w : Fin n → Fin 4 → ℂ =>
        ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β w) Set.univ :=
    fun w _ => analyticAt_finset_sum_normed Finset.univ
      (fun β _ => analyticAt_const.mul (F.analyticAt_H n β w))
  refine analyticOnNhd_univ_eq_of_schwartz_integral_eq n hG₁ hG₂ (fun f => ?_) z
  have h_lhs :
      (∫ x : Fin n → Fin 4 → ℝ,
        F.H n α (spinorPhi (A, sl2c_conj A) • coeReal n x) * f x) =
      F.toWightmanFamily n α (schwartzLorentzCLM n A⁻¹ f) := by
    rw [F.toWightmanFamily_eq_integral_H_real]
    have h_mp := measurePreserving_lorentzEquiv_n n A
    have h_emb := (lorentzEquiv n A).toHomeomorph.measurableEmbedding
    rw [← h_mp.integral_comp h_emb
      (fun y : Fin n → Fin 4 → ℝ =>
        F.H n α (coeReal n y) * schwartzLorentzCLM n A⁻¹ f y)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    have h_coe : coeReal n (lorentzEquiv n A x) =
        spinorPhi (A, sl2c_conj A) • coeReal n x := by
      ext i μ
      exact congrFun (lorentzOfSL2C_mulVec_coe A (x i)) μ
    have h_rel : schwartzLorentzCLM n A⁻¹ f (lorentzEquiv n A x) = f x :=
      schwartzLorentz_rel n A f x
    rw [h_coe, h_rel]
  have h_rhs :
      (∫ x : Fin n → Fin 4 → ℝ,
        (∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β (coeReal n x)) * f x) =
      ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.toWightmanFamily n β f := by
    simp_rw [F.toWightmanFamily_eq_integral_H_real n _ f, ← MeasureTheory.integral_const_mul]
    rw [← integral_finsetSum Finset.univ (fun β _ =>
      (F.integrable_H_real_mul_f n β f).const_mul (∏ i, R.rep A (α i) (β i)))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun β _ => mul_assoc _ _ _)
  rw [h_lhs, h_rhs]
  exact wightman_lorentz_cov R F.toWightmanFamily h_poinc n A f α

theorem tubeCovariant_iff_poincareCovariant [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι) (R : HolomorphicLorentzRep ι) :
    TubeCovariant R F.toTubeExtension ↔ PoincareCovariant R F.toWightmanFamily :=
  ⟨F.poincareCovariant_of_tubeCovariant R, F.tubeCovariant_of_poincareCovariant R⟩

theorem wightman_pct_of_weakLocality [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (hloc : WeakLocality η F.toWightmanFamily) :
    WightmanPCT η R F.toWightmanFamily :=
  wightman_pct_of_weakLocality_general R F.toWightmanFamily F.toTubeExtension
    h_tcov F.tubeTranslationInvariant hloc

theorem weakLocality_of_wightman_pct [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (h_pct : WightmanPCT η R F.toWightmanFamily) :
    WeakLocality η F.toWightmanFamily :=
  entire_weakLocality_of_tubePCT R F.toWightmanFamily F.toTubeExtension
    F.analyticAt_H h_tcov
    (tubePCT_of_wightmanPCT R F.toWightmanFamily F.toTubeExtension h_tcov h_pct)

theorem wightman_pct_iff_weakLocality [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_tcov : TubeCovariant R F.toTubeExtension) :
    WightmanPCT η R F.toWightmanFamily ↔ WeakLocality η F.toWightmanFamily :=
  ⟨F.weakLocality_of_wightman_pct R h_tcov, F.wightman_pct_of_weakLocality R h_tcov⟩

theorem wightman_pct_iff_weakLocality_of_poincare [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_poinc : PoincareCovariant R F.toWightmanFamily) :
    WightmanPCT η R F.toWightmanFamily ↔ WeakLocality η F.toWightmanFamily :=
  F.wightman_pct_iff_weakLocality R (F.tubeCovariant_of_poincareCovariant R h_poinc)

theorem tubeWeakLocality_of_weakLocality [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (h_pt : TubePTScalar R F.toTubeExtension)
    (hloc : WeakLocality η F.toWightmanFamily) :
    TubeWeakLocality η F.toTubeExtension :=
  tubeWeakLocality_of_weakLocality_general R F.toWightmanFamily F.toTubeExtension
    h_tcov h_pt hloc

theorem weakLocality_of_tubeWeakLocality [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (h_pt : TubePTScalar R F.toTubeExtension)
    (h_tloc : TubeWeakLocality η F.toTubeExtension) :
    WeakLocality η F.toWightmanFamily :=
  entire_weakLocality_of_tubePCT R F.toWightmanFamily F.toTubeExtension
    F.analyticAt_H h_tcov
    (tubePCT_of_tubeWeakLocality_general R F.toTubeExtension h_pt h_tloc)

theorem weakLocality_iff_tubeWeakLocality [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (h_pt : TubePTScalar R F.toTubeExtension) :
    WeakLocality η F.toWightmanFamily ↔ TubeWeakLocality η F.toTubeExtension :=
  ⟨F.tubeWeakLocality_of_weakLocality R h_tcov h_pt,
   F.weakLocality_of_tubeWeakLocality R h_tcov h_pt⟩

theorem weakLocality_iff_tubeWeakLocality_trivialRep
    (F : ForwardConeSpectralFamily Unit) {η : ℂ}
    (h_tcov : TubeCovariant trivialRep F.toTubeExtension) :
    WeakLocality η F.toWightmanFamily ↔ TubeWeakLocality η F.toTubeExtension :=
  F.weakLocality_iff_tubeWeakLocality trivialRep h_tcov
    (tubePTScalar_trivialRep F.toTubeExtension)

theorem weakLocality_iff_tubeWeakLocality_leftWeylRep
    (F : ForwardConeSpectralFamily (Fin 2)) {η : ℂ}
    (h_tcov : TubeCovariant leftWeylRep F.toTubeExtension) :
    WeakLocality η F.toWightmanFamily ↔ TubeWeakLocality η F.toTubeExtension :=
  F.weakLocality_iff_tubeWeakLocality leftWeylRep h_tcov
    (tubePTScalar_leftWeylRep F.toTubeExtension h_tcov)

theorem weakLocality_iff_tubeWeakLocality_rightWeylRep
    (F : ForwardConeSpectralFamily (Fin 2)) {η : ℂ}
    (h_tcov : TubeCovariant rightWeylRep F.toTubeExtension) :
    WeakLocality η F.toWightmanFamily ↔ TubeWeakLocality η F.toTubeExtension :=
  F.weakLocality_iff_tubeWeakLocality rightWeylRep h_tcov
    (tubePTScalar_rightWeylRep F.toTubeExtension)

theorem tubePCT_of_posOrderedEuclidN [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_euclid : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (wickEmbedN n (-(x ∘ Fin.rev))) =
        η ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → ι,
            (∏ i, R.σ (-1, 1) (α i) (β i)) * F.toSchwingerFamily n (β ∘ Fin.rev) x) :
    TubePCT η R F.toTubeExtension := by
  intro n α z hz
  have h_rhs_an : AnalyticOn ℂ
      (fun w : Fin n → Fin 4 → ℂ =>
        η ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * F.H n (β ∘ Fin.rev) w)
      (forward_tube_n n) := by
    refine AnalyticOnNhd.analyticOn (fun w _ => analyticAt_const.mul ?_)
    refine analyticAt_finset_sum_normed Finset.univ (fun β _ => analyticAt_const.mul ?_)
    exact F.analyticAt_H n (β ∘ Fin.rev) w
  refine analyticOn_forward_tube_eq_of_posOrderedEuclidN_eq n
    (F.analyticOn_H_neg_rev n α (forward_tube_n n)) h_rhs_an (fun x hx => ?_) hz
  change F.H n α (-(wickEmbedN n x ∘ Fin.rev)) =
    η ^ (n * (n - 1) / 2) *
      ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * F.toSchwingerFamily n (β ∘ Fin.rev) x
  rw [← wickEmbedN_neg_comp_rev n x]
  exact h_euclid n α x hx

theorem weakLocality_of_tubePCT [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (hpct : TubePCT η R F.toTubeExtension) :
    WeakLocality η F.toWightmanFamily :=
  entire_weakLocality_of_tubePCT R F.toWightmanFamily F.toTubeExtension
    F.analyticAt_H h_tcov hpct

theorem tubePCT_of_weakLocality_self [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (hloc : WeakLocality η F.toWightmanFamily) :
    TubePCT η R F.toTubeExtension :=
  tubePCT_of_weakLocality R F.toWightmanFamily F.toTubeExtension h_tcov hloc

theorem tubePCT_iff_weakLocality [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_tcov : TubeCovariant R F.toTubeExtension) :
    TubePCT η R F.toTubeExtension ↔ WeakLocality η F.toWightmanFamily :=
  entire_tubePCT_iff_weakLocality R F.toWightmanFamily F.toTubeExtension
    F.analyticAt_H h_tcov

def toForwardConeOSEuclideanTubeBridgeOfTube [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι)
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = F.toSchwingerFamily n α x)
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (h_tpct : TubePCT η R F.toTubeExtension)
    (h_pos : Positivity S F.toWightmanFamily) :
    ForwardConeOSEuclideanTubeBridge R S η 𝒮 :=
  F.toForwardConeOSEuclideanTubeBridge R S η 𝒮 h_schw h_tcov h_tpct
    (F.poincareCovariant_of_tubeCovariant R h_tcov)
    (F.weakLocality_of_tubePCT R h_tcov h_tpct)
    h_pos

def toForwardConeOSEuclideanTubeBridgeOfWightman [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι)
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = F.toSchwingerFamily n α x)
    (h_poinc : PoincareCovariant R F.toWightmanFamily)
    (h_loc : WeakLocality η F.toWightmanFamily)
    (h_pos : Positivity S F.toWightmanFamily) :
    ForwardConeOSEuclideanTubeBridge R S η 𝒮 :=
  let h_tcov := F.tubeCovariant_of_poincareCovariant R h_poinc
  F.toForwardConeOSEuclideanTubeBridge R S η 𝒮 h_schw h_tcov
    (F.tubePCT_of_weakLocality_self R h_tcov h_loc)
    h_poinc h_loc h_pos

theorem toWightmanFamily_borchersProduct_apply (F : ForwardConeSpectralFamily ι)
    (j k : ℕ) (γ : Fin (j + k) → ι)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (G : SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hG : ∀ x : Fin (j + k) → Fin 4 → ℝ,
      G x = (starRingEnd ℂ) (f (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        g (fun i => x (Fin.natAdd j i))) :
    F.toWightmanFamily (j + k) γ G =
      ∑ r : Fin (F.m (j + k)),
        F.c (j + k) γ r *
          (star (minkowskiFourier f (fun i => -F.p (j + k) γ r (Fin.castAdd k (Fin.rev i)))) *
            minkowskiFourier g (fun i => F.p (j + k) γ r (Fin.natAdd j i))) := by
  rw [F.toWightmanFamily_apply]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [minkowskiFourier_borchersProduct_eq j k f g G hG (F.p (j + k) γ r)]

theorem wightmanSesquilinear_eq_norm_sq_of_hilbertWavepacket [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι)
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ → H)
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
        ⟪Φ j α f, Φ k α' g⟫_ℂ)
    (N : ℕ)
    (F_test : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (G : ∀ j k : ℕ, (Fin j → ι) → (Fin k → ι) →
      SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hG : ∀ j k α α' (x : Fin (j + k) → Fin 4 → ℝ),
      G j k α α' x =
        (starRingEnd ℂ) (F_test j α (fun i => x (Fin.castAdd k (Fin.rev i)))) *
          F_test k α' (fun i => x (Fin.natAdd j i))) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          F.toWightmanFamily (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
      (‖∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι, Φ j α (F_test j α)‖ ^ 2 : ℂ) := by
  have h_sum_eq :
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
          (∏ i : Fin j, S.C (α i) (β i)) *
            F.toWightmanFamily (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
        ⟪∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι, Φ j α (F_test j α),
          ∑ k ∈ Finset.range (N + 1), ∑ α' : Fin k → ι, Φ k α' (F_test k α')⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [inner_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [inner_sum]
    refine Finset.sum_congr rfl (fun α' _ => ?_)
    rw [← h_inner j k α α' (F_test j α) (F_test k α')]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [F.toWightmanFamily_borchersProduct_apply j k (Fin.append (β ∘ Fin.rev) α')
        (F_test j α) (F_test k α') (G j k α α') (hG j k α α')]
  exact h_sum_eq.trans
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι, Φ j α (F_test j α)))

theorem positivity_of_hilbertWavepacket [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι)
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ → H)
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
    Positivity S F.toWightmanFamily := by
  intro N F_test G hG
  rw [F.wightmanSesquilinear_eq_norm_sq_of_hilbertWavepacket S Φ h_inner N F_test G hG]
  have h_nonneg :
      0 ≤ ‖∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι, Φ j α (F_test j α)‖ ^ 2 :=
    sq_nonneg _
  exact_mod_cast h_nonneg

theorem positivity_of_osHilbertWavepacket [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralFamily ι)
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    (Φ : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ → OSHilbert D)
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
    Positivity S F.toWightmanFamily :=
  F.positivity_of_hilbertWavepacket S Φ h_inner

end ForwardConeSpectralFamily


end

end QFT
