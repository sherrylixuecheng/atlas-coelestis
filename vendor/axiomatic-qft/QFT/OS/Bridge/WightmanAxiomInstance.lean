import QFT.OS.Vacuum
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import QFT.OS.Bridge.ClusterAndVacuum

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace Convolution
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace WightmanAxiomsWithUniqueVacuum

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ}

@[simp]
theorem inner_vacuum_self (A : WightmanAxiomsWithUniqueVacuum R S η) :
    ⟪A.toWightmanAxioms.vacuum, A.toWightmanAxioms.vacuum⟫_ℂ = 1 :=
  inner_wightmanVacuum_self_of_normalized A.WData A.vacuumNormalized

@[simp]
theorem norm_vacuum (A : WightmanAxiomsWithUniqueVacuum R S η) :
    ‖A.toWightmanAxioms.vacuum‖ = 1 :=
  norm_wightmanVacuum_of_normalized A.WData A.vacuumNormalized

theorem eq_smul_vacuum_of_translate_fixed
    (A : WightmanAxiomsWithUniqueVacuum R S η)
    {Ψ : A.toWightmanAxioms.Hilbert}
    (hfixed : ∀ a : Fin 4 → ℝ, A.toWightmanAxioms.translate a Ψ = Ψ) :
    Ψ = ⟪A.toWightmanAxioms.vacuum, Ψ⟫_ℂ • A.toWightmanAxioms.vacuum :=
  A.vacuumUnique Ψ hfixed

end WightmanAxiomsWithUniqueVacuum

namespace ForwardConeOSEuclideanTubeBridge

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

noncomputable def toWightmanAxioms
    (B : ForwardConeOSEuclideanTubeBridge R S η 𝒮) :
    WightmanAxioms R S η where
  WData := B.toWightmanPositiveData
  E := B.E
  positivity := B.positivity
  poincare := B.poincare
  spectrum := B.spectrum
  weakLocality := B.weakLocality
  tube_covariant := B.tube_covariant
  tube_pct := B.tube_pct
  cyclic := wightmanVacuumCyclic B.toWightmanPositiveData

end ForwardConeOSEuclideanTubeBridge

namespace OSEuclideanTubeBridge

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

noncomputable def toWightmanAxioms (B : OSEuclideanTubeBridge R S η 𝒮) :
    WightmanAxioms R S η :=
  B.toForwardConeOSEuclideanTubeBridge.toWightmanAxioms

end OSEuclideanTubeBridge

namespace ForwardConeOSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

noncomputable def toWightmanAxioms
    (P : ForwardConeOSReconstructedWightman R S η 𝒮) :
    WightmanAxioms R S η where
  WData := P.toWightmanPositiveData
  E := P.E
  positivity := P.positivity
  poincare := P.poincare
  spectrum := P.spectrum
  weakLocality := P.weakLocality
  tube_covariant := P.tube_covariant
  tube_pct := P.tube_pct
  cyclic := wightmanVacuumCyclic P.toWightmanPositiveData

end ForwardConeOSReconstructedWightman

namespace OSReconstructionData

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}
  {hOS : OSAxioms R S η 𝒮}
  {hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData}

noncomputable def toWightmanAxioms
    (G : OSReconstructionData hOS hcluster) :
    WightmanAxioms R S η :=
  G.toForwardConeOSReconstructedWightman.toWightmanAxioms

@[simp]
theorem toWightmanAxioms_W
    (G : OSReconstructionData hOS hcluster) :
    G.toWightmanAxioms.WData.W = G.F.toWightmanFamily := rfl

@[simp]
theorem toWightmanAxioms_E
    (G : OSReconstructionData hOS hcluster) :
    G.toWightmanAxioms.E = G.F.toTubeExtension := rfl

end OSReconstructionData

namespace OSReconstructedWightman

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}

noncomputable def toWightmanAxioms
    (P : OSReconstructedWightman R S η 𝒮) :
    WightmanAxioms R S η :=
  P.toForwardConeOSReconstructedWightman.toWightmanAxioms

noncomputable def toWightmanAxiomsWithUniqueVacuum
    (P : OSReconstructedWightman R S η 𝒮)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = vladimirovSchwinger P.W n α x)
    (hnorm : OSVacuumNormalized 𝒮)
    (hcluster : OSTimeClusterDecomposition P.osData) :
    WightmanAxiomsWithUniqueVacuum R S η where
  toWightmanAxioms := P.toWightmanAxioms
  vacuumNormalized :=
    (wightmanVacuumNormalized_iff_osVacuumNormalized_of_vladimirov
      P.osData P.W P.spectrum h_schw).mpr hnorm
  cluster a _ha :=
    (P.wightmanClusterAlong_iff_osTimeCluster h_schw a).mpr hcluster
  vacuumUnique :=
    (P.wightmanVacuumUnique_iff_osVacuumUnique h_schw).mpr
      (osVacuumUnique_of_timeCluster P.osData P.contraction hcluster)

end OSReconstructedWightman

noncomputable def vacWightmanAxioms
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) :
    WightmanAxioms R S η :=
  (vacOSReconstructedWightman R S η).toWightmanAxioms

noncomputable def vacWightmanAxiomsWithUniqueVacuum
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) :
    WightmanAxiomsWithUniqueVacuum R S η :=
  (vacOSReconstructedWightman R S η).toWightmanAxiomsWithUniqueVacuum
    (fun n α x _ => by
      change vacS n α x = vladimirovSchwinger vacW n α x
      rw [vladimirovSchwinger_vacW])
    vacS_vacuumNormalized
    (vacOSTimeCluster R S)

noncomputable def z2FreeWightmanAxioms :
    WightmanAxioms trivialRep trivialStarStructure 1 :=
  z2FreeOSReconstructedWightman.toWightmanAxioms

noncomputable def coherentWightmanAxiomsWithUniqueVacuum (r : ℝ) :
    WightmanAxiomsWithUniqueVacuum trivialRep trivialStarStructure 1 :=
  (coherentOSReconstructedWightman r).toWightmanAxiomsWithUniqueVacuum
    (fun n α x _ => by
      change coherentS r n α x = vladimirovSchwinger (coherentW r) n α x
      rw [coherentS, coherentW, vladimirovSchwinger_momentW])
    (by
      unfold OSVacuumNormalized coherentS momentS
      simp [coherentCoeff_apply])
    (coherentOSTimeCluster r)

theorem phase5_wightman_axioms_reconstruction_master
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ)
    (q : Fin 4 → ℝ) :
    (WightmanEigenstatePositiveEnergy (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) ↔
      ∀ v ∈ forward_light_cone, 0 ≤ minkowskiInner q v) ∧
    (q ∈ closure forward_light_cone →
      WightmanEigenstatePositiveEnergy (fourMomentumWightmanData q)
        (fourMomentumW_wightmanTranslationInvariant q) ∧
      ForwardConeSpectrumCondition (fourMomentumW q)) ∧
    WightmanVacuumCyclic (vacWightmanAxioms R S η).WData ∧
    WightmanVacuumUnique (vacWightmanAxiomsWithUniqueVacuum R S η).WData
      (vacWightmanAxiomsWithUniqueVacuum R S η).toWightmanAxioms.translationInvariant ∧
    WightmanVacuumCyclic z2FreeWightmanAxioms.WData :=
  ⟨wightmanEigenstatePositiveEnergy_fourMomentumWightmanData_iff q,
   fun hq =>
     ⟨wightmanEigenstatePositiveEnergy_fourMomentumWightmanData_of_mem_closure hq,
      fourMomentumW_forwardConeSpectrumCondition hq⟩,
   (vacWightmanAxioms R S η).cyclic,
   (vacWightmanAxiomsWithUniqueVacuum R S η).vacuumUnique,
   z2FreeWightmanAxioms.cyclic⟩

theorem wightman_bridge_grand_master
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ)
    (W : WightmanFamily ι)
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) :
    ((CompactPositivity S W ↔
      (WightmanKernelPositive S W ∧ WightmanKernelHermiticity S W)) ∧
     (ZeroMomentumSpectrumCondition W →
      (Positivity S W ↔
        (WightmanKernelPositive S W ∧ WightmanKernelHermiticity S W)))) ∧
    ((∀ a b : Fin 4 → ℝ,
      wightmanTranslate WData htrans (a + b) =
        (wightmanTranslate WData htrans a).comp
          (wightmanTranslate WData htrans b)) ∧
     (∀ (t : ℝ) (Φ : OSHilbert (fourMomentumOSData q)),
      fourMomentumOSWightmanLinearIsometryEquiv q
        ((fourMomentumOSHolomorphicSemigroup hq0).realTimeUnitary (-t) Φ) =
      wightmanTimeTranslate (fourMomentumWightmanData q)
        (fourMomentumW_wightmanTranslationInvariant q) t
        (fourMomentumOSWightmanLinearIsometryEquiv q Φ))) ∧
    ((WightmanVacuumUnique (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) ↔ q ≠ 0) ∧
     (WightmanTimeVacuumUnique (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) ↔ q 0 ≠ 0)) ∧
    (WightmanVacuumCyclic WData ∧
     (∀ (a : Fin 4 → ℝ) (A : WightmanConfig ι)
       (Ψ : WightmanPreHilbertSpace WData),
       wightmanTranslateLM WData a (wightmanFieldLM WData A Ψ) =
         wightmanFieldLM WData (wightmanConfigTranslate a A)
           (wightmanTranslateLM WData a Ψ))) ∧
    ((WightmanEigenstatePositiveEnergy (fourMomentumWightmanData q)
      (fourMomentumW_wightmanTranslationInvariant q) ↔
      ∀ v ∈ forward_light_cone, 0 ≤ minkowskiInner q v) ∧
     WightmanVacuumUnique (vacWightmanAxiomsWithUniqueVacuum R S η).WData
       (vacWightmanAxiomsWithUniqueVacuum R S η).toWightmanAxioms.translationInvariant) :=
  ⟨⟨compactPositivity_iff_wightmanKernelPositive_and_hermiticity S W,
    positivity_iff_wightmanKernelPositive_and_hermiticity_of_zeroMomentumSpectrumCondition S⟩,
   ⟨wightmanTranslate_add WData htrans,
    fourMomentumOSWightmanLinearIsometryEquiv_intertwines_realTimeUnitary hq0⟩,
   ⟨wightmanVacuumUnique_fourMomentumWightmanData_iff q,
    wightmanTimeVacuumUnique_fourMomentumWightmanData_iff q⟩,
   ⟨wightmanVacuumCyclic WData,
    wightmanTranslateLM_wightmanFieldLM WData⟩,
   ⟨wightmanEigenstatePositiveEnergy_fourMomentumWightmanData_iff q,
    (vacWightmanAxiomsWithUniqueVacuum R S η).vacuumUnique⟩⟩

def compactCutoff (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (m : ℕ) :
    CompactSchwartz n :=
  ⟨schwartzCutoffSeq n f m, schwartzCutoffSeq_hasCompactSupport n f m⟩

@[simp]
lemma compactCutoff_val (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (m : ℕ) :
    (compactCutoff n f m).val = schwartzCutoffSeq n f m := rfl

def concatProjLeftCLM (j k : ℕ) :
    (Fin (j + k) → Fin 4 → ℝ) →L[ℝ] (Fin j → Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i => x (Fin.castAdd k (Fin.rev i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def concatProjRightCLM (j k : ℕ) :
    (Fin (j + k) → Fin 4 → ℝ) →L[ℝ] (Fin k → Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i => x (Fin.natAdd j i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp]
lemma concatProjLeftCLM_apply (j k : ℕ) (x : Fin (j + k) → Fin 4 → ℝ) (i : Fin j) :
    concatProjLeftCLM j k x i = x (Fin.castAdd k (Fin.rev i)) := rfl

@[simp]
lemma concatProjRightCLM_apply (j k : ℕ) (x : Fin (j + k) → Fin 4 → ℝ) (i : Fin k) :
    concatProjRightCLM j k x i = x (Fin.natAdd j i) := rfl

lemma norm_concatProjLeftCLM_apply_le (j k : ℕ) (x : Fin (j + k) → Fin 4 → ℝ) :
    ‖concatProjLeftCLM j k x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun i =>
    norm_le_pi_norm x (Fin.castAdd k (Fin.rev i)))

lemma norm_concatProjRightCLM_apply_le (j k : ℕ) (x : Fin (j + k) → Fin 4 → ℝ) :
    ‖concatProjRightCLM j k x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun i =>
    norm_le_pi_norm x (Fin.natAdd j i))

lemma opNorm_concatProjLeftCLM_le_one (j k : ℕ) :
    ‖concatProjLeftCLM j k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    simpa [one_mul] using norm_concatProjLeftCLM_apply_le j k x)

lemma opNorm_concatProjRightCLM_le_one (j k : ℕ) :
    ‖concatProjRightCLM j k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    simpa [one_mul] using norm_concatProjRightCLM_apply_le j k x)

lemma starRingEnd_vladimirov_cutoff_bump_schwartz (n : ℕ) (y : Fin n → Fin 4 → ℝ) :
    (starRingEnd ℂ) (vladimirov_cutoff_bump_schwartz n y) =
      vladimirov_cutoff_bump_schwartz n y := by
  change (starRingEnd ℂ) ((vladimirovCutoffBump n 1 Real.zero_lt_one y : ℝ) : ℂ) =
    ((vladimirovCutoffBump n 1 Real.zero_lt_one y : ℝ) : ℂ)
  exact Complex.conj_ofReal _

lemma norm_iteratedFDeriv_bump_comp_clm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ)
    (L : E →L[ℝ] (Fin n → Fin 4 → ℝ)) (hL : ‖L‖ ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (q : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ q
      (fun y : E => vladimirov_cutoff_bump_schwartz n (r • L y)) x‖ ≤
      SchwartzMap.seminorm ℝ 0 q (vladimirov_cutoff_bump_schwartz n) := by
  let M : E →L[ℝ] (Fin n → Fin 4 → ℝ) := r • L
  have hM_norm : ‖M‖ ≤ 1 := by
    dsimp [M]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
    nlinarith [norm_nonneg L]
  have h_smooth : ContDiff ℝ (q : ℕ∞)
      (vladimirov_cutoff_bump_schwartz n : (Fin n → Fin 4 → ℝ) → ℂ) :=
    ((vladimirov_cutoff_bump_schwartz n).smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)
  have h_fn : (fun y : E => vladimirov_cutoff_bump_schwartz n (r • L y)) =
      (vladimirov_cutoff_bump_schwartz n : (Fin n → Fin 4 → ℝ) → ℂ) ∘ M := rfl
  rw [h_fn, M.iteratedFDeriv_comp_right h_smooth x (le_refl _)]
  have h_comp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ q (vladimirov_cutoff_bump_schwartz n : (Fin n → Fin 4 → ℝ) → ℂ) (M x))
    (fun _ : Fin q => M)
  have h_prod : (∏ _ : Fin q, ‖M‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg M) (fun _ _ => hM_norm)
  have h_sem := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ
    (vladimirov_cutoff_bump_schwartz n) q (M x)
  calc ‖(iteratedFDeriv ℝ q (vladimirov_cutoff_bump_schwartz n) (M x)).compContinuousLinearMap
        (fun _ => M)‖
      ≤ ‖iteratedFDeriv ℝ q (vladimirov_cutoff_bump_schwartz n) (M x)‖ *
          ∏ _ : Fin q, ‖M‖ := h_comp
    _ ≤ SchwartzMap.seminorm ℝ 0 q (vladimirov_cutoff_bump_schwartz n) * 1 :=
        mul_le_mul h_sem h_prod (Finset.prod_nonneg (fun _ _ => norm_nonneg M))
          (apply_nonneg _ _)
    _ = SchwartzMap.seminorm ℝ 0 q (vladimirov_cutoff_bump_schwartz n) := mul_one _

lemma norm_iteratedFDeriv_concatBumpDiff_le (j k m i : ℕ)
    (x : Fin (j + k) → Fin 4 → ℝ) :
    ‖iteratedFDeriv ℝ i
      (fun y : Fin (j + k) → Fin 4 → ℝ =>
        vladimirov_cutoff_bump_schwartz j
          ((((m : ℝ) + 1)⁻¹) • concatProjLeftCLM j k y) *
        vladimirov_cutoff_bump_schwartz k
          ((((m : ℝ) + 1)⁻¹) • concatProjRightCLM j k y) - 1) x‖ ≤
      (∑ q ∈ Finset.range (i + 1),
        (i.choose q : ℝ) *
          SchwartzMap.seminorm ℝ 0 q (vladimirov_cutoff_bump_schwartz j) *
          SchwartzMap.seminorm ℝ 0 (i - q) (vladimirov_cutoff_bump_schwartz k)) + 1 := by
  let r : ℝ := ((m : ℝ) + 1)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  let b₁ : (Fin (j + k) → Fin 4 → ℝ) → ℂ :=
    fun y => vladimirov_cutoff_bump_schwartz j (r • concatProjLeftCLM j k y)
  let b₂ : (Fin (j + k) → Fin 4 → ℝ) → ℂ :=
    fun y => vladimirov_cutoff_bump_schwartz k (r • concatProjRightCLM j k y)
  have hb₁_smooth : ContDiff ℝ (⊤ : ℕ∞) b₁ :=
    ((vladimirov_cutoff_bump_schwartz j).smooth ⊤).comp
      ((r • concatProjLeftCLM j k).contDiff)
  have hb₂_smooth : ContDiff ℝ (⊤ : ℕ∞) b₂ :=
    ((vladimirov_cutoff_bump_schwartz k).smooth ⊤).comp
      ((r • concatProjRightCLM j k).contDiff)
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have h1 := norm_iteratedFDeriv_bump_comp_clm_le j (concatProjLeftCLM j k)
      (opNorm_concatProjLeftCLM_le_one j k) hr0 hr1 0 x
    have h2 := norm_iteratedFDeriv_bump_comp_clm_le k (concatProjRightCLM j k)
      (opNorm_concatProjRightCLM_le_one j k) hr0 hr1 0 x
    rw [norm_iteratedFDeriv_zero] at h1 h2
    have h_mul : ‖b₁ x * b₂ x‖ ≤
        SchwartzMap.seminorm ℝ 0 0 (vladimirov_cutoff_bump_schwartz j) *
          SchwartzMap.seminorm ℝ 0 0 (vladimirov_cutoff_bump_schwartz k) := by
      rw [norm_mul]
      exact mul_le_mul h1 h2 (norm_nonneg _) (apply_nonneg _ _)
    calc ‖b₁ x * b₂ x - 1‖
        ≤ ‖b₁ x * b₂ x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖b₁ x * b₂ x‖ + 1 := by simp
      _ ≤ (∑ q ∈ Finset.range 1,
            ((0 : ℕ).choose q : ℝ) *
              SchwartzMap.seminorm ℝ 0 q (vladimirov_cutoff_bump_schwartz j) *
              SchwartzMap.seminorm ℝ 0 (0 - q) (vladimirov_cutoff_bump_schwartz k)) + 1 := by
          simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_self,
            Nat.cast_one, one_mul, Nat.sub_self]
          linarith
  | succ p =>
    have h_prod_smooth : ContDiff ℝ (p + 1 : ℕ) (fun y => b₁ y * b₂ y) :=
      (hb₁_smooth.mul hb₂_smooth).of_le (WithTop.coe_le_coe.mpr le_top)
    have h_const_smooth : ContDiff ℝ (p + 1 : ℕ)
        (fun _ : Fin (j + k) → Fin 4 → ℝ => (1 : ℂ)) := contDiff_const
    have h_fn : (fun y => b₁ y * b₂ y - 1) = (fun y => b₁ y * b₂ y) - fun _ => (1 : ℂ) := rfl
    have h_fderiv :
        ‖iteratedFDeriv ℝ (p + 1) (fun y => b₁ y * b₂ y - 1) x‖ =
          ‖iteratedFDeriv ℝ (p + 1) (fun y => b₁ y * b₂ y) x‖ := by
      rw [h_fn, iteratedFDeriv_sub_apply h_prod_smooth.contDiffAt h_const_smooth.contDiffAt,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero p) (1 : ℂ), Pi.zero_apply, sub_zero]
    have h_leib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := b₁) (g := b₂)
      (n := p + 1) (N := (⊤ : ℕ∞)) hb₁_smooth hb₂_smooth x (WithTop.coe_le_coe.mpr le_top)
    have h_sum_le :
        (∑ q ∈ Finset.range (p + 1 + 1),
          ((p + 1).choose q : ℝ) * ‖iteratedFDeriv ℝ q b₁ x‖ *
            ‖iteratedFDeriv ℝ (p + 1 - q) b₂ x‖) ≤
        ∑ q ∈ Finset.range (p + 1 + 1),
          ((p + 1).choose q : ℝ) *
            SchwartzMap.seminorm ℝ 0 q (vladimirov_cutoff_bump_schwartz j) *
            SchwartzMap.seminorm ℝ 0 (p + 1 - q) (vladimirov_cutoff_bump_schwartz k) := by
      refine Finset.sum_le_sum (fun q _ => ?_)
      have hq1 := norm_iteratedFDeriv_bump_comp_clm_le j (concatProjLeftCLM j k)
        (opNorm_concatProjLeftCLM_le_one j k) hr0 hr1 q x
      have hq2 := norm_iteratedFDeriv_bump_comp_clm_le k (concatProjRightCLM j k)
        (opNorm_concatProjRightCLM_le_one j k) hr0 hr1 (p + 1 - q) x
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hq1 (Nat.cast_nonneg _))
        hq2 (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
    have h_bound : ‖iteratedFDeriv ℝ (p + 1) (fun y => b₁ y * b₂ y) x‖ ≤
        (∑ q ∈ Finset.range (p + 1 + 1),
          ((p + 1).choose q : ℝ) *
            SchwartzMap.seminorm ℝ 0 q (vladimirov_cutoff_bump_schwartz j) *
            SchwartzMap.seminorm ℝ 0 (p + 1 - q) (vladimirov_cutoff_bump_schwartz k)) + 1 := by
      linarith
    exact h_fderiv.trans_le h_bound

theorem tendsto_wightmanConcatSchwartz_compactCutoff (j k : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (G : SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hG : ∀ x : Fin (j + k) → Fin 4 → ℝ,
      G x = (starRingEnd ℂ) (f (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        g (fun i => x (Fin.natAdd j i))) :
    Tendsto
      (fun m : ℕ =>
        wightmanConcatSchwartz j k (compactCutoff j f m) (compactCutoff k g m))
      Filter.atTop (𝓝 G) := by
  let H_seq : ℕ → SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ :=
    fun m => wightmanConcatSchwartz j k (compactCutoff j f m) (compactCutoff k g m)
  have h_sub : Tendsto (fun m => H_seq m - G) Filter.atTop (𝓝 0) := by
    rw [(schwartz_withSeminorms ℝ (Fin (j + k) → Fin 4 → ℝ) ℂ).tendsto_nhds _ 0]
    rintro ⟨l, n_der⟩ ε hε
    let K_bump : ℕ → ℝ := fun i =>
      (∑ q ∈ Finset.range (i + 1),
        (i.choose q : ℝ) *
          SchwartzMap.seminorm ℝ 0 q (vladimirov_cutoff_bump_schwartz j) *
          SchwartzMap.seminorm ℝ 0 (i - q) (vladimirov_cutoff_bump_schwartz k)) + 1
    let C : ℝ := ∑ i ∈ Finset.range (n_der + 1),
      (n_der.choose i : ℝ) * K_bump i * SchwartzMap.seminorm ℝ (l + 1) (n_der - i) G
    have hK_nonneg : ∀ i, 0 ≤ K_bump i := fun i =>
      add_nonneg (Finset.sum_nonneg (fun q _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
          (apply_nonneg _ _))) zero_le_one
    have hC_nonneg : 0 ≤ C :=
      Finset.sum_nonneg (fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK_nonneg i)) (apply_nonneg _ _))
    have h_bound_m : ∀ m : ℕ,
        SchwartzMap.seminorm ℝ l n_der (H_seq m - G) ≤ C * (((m : ℝ) + 1)⁻¹) := by
      intro m
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      refine SchwartzMap.seminorm_le_bound ℝ l n_der (H_seq m - G)
        (mul_nonneg hC_nonneg (inv_nonneg.mpr hm_pos.le)) (fun x => ?_)
      let d : (Fin (j + k) → Fin 4 → ℝ) → ℂ := fun y =>
        vladimirov_cutoff_bump_schwartz j
          ((((m : ℝ) + 1)⁻¹) • concatProjLeftCLM j k y) *
        vladimirov_cutoff_bump_schwartz k
          ((((m : ℝ) + 1)⁻¹) • concatProjRightCLM j k y) - 1
      have h_fn_eq :
          ((H_seq m - G : SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ) :
            (Fin (j + k) → Fin 4 → ℝ) → ℂ) =
          fun y => d y * G y := by
        ext y
        change wightmanConcatSchwartz j k (compactCutoff j f m) (compactCutoff k g m) y - G y =
          d y * G y
        rw [wightmanConcatSchwartz_apply, compactCutoff_val, compactCutoff_val,
            schwartzCutoffSeq_apply, schwartzCutoffSeq_apply, map_mul,
            starRingEnd_vladimirov_cutoff_bump_schwartz, hG y]
        dsimp [d, concatProjLeftCLM, concatProjRightCLM]
        ring
      by_cases hx : ‖x‖ < (m : ℝ) + 1
      · have h_ev :
            ((H_seq m - G : SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ) :
              (Fin (j + k) → Fin 4 → ℝ) → ℂ) =ᶠ[𝓝 x]
              (fun _ => (0 : ℂ)) := by
          have hx_ball : x ∈ Metric.ball (0 : Fin (j + k) → Fin 4 → ℝ) ((m : ℝ) + 1) := by
            simpa [Metric.mem_ball, dist_zero_right] using hx
          filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
          rw [Metric.mem_ball, dist_zero_right] at hy
          have hy_left :
              (((m : ℝ) + 1)⁻¹) • concatProjLeftCLM j k y ∈
                Metric.ball (0 : Fin j → Fin 4 → ℝ) 1 := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hm_pos), inv_mul_lt_iff₀ hm_pos, mul_one]
            exact (norm_concatProjLeftCLM_apply_le j k y).trans_lt hy
          have hy_right :
              (((m : ℝ) + 1)⁻¹) • concatProjRightCLM j k y ∈
                Metric.ball (0 : Fin k → Fin 4 → ℝ) 1 := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hm_pos), inv_mul_lt_iff₀ hm_pos, mul_one]
            exact (norm_concatProjRightCLM_apply_le j k y).trans_lt hy
          have h_one₁ :
              vladimirov_cutoff_bump_schwartz j
                ((((m : ℝ) + 1)⁻¹) • concatProjLeftCLM j k y) = 1 := by
            change ((vladimirovCutoffBump j 1 Real.zero_lt_one
              ((((m : ℝ) + 1)⁻¹) • concatProjLeftCLM j k y) : ℝ) : ℂ) = 1
            rw [vladimirov_cutoff_bump_one_of_mem_ball_gen j 1 le_rfl _ hy_left]
            simp
          have h_one₂ :
              vladimirov_cutoff_bump_schwartz k
                ((((m : ℝ) + 1)⁻¹) • concatProjRightCLM j k y) = 1 := by
            change ((vladimirovCutoffBump k 1 Real.zero_lt_one
              ((((m : ℝ) + 1)⁻¹) • concatProjRightCLM j k y) : ℝ) : ℂ) = 1
            rw [vladimirov_cutoff_bump_one_of_mem_ball_gen k 1 le_rfl _ hy_right]
            simp
          have h_pt := congrFun h_fn_eq y
          dsimp [d] at h_pt
          rw [h_one₁, h_one₂, one_mul, sub_self, zero_mul] at h_pt
          exact h_pt
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h_ev n_der).eq_of_nhds,
            iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
        exact mul_nonneg hC_nonneg (inv_nonneg.mpr hm_pos.le)
      · push Not at hx
        have hd_smooth : ContDiff ℝ (⊤ : ℕ∞) d := by
          have hb₁ : ContDiff ℝ (⊤ : ℕ∞) (fun y =>
              vladimirov_cutoff_bump_schwartz j
                ((((m : ℝ) + 1)⁻¹) • concatProjLeftCLM j k y)) :=
            ((vladimirov_cutoff_bump_schwartz j).smooth ⊤).comp
              (((((m : ℝ) + 1)⁻¹) • concatProjLeftCLM j k).contDiff)
          have hb₂ : ContDiff ℝ (⊤ : ℕ∞) (fun y =>
              vladimirov_cutoff_bump_schwartz k
                ((((m : ℝ) + 1)⁻¹) • concatProjRightCLM j k y)) :=
            ((vladimirov_cutoff_bump_schwartz k).smooth ⊤).comp
              (((((m : ℝ) + 1)⁻¹) • concatProjRightCLM j k).contDiff)
          exact (hb₁.mul hb₂).sub contDiff_const
        rw [h_fn_eq]
        have h_leib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ)
          (f := d) (g := (G : (Fin (j + k) → Fin 4 → ℝ) → ℂ))
          (n := n_der) (N := (⊤ : ℕ∞))
          hd_smooth (G.smooth ⊤) x (WithTop.coe_le_coe.mpr le_top)
        have h_norm_pow : ‖x‖ ^ l ≤ (((m : ℝ) + 1)⁻¹) * ‖x‖ ^ (l + 1) := by
          rw [le_inv_mul_iff₀ hm_pos]
          have h_mul : ((m : ℝ) + 1) * ‖x‖ ^ l ≤ ‖x‖ * ‖x‖ ^ l :=
            mul_le_mul_of_nonneg_right hx (pow_nonneg (norm_nonneg x) l)
          rwa [pow_succ']
        calc ‖x‖ ^ l * ‖iteratedFDeriv ℝ n_der (fun y => d y * G y) x‖
            ≤ ((((m : ℝ) + 1)⁻¹) * ‖x‖ ^ (l + 1)) *
                ∑ i ∈ Finset.range (n_der + 1),
                  (n_der.choose i : ℝ) * ‖iteratedFDeriv ℝ i d x‖ *
                    ‖iteratedFDeriv ℝ (n_der - i)
                      (G : (Fin (j + k) → Fin 4 → ℝ) → ℂ) x‖ :=
              mul_le_mul h_norm_pow h_leib (norm_nonneg _)
                (mul_nonneg (inv_nonneg.mpr hm_pos.le) (pow_nonneg (norm_nonneg x) (l + 1)))
          _ = (((m : ℝ) + 1)⁻¹) *
                ∑ i ∈ Finset.range (n_der + 1),
                  (n_der.choose i : ℝ) * ‖iteratedFDeriv ℝ i d x‖ *
                    (‖x‖ ^ (l + 1) *
                      ‖iteratedFDeriv ℝ (n_der - i)
                        (G : (Fin (j + k) → Fin 4 → ℝ) → ℂ) x‖) := by
              rw [mul_assoc, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl (fun i _ => by ring)
          _ ≤ (((m : ℝ) + 1)⁻¹) * C := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_))
                (inv_nonneg.mpr hm_pos.le)
              have h_di := norm_iteratedFDeriv_concatBumpDiff_le j k m i x
              have h_Gi := SchwartzMap.le_seminorm ℝ (l + 1) (n_der - i) G x
              have h1 : (n_der.choose i : ℝ) * ‖iteratedFDeriv ℝ i d x‖ ≤
                  (n_der.choose i : ℝ) * K_bump i :=
                mul_le_mul_of_nonneg_left h_di (Nat.cast_nonneg _)
              exact mul_le_mul h1 h_Gi
                (mul_nonneg (pow_nonneg (norm_nonneg x) (l + 1)) (norm_nonneg _))
                (mul_nonneg (Nat.cast_nonneg _) (hK_nonneg i))
          _ = C * (((m : ℝ) + 1)⁻¹) := mul_comm _ _
    have h_lim : Tendsto (fun m : ℕ => C * (((m : ℝ) + 1)⁻¹)) Filter.atTop (𝓝 0) := by
      have h_inv : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul h_inv
    filter_upwards [(tendsto_order.mp h_lim).2 ε hε] with m hm
    rw [SchwartzMap.schwartzSeminormFamily_apply, sub_zero]
    exact (h_bound_m m).trans_lt hm
  simpa using h_sub.add (tendsto_const_nhds (x := G))

theorem positivity_of_compactPositivity
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {W : WightmanFamily ι}
    (hcpos : CompactPositivity S W) :
    Positivity S W := by
  intro N F G hG
  let seq : ℕ → ℂ := fun m =>
    ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (wightmanConcatSchwartz j k
              (compactCutoff j (F j α) m) (compactCutoff k (F k α') m))
  let limVal : ℂ :=
    ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')
  have h_tendsto : Tendsto seq Filter.atTop (𝓝 limVal) := by
    refine tendsto_finsetSum _ (fun j _ =>
      tendsto_finsetSum _ (fun k _ =>
        tendsto_finsetSum _ (fun α _ =>
          tendsto_finsetSum _ (fun α' _ =>
            tendsto_finsetSum _ (fun β _ => ?_)))))
    have h_cat := tendsto_wightmanConcatSchwartz_compactCutoff j k
      (F j α) (F k α') (G j k α α') (hG j k α α')
    have h_W := (W (j + k) (Fin.append (β ∘ Fin.rev) α')).continuous.tendsto
      (G j k α α') |>.comp h_cat
    exact tendsto_const_nhds.mul h_W
  have h_nonneg : ∀ m : ℕ, 0 ≤ seq m := fun m =>
    hcpos N (fun j α => compactCutoff j (F j α) m)
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · exact ge_of_tendsto (Complex.continuous_re.tendsto limVal |>.comp h_tendsto)
      (Filter.Eventually.of_forall (fun m => (Complex.nonneg_iff.mp (h_nonneg m)).1))
  · have h_im_seq : Complex.im ∘ seq = fun _ => (0 : ℝ) :=
      funext (fun m => ((Complex.nonneg_iff.mp (h_nonneg m)).2).symm)
    have h_im_lim := Complex.continuous_im.tendsto limVal |>.comp h_tendsto
    rw [h_im_seq] at h_im_lim
    exact tendsto_nhds_unique tendsto_const_nhds h_im_lim

theorem positivity_iff_compactPositivity
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι) :
    Positivity S W ↔ CompactPositivity S W :=
  ⟨compactPositivity_of_positivity, positivity_of_compactPositivity⟩

theorem positivity_iff_wightmanKernelPositive_and_hermiticity
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι) :
    Positivity S W ↔
      (WightmanKernelPositive S W ∧ WightmanKernelHermiticity S W) :=
  (positivity_iff_compactPositivity S W).trans
    (compactPositivity_iff_wightmanKernelPositive_and_hermiticity S W)

theorem positivity_of_wightmanPositiveData
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) :
    Positivity S WData.W :=
  positivity_of_compactPositivity (compactPositivity_of_wightmanPositiveData WData)

omit [Fintype ι] [DecidableEq ι] in
theorem wightmanZeroPoint_eq_schwingerFromTube_mul_integral
    {W : WightmanFamily ι} (E : TubeExtension W)
    (f : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ) :
    W 0 Fin.elim0 f =
      schwingerFromTube E 0 Fin.elim0 (euclidOrderedBasePoint 0) *
        ∫ x : Fin 0 → Fin 4 → ℝ, f x := by
  have h_bd := E.boundary 0 Fin.elim0 f (euclidTimeVec 1) timeUnitVec_mem_forward_light_cone
  have h_const :
      (fun t : ℝ => ∫ x : Fin 0 → Fin 4 → ℝ,
        E.H 0 Fin.elim0
          (fun i k => (x i k : ℂ) +
            Complex.I * ((t * (i : ℕ) * (euclidTimeVec 1) k : ℝ) : ℂ)) * f x) =
      fun _ : ℝ =>
        schwingerFromTube E 0 Fin.elim0 (euclidOrderedBasePoint 0) *
          ∫ x : Fin 0 → Fin 4 → ℝ, f x := by
    ext t
    have h_arg : ∀ x : Fin 0 → Fin 4 → ℝ,
        (fun (i : Fin 0) (k : Fin 4) => (x i k : ℂ) +
          Complex.I * ((t * (i : ℕ) * (euclidTimeVec 1) k : ℝ) : ℂ)) =
        wickEmbedN 0 (euclidOrderedBasePoint 0) :=
      fun _ => Subsingleton.elim _ _
    simp_rw [h_arg]
    exact MeasureTheory.integral_const_mul _ _
  rw [h_const] at h_bd
  exact tendsto_nhds_unique h_bd tendsto_const_nhds

theorem wightmanKernel_vacuum_eq_schwingerFromTube
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {W : WightmanFamily ι} (E : TubeExtension W) :
    wightmanKernel S W (wightmanVacuumConfig ι) (wightmanVacuumConfig ι) =
      schwingerFromTube E 0 Fin.elim0 (euclidOrderedBasePoint 0) := by
  dsimp only [wightmanVacuumConfig, wightmanBaseConfig]
  rw [wightmanKernel_mk, Finset.univ_unique, Finset.sum_singleton]
  have h_prod : (∏ i : Fin 0, S.C (Fin.elim0 i)
      ((default : Fin 0 → ι) i)) = 1 := Finset.prod_empty
  have h_idx : Fin.append ((default : Fin 0 → ι) ∘ Fin.rev) Fin.elim0 =
      Fin.elim0 := funext (fun i => Fin.elim0 i)
  have h_int_cat :
      (∫ x : Fin 0 → Fin 4 → ℝ,
        (wightmanConcatSchwartz 0 0
          (momentumWavepacketCompactSchwartz 0 0)
          (momentumWavepacketCompactSchwartz 0 0)) x) = 1 := by
    have hc := integral_wightmanConcatSchwartz 0 0
      (momentumWavepacketCompactSchwartz 0 0)
      (momentumWavepacketCompactSchwartz 0 0)
    change (∫ x : Fin 0 → Fin 4 → ℝ,
        (wightmanConcatSchwartz 0 0
          (momentumWavepacketCompactSchwartz 0 0)
          (momentumWavepacketCompactSchwartz 0 0)) x) = _ at hc
    have hm : (∫ y : Fin 0 → Fin 4 → ℝ,
        (momentumWavepacketCompactSchwartz 0 0 :
          SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ) y) = 1 :=
      integral_momentumWavepacketSchwartz_zero 0
    rw [hc, hm, star_one, one_mul]
  change (∏ i : Fin 0, S.C (Fin.elim0 i) ((default : Fin 0 → ι) i)) *
      W 0 (Fin.append ((default : Fin 0 → ι) ∘ Fin.rev) Fin.elim0)
        (wightmanConcatSchwartz 0 0
          (momentumWavepacketCompactSchwartz 0 0)
          (momentumWavepacketCompactSchwartz 0 0)) = _
  rw [h_prod, one_mul, h_idx, wightmanZeroPoint_eq_schwingerFromTube_mul_integral E,
      h_int_cat, mul_one]

theorem wightmanVacuumNormalized_iff_osVacuumNormalized_of_schwinger_eq
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {W : WightmanFamily ι} (E : TubeExtension W) (𝒮 : SchwingerFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x) :
    WightmanVacuumNormalized S W ↔ OSVacuumNormalized 𝒮 := by
  unfold WightmanVacuumNormalized OSVacuumNormalized
  rw [wightmanKernel_vacuum_eq_schwingerFromTube S E,
      ← h_schw 0 Fin.elim0 (euclidOrderedBasePoint 0)
          (euclidOrderedBasePoint_mem_orderedEuclidN 0)]

def wightmanPositiveDataOfWavepacket
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S W A B) :
    WightmanPositiveData R S where
  W := W
  hermiticity A B := by
    rw [← h_ker B A, ← h_ker A B, Complex.star_def, inner_conj_symm]
  positivity Ψ := by
    let v : H := Ψ.sum (fun A c => c • Φ A)
    have h_inner : ⟪v, v⟫_ℂ = wightmanPreInner S W Ψ Ψ := by
      dsimp [v]
      unfold wightmanPreInner
      simp only [Finsupp.sum]
      rw [sum_inner (𝕜 := ℂ)]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [inner_smul_left, inner_sum (𝕜 := ℂ), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun B _ => ?_)
      rw [inner_smul_right, h_ker A B, ← Complex.star_def]
      ring
    rw [← h_inner]
    exact inner_self_nonneg (𝕜 := ℂ)

theorem positivity_of_hilbertWavepacketConfig
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} (S : StarStructure R) (W : WightmanFamily ι)
    (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S W A B) :
    Positivity S W :=
  positivity_of_wightmanPositiveData (wightmanPositiveDataOfWavepacket S W Φ h_ker)

noncomputable def wavepacketWightmanPreLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H) :
    WightmanPreHilbertSpace WData →ₗ[ℂ] H :=
  (Finsupp.lsum ℂ (fun A => LinearMap.toSpanSingleton ℂ H (Φ A))).comp
    (WightmanPreHilbertSpace.equivFinsupp WData).toLinearMap

@[simp]
lemma wavepacketWightmanPreLM_wightmanBasisPre
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H)
    (A : WightmanConfig ι) :
    wavepacketWightmanPreLM WData Φ (wightmanBasisPre WData A) = Φ A := by
  dsimp [wavepacketWightmanPreLM, wightmanBasisPre, WightmanPreHilbertSpace.equivFinsupp]
  simp

theorem inner_wavepacketWightmanPreLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S WData.W A B)
    (Ψ₁ Ψ₂ : WightmanPreHilbertSpace WData) :
    ⟪wavepacketWightmanPreLM WData Φ Ψ₁, wavepacketWightmanPreLM WData Φ Ψ₂⟫_ℂ =
      ⟪Ψ₁, Ψ₂⟫_ℂ := by
  let L := wavepacketWightmanPreLM WData Φ
  have hL : ∀ X : WightmanPreHilbertSpace WData,
      L X = ∑ A ∈ X.toFinsupp.support, X.toFinsupp A • Φ A := by
    intro X
    conv_lhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData X]
    rw [map_finsuppSum]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl (fun A _ => ?_)
    dsimp only
    rw [L.map_smul, wavepacketWightmanPreLM_wightmanBasisPre]
  have hX : ∀ X : WightmanPreHilbertSpace WData,
      X = ∑ A ∈ X.toFinsupp.support, X.toFinsupp A • wightmanBasisPre WData A := by
    intro X
    conv_lhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData X]
    rfl
  rw [hL Ψ₁, hL Ψ₂]
  conv_rhs => rw [hX Ψ₁, hX Ψ₂]
  rw [sum_inner (𝕜 := ℂ), sum_inner (𝕜 := ℂ)]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [inner_smul_left, inner_smul_left, inner_sum (𝕜 := ℂ), inner_sum (𝕜 := ℂ)]
  congr 1
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [inner_smul_right, inner_smul_right, h_ker A B, inner_wightmanBasisPre]

theorem norm_wavepacketWightmanPreLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S WData.W A B)
    (Ψ : WightmanPreHilbertSpace WData) :
    ‖wavepacketWightmanPreLM WData Φ Ψ‖ = ‖Ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_wavepacketWightmanPreLM WData Φ h_ker Ψ Ψ]

noncomputable def wavepacketWightmanPreCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S WData.W A B) :
    WightmanPreHilbertSpace WData →L[ℂ] H :=
  (wavepacketWightmanPreLM WData Φ).mkContinuous 1 (fun Ψ => by
    rw [one_mul, norm_wavepacketWightmanPreLM WData Φ h_ker Ψ])

noncomputable def wavepacketWightmanCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S WData.W A B) :
    WightmanHilbert WData →L[ℂ] H :=
  (wavepacketWightmanPreCLM WData Φ h_ker).extend (toWightmanHilbert WData)

@[simp]
lemma wavepacketWightmanCLM_toWightmanHilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S WData.W A B)
    (Ψ : WightmanPreHilbertSpace WData) :
    wavepacketWightmanCLM WData Φ h_ker (toWightmanHilbert WData Ψ) =
      wavepacketWightmanPreLM WData Φ Ψ :=
  (wavepacketWightmanPreCLM WData Φ h_ker).extend_eq
    UniformSpace.Completion.isDenseInducing_coe.dense
    (UniformSpace.Completion.isUniformInducing_coe _) Ψ

@[simp]
theorem wavepacketWightmanCLM_wightmanBasis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S WData.W A B)
    (A : WightmanConfig ι) :
    wavepacketWightmanCLM WData Φ h_ker (wightmanBasis WData A) = Φ A := by
  dsimp [wightmanBasis]
  rw [wavepacketWightmanCLM_toWightmanHilbert, wavepacketWightmanPreLM_wightmanBasisPre]

@[simp]
theorem wavepacketWightmanCLM_wightmanVacuum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S WData.W A B) :
    wavepacketWightmanCLM WData Φ h_ker (wightmanVacuum WData) =
      Φ (wightmanVacuumConfig ι) :=
  wavepacketWightmanCLM_wightmanBasis WData Φ h_ker (wightmanVacuumConfig ι)

theorem inner_wavepacketWightmanCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S WData.W A B)
    (x y : WightmanHilbert WData) :
    ⟪wavepacketWightmanCLM WData Φ h_ker x,
      wavepacketWightmanCLM WData Φ h_ker y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ₁ Ψ₂ =>
    change ⟪wavepacketWightmanCLM WData Φ h_ker (toWightmanHilbert WData Ψ₁),
        wavepacketWightmanCLM WData Φ h_ker (toWightmanHilbert WData Ψ₂)⟫_ℂ =
      ⟪toWightmanHilbert WData Ψ₁, toWightmanHilbert WData Ψ₂⟫_ℂ
    rw [wavepacketWightmanCLM_toWightmanHilbert,
        wavepacketWightmanCLM_toWightmanHilbert,
        inner_toWightmanHilbert,
        inner_wavepacketWightmanPreLM WData Φ h_ker Ψ₁ Ψ₂]

theorem norm_wavepacketWightmanCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S WData.W A B)
    (x : WightmanHilbert WData) :
    ‖wavepacketWightmanCLM WData Φ h_ker x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_wavepacketWightmanCLM WData Φ h_ker x x]

noncomputable def wavepacketWightmanLinearIsometry
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S WData.W A B) :
    WightmanHilbert WData →ₗᵢ[ℂ] H where
  toLinearMap := (wavepacketWightmanCLM WData Φ h_ker).toLinearMap
  norm_map' := norm_wavepacketWightmanCLM WData Φ h_ker

@[simp]
theorem wavepacketWightmanLinearIsometry_wightmanBasis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S WData.W A B)
    (A : WightmanConfig ι) :
    wavepacketWightmanLinearIsometry WData Φ h_ker (wightmanBasis WData A) = Φ A :=
  wavepacketWightmanCLM_wightmanBasis WData Φ h_ker A

@[simp]
theorem wavepacketWightmanLinearIsometry_wightmanVacuum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S WData.W A B) :
    wavepacketWightmanLinearIsometry WData Φ h_ker (wightmanVacuum WData) =
      Φ (wightmanVacuumConfig ι) :=
  wavepacketWightmanCLM_wightmanVacuum WData Φ h_ker

theorem wavepacketWightmanLinearIsometry_intertwines_translate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S WData.W A B)
    (U : (Fin 4 → ℝ) → (H →L[ℂ] H))
    (h_U : ∀ (a : Fin 4 → ℝ) (A : WightmanConfig ι),
      Φ (wightmanConfigTranslate a A) = U a (Φ A))
    (a : Fin 4 → ℝ) (x : WightmanHilbert WData) :
    wavepacketWightmanLinearIsometry WData Φ h_ker
        (wightmanTranslate WData htrans a x) =
      U a (wavepacketWightmanLinearIsometry WData Φ h_ker x) := by
  let J := wavepacketWightmanCLM WData Φ h_ker
  change J (wightmanTranslate WData htrans a x) = U a (J x)
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    have h_exp : toWightmanHilbert WData Ψ =
        ∑ A ∈ Ψ.toFinsupp.support, Ψ.toFinsupp A • wightmanBasis WData A := by
      conv_lhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ]
      rw [map_finsuppSum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl (fun A _ => (toWightmanHilbert WData).map_smul _ _)
    change J (wightmanTranslate WData htrans a (toWightmanHilbert WData Ψ)) =
      U a (J (toWightmanHilbert WData Ψ))
    rw [h_exp, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [map_smul, map_smul, map_smul, map_smul, wightmanTranslate_wightmanBasis]
    dsimp [J]
    rw [wavepacketWightmanCLM_wightmanBasis, wavepacketWightmanCLM_wightmanBasis, h_U]

theorem linearIsometry_surjective_of_denseRange
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι_W : E →ₗᵢ[ℂ] H) (hdense : DenseRange ι_W) :
    Function.Surjective ι_W := by
  intro y
  have h_closed : IsClosed (Set.range ι_W) :=
    ι_W.isometry.isUniformInducing.isComplete_range.isClosed
  have h_univ : Set.range ι_W = Set.univ := by
    rw [← h_closed.closure_eq]
    exact hdense.closure_eq
  have hy : y ∈ Set.range ι_W := by
    rw [h_univ]
    trivial
  exact hy

noncomputable def wavepacketWightmanLinearIsometryEquiv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Φ : WightmanConfig ι → H)
    (h_ker : ∀ A B : WightmanConfig ι, ⟪Φ A, Φ B⟫_ℂ = wightmanKernel S WData.W A B)
    (hdense : Dense (↑(Submodule.span ℂ (Set.range Φ)) : Set H)) :
    WightmanHilbert WData ≃ₗᵢ[ℂ] H := by
  let ι_W := wavepacketWightmanLinearIsometry WData Φ h_ker
  have h_sub : (Submodule.span ℂ (Set.range Φ) : Set H) ⊆ Set.range ι_W := by
    have h_le : Submodule.span ℂ (Set.range Φ) ≤ LinearMap.range ι_W.toLinearMap :=
      Submodule.span_le.mpr (by
        rintro _ ⟨A, rfl⟩
        exact ⟨wightmanBasis WData A,
          wavepacketWightmanLinearIsometry_wightmanBasis WData Φ h_ker A⟩)
    exact h_le
  have h_dr : DenseRange ι_W := Dense.mono h_sub hdense
  exact LinearIsometryEquiv.ofSurjective ι_W
    (linearIsometry_surjective_of_denseRange ι_W h_dr)

theorem wightmanVacuumNormalized_of_linearIsometry
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (ι_W : WightmanHilbert WData →ₗᵢ[ℂ] H)
    {Ω : H} (hvac : ι_W (wightmanVacuum WData) = Ω)
    (hnorm : ⟪Ω, Ω⟫_ℂ = 1) :
    WightmanVacuumNormalized S WData.W := by
  unfold WightmanVacuumNormalized
  rw [← inner_wightmanVacuum_self WData, ← ι_W.inner_map_map, hvac, hnorm]

theorem wightmanClusterAlong_of_linearIsometry
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (ι_W : WightmanHilbert WData →ₗᵢ[ℂ] H)
    {Ω : H} (hvac : ι_W (wightmanVacuum WData) = Ω)
    (U : (Fin 4 → ℝ) → (H →L[ℂ] H))
    (h_inter : ∀ (a : Fin 4 → ℝ) (x : WightmanHilbert WData),
      ι_W (wightmanTranslate WData htrans a x) = U a (ι_W x))
    {a : Fin 4 → ℝ}
    (h_cluster : ∀ x y : H,
      Tendsto (fun t : ℝ => ⟪x, U (t • a) y⟫_ℂ) Filter.atTop
        (𝓝 (⟪x, Ω⟫_ℂ * ⟪Ω, y⟫_ℂ))) :
    WightmanClusterAlong WData a := by
  intro A B
  have h_eq : (fun t : ℝ =>
      wightmanKernel S WData.W A (wightmanConfigTranslate (t • a) B)) =
      fun t : ℝ => ⟪ι_W (wightmanBasis WData A), U (t • a) (ι_W (wightmanBasis WData B))⟫_ℂ := by
    ext t
    rw [← inner_wightmanBasis WData A (wightmanConfigTranslate (t • a) B),
        ← wightmanTranslate_wightmanBasis WData htrans (t • a) B,
        ← ι_W.inner_map_map, h_inter]
  have h_lim_eq :
      wightmanKernel S WData.W A (wightmanVacuumConfig ι) *
        wightmanKernel S WData.W (wightmanVacuumConfig ι) B =
      ⟪ι_W (wightmanBasis WData A), Ω⟫_ℂ * ⟪Ω, ι_W (wightmanBasis WData B)⟫_ℂ := by
    rw [← inner_wightmanBasis_wightmanVacuum WData A,
        ← inner_wightmanVacuum_wightmanBasis WData B,
        ← hvac, ι_W.inner_map_map, ι_W.inner_map_map]
  rw [h_eq, h_lim_eq]
  exact h_cluster (ι_W (wightmanBasis WData A)) (ι_W (wightmanBasis WData B))

theorem wightmanVacuumUnique_of_linearIsometry
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S)
    (htrans : WightmanTranslationInvariant WData.W)
    (ι_W : WightmanHilbert WData →ₗᵢ[ℂ] H)
    {Ω : H} (hvac : ι_W (wightmanVacuum WData) = Ω)
    (U : (Fin 4 → ℝ) → (H →L[ℂ] H))
    (h_inter : ∀ (a : Fin 4 → ℝ) (x : WightmanHilbert WData),
      ι_W (wightmanTranslate WData htrans a x) = U a (ι_W x))
    (h_uniq : ∀ v : H, (∀ a : Fin 4 → ℝ, U a v = v) → v = ⟪Ω, v⟫_ℂ • Ω) :
    WightmanVacuumUnique WData htrans := by
  intro Ψ hfixed
  apply ι_W.injective
  have hU_fixed : ∀ a : Fin 4 → ℝ, U a (ι_W Ψ) = ι_W Ψ := fun a => by
    rw [← h_inter a Ψ, hfixed a]
  have h_eq := h_uniq (ι_W Ψ) hU_fixed
  rw [← hvac, ι_W.inner_map_map, ← ι_W.map_smul] at h_eq
  exact h_eq

theorem eq_zero_on_rightHalfPlane_of_imag_zero {g : ℂ → ℂ}
    (hg_holo : DifferentiableOn ℂ g {z : ℂ | 0 < z.re})
    (hg_cont : ContinuousOn g rightHalfPlane)
    (hg_imag : ∀ t : ℝ, g (Complex.I * (t : ℂ)) = 0) :
    ∀ z ∈ rightHalfPlane, g z = 0 := by
  let f : ℂ → ℂ := fun w => if 0 ≤ w.im then g (-Complex.I * w) else 0
  have h_slit : Analysis.slitDomain (Set.univ : Set ℝ) = Set.univ := by
    ext w
    simp [Analysis.slitDomain]
  have h_rot_mem : ∀ {w : ℂ}, 0 ≤ w.im → -Complex.I * w ∈ rightHalfPlane := by
    intro w hw
    change 0 ≤ (-Complex.I * w).re
    simpa [Complex.mul_re] using hw
  have h_rot_real : ∀ w : ℂ, w.im = 0 → g (-Complex.I * w) = 0 := by
    intro w hw
    have hw_eq : -Complex.I * w = Complex.I * ((-w.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hw]
    rw [hw_eq]
    exact hg_imag (-w.re)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro w₀
    by_cases hpos : 0 < w₀.im
    · have h_open_im : IsOpen {w : ℂ | 0 < w.im} :=
        isOpen_lt continuous_const Complex.continuous_im
      have h_ev : f =ᶠ[𝓝 w₀] fun w => g (-Complex.I * w) := by
        filter_upwards [h_open_im.mem_nhds hpos] with w hw
        exact ite_eq_left (le_of_lt hw)
      have h_re_pos : (0 : ℝ) < (-Complex.I * w₀).re := by
        simp [Complex.mul_re, hpos]
      have h_open_re : IsOpen {z : ℂ | 0 < z.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have h_nhds : rightHalfPlane ∈ 𝓝 (-Complex.I * w₀) :=
        Filter.mem_of_superset
          (h_open_re.mem_nhds h_re_pos)
          (fun z (hz : 0 < z.re) => (le_of_lt hz : z ∈ rightHalfPlane))
      have hg_at : ContinuousAt g (-Complex.I * w₀) :=
        hg_cont.continuousAt h_nhds
      exact (hg_at.comp (continuous_const.mul continuous_id).continuousAt).congr h_ev.symm
    · by_cases hneg : w₀.im < 0
      · have h_open_im_lt : IsOpen {w : ℂ | w.im < 0} :=
          isOpen_lt Complex.continuous_im continuous_const
        have h_ev : f =ᶠ[𝓝 w₀] fun _ => (0 : ℂ) := by
          filter_upwards [h_open_im_lt.mem_nhds hneg] with w hw
          exact ite_eq_right (not_le_of_gt hw)
        exact continuousAt_const.congr h_ev.symm
      · have hw0 : w₀.im = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
        have hfw0 : f w₀ = 0 := by
          dsimp [f]
          rw [ite_eq_left (le_of_eq hw0.symm)]
          exact h_rot_real w₀ hw0
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hg_within : ContinuousWithinAt (fun w : ℂ => g (-Complex.I * w))
            {w : ℂ | 0 ≤ w.im} w₀ :=
          (hg_cont.comp (continuous_const.mul continuous_id).continuousOn
            (fun _ hw => h_rot_mem hw)).continuousWithinAt (le_of_eq hw0.symm)
        rw [Metric.continuousWithinAt_iff] at hg_within
        rcases hg_within ε hε with ⟨δ, hδ_pos, hδ⟩
        refine ⟨δ, hδ_pos, fun w hw_dist => ?_⟩
        rw [hfw0]
        dsimp [f]
        split_ifs with hw_im
        · have h_step := hδ hw_im hw_dist
          rwa [h_rot_real w₀ hw0] at h_step
        · simpa using hε
  have hf_ana_pos : AnalyticOn ℂ f Analysis.upperHalfPlane := by
    have h_open_uhp : IsOpen Analysis.upperHalfPlane :=
      isOpen_lt continuous_const Complex.continuous_im
    refine DifferentiableOn.analyticOn ?_ h_open_uhp
    have h_diff_comp : DifferentiableOn ℂ (fun w : ℂ => g (-Complex.I * w))
        Analysis.upperHalfPlane :=
      hg_holo.comp (differentiable_const (-Complex.I) |>.mul differentiable_id).differentiableOn
        (fun w hw => by
          have hw' : 0 < w.im := hw
          change 0 < (-Complex.I * w).re
          simpa [Complex.mul_re] using hw')
    exact h_diff_comp.congr (fun w hw => ite_eq_left (le_of_lt hw))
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
    have h_open_lhp : IsOpen Analysis.lowerHalfPlane :=
      isOpen_lt Complex.continuous_im continuous_const
    have h_mem : Analysis.lowerHalfPlane ∈ 𝓝 (-Complex.I) :=
      h_open_lhp.mem_nhds (show (-Complex.I).im < 0 by simp)
    filter_upwards [h_mem] with w hw
    exact ite_eq_right (not_le_of_gt hw)
  have hf_all_zero : Set.EqOn f 0 Set.univ :=
    hf_ana_univ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (-Complex.I)) hf_ev_zero
  intro z hz
  have hz' : 0 ≤ z.re := hz
  have hz_im : 0 ≤ (Complex.I * z).im := by
    simpa [Complex.mul_im] using hz'
  have h_eval : f (Complex.I * z) = 0 := hf_all_zero (Set.mem_univ (Complex.I * z))
  dsimp [f] at h_eval
  rw [ite_eq_left hz_im] at h_eval
  have h_mul : -Complex.I * (Complex.I * z) = z := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rwa [h_mul] at h_eval

def OSHolomorphicSemigroup.IsWeaklyHolomorphic
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr) : Prop :=
  ∀ χ Ψ : OSHilbert D, ∃ F : ℂ → ℂ,
    (∀ (z : ℂ) (hz : z ∈ rightHalfPlane), F z = ⟪χ, ℰ.Z z hz Ψ⟫_ℂ) ∧
    ContinuousOn F rightHalfPlane ∧
    DifferentiableOn ℂ F {z : ℂ | 0 < z.re}

theorem OSSpectralDecomposition.isWeaklyHolomorphic_toOSHolomorphicSemigroup
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D} {m : ℕ}
    (spec : OSSpectralDecomposition D hcontr m) :
    spec.toOSHolomorphicSemigroup.IsWeaklyHolomorphic := by
  intro χ Ψ
  refine ⟨fun z => ∑ k : Fin m, laplaceExp (spec.E k) z * ⟪χ, spec.P k Ψ⟫_ℂ,
    fun z _ => ?_, ?_, ?_⟩
  · change (∑ k : Fin m, laplaceExp (spec.E k) z * ⟪χ, spec.P k Ψ⟫_ℂ) =
      ⟪χ, spec.entireZ z Ψ⟫_ℂ
    rw [spec.entireZ_apply, inner_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [inner_smul_right]
  · have h_diff : Differentiable ℂ
        (fun z : ℂ => ∑ k : Fin m, laplaceExp (spec.E k) z * ⟪χ, spec.P k Ψ⟫_ℂ) := by
      have h_term : ∀ k : Fin m,
          Differentiable ℂ (fun z : ℂ => laplaceExp (spec.E k) z * ⟪χ, spec.P k Ψ⟫_ℂ) :=
        fun k => (differentiable_laplaceExp (spec.E k)).mul (differentiable_const _)
      fun_prop
    exact h_diff.continuous.continuousOn
  · have h_diff : Differentiable ℂ
        (fun z : ℂ => ∑ k : Fin m, laplaceExp (spec.E k) z * ⟪χ, spec.P k Ψ⟫_ℂ) := by
      have h_term : ∀ k : Fin m,
          Differentiable ℂ (fun z : ℂ => laplaceExp (spec.E k) z * ⟪χ, spec.P k Ψ⟫_ℂ) :=
        fun k => (differentiable_laplaceExp (spec.E k)).mul (differentiable_const _)
      fun_prop
    exact h_diff.differentiableOn

theorem isWeaklyHolomorphic_canonicalOSHolomorphicSemigroup
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n)) :
    (canonicalOSHolomorphicSemigroup D htrans hcontr hsmooth).IsWeaklyHolomorphic := by
  intro χ Ψ
  let Z_tot := canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth
  refine ⟨fun z => ⟪χ, Z_tot z Ψ⟫_ℂ, fun z hz => ?_, ?_, ?_⟩
  · dsimp [Z_tot]
    rw [canonicalOSHolomorphicSemigroupTotal_eq D htrans hcontr hsmooth hz]
  · exact (innerSL ℂ χ).continuous.comp_continuousOn
      (continuousOn_canonicalOSHolomorphicSemigroupTotal_apply D htrans hcontr hsmooth Ψ)
  · let L : (OSHilbert D →L[ℂ] OSHilbert D) →L[ℂ] ℂ :=
      (innerSL ℂ χ).comp (ContinuousLinearMap.apply ℂ (OSHilbert D) Ψ)
    exact L.differentiable.comp_differentiableOn
      (differentiableOn_canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth)

theorem OSAxioms.isWeaklyHolomorphic_canonicalHolomorphicSemigroup_of_contraction
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcontr : OSContractionCondition hOS.toReflectionPositiveData) :
    (hOS.canonicalHolomorphicSemigroup_of_contraction hcontr).IsWeaklyHolomorphic :=
  isWeaklyHolomorphic_canonicalOSHolomorphicSemigroup hOS.toReflectionPositiveData
    hOS.os1_translation hcontr hOS.os0_smooth

theorem OSAxioms.isWeaklyHolomorphic_canonicalHolomorphicSemigroup_of_timeCluster
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData) :
    (hOS.canonicalHolomorphicSemigroup_of_timeCluster hcluster).IsWeaklyHolomorphic :=
  hOS.isWeaklyHolomorphic_canonicalHolomorphicSemigroup_of_contraction _

theorem OSAxioms.isWeaklyHolomorphic_canonicalHolomorphicSemigroup_of_diagonalBounded
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hdiag : OSDiagonalKernelBounded S 𝒮) :
    (hOS.canonicalHolomorphicSemigroup_of_diagonalBounded hdiag).IsWeaklyHolomorphic :=
  hOS.isWeaklyHolomorphic_canonicalHolomorphicSemigroup_of_contraction _

lemma mul_exp_neg_mul_le_inv_of_nonneg {E r u : ℝ}
    (hE : 0 ≤ E) (hr : 0 < r) (hru : r ≤ u) :
    E * Real.exp (-(E * u)) ≤ r⁻¹ := by
  have h1 : E * r ≤ Real.exp (E * r) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (E * r))
  have h2 : Real.exp (-(E * u)) ≤ Real.exp (-(E * r)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hru hE))
  have h3 : E * Real.exp (-(E * r)) ≤ r⁻¹ := by
    calc E * Real.exp (-(E * r))
        = r⁻¹ * ((E * r) * Real.exp (-(E * r))) := by
          field_simp [hr.ne']
      _ ≤ r⁻¹ * (Real.exp (E * r) * Real.exp (-(E * r))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
            (inv_nonneg.mpr hr.le)
      _ = r⁻¹ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact (mul_le_mul_of_nonneg_left h2 hE).trans h3

theorem OSSpectralMeasure.isWeaklyHolomorphic_toOSHolomorphicSemigroupOfBochner
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    {A : Type*} [MeasurableSpace A]
    (M : OSSpectralMeasure D hcontr A)
    (hE_meas : Measurable M.E)
    (Z : ℂ → (OSHilbert D →L[ℂ] OSHilbert D))
    (h_eq : ∀ (z : ℂ), z ∈ rightHalfPlane → ∀ x : OSHilbert D, Z z x = M.bochnerZ z x)
    (h_int : ∀ (z : ℂ), z ∈ rightHalfPlane → ∀ x : OSHilbert D,
      Integrable (fun a : A => laplaceExp (M.E a) z • M.P a x) M.μ)
    (h_add : ∀ (z₁ z₂ : ℂ), z₁ ∈ rightHalfPlane → z₂ ∈ rightHalfPlane →
      Z (z₁ + z₂) = (Z z₁).comp (Z z₂))
    (h_vac : ∀ (z : ℂ), z ∈ rightHalfPlane → M.bochnerZ z (osVacuum D) = osVacuum D)
    (h_contr : ∀ (z : ℂ), z ∈ rightHalfPlane → ∀ x : OSHilbert D,
      ‖M.bochnerZ z x‖ ≤ ‖x‖) :
    (M.toOSHolomorphicSemigroupOfBochner Z h_eq h_int h_add h_vac h_contr).IsWeaklyHolomorphic := by
  intro χ Ψ
  let g : A → ℂ := fun a => ⟪χ, M.P a Ψ⟫_ℂ
  have hg_int : Integrable g M.μ := by
    have h0 := (OSSpectralMeasure.innerRightCLM (D := D) χ).integrable_comp
      (h_int 0 zero_mem_rightHalfPlane Ψ)
    simpa [g, laplaceExp_zero_right] using h0
  have h_meas_F : ∀ z : ℂ,
      AEStronglyMeasurable (fun a : A => laplaceExp (M.E a) z * g a) M.μ := by
    intro z
    have h_lap_meas : Measurable (fun a : A => laplaceExp (M.E a) z) := by
      unfold laplaceExp
      exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable.comp hE_meas
    exact h_lap_meas.aestronglyMeasurable.mul hg_int.aestronglyMeasurable
  let F : ℂ → ℂ := fun z => ∫ a : A, laplaceExp (M.E a) z * g a ∂M.μ
  refine ⟨F, fun z hz => ?_, ?_, ?_⟩
  · change F z = ⟪χ, Z z Ψ⟫_ℂ
    rw [h_eq z hz Ψ, M.inner_bochnerZ_right z Ψ χ (h_int z hz Ψ)]
  · refine MeasureTheory.continuousOn_of_dominated
      (fun z _ => h_meas_F z)
      (fun z hz => Filter.Eventually.of_forall
        (fun a => M.norm_laplaceExp_mul_inner_proj_le_half_add_norm_sq hz a χ Ψ))
      (M.integrable_half_add_norm_sq χ Ψ)
      (Filter.Eventually.of_forall (fun a =>
        ((differentiable_laplaceExp (M.E a)).continuous.mul continuous_const).continuousOn))
  · intro z₀ hz₀
    have hz₀_pos : 0 < z₀.re := hz₀
    let r : ℝ := z₀.re / 2
    have hr_pos : 0 < r := half_pos hz₀_pos
    let s : Set ℂ := Metric.ball z₀ r
    have hs_nhds : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr_pos
    have hs_re : ∀ z ∈ s, r ≤ z.re := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h_abs : |z.re - z₀.re| < r :=
        (Complex.abs_re_le_norm (z - z₀)).trans_lt hz
      have h_low := (abs_lt.mp h_abs).1
      dsimp [r] at h_low ⊢
      linarith
    let F' : ℂ → A → ℂ := fun z a => (-(M.E a : ℂ) * laplaceExp (M.E a) z) * g a
    have hF'_meas : AEStronglyMeasurable (F' z₀) M.μ := by
      have hE_c : Measurable (fun a : A => -(M.E a : ℂ)) :=
        (continuous_neg.comp Complex.continuous_ofReal).measurable.comp hE_meas
      have h_eq' : F' z₀ = fun a => (-(M.E a : ℂ)) * (laplaceExp (M.E a) z₀ * g a) := by
        ext a
        dsimp [F']
        ring
      rw [h_eq']
      exact hE_c.aestronglyMeasurable.mul (h_meas_F z₀)
    let bound : A → ℝ := fun a => r⁻¹ * ((‖M.P a χ‖ ^ 2 + ‖M.P a Ψ‖ ^ 2) / 2)
    have h_bound_int : Integrable bound M.μ :=
      (M.integrable_half_add_norm_sq χ Ψ).const_mul r⁻¹
    have h_bound : ∀ᵐ a : A ∂M.μ, ∀ z ∈ s, ‖F' z a‖ ≤ bound a := by
      refine Filter.Eventually.of_forall (fun a z hz => ?_)
      have h_lap_norm : ‖-(M.E a : ℂ) * laplaceExp (M.E a) z‖ ≤ r⁻¹ := by
        have h_exp_arg : -z.re * M.E a = -(M.E a * z.re) := by ring
        rw [norm_mul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (M.energy_nonneg a), norm_laplaceExp, h_exp_arg]
        exact mul_exp_neg_mul_le_inv_of_nonneg (M.energy_nonneg a) hr_pos (hs_re z hz)
      have h_g := M.norm_inner_proj_le_half_add_norm_sq a χ Ψ
      dsimp [F', bound]
      rw [norm_mul]
      exact mul_le_mul h_lap_norm h_g (norm_nonneg _) (inv_nonneg.mpr hr_pos.le)
    have h_diff : ∀ᵐ a : A ∂M.μ, ∀ z ∈ s,
        HasDerivAt (fun w => laplaceExp (M.E a) w * g a) (F' z a) z := by
      refine Filter.Eventually.of_forall (fun a z _ => ?_)
      have h_lin : HasDerivAt (fun w : ℂ => -w * (M.E a : ℂ))
          (-1 * (M.E a : ℂ)) z :=
        (hasDerivAt_id z).neg.mul_const (M.E a : ℂ)
      have h_exp : HasDerivAt (laplaceExp (M.E a))
          (laplaceExp (M.E a) z * (-1 * (M.E a : ℂ))) z :=
        h_lin.cexp
      have h_mul := h_exp.mul_const (g a)
      have h_eq_d : (laplaceExp (M.E a) z * (-1 * (M.E a : ℂ))) * g a = F' z a := by
        dsimp [F']
        ring
      rwa [h_eq_d] at h_mul
    have hz₀_rhp : z₀ ∈ rightHalfPlane := le_of_lt hz₀_pos
    have hF_z₀_int : Integrable (fun a : A => laplaceExp (M.E a) z₀ * g a) M.μ :=
      (M.integrable_half_add_norm_sq χ Ψ).mono' (h_meas_F z₀)
        (Filter.Eventually.of_forall
          (fun a => M.norm_laplaceExp_mul_inner_proj_le_half_add_norm_sq hz₀_rhp a χ Ψ))
    have h_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_nhds (Filter.Eventually.of_forall h_meas_F) hF_z₀_int hF'_meas
      h_bound h_bound_int h_diff).2
    exact h_deriv.differentiableAt.differentiableWithinAt

theorem OSContinuousSpectralData.isWeaklyHolomorphic
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    {Ω : Type*} [MeasurableSpace Ω]
    (M : OSContinuousSpectralData D hcontr Ω) :
    M.ℰ.IsWeaklyHolomorphic := by
  intro χ Ψ
  let g : Ω → ℂ := fun a => star (M.wave χ a) * M.wave Ψ a
  have hg_int : Integrable g M.μ := M.integrable_star_wave_mul χ Ψ
  have h_meas_F : ∀ z : ℂ,
      AEStronglyMeasurable (fun a : Ω => laplaceExp (M.E a) z * g a) M.μ := by
    intro z
    have h_lap_meas : Measurable (fun a : Ω => laplaceExp (M.E a) z) := by
      unfold laplaceExp
      exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable.comp M.measurable_E
    exact h_lap_meas.aestronglyMeasurable.mul hg_int.aestronglyMeasurable
  let F : ℂ → ℂ := fun z => ∫ a : Ω, laplaceExp (M.E a) z * g a ∂M.μ
  refine ⟨F, fun z hz => (M.semigroup_inner_eq z hz χ Ψ).symm, ?_, ?_⟩
  · refine MeasureTheory.continuousOn_of_dominated
      (fun z _ => h_meas_F z)
      (fun z hz => Filter.Eventually.of_forall
        (fun a => M.norm_laplaceExp_mul_wave_le_half_add_norm_sq hz a χ Ψ))
      (M.integrable_half_add_norm_sq χ Ψ)
      (Filter.Eventually.of_forall (fun a =>
        ((differentiable_laplaceExp (M.E a)).continuous.mul continuous_const).continuousOn))
  · intro z₀ hz₀
    have hz₀_pos : 0 < z₀.re := hz₀
    let r : ℝ := z₀.re / 2
    have hr_pos : 0 < r := half_pos hz₀_pos
    let s : Set ℂ := Metric.ball z₀ r
    have hs_nhds : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr_pos
    have hs_re : ∀ z ∈ s, r ≤ z.re := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h_abs : |z.re - z₀.re| < r :=
        (Complex.abs_re_le_norm (z - z₀)).trans_lt hz
      have h_low := (abs_lt.mp h_abs).1
      dsimp [r] at h_low ⊢
      linarith
    let F' : ℂ → Ω → ℂ := fun z a => (-(M.E a : ℂ) * laplaceExp (M.E a) z) * g a
    have hF'_meas : AEStronglyMeasurable (F' z₀) M.μ := by
      have hE_c : Measurable (fun a : Ω => -(M.E a : ℂ)) :=
        (continuous_neg.comp Complex.continuous_ofReal).measurable.comp M.measurable_E
      have h_eq' : F' z₀ = fun a => (-(M.E a : ℂ)) * (laplaceExp (M.E a) z₀ * g a) := by
        ext a
        dsimp [F']
        ring
      rw [h_eq']
      exact hE_c.aestronglyMeasurable.mul (h_meas_F z₀)
    let bound : Ω → ℝ := fun a => r⁻¹ * ((‖M.wave χ a‖ ^ 2 + ‖M.wave Ψ a‖ ^ 2) / 2)
    have h_bound_int : Integrable bound M.μ :=
      (M.integrable_half_add_norm_sq χ Ψ).const_mul r⁻¹
    have h_bound : ∀ᵐ a : Ω ∂M.μ, ∀ z ∈ s, ‖F' z a‖ ≤ bound a := by
      refine Filter.Eventually.of_forall (fun a z hz => ?_)
      have h_lap_norm : ‖-(M.E a : ℂ) * laplaceExp (M.E a) z‖ ≤ r⁻¹ := by
        have h_exp_arg : -z.re * M.E a = -(M.E a * z.re) := by ring
        rw [norm_mul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (M.energy_nonneg a), norm_laplaceExp, h_exp_arg]
        exact mul_exp_neg_mul_le_inv_of_nonneg (M.energy_nonneg a) hr_pos (hs_re z hz)
      have h_g := M.norm_star_wave_mul_le_half_add_norm_sq a χ Ψ
      dsimp [F', bound]
      rw [norm_mul]
      exact mul_le_mul h_lap_norm h_g (norm_nonneg _) (inv_nonneg.mpr hr_pos.le)
    have h_diff : ∀ᵐ a : Ω ∂M.μ, ∀ z ∈ s,
        HasDerivAt (fun w => laplaceExp (M.E a) w * g a) (F' z a) z := by
      refine Filter.Eventually.of_forall (fun a z _ => ?_)
      have h_lin : HasDerivAt (fun w : ℂ => -w * (M.E a : ℂ))
          (-1 * (M.E a : ℂ)) z :=
        (hasDerivAt_id z).neg.mul_const (M.E a : ℂ)
      have h_exp : HasDerivAt (laplaceExp (M.E a))
          (laplaceExp (M.E a) z * (-1 * (M.E a : ℂ))) z :=
        h_lin.cexp
      have h_mul := h_exp.mul_const (g a)
      have h_eq_d : (laplaceExp (M.E a) z * (-1 * (M.E a : ℂ))) * g a = F' z a := by
        dsimp [F']
        ring
      rwa [h_eq_d] at h_mul
    have hz₀_rhp : z₀ ∈ rightHalfPlane := le_of_lt hz₀_pos
    have hF_z₀_int : Integrable (fun a : Ω => laplaceExp (M.E a) z₀ * g a) M.μ :=
      (M.integrable_half_add_norm_sq χ Ψ).mono' (h_meas_F z₀)
        (Filter.Eventually.of_forall
          (fun a => M.norm_laplaceExp_mul_wave_le_half_add_norm_sq hz₀_rhp a χ Ψ))
    have h_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_nhds (Filter.Eventually.of_forall h_meas_F) hF_z₀_int hF'_meas
      h_bound h_bound_int h_diff).2
    exact h_deriv.differentiableAt.differentiableWithinAt

theorem osContractionSemigroup_fixed_of_realTimeUnitary_fixed
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr)
    (h_holo : ℰ.IsWeaklyHolomorphic)
    {Ψ : OSHilbert D}
    (hfixed : ∀ t : ℝ, ℰ.realTimeUnitary t Ψ = Ψ)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    osContractionSemigroup D hcontr τ hτ Ψ = Ψ := by
  apply ext_inner_left ℂ
  intro χ
  rcases h_holo χ Ψ with ⟨F, hF_eq, hF_cont, hF_diff⟩
  let g : ℂ → ℂ := fun z => F z - ⟪χ, Ψ⟫_ℂ
  have hg_holo : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} :=
    hF_diff.sub (differentiableOn_const _)
  have hg_cont : ContinuousOn g rightHalfPlane :=
    hF_cont.sub continuousOn_const
  have hg_imag : ∀ t : ℝ, g (Complex.I * (t : ℂ)) = 0 := by
    intro t
    dsimp [g]
    rw [hF_eq (Complex.I * (t : ℂ)) (mul_I_mem_rightHalfPlane t)]
    change ⟪χ, ℰ.realTimeUnitary t Ψ⟫_ℂ - ⟪χ, Ψ⟫_ℂ = 0
    rw [hfixed t, sub_self]
  have hτ_zero := eq_zero_on_rightHalfPlane_of_imag_zero hg_holo hg_cont hg_imag
    (τ : ℂ) (ofReal_mem_rightHalfPlane hτ)
  dsimp [g] at hτ_zero
  rw [hF_eq (τ : ℂ) (ofReal_mem_rightHalfPlane hτ), ℰ.real_eq τ hτ] at hτ_zero
  exact sub_eq_zero.mp hτ_zero

theorem eq_smul_osVacuum_of_spacetimeTranslate_fixed
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
    (ℰ : OSHolomorphicSemigroup D hcontr)
    (h_holo : ℰ.IsWeaklyHolomorphic)
    (htrans : OSTranslationInvariant D.𝒮)
    (hcluster : OSTimeClusterDecomposition D)
    {Ψ : OSHilbert D}
    (hfixed : ∀ a : Fin 4 → ℝ, ℰ.spacetimeTranslate htrans a Ψ = Ψ) :
    Ψ = ⟪osVacuum D, Ψ⟫_ℂ • osVacuum D := by
  have h_rt : ∀ t : ℝ, ℰ.realTimeUnitary t Ψ = Ψ := by
    intro t
    have h_a := hfixed (euclidTimeVec t)
    unfold OSHolomorphicSemigroup.spacetimeTranslate at h_a
    have h_sp : spatialPart (euclidTimeVec t) = 0 := by
      ext i
      simp [spatialPart, euclidTimeVec]
    have h_t0 : euclidTimeVec t 0 = t := rfl
    rw [h_sp, h_t0, ContinuousLinearMap.comp_apply, osSpatialTranslate_zero,
        ContinuousLinearMap.id_apply] at h_a
    exact h_a
  exact eq_smul_osVacuum_of_osContractionSemigroup_fixed D hcontr hcluster
    (osContractionSemigroup_fixed_of_realTimeUnitary_fixed ℰ h_holo h_rt)

structure GeneralWightmanAxiomsWithUniqueVacuum
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) extends
    WightmanAxioms R S η where
  vacuumNormalized : WightmanVacuumNormalized S WData.W
  vacuumUnique :
    WightmanVacuumUnique WData
      (wightmanTranslationInvariant_of_poincare R poincare)

omit [Fintype ι] [DecidableEq ι] in
noncomputable def euclidLaplace {n : ℕ} (x : Fin n → Fin 4 → ℝ)
    (q : Fin n → Fin 4 → ℝ) : ℂ :=
  Complex.exp (∑ i : Fin n,
    ((q i 0 : ℂ) * (x i 0 : ℂ) +
      Complex.I * ((q i 1 : ℂ) * (x i 1 : ℂ) +
        (q i 2 : ℂ) * (x i 2 : ℂ) + (q i 3 : ℂ) * (x i 3 : ℂ))))

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_euclidLaplace {n : ℕ} (x : Fin n → Fin 4 → ℝ) :
    Continuous (euclidLaplace x) := by
  unfold euclidLaplace
  refine Complex.continuous_exp.comp (continuous_finsetSum Finset.univ (fun i _ => ?_))
  have hc : ∀ μ : Fin 4, Continuous (fun q : Fin n → Fin 4 → ℝ => (q i μ : ℂ)) :=
    fun μ => Complex.continuous_ofReal.comp ((continuous_apply μ).comp (continuous_apply i))
  exact ((hc 0).mul continuous_const).add
    (continuous_const.mul
      ((((hc 1).mul continuous_const).add ((hc 2).mul continuous_const)).add
        ((hc 3).mul continuous_const)))

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_kernel_wickEmbedN_eq_euclidLaplace (n : ℕ)
    (y : Fin n → Fin 4 → ℝ) (q : Fin n → Fin 4 → ℝ) :
    vladimirov_kernel n (wickEmbedN n y) q = euclidLaplace y q := by
  unfold vladimirov_kernel euclidLaplace
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  change -Complex.I * minkowskiInnerC (fun μ => (q t μ : ℂ)) (wickEmbed (y t)) = _
  simp only [minkowskiInnerC, wickEmbed, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring_nf
  simp only [Complex.I_sq]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_kernel_osConcatPoint_eq (j k : ℕ)
    (x : Fin j → Fin 4 → ℝ) (y : Fin k → Fin 4 → ℝ) (p : Fin (j + k) → Fin 4 → ℝ) :
    vladimirov_kernel (j + k) (wickEmbedN (j + k) (osConcatPoint j k x y)) p =
      star (euclidLaplace x (fun i => -p (Fin.castAdd k (Fin.rev i)))) *
        euclidLaplace y (fun t => p (Fin.natAdd j t)) := by
  unfold vladimirov_kernel euclidLaplace
  rw [Fin.sum_univ_add, ← Equiv.sum_comp Fin.revPerm, mul_add,
    Complex.exp_add, Complex.star_def, ← Complex.exp_conj]
  congr 1
  · congr 1
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h_pt : wickEmbedN (j + k) (osConcatPoint j k x y)
        (Fin.castAdd k (Fin.revPerm i)) =
        wickEmbed (euclidTimeReflect (x i)) := by
      change wickEmbed (osConcatPoint j k x y (Fin.castAdd k (Fin.rev i))) = _
      rw [osConcatPoint_castAdd, Fin.rev_rev]
    rw [h_pt]
    change -Complex.I * minkowskiInnerC
        (fun μ => (p (Fin.castAdd k (Fin.rev i)) μ : ℂ))
        (wickEmbed (euclidTimeReflect (x i))) =
      (starRingEnd ℂ)
        (((-p (Fin.castAdd k (Fin.rev i)) 0 : ℝ) : ℂ) * (x i 0 : ℂ) +
          Complex.I *
            (((-p (Fin.castAdd k (Fin.rev i)) 1 : ℝ) : ℂ) * (x i 1 : ℂ) +
              ((-p (Fin.castAdd k (Fin.rev i)) 2 : ℝ) : ℂ) * (x i 2 : ℂ) +
              ((-p (Fin.castAdd k (Fin.rev i)) 3 : ℝ) : ℂ) * (x i 3 : ℂ)))
    simp only [minkowskiInnerC, wickEmbed, euclidTimeReflect, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have h_pt : wickEmbedN (j + k) (osConcatPoint j k x y)
        (Fin.natAdd j t) = wickEmbed (y t) := by
      change wickEmbed (osConcatPoint j k x y (Fin.natAdd j t)) = _
      rw [osConcatPoint_natAdd]
    rw [h_pt]
    change -Complex.I * minkowskiInnerC
        (fun μ => (p (Fin.natAdd j t) μ : ℂ)) (wickEmbed (y t)) = _
    simp only [minkowskiInnerC, wickEmbed, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring_nf
    simp only [Complex.I_sq]
    ring

omit [Fintype ι] [DecidableEq ι] in
lemma orderedEuclidN_time_lt_of_lt {n : ℕ} {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) {u v : Fin n} (huv : u < v) :
    x u 0 < x v 0 := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  change u < v at huv
  induction v, huv using Nat.le_induction with
  | base => exact hx ⟨u, hu⟩ hv
  | succ m hm ih =>
    exact lt_trans (ih (Nat.lt_of_succ_lt hv)) (hx ⟨m, Nat.lt_of_succ_lt hv⟩ hv)

noncomputable def wavepacketOSPreLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H) :
    OSPreHilbertSpace D →ₗ[ℂ] H :=
  (Finsupp.lsum ℂ (fun A => LinearMap.toSpanSingleton ℂ H (Φ A))).comp
    (OSPreHilbertSpace.equivFinsupp D).toLinearMap

@[simp]
lemma wavepacketOSPreLM_osBasisPre
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H) (A : OSConfig ι) :
    wavepacketOSPreLM D Φ (osBasisPre D A) = Φ A := by
  dsimp [wavepacketOSPreLM, osBasisPre, OSPreHilbertSpace.equivFinsupp]
  simp

theorem inner_wavepacketOSPreLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B)
    (Ψ₁ Ψ₂ : OSPreHilbertSpace D) :
    ⟪wavepacketOSPreLM D Φ Ψ₁, wavepacketOSPreLM D Φ Ψ₂⟫_ℂ = ⟪Ψ₁, Ψ₂⟫_ℂ := by
  let L := wavepacketOSPreLM D Φ
  have hL : ∀ X : OSPreHilbertSpace D,
      L X = ∑ A ∈ X.toFinsupp.support, X.toFinsupp A • Φ A := by
    intro X
    conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D X]
    rw [map_finsuppSum]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl (fun A _ => ?_)
    dsimp only
    rw [L.map_smul, wavepacketOSPreLM_osBasisPre]
  have hX : ∀ X : OSPreHilbertSpace D,
      X = ∑ A ∈ X.toFinsupp.support, X.toFinsupp A • osBasisPre D A := by
    intro X
    conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D X]
    rfl
  rw [hL Ψ₁, hL Ψ₂]
  conv_rhs => rw [hX Ψ₁, hX Ψ₂]
  rw [sum_inner (𝕜 := ℂ), sum_inner (𝕜 := ℂ)]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [inner_smul_left, inner_smul_left, inner_sum (𝕜 := ℂ), inner_sum (𝕜 := ℂ)]
  congr 1
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [inner_smul_right, inner_smul_right, h_ker A B, inner_osBasisPre]

theorem norm_wavepacketOSPreLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B)
    (Ψ : OSPreHilbertSpace D) :
    ‖wavepacketOSPreLM D Φ Ψ‖ = ‖Ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_wavepacketOSPreLM D Φ h_ker Ψ Ψ]

noncomputable def wavepacketOSPreCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B) :
    OSPreHilbertSpace D →L[ℂ] H :=
  (wavepacketOSPreLM D Φ).mkContinuous 1 (fun Ψ => by
    rw [one_mul, norm_wavepacketOSPreLM D Φ h_ker Ψ])

noncomputable def wavepacketOSCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B) :
    OSHilbert D →L[ℂ] H :=
  (wavepacketOSPreCLM D Φ h_ker).extend (toOSHilbert D)

@[simp]
lemma wavepacketOSCLM_toOSHilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B)
    (Ψ : OSPreHilbertSpace D) :
    wavepacketOSCLM D Φ h_ker (toOSHilbert D Ψ) = wavepacketOSPreLM D Φ Ψ :=
  (wavepacketOSPreCLM D Φ h_ker).extend_eq
    UniformSpace.Completion.isDenseInducing_coe.dense
    (UniformSpace.Completion.isUniformInducing_coe _) Ψ

@[simp]
theorem wavepacketOSCLM_osBasis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B)
    (A : OSConfig ι) :
    wavepacketOSCLM D Φ h_ker (osBasis D A) = Φ A := by
  dsimp [osBasis]
  rw [wavepacketOSCLM_toOSHilbert, wavepacketOSPreLM_osBasisPre]

@[simp]
theorem wavepacketOSCLM_osVacuum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B) :
    wavepacketOSCLM D Φ h_ker (osVacuum D) = Φ (osVacuumConfig ι) :=
  wavepacketOSCLM_osBasis D Φ h_ker (osVacuumConfig ι)

theorem inner_wavepacketOSCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B)
    (x y : OSHilbert D) :
    ⟪wavepacketOSCLM D Φ h_ker x, wavepacketOSCLM D Φ h_ker y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ₁ Ψ₂ =>
    change ⟪wavepacketOSCLM D Φ h_ker (toOSHilbert D Ψ₁),
        wavepacketOSCLM D Φ h_ker (toOSHilbert D Ψ₂)⟫_ℂ =
      ⟪toOSHilbert D Ψ₁, toOSHilbert D Ψ₂⟫_ℂ
    rw [wavepacketOSCLM_toOSHilbert, wavepacketOSCLM_toOSHilbert,
        inner_toOSHilbert, inner_wavepacketOSPreLM D Φ h_ker Ψ₁ Ψ₂]

theorem norm_wavepacketOSCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B)
    (x : OSHilbert D) :
    ‖wavepacketOSCLM D Φ h_ker x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_wavepacketOSCLM D Φ h_ker x x]

noncomputable def wavepacketOSLinearIsometry
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B) :
    OSHilbert D →ₗᵢ[ℂ] H where
  toLinearMap := (wavepacketOSCLM D Φ h_ker).toLinearMap
  norm_map' := norm_wavepacketOSCLM D Φ h_ker

@[simp]
theorem wavepacketOSLinearIsometry_osBasis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B)
    (A : OSConfig ι) :
    wavepacketOSLinearIsometry D Φ h_ker (osBasis D A) = Φ A :=
  wavepacketOSCLM_osBasis D Φ h_ker A

@[simp]
theorem wavepacketOSLinearIsometry_osVacuum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B) :
    wavepacketOSLinearIsometry D Φ h_ker (osVacuum D) = Φ (osVacuumConfig ι) :=
  wavepacketOSCLM_osVacuum D Φ h_ker

theorem surjective_wavepacketOSLinearIsometry_of_ortho_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B)
    (h_ortho : ∀ χ : H, (∀ A : OSConfig ι, ⟪χ, Φ A⟫_ℂ = 0) → χ = 0) :
    Function.Surjective (wavepacketOSLinearIsometry D Φ h_ker) := by
  let ι_OS := wavepacketOSLinearIsometry D Φ h_ker
  let K : Submodule ℂ H := LinearMap.range ι_OS.toLinearMap
  have hK_closed : IsClosed (K : Set H) :=
    ι_OS.isometry.isUniformInducing.isComplete_range.isClosed
  have hK_ortho : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro χ hχ
    refine h_ortho χ (fun A => ?_)
    have hA_mem : Φ A ∈ K := ⟨osBasis D A, wavepacketOSLinearIsometry_osBasis D Φ h_ker A⟩
    exact Submodule.inner_left_of_mem_orthogonal hA_mem hχ
  have hK_top : K = ⊤ := by
    have h1 : Kᗮᗮ = K := by
      rw [K.orthogonal_orthogonal_eq_closure]
      exact SetLike.ext' hK_closed.closure_eq
    rw [← h1, hK_ortho, Submodule.bot_orthogonal_eq_top]
  intro y
  have hy : y ∈ K := by
    rw [hK_top]
    exact Submodule.mem_top
  exact hy

noncomputable def wavepacketOSLinearIsometryEquiv_of_ortho_eq_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B)
    (h_ortho : ∀ χ : H, (∀ A : OSConfig ι, ⟪χ, Φ A⟫_ℂ = 0) → χ = 0) :
    OSHilbert D ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (wavepacketOSLinearIsometry D Φ h_ker)
    (surjective_wavepacketOSLinearIsometry_of_ortho_eq_zero D Φ h_ker h_ortho)

theorem wavepacketOSLinearIsometry_intertwines_contraction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B)
    (τ : ℝ) (hτ : 0 ≤ τ) (T : H →L[ℂ] H)
    (h_T : ∀ A : OSConfig ι, Φ (osConfigTimeShift τ hτ A) = T (Φ A))
    (x : OSHilbert D) :
    wavepacketOSLinearIsometry D Φ h_ker (osContractionSemigroup D hcontr τ hτ x) =
      T (wavepacketOSLinearIsometry D Φ h_ker x) := by
  let J := wavepacketOSCLM D Φ h_ker
  change J (osContractionSemigroup D hcontr τ hτ x) = T (J x)
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change J (osContractionSemigroup D hcontr τ hτ (toOSHilbert D Ψ)) =
      T (J (toOSHilbert D Ψ))
    rw [osContractionSemigroup_toOSHilbert, wavepacketOSCLM_toOSHilbert,
        wavepacketOSCLM_toOSHilbert]
    conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
    conv_rhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
    unfold osTimeShiftLM Finsupp.sum
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, T.map_smul,
        osLiftConfigMap_osBasisPre, wavepacketOSPreLM_osBasisPre,
        wavepacketOSPreLM_osBasisPre, h_T]

theorem wavepacketOSLinearIsometry_intertwines_spatial
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (Φ : OSConfig ι → H)
    (h_ker : ∀ A B : OSConfig ι, ⟪Φ A, Φ B⟫_ℂ = osKernel S D.𝒮 A B)
    (b : Fin 3 → ℝ) (U : H →L[ℂ] H)
    (h_U : ∀ A : OSConfig ι, Φ (osConfigSpatialShift b A) = U (Φ A))
    (x : OSHilbert D) :
    wavepacketOSLinearIsometry D Φ h_ker (osSpatialTranslate D htrans b x) =
      U (wavepacketOSLinearIsometry D Φ h_ker x) := by
  let J := wavepacketOSCLM D Φ h_ker
  change J (osSpatialTranslate D htrans b x) = U (J x)
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change J (osSpatialTranslate D htrans b (toOSHilbert D Ψ)) =
      U (J (toOSHilbert D Ψ))
    rw [osSpatialTranslate_toOSHilbert, wavepacketOSCLM_toOSHilbert,
        wavepacketOSCLM_toOSHilbert]
    conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
    conv_rhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
    unfold osSpatialTranslateLM Finsupp.sum
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, U.map_smul,
        osLiftConfigMap_osBasisPre, wavepacketOSPreLM_osBasisPre,
        wavepacketOSPreLM_osBasisPre, h_U]

omit [Fintype ι] [DecidableEq ι] in
lemma eq_zero_on_rightHalfPlane_of_real_zero {g : ℂ → ℂ}
    (hg_holo : DifferentiableOn ℂ g {z : ℂ | 0 < z.re})
    (hg_cont : ContinuousOn g rightHalfPlane)
    (hg_real : ∀ (τ : ℝ), 0 ≤ τ → g (τ : ℂ) = 0) :
    ∀ z ∈ rightHalfPlane, g z = 0 := by
  have h_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg_ana : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re} :=
    h_open.analyticOn_iff_analyticOnNhd.mp (hg_holo.analyticOn h_open)
  have h_conv : Convex ℝ {z : ℂ | 0 < z.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hy
    · nlinarith
  let r_seq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hr_pos : ∀ n : ℕ, 0 < r_seq n := fun n => by dsimp [r_seq]; positivity
  have h_inv_tendsto : Tendsto (fun n : ℕ => (r_seq n : ℂ)) atTop (𝓝 0) := by
    have hr : Tendsto r_seq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have h_freq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), g w = 0 := by
    let u : ℕ → ℂ := fun n => (1 : ℂ) + (r_seq n : ℂ)
    have hu_t : Tendsto u atTop (𝓝 (1 : ℂ)) := by
      simpa [u] using tendsto_const_nhds.add h_inv_tendsto
    have hu_ne : ∀ n : ℕ, u n ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
      intro n h1
      rw [Set.mem_singleton_iff] at h1
      have hre := congrArg Complex.re h1
      simp only [u, Complex.add_re, Complex.one_re, Complex.ofReal_re, add_eq_left] at hre
      linarith [hr_pos n]
    have hu_within : Tendsto u atTop (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_t
        (Filter.Eventually.of_forall hu_ne)
    rw [Filter.frequently_iff]
    intro U hU
    rcases (hu_within.eventually hU).exists with ⟨n, hn⟩
    refine ⟨u n, hn, ?_⟩
    have hu_real : u n = ((1 + r_seq n : ℝ) : ℂ) := by dsimp [u]; push_cast; rfl
    rw [hu_real]
    exact hg_real _ (by linarith [hr_pos n])
  have h_open_zero : Set.EqOn g 0 {z : ℂ | 0 < z.re} :=
    hg_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero h_conv.isPreconnected
      (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re}) h_freq
  intro z hz
  let v : ℕ → ℂ := fun n => z + (r_seq n : ℂ)
  have hv_t : Tendsto v atTop (𝓝 z) := by
    simpa [v] using tendsto_const_nhds.add h_inv_tendsto
  have hv_pos : ∀ n : ℕ, 0 < (v n).re := by
    intro n
    have hz_re : 0 ≤ z.re := hz
    simp only [v, Complex.add_re, Complex.ofReal_re]
    linarith [hr_pos n]
  have hv_within : Tendsto v atTop (𝓝[rightHalfPlane] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv_t
      (Filter.Eventually.of_forall (fun n => (hv_pos n).le))
  have hg_lim₁ : Tendsto (g ∘ v) atTop (𝓝 (g z)) :=
    (hg_cont.continuousWithinAt hz).tendsto.comp hv_within
  have hg_lim₂ : Tendsto (g ∘ v) atTop (𝓝 0) := by
    have h0 : g ∘ v = fun _ : ℕ => (0 : ℂ) :=
      funext (fun n => h_open_zero (hv_pos n))
    rw [h0]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hg_lim₁ hg_lim₂

omit [Fintype ι] [DecidableEq ι] in
private lemma tubeConv_seq_tendsto_zero_of_bdy_cc
    {n : ℕ} {D_flat : (Fin (n * 4) → ℂ) → ℂ}
    (hD_diff : DifferentiableOn ℂ D_flat (TubeDomain (forwardTubeConeFlat n)))
    {θ₀ : Fin (n * 4) → ℝ} (hθ₀ : θ₀ ∈ forwardTubeConeFlat n)
    (hD_bdy_cc : ∀ (φ : (Fin (n * 4) → ℝ) → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ => ∫ u : Fin (n * 4) → ℝ,
        D_flat (fun p => (u p : ℂ) + ((t * θ₀ p : ℝ) : ℂ) * Complex.I) * φ u)
        (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (t_seq : ℕ → ℝ) (ht_pos : ∀ m, 0 < t_seq m) (ht_lim : Tendsto t_seq atTop (𝓝 0))
    (u_seq : ℕ → (Fin (n * 4) → ℝ)) (u_star : Fin (n * 4) → ℝ)
    (hu_mem : ∀ m, u_seq m ∈ Metric.closedBall 0 (1 / 2))
    (hu_lim : Tendsto u_seq atTop (𝓝 u_star)) :
    let ψ := Distribution.unitMollifier (n * 4) (half_pos hε)
    let Φ_ε : (Fin (n * 4) → ℝ) → ℝ := fun s => ∫ v : Fin (n * 4) → ℝ, ψ v * ψ (v - s)
    Tendsto (fun m => Distribution.tubeConv D_flat Φ_ε
      (fun p => (u_seq m p : ℂ) + ((t_seq m * θ₀ p : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  let d : ℕ := n * 4
  intro ψ Φ_ε
  let χ₁_bump : ContDiffBump (0 : Fin d → ℝ) :=
    Distribution.bumpOfPos d (by norm_num : (0 : ℝ) < 2)
  let χ₁ : (Fin d → ℝ) → ℝ := fun w => χ₁_bump w
  have hχ₁_cd : ContDiff ℝ (⊤ : ℕ∞) χ₁ := χ₁_bump.contDiff
  have hχ₁_supp : HasCompactSupport χ₁ := χ₁_bump.hasCompactSupport
  have hχ₁_one : ∀ w : Fin d → ℝ, ‖w‖ ≤ 1 → χ₁ w = 1 := by
    intro w hw
    have hrIn : χ₁_bump.rIn = 1 := by dsimp [χ₁_bump, Distribution.bumpOfPos]; norm_num
    exact χ₁_bump.one_of_mem_closedBall (by
      rw [hrIn, Metric.mem_closedBall, dist_zero_right]; exact hw)
  have hχ₁_supp_sub : Function.support χ₁ ⊆ Metric.ball 0 2 := by
    rw [χ₁_bump.support_eq]
    rfl
  let ψ_c : (Fin d → ℝ) → ℂ := fun u => (ψ u : ℂ)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := Distribution.contDiff_unitMollifier d (half_pos hε)
  have hψ_supp : HasCompactSupport ψ :=
    Distribution.hasCompactSupport_unitMollifier d (half_pos hε)
  have hψc_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_c := Complex.ofRealCLM.contDiff.comp hψ_cd
  have hψc_supp : HasCompactSupport ψ_c := hψ_supp.comp_left Complex.ofReal_zero
  let B := BoundedContinuousFunction (Fin d → ℝ) ℂ
  let cutB : B → (Fin d → ℝ) → ℂ := fun g w => g w * (χ₁ w : ℂ)
  let convB : B → (Fin d → ℝ) → ℂ :=
    fun g => (cutB g) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] ψ_c
  have hcut_cont : ∀ g : B, Continuous (cutB g) := fun g =>
    g.continuous.mul (Complex.continuous_ofReal.comp hχ₁_cd.continuous)
  have hcut_supp : ∀ g : B, HasCompactSupport (cutB g) := fun _ =>
    (hχ₁_supp.comp_left Complex.ofReal_zero).mul_left
  have hconv_cd : ∀ g : B, ContDiff ℝ (⊤ : ℕ∞) (convB g) := fun g =>
    hψc_supp.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      (hcut_cont g).locallyIntegrable hψc_cd
  have hconv_supp : ∀ g : B, HasCompactSupport (convB g) := fun g =>
    (hcut_supp g).convolution (ContinuousLinearMap.mul ℝ ℂ) hψc_supp
  have hconv_zero_outside : ∀ (g : B) (u : Fin d → ℝ),
      u ∉ Metric.closedBall (0 : Fin d → ℝ) 3 → convB g u = 0 := by
    intro g u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    push Not at hu
    dsimp [convB]
    rw [MeasureTheory.convolution_def]
    have h_zero_fn : (fun w : Fin d → ℝ =>
        ContinuousLinearMap.mul ℝ ℂ (cutB g w) (ψ_c (u - w))) = fun _ => 0 := by
      ext w
      by_cases hw : ‖w‖ < 2
      · have huw : ε / 2 < ‖u - w‖ := by
          have htri : ‖u‖ ≤ ‖w‖ + ‖u - w‖ := norm_le_insert' u w
          linarith
        have hψ0 : ψ (u - w) = 0 := by
          by_contra hne
          have hm := Distribution.tsupport_unitMollifier_subset d (half_pos hε)
            (subset_tsupport ψ hne)
          rw [Metric.mem_closedBall, dist_zero_right] at hm
          linarith
        simp [ψ_c, hψ0]
      · push Not at hw
        have hχ0 : χ₁ w = 0 := by
          by_contra hne
          have hm : w ∈ Metric.ball (0 : Fin d → ℝ) 2 := hχ₁_supp_sub hne
          rw [Metric.mem_ball, dist_zero_right] at hm
          linarith
        simp [cutB, hχ0]
    rw [h_zero_fn, MeasureTheory.integral_zero]
  have hconv_norm_le : ∀ (g : B) (u : Fin d → ℝ), ‖convB g u‖ ≤ ‖g‖ := by
    intro g u
    dsimp [convB]
    rw [MeasureTheory.convolution_def]
    have h_int_psi : Integrable (fun w : Fin d → ℝ => ‖g‖ * ψ (u - w)) volume :=
      ((Distribution.integrable_unitMollifier d (half_pos hε)).comp_sub_left u).const_mul ‖g‖
    have h_le : ∀ w : Fin d → ℝ,
        ‖ContinuousLinearMap.mul ℝ ℂ (cutB g w) (ψ_c (u - w))‖ ≤ ‖g‖ * ψ (u - w) := by
      intro w
      have hψ_nn : 0 ≤ ψ (u - w) := Distribution.nonneg_unitMollifier d (half_pos hε) (u - w)
      have hχ_nn : 0 ≤ χ₁ w := χ₁_bump.nonneg
      have hχ_le : χ₁ w ≤ 1 := χ₁_bump.le_one
      change ‖(g w * (χ₁ w : ℂ)) * (ψ (u - w) : ℂ)‖ ≤ ‖g‖ * ψ (u - w)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hχ_nn, Real.norm_of_nonneg hψ_nn]
      have hg_le : ‖g w‖ ≤ ‖g‖ := g.norm_coe_le_norm w
      calc ‖g w‖ * χ₁ w * ψ (u - w)
          ≤ (‖g‖ * 1) * ψ (u - w) :=
            mul_le_mul (mul_le_mul hg_le hχ_le hχ_nn (norm_nonneg g)) le_rfl hψ_nn
              (mul_nonneg (norm_nonneg g) zero_le_one)
        _ = ‖g‖ * ψ (u - w) := by ring
    calc ‖∫ w : Fin d → ℝ, ContinuousLinearMap.mul ℝ ℂ (cutB g w) (ψ_c (u - w))‖
        ≤ ∫ w : Fin d → ℝ, ‖g‖ * ψ (u - w) := norm_integral_le_of_norm_le h_int_psi
            (Filter.Eventually.of_forall h_le)
      _ = ‖g‖ * ∫ w : Fin d → ℝ, ψ (u - w) := MeasureTheory.integral_const_mul _ _
      _ = ‖g‖ * ∫ v : Fin d → ℝ, ψ v := by
          rw [MeasureTheory.integral_sub_left_eq_self ψ volume u]
      _ = ‖g‖ := by rw [Distribution.integral_unitMollifier d (half_pos hε), mul_one]
  have hconv_add : ∀ (g₁ g₂ : B) (u : Fin d → ℝ),
      convB (g₁ + g₂) u = convB g₁ u + convB g₂ u := by
    intro g₁ g₂ u
    dsimp [convB]
    rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def,
        MeasureTheory.convolution_def]
    have hi₁ : Integrable (fun w : Fin d → ℝ =>
        ContinuousLinearMap.mul ℝ ℂ (cutB g₁ w) (ψ_c (u - w))) :=
      ((hcut_cont g₁).mul (hψc_cd.continuous.comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((hcut_supp g₁).mul_right)
    have hi₂ : Integrable (fun w : Fin d → ℝ =>
        ContinuousLinearMap.mul ℝ ℂ (cutB g₂ w) (ψ_c (u - w))) :=
      ((hcut_cont g₂).mul (hψc_cd.continuous.comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((hcut_supp g₂).mul_right)
    rw [← MeasureTheory.integral_add hi₁ hi₂]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    change ((g₁ w + g₂ w) * (χ₁ w : ℂ)) * ψ_c (u - w) =
      (g₁ w * (χ₁ w : ℂ)) * ψ_c (u - w) + (g₂ w * (χ₁ w : ℂ)) * ψ_c (u - w)
    ring
  have hconv_smul : ∀ (c : ℂ) (g : B) (u : Fin d → ℝ),
      convB (c • g) u = c * convB g u := by
    intro c g u
    dsimp [convB]
    rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def,
        ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    change ((c * g w) * (χ₁ w : ℂ)) * ψ_c (u - w) =
      c * ((g w * (χ₁ w : ℂ)) * ψ_c (u - w))
    ring
  have hψ_bdd : ∃ M_ψ : ℝ, 0 ≤ M_ψ ∧ ∀ v : Fin d → ℝ, ‖(ψ v : ℂ)‖ ≤ M_ψ := by
    rcases (hψ_supp.isCompact.image
      (Complex.continuous_ofReal.comp hψ_cd.continuous).norm).isBounded.exists_norm_le with
      ⟨M₀, hM₀⟩
    refine ⟨max M₀ 0, le_max_right _ _, fun v => ?_⟩
    by_cases hv_s : v ∈ tsupport ψ
    · have hm := hM₀ ‖(ψ v : ℂ)‖ ⟨v, hv_s, rfl⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hm
      exact hm.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hv_s, Complex.ofReal_zero, norm_zero]
      exact le_max_right _ _
  rcases hψ_bdd with ⟨M_ψ, _hMψ_nn, hM_ψ⟩
  let g_tr : (Fin d → ℝ) → B := fun u₀ =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun w => (ψ (u₀ - w) : ℂ))
      (Complex.continuous_ofReal.comp
        (hψ_cd.continuous.comp (continuous_const.sub continuous_id)))
      M_ψ (fun w => hM_ψ (u₀ - w))
  have hg_tr_cont : Continuous g_tr := by
    rw [Metric.continuous_iff]
    intro u₀ η hη
    have h_uc : UniformContinuous (fun v : Fin d → ℝ => (ψ v : ℂ)) :=
      hψc_supp.uniformContinuous_of_continuous hψc_cd.continuous
    rcases Metric.uniformContinuous_iff.mp h_uc (η / 2) (half_pos hη) with ⟨δ, hδ, h_close⟩
    refine ⟨δ, hδ, fun u₁ hu₁ => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hη).le).mpr fun w => ?_)
      (half_lt_self hη)
    change ‖(ψ (u₁ - w) : ℂ) - (ψ (u₀ - w) : ℂ)‖ ≤ η / 2
    have h_dist : dist (u₁ - w) (u₀ - w) < δ := by
      rwa [dist_sub_right]
    rw [← dist_eq_norm]
    exact (h_close h_dist).le
  have hconv_gtr_eq : ∀ {u₀ : Fin d → ℝ},
      u₀ ∈ Metric.closedBall (0 : Fin d → ℝ) (1 / 2) →
      ∀ u : Fin d → ℝ, convB (g_tr u₀) u = (Φ_ε (u₀ - u) : ℂ) := by
    intro u₀ hu₀ u
    rw [Metric.mem_closedBall, dist_zero_right] at hu₀
    dsimp [convB]
    rw [MeasureTheory.convolution_def]
    have h_cut_eq : ∀ w : Fin d → ℝ,
        ContinuousLinearMap.mul ℝ ℂ (cutB (g_tr u₀) w) (ψ_c (u - w)) =
          (ψ (u₀ - w) : ℂ) * (ψ (u - w) : ℂ) := by
      intro w
      change ((ψ (u₀ - w) : ℂ) * (χ₁ w : ℂ)) * (ψ (u - w) : ℂ) = _
      by_cases hψw : ψ (u₀ - w) = 0
      · simp [hψw]
      · have hw_dist : ‖u₀ - w‖ ≤ ε / 2 := by
          have hm := Distribution.tsupport_unitMollifier_subset d (half_pos hε)
            (subset_tsupport ψ hψw)
          rwa [Metric.mem_closedBall, dist_zero_right] at hm
        have hw_le : ‖w‖ ≤ 1 := by
          have htri : ‖w‖ ≤ ‖u₀‖ + ‖u₀ - w‖ := by
            calc ‖w‖ = ‖u₀ - (u₀ - w)‖ := by abel_nf
              _ ≤ ‖u₀‖ + ‖u₀ - w‖ := norm_sub_le _ _
          linarith
        rw [hχ₁_one w hw_le, Complex.ofReal_one, mul_one]
    simp_rw [h_cut_eq]
    have h_congr : (∫ w : Fin d → ℝ, (ψ (u₀ - w) : ℂ) * (ψ (u - w) : ℂ)) =
        ∫ w : Fin d → ℝ, (fun v : Fin d → ℝ => (ψ v : ℂ) * (ψ (u - (u₀ - v)) : ℂ)) (u₀ - w) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [sub_sub_cancel]
    rw [h_congr, MeasureTheory.integral_sub_left_eq_self
      (fun v : Fin d → ℝ => (ψ v : ℂ) * (ψ (u - (u₀ - v)) : ℂ)) volume u₀]
    have h_ofReal : (∫ v : Fin d → ℝ, (ψ v : ℂ) * (ψ (u - (u₀ - v)) : ℂ)) =
        ∫ v : Fin d → ℝ, ((ψ v * ψ (v - (u₀ - u)) : ℝ) : ℂ) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only
      have hv : u - (u₀ - v) = v - (u₀ - u) := by abel
      rw [hv, Complex.ofReal_mul]
    rw [h_ofReal, integral_complex_ofReal]
  have ht_within : Tendsto t_seq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t_seq ht_lim
      (Filter.Eventually.of_forall ht_pos)
  let K₃ : Set (Fin d → ℝ) := Metric.closedBall 0 3
  have hK₃_meas : MeasurableSet K₃ := Metric.isClosed_closedBall.measurableSet
  have hK₃_fin : volume K₃ < ⊤ := measure_closedBall_lt_top
  have h_ell_ex : ∀ m : ℕ, ∃ L : B →L[ℂ] ℂ, ∀ g : B,
      L g = ∫ u : Fin d → ℝ,
        D_flat (fun p => (u p : ℂ) + ((t_seq m * θ₀ p : ℝ) : ℂ) * Complex.I) * convB g u := by
    intro m
    have hD_m_cont : Continuous (fun u : Fin d → ℝ =>
        D_flat (fun p => (u p : ℂ) + ((t_seq m * θ₀ p : ℝ) : ℂ) * Complex.I)) := by
      refine hD_diff.continuousOn.comp_continuous
        (continuous_pi fun p =>
          (Complex.continuous_ofReal.comp (continuous_apply p)).add continuous_const)
        (fun u => ?_)
      change (fun p => ((u p : ℂ) + ((t_seq m * θ₀ p : ℝ) : ℂ) * Complex.I).im) ∈
        forwardTubeConeFlat n
      have him : (fun p => ((u p : ℂ) + ((t_seq m * θ₀ p : ℝ) : ℂ) * Complex.I).im) =
          (t_seq m) • θ₀ := by
        ext p; simp
      rw [him]
      exact smul_mem_forwardTubeConeFlat n (ht_pos m) hθ₀
    have hD_m_bdd := ((isCompact_closedBall (0 : Fin d → ℝ) 3).image hD_m_cont.norm).isBounded
    rcases hD_m_bdd.exists_norm_le with ⟨M₀, hM₀⟩
    let M_m : ℝ := max M₀ 0
    have hMm_nn : 0 ≤ M_m := le_max_right _ _
    let V₃ : ℝ := (volume K₃).toReal
    let L_lin : B →ₗ[ℂ] ℂ :=
      { toFun := fun g => ∫ u : Fin d → ℝ,
          D_flat (fun p => (u p : ℂ) + ((t_seq m * θ₀ p : ℝ) : ℂ) * Complex.I) * convB g u
        map_add' := fun g₁ g₂ => by
          have hi₁ : Integrable (fun u : Fin d → ℝ =>
              D_flat (fun p => (u p : ℂ) + ((t_seq m * θ₀ p : ℝ) : ℂ) * Complex.I) *
                convB g₁ u) :=
            (hD_m_cont.mul (hconv_cd g₁).continuous).integrable_of_hasCompactSupport
              (hconv_supp g₁).mul_left
          have hi₂ : Integrable (fun u : Fin d → ℝ =>
              D_flat (fun p => (u p : ℂ) + ((t_seq m * θ₀ p : ℝ) : ℂ) * Complex.I) *
                convB g₂ u) :=
            (hD_m_cont.mul (hconv_cd g₂).continuous).integrable_of_hasCompactSupport
              (hconv_supp g₂).mul_left
          rw [← MeasureTheory.integral_add hi₁ hi₂]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp only
          rw [hconv_add, mul_add]
        map_smul' := fun c g => by
          simp only [RingHom.id_apply, smul_eq_mul, ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp only
          rw [hconv_smul]
          ring }
    refine ⟨L_lin.mkContinuous (M_m * V₃) (fun g => ?_), fun _ => rfl⟩
    let dom_g : (Fin d → ℝ) → ℝ := Set.indicator K₃ (fun _ => M_m * ‖g‖)
    have hdom_int : Integrable dom_g volume :=
      (integrableOn_const (hs := hK₃_fin.ne) (hC := ENNReal.coe_ne_top)).integrable_indicator
        hK₃_meas
    have h_pt : ∀ u : Fin d → ℝ,
        ‖D_flat (fun p => (u p : ℂ) + ((t_seq m * θ₀ p : ℝ) : ℂ) * Complex.I) *
          convB g u‖ ≤ dom_g u := by
      intro u
      by_cases hu : u ∈ K₃
      · simp only [dom_g, Set.indicator_of_mem hu, norm_mul]
        have h1 : ‖D_flat (fun p => (u p : ℂ) +
            ((t_seq m * θ₀ p : ℝ) : ℂ) * Complex.I)‖ ≤ M_m := by
          have hm_in := hM₀ _ ⟨u, hu, rfl⟩
          rw [Real.norm_of_nonneg (norm_nonneg _)] at hm_in
          exact hm_in.trans (le_max_left _ _)
        exact mul_le_mul h1 (hconv_norm_le g u) (norm_nonneg _) hMm_nn
      · simp [dom_g, hu, hconv_zero_outside g u hu]
    calc ‖L_lin g‖
        ≤ ∫ u : Fin d → ℝ, dom_g u :=
          norm_integral_le_of_norm_le hdom_int (Filter.Eventually.of_forall h_pt)
      _ = (M_m * V₃) * ‖g‖ := by
          dsimp [dom_g, V₃]
          rw [MeasureTheory.integral_indicator hK₃_meas, setIntegral_const,
              MeasureTheory.Measure.real_def, smul_eq_mul]
          ring
  choose ℓ hℓ_apply using h_ell_ex
  have h_pt_tendsto : ∀ g : B, Tendsto (fun m => ℓ m g) atTop (𝓝 0) := by
    intro g
    have h1 := (hD_bdy_cc (convB g) (hconv_cd g) (hconv_supp g)).comp ht_within
    exact h1.congr fun m => (hℓ_apply m g).symm
  have h_pt_bdd : ∀ g : B, ∃ C : ℝ, ∀ m : ℕ, ‖ℓ m g‖ ≤ C := by
    intro g
    have h_rng := Metric.isBounded_range_of_tendsto (fun m => ℓ m g) (h_pt_tendsto g)
    rcases h_rng.exists_norm_le with ⟨C, hC⟩
    exact ⟨C, fun m => hC _ ⟨m, rfl⟩⟩
  rcases banach_steinhaus h_pt_bdd with ⟨C', hC'⟩
  let C_op : ℝ := max C' 0
  have h_diff_tend : Tendsto (fun m => C_op * ‖g_tr (u_seq m) - g_tr u_star‖ +
      ‖ℓ m (g_tr u_star)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => ‖g_tr (u_seq m) - g_tr u_star‖) atTop (𝓝 0) := by
      have hg_lim := (hg_tr_cont.tendsto u_star).comp hu_lim
      simpa using (hg_lim.sub (tendsto_const_nhds (x := g_tr u_star))).norm
    have h2 : Tendsto (fun m => ‖ℓ m (g_tr u_star)‖) atTop (𝓝 0) := by
      simpa using (h_pt_tendsto (g_tr u_star)).norm
    simpa using (h1.const_mul C_op).add h2
  have h_ell_seq : Tendsto (fun m => ℓ m (g_tr (u_seq m))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) h_diff_tend
    have h_split : ℓ m (g_tr (u_seq m)) =
        ℓ m (g_tr (u_seq m) - g_tr u_star) + ℓ m (g_tr u_star) := by
      rw [← map_add, sub_add_cancel]
    rw [h_split]
    calc ‖ℓ m (g_tr (u_seq m) - g_tr u_star) + ℓ m (g_tr u_star)‖
        ≤ ‖ℓ m (g_tr (u_seq m) - g_tr u_star)‖ + ‖ℓ m (g_tr u_star)‖ := norm_add_le _ _
      _ ≤ ‖ℓ m‖ * ‖g_tr (u_seq m) - g_tr u_star‖ + ‖ℓ m (g_tr u_star)‖ := by
          gcongr
          exact (ℓ m).le_opNorm _
      _ ≤ C_op * ‖g_tr (u_seq m) - g_tr u_star‖ + ‖ℓ m (g_tr u_star)‖ := by
          gcongr
          exact (hC' m).trans (le_max_left _ _)
  refine h_ell_seq.congr fun m => ?_
  rw [hℓ_apply m (g_tr (u_seq m))]
  have h_conv_eq : ∀ u : Fin d → ℝ,
      convB (g_tr (u_seq m)) u = (Φ_ε (u_seq m - u) : ℂ) :=
    hconv_gtr_eq (hu_mem m)
  simp_rw [h_conv_eq]
  dsimp [Distribution.tubeConv]
  let f_m : (Fin d → ℝ) → ℂ := fun s =>
    D_flat (fun p => ((u_seq m - s) p : ℂ) + ((t_seq m * θ₀ p : ℝ) : ℂ) * Complex.I) *
      (Φ_ε s : ℂ)
  have h_congr_m : (∫ u : Fin d → ℝ,
      D_flat (fun p => (u p : ℂ) + ((t_seq m * θ₀ p : ℝ) : ℂ) * Complex.I) *
        (Φ_ε (u_seq m - u) : ℂ)) =
      ∫ u : Fin d → ℝ, f_m (u_seq m - u) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp [f_m]
    congr 2
    ext p
    simp
  rw [h_congr_m, MeasureTheory.integral_sub_left_eq_self f_m volume (u_seq m)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp [f_m]
  congr 2
  ext p
  simp
  ring

omit [Fintype ι] [DecidableEq ι] in
private lemma tubeConv_eq_zero_at_base_of_bdy_cc_eps
    {n : ℕ} {D_flat : (Fin (n * 4) → ℂ) → ℂ}
    (hD_diff : DifferentiableOn ℂ D_flat (TubeDomain (forwardTubeConeFlat n)))
    {θ₀ : Fin (n * 4) → ℝ} (hθ₀ : θ₀ ∈ forwardTubeConeFlat n)
    (hD_bdy_cc : ∀ (φ : (Fin (n * 4) → ℝ) → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ => ∫ u : Fin (n * 4) → ℝ,
        D_flat (fun p => (u p : ℂ) + ((t * θ₀ p : ℝ) : ℂ) * Complex.I) * φ u)
        (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) :
    let ψ := Distribution.unitMollifier (n * 4) (half_pos hε)
    let Φ_ε : (Fin (n * 4) → ℝ) → ℝ := fun s => ∫ v : Fin (n * 4) → ℝ, ψ v * ψ (v - s)
    Distribution.tubeConv D_flat Φ_ε (fun p => (θ₀ p : ℂ) * Complex.I) = 0 := by
  let d : ℕ := n * 4
  let U_flat : Set (Fin d → ℂ) := TubeDomain (forwardTubeConeFlat n)
  intro ψ Φ_ε
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := Distribution.contDiff_unitMollifier d (half_pos hε)
  have hψ_supp : HasCompactSupport ψ :=
    Distribution.hasCompactSupport_unitMollifier d (half_pos hε)
  have h_eq_Φ : Φ_ε = ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun x => ψ (-x)) := by
    ext s
    rw [MeasureTheory.convolution_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    change ψ v * ψ (v - s) = ψ v * ψ (-(s - v))
    rw [neg_sub]
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ_ε := by
    rw [h_eq_Φ]
    exact (hψ_supp.comp_homeomorph (Homeomorph.neg _)).contDiff_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) hψ_cd.continuous.locallyIntegrable
      (hψ_cd.comp contDiff_neg)
  have hΦ_supp : HasCompactSupport Φ_ε := by
    rw [h_eq_Φ]
    exact hψ_supp.convolution (ContinuousLinearMap.mul ℝ ℝ)
      (hψ_supp.comp_homeomorph (Homeomorph.neg _))
  let G_ε : (Fin d → ℂ) → ℂ := Distribution.tubeConv D_flat Φ_ε
  have hG_diff : DifferentiableOn ℂ G_ε U_flat :=
    Distribution.differentiableOn_tubeConv (isOpen_forwardTubeConeFlat n)
      hD_diff hΦ_cd.continuous hΦ_supp
  have h_ball_zero : ∀ u₀ ∈ Metric.ball (0 : Fin d → ℝ) (1 / 4),
      G_ε (fun p => (u₀ p : ℂ) + (θ₀ p : ℂ) * Complex.I) = 0 := by
    intro u₀ hu₀
    rw [Metric.mem_ball, dist_zero_right] at hu₀
    let r₀ : ℝ := (4 * (‖θ₀‖ + 1))⁻¹
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
    let F_ε : ℂ → ℂ := fun ζ =>
      if 0 < ζ.im then G_ε (fun p => (u₀ p : ℂ) + ζ * (θ₀ p : ℂ)) else 0
    have h_ray_diff : DifferentiableOn ℂ
        (fun ζ : ℂ => G_ε (fun p => (u₀ p : ℂ) + ζ * (θ₀ p : ℂ))) Analysis.upperHalfPlane := by
      have h_aff : Differentiable ℂ
          (fun ζ : ℂ => fun p : Fin d => (u₀ p : ℂ) + ζ * (θ₀ p : ℂ)) :=
        differentiable_pi.mpr fun p =>
          (differentiable_const _).add (differentiable_id.mul_const _)
      refine hG_diff.comp h_aff.differentiableOn (fun ζ hζ => ?_)
      change (fun p => ((u₀ p : ℂ) + ζ * (θ₀ p : ℂ)).im) ∈ forwardTubeConeFlat n
      have him : (fun p => ((u₀ p : ℂ) + ζ * (θ₀ p : ℂ)).im) = ζ.im • θ₀ := by
        ext p; simp
      rw [him]
      exact smul_mem_forwardTubeConeFlat n hζ hθ₀
    have hF_ana_pos : AnalyticOn ℂ F_ε Analysis.upperHalfPlane := by
      have h_open_uhp : IsOpen Analysis.upperHalfPlane :=
        isOpen_lt continuous_const Complex.continuous_im
      have h_eq : Set.EqOn F_ε
          (fun ζ => G_ε (fun p => (u₀ p : ℂ) + ζ * (θ₀ p : ℂ))) Analysis.upperHalfPlane :=
        fun ζ hζ => ite_eq_left hζ
      exact (h_ray_diff.analyticOn h_open_uhp).congr h_eq
    have hF_ana_neg : AnalyticOn ℂ F_ε Analysis.lowerHalfPlane := by
      have h_eq : Set.EqOn F_ε 0 Analysis.lowerHalfPlane := fun ζ (hζ : ζ.im < 0) =>
        ite_eq_right (not_lt.mpr hζ.le)
      exact analyticOn_const.congr h_eq
    have hF_cont : ContinuousOn F_ε (Analysis.slitDomain (Set.Ioo (-r₀) r₀)) := by
      intro z₀ hz₀
      by_cases him_pos : 0 < z₀.im
      · have h_open_uhp : IsOpen Analysis.upperHalfPlane :=
          isOpen_lt continuous_const Complex.continuous_im
        exact (hF_ana_pos.continuousOn.continuousAt (h_open_uhp.mem_nhds him_pos)
          ).continuousWithinAt
      · by_cases him_neg : z₀.im < 0
        · have h_open_lhp : IsOpen Analysis.lowerHalfPlane :=
            isOpen_lt Complex.continuous_im continuous_const
          exact (hF_ana_neg.continuousOn.continuousAt (h_open_lhp.mem_nhds him_neg)
            ).continuousWithinAt
        · have hz₀_im : z₀.im = 0 := le_antisymm (not_lt.mp him_pos) (not_lt.mp him_neg)
          have hz₀_re : z₀.re ∈ Set.Ioo (-r₀) r₀ := by
            rcases hz₀ with hne | hre
            · exact absurd hz₀_im hne
            · exact hre
          have hF_z₀ : F_ε z₀ = 0 := ite_eq_right him_pos
          refine ContinuousAt.continuousWithinAt ?_
          rw [ContinuousAt, hF_z₀]
          have h_pos_part : Tendsto F_ε (𝓝[{ζ : ℂ | 0 < ζ.im}] z₀) (𝓝 0) := by
            rw [Filter.tendsto_iff_seq_tendsto]
            intro ζ_seq hζ_seq
            have h_ev_im : ∀ᶠ m in atTop, 0 < (ζ_seq m).im :=
              hζ_seq.eventually self_mem_nhdsWithin
            have h_ev_re : ∀ᶠ m in atTop, (ζ_seq m).re ∈ Set.Ioo (-r₀) r₀ := by
              have h_nhds : {ζ : ℂ | ζ.re ∈ Set.Ioo (-r₀) r₀} ∈ 𝓝 z₀ :=
                (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hz₀_re
              exact (tendsto_nhds_of_tendsto_nhdsWithin hζ_seq).eventually h_nhds
            rcases (Filter.eventually_atTop.mp (h_ev_im.and h_ev_re)) with ⟨N₀, hN₀⟩
            rw [← Filter.tendsto_add_atTop_iff_nat N₀]
            let t_seq : ℕ → ℝ := fun m => (ζ_seq (m + N₀)).im
            have ht_pos : ∀ m, 0 < t_seq m := fun m => (hN₀ (m + N₀) (Nat.le_add_left _ _)).1
            have ht_lim : Tendsto t_seq atTop (𝓝 0) := by
              have h1 := (Complex.continuous_im.tendsto z₀).comp
                ((tendsto_nhds_of_tendsto_nhdsWithin hζ_seq).comp (tendsto_add_atTop_nat N₀))
              rwa [hz₀_im] at h1
            let u_seq : ℕ → (Fin d → ℝ) := fun m => u₀ + (ζ_seq (m + N₀)).re • θ₀
            let u_star : Fin d → ℝ := u₀ + z₀.re • θ₀
            have hu_mem : ∀ m, u_seq m ∈ Metric.closedBall 0 (1 / 2) := by
              intro m
              rw [Metric.mem_closedBall, dist_zero_right]
              have hre_m := (hN₀ (m + N₀) (Nat.le_add_left _ _)).2
              have habs : |(ζ_seq (m + N₀)).re| < r₀ := abs_lt.mpr hre_m
              have h_prod : |(ζ_seq (m + N₀)).re| * ‖θ₀‖ ≤ 1 / 4 := by
                have h1 : |(ζ_seq (m + N₀)).re| * (‖θ₀‖ + 1) ≤ r₀ * (‖θ₀‖ + 1) :=
                  mul_le_mul_of_nonneg_right habs.le (by positivity)
                have h2 : r₀ * (‖θ₀‖ + 1) = 1 / 4 := by
                  dsimp [r₀]
                  field_simp
                nlinarith [abs_nonneg (ζ_seq (m + N₀)).re]
              calc ‖u₀ + (ζ_seq (m + N₀)).re • θ₀‖
                  ≤ ‖u₀‖ + ‖(ζ_seq (m + N₀)).re • θ₀‖ := norm_add_le _ _
                _ = ‖u₀‖ + |(ζ_seq (m + N₀)).re| * ‖θ₀‖ := by
                    rw [norm_smul, Real.norm_eq_abs]
                _ ≤ 1 / 2 := by linarith
            have hu_lim : Tendsto u_seq atTop (𝓝 u_star) := by
              have hre_t := (Complex.continuous_re.tendsto z₀).comp
                ((tendsto_nhds_of_tendsto_nhdsWithin hζ_seq).comp (tendsto_add_atTop_nat N₀))
              exact tendsto_const_nhds.add (hre_t.smul tendsto_const_nhds)
            refine (tubeConv_seq_tendsto_zero_of_bdy_cc hD_diff hθ₀ hD_bdy_cc hε hε_le
              t_seq ht_pos ht_lim u_seq u_star hu_mem hu_lim).congr fun m => ?_
            dsimp [F_ε]
            rw [ite_eq_left (ht_pos m)]
            congr 1
            ext p
            dsimp [u_seq, t_seq]
            have hζ_eq : ζ_seq (m + N₀) =
                ((ζ_seq (m + N₀)).re : ℂ) + ((ζ_seq (m + N₀)).im : ℂ) * Complex.I :=
              (Complex.re_add_im _).symm
            conv_rhs => rw [hζ_eq]
            push_cast
            ring
          let S_up : Set ℂ := {ζ : ℂ | 0 < ζ.im}
          have h_neg_part : Tendsto F_ε (𝓝[S_upᶜ] z₀) (𝓝 0) :=
            tendsto_const_nhds.congr' (by
              filter_upwards [self_mem_nhdsWithin] with ζ (hζ : ¬ 0 < ζ.im)
              exact (ite_eq_right hζ).symm)
          have h_sup : 𝓝 z₀ = (𝓝[S_up] z₀) ⊔ (𝓝[S_upᶜ] z₀) := by
            rw [← nhdsWithin_union, Set.union_compl_self, nhdsWithin_univ]
          rw [h_sup]
          exact h_pos_part.sup h_neg_part
    have hF_ana_slit : AnalyticOn ℂ F_ε (Analysis.slitDomain (Set.Ioo (-r₀) r₀)) :=
      Analysis.eow_1d_continuous (Set.Ioo (-r₀) r₀) isOpen_Ioo F_ε
        hF_cont hF_ana_pos hF_ana_neg
    have h0_mem : (0 : ℂ) ∈ Analysis.slitDomain (Set.Ioo (-r₀) r₀) :=
      Or.inr (by simp [hr₀_pos])
    have hF_at0 : AnalyticAt ℂ F_ε (0 : ℝ) := by
      simpa using ((Analysis.isOpen_slitDomain isOpen_Ioo).analyticOn_iff_analyticOnNhd.mp
        hF_ana_slit) 0 h0_mem
    have hF_real0 : ∀ᶠ s : ℝ in 𝓝 0, F_ε (s : ℂ) = 0 := by
      filter_upwards with s
      dsimp [F_ε]
      simp
    have hF_nhds0 : ∀ᶠ ζ : ℂ in 𝓝 (0 : ℂ), F_ε ζ = 0 := by
      simpa using Analysis.analytic_nhds_eq_of_real_eq_1D F_ε 0 0
        hF_at0 analyticAt_const hF_real0
    rcases Metric.mem_nhds_iff.mp hF_nhds0 with ⟨δ₀, hδ₀, hF_ball⟩
    let ζ₁ : ℂ := ((δ₀ / 2 : ℝ) : ℂ) * Complex.I
    have hζ₁_uhp : ζ₁ ∈ Analysis.upperHalfPlane := by
      change 0 < ζ₁.im
      simp [ζ₁, half_pos hδ₀]
    have h_open_uhp : IsOpen Analysis.upperHalfPlane :=
      isOpen_lt continuous_const Complex.continuous_im
    have h_conv_uhp : Convex ℝ Analysis.upperHalfPlane := by
      intro a ha b hb c₁ c₂ hc₁ hc₂ hc₁₂
      change 0 < (c₁ • a + c₂ • b).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
      · simp only [zero_add] at hc₁₂
        rw [hc₁₂, zero_mul, zero_add, one_mul]
        exact hb
      · have : 0 < a.im := ha
        have : 0 < b.im := hb
        nlinarith
    have hF_nhds_ζ₁ : ∀ᶠ ζ : ℂ in 𝓝 ζ₁, F_ε ζ = 0 := by
      have hζ₁_in : ζ₁ ∈ Metric.ball (0 : ℂ) δ₀ := by
        rw [Metric.mem_ball, dist_zero_right]
        have h_norm : ‖ζ₁‖ = δ₀ / 2 := by
          simp only [ζ₁, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, abs_of_pos (half_pos hδ₀)]
        rw [h_norm]
        exact half_lt_self hδ₀
      filter_upwards [Metric.isOpen_ball.mem_nhds hζ₁_in] with ζ hζ
      exact hF_ball hζ
    have hF_uhp_zero := (h_open_uhp.analyticOn_iff_analyticOnNhd.mp hF_ana_pos
      ).eqOn_zero_of_preconnected_of_eventuallyEq_zero h_conv_uhp.isPreconnected
      hζ₁_uhp hF_nhds_ζ₁
    have hI_uhp : Complex.I ∈ Analysis.upperHalfPlane := by
      change 0 < Complex.I.im
      simp
    have hFI : F_ε Complex.I = 0 := hF_uhp_zero hI_uhp
    have hFI_eq : F_ε Complex.I = G_ε (fun p => (u₀ p : ℂ) + Complex.I * (θ₀ p : ℂ)) :=
      ite_eq_left (by simp : 0 < Complex.I.im)
    rw [hFI_eq] at hFI
    simpa [mul_comm Complex.I] using hFI
  simpa [G_ε] using h_ball_zero 0 (Metric.mem_ball_self (by norm_num))

omit [Fintype ι] [DecidableEq ι] in
lemma tubeConv_eq_zero_of_bdy_cc_eps
    {n : ℕ} {D_flat : (Fin (n * 4) → ℂ) → ℂ}
    (hD_diff : DifferentiableOn ℂ D_flat (TubeDomain (forwardTubeConeFlat n)))
    {θ₀ : Fin (n * 4) → ℝ} (hθ₀ : θ₀ ∈ forwardTubeConeFlat n)
    (hD_bdy_cc : ∀ (φ : (Fin (n * 4) → ℝ) → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ => ∫ u : Fin (n * 4) → ℝ,
        D_flat (fun p => (u p : ℂ) + ((t * θ₀ p : ℝ) : ℂ) * Complex.I) * φ u)
        (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) :
    let ψ := Distribution.unitMollifier (n * 4) (half_pos hε)
    let Φ_ε : (Fin (n * 4) → ℝ) → ℝ := fun s => ∫ v : Fin (n * 4) → ℝ, ψ v * ψ (v - s)
    ∀ w ∈ TubeDomain (forwardTubeConeFlat n), Distribution.tubeConv D_flat Φ_ε w = 0 := by
  let d : ℕ := n * 4
  let U_flat : Set (Fin d → ℂ) := TubeDomain (forwardTubeConeFlat n)
  have hU_open : IsOpen U_flat := isOpen_TubeDomain (isOpen_forwardTubeConeFlat n)
  have hU_conv : Convex ℝ U_flat := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    have h_im : (fun p => ((a • w₁ + b • w₂) p).im) =
        a • (fun p => (w₁ p).im) + b • (fun p => (w₂ p).im) := by
      ext p; simp
    change (fun p => ((a • w₁ + b • w₂) p).im) ∈ forwardTubeConeFlat n
    rw [h_im]
    exact convex_forwardTubeConeFlat n hw₁ hw₂ ha hb hab
  intro ψ Φ_ε
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := Distribution.contDiff_unitMollifier d (half_pos hε)
  have hψ_supp : HasCompactSupport ψ :=
    Distribution.hasCompactSupport_unitMollifier d (half_pos hε)
  have h_eq_Φ : Φ_ε = ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun x => ψ (-x)) := by
    ext s
    rw [MeasureTheory.convolution_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    change ψ v * ψ (v - s) = ψ v * ψ (-(s - v))
    rw [neg_sub]
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ_ε := by
    rw [h_eq_Φ]
    exact (hψ_supp.comp_homeomorph (Homeomorph.neg _)).contDiff_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) hψ_cd.continuous.locallyIntegrable
      (hψ_cd.comp contDiff_neg)
  have hΦ_supp : HasCompactSupport Φ_ε := by
    rw [h_eq_Φ]
    exact hψ_supp.convolution (ContinuousLinearMap.mul ℝ ℝ)
      (hψ_supp.comp_homeomorph (Homeomorph.neg _))
  let G_ε : (Fin d → ℂ) → ℂ := Distribution.tubeConv D_flat Φ_ε
  have hG_diff : DifferentiableOn ℂ G_ε U_flat :=
    Distribution.differentiableOn_tubeConv (isOpen_forwardTubeConeFlat n)
      hD_diff hΦ_cd.continuous hΦ_supp
  let w₀ : Fin d → ℂ := fun p => (θ₀ p : ℂ) * Complex.I
  have hw₀ : w₀ ∈ U_flat := by
    change (fun p => (w₀ p).im) ∈ forwardTubeConeFlat n
    have him : (fun p => (w₀ p).im) = θ₀ := by ext p; simp [w₀]
    rwa [him]
  refine differentiableOn_eq_zero_of_convex_shifted_real hU_open hU_conv hw₀ hG_diff (fun u₀ => ?_)
  let D_sh : (Fin d → ℂ) → ℂ := fun w => D_flat (w + fun p => (u₀ p : ℂ))
  have hD_sh_diff : DifferentiableOn ℂ D_sh U_flat := by
    refine hD_diff.comp (differentiable_id.add (differentiable_const _)).differentiableOn
      (fun w hw => ?_)
    change (fun p => ((w + fun q => (u₀ q : ℂ)) p).im) ∈ forwardTubeConeFlat n
    have him : (fun p => ((w + fun q => (u₀ q : ℂ)) p).im) = fun p => (w p).im := by
      ext p; simp
    rwa [him]
  have hD_sh_bdy : ∀ (φ : (Fin d → ℝ) → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ => ∫ u : Fin d → ℝ,
        D_sh (fun p => (u p : ℂ) + ((t * θ₀ p : ℝ) : ℂ) * Complex.I) * φ u)
        (𝓝[>] 0) (𝓝 0) := by
    intro φ hφ_cd hφ_supp
    let φ_sh : (Fin d → ℝ) → ℂ := fun s => φ (s - u₀)
    have hφ_sh_cd : ContDiff ℝ (⊤ : ℕ∞) φ_sh :=
      hφ_cd.comp (contDiff_id.sub contDiff_const)
    have hφ_sh_supp : HasCompactSupport φ_sh :=
      hφ_supp.comp_homeomorph (Homeomorph.subRight u₀)
    refine (hD_bdy_cc φ_sh hφ_sh_cd hφ_sh_supp).congr fun t => ?_
    let g_s : (Fin d → ℝ) → ℂ := fun s =>
      D_flat (fun p => (s p : ℂ) + ((t * θ₀ p : ℝ) : ℂ) * Complex.I) * φ_sh s
    have h_add := MeasureTheory.integral_add_right_eq_self (μ := volume) g_s u₀
    refine h_add.symm.trans
      (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
    dsimp [g_s, φ_sh, D_sh]
    rw [add_sub_cancel_right]
    congr 2
    ext p
    simp
    ring
  have h0_sh := tubeConv_eq_zero_at_base_of_bdy_cc_eps hD_sh_diff hθ₀ hD_sh_bdy hε hε_le
  have h_tc_eq : G_ε ((fun p => (u₀ p : ℂ)) + w₀) =
      Distribution.tubeConv D_sh Φ_ε w₀ := by
    dsimp [G_ε, Distribution.tubeConv, D_sh, w₀]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    congr 2
    ext p
    simp
    ring
  exact h_tc_eq.trans h0_sh


end

end QFT
