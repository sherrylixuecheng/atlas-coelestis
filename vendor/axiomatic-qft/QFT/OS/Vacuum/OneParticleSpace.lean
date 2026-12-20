import QFT.OS.Reconstruction
import QFT.OS.Vacuum.WeylTubeExtension

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp]
lemma vectorMomentumW_apply (e q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Fin 4)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    vectorMomentumW e q n α f =
      vectorPolarizationFactor e n α * fourMomentumW q n default f :=
  coeffMomentumW_apply (vectorPolarizationFactor e) q n α f

@[simp]
lemma vectorMomentumH_apply (e q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Fin 4)
    (z : Fin n → Fin 4 → ℂ) :
    vectorMomentumH e q n α z =
      vectorPolarizationFactor e n α * fourMomentumH q n default z := rfl

@[simp]
lemma vectorMomentumS_apply (e q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Fin 4)
    (x : Fin n → Fin 4 → ℝ) :
    vectorMomentumS e q n α x =
      vectorPolarizationFactor e n α * fourMomentumS q n default x := rfl

@[simp]
theorem vectorMomentumH_two_euclidTimeVec (e : Fin 4 → ℝ) (E : ℝ)
    (α : Fin 2 → Fin 4) (z : Fin 2 → Fin 4 → ℂ) :
    vectorMomentumH e (euclidTimeVec E) 2 α z =
      ((e (α 0) : ℂ) * (e (α 1) : ℂ)) * spectralTwoPointTube E z := by
  rw [vectorMomentumH_apply, vectorPolarizationFactor_two, fourMomentumH_two_euclidTimeVec]

@[simp]
theorem vectorMomentumS_two_euclidTimeVec (e : Fin 4 → ℝ) (E : ℝ)
    (α : Fin 2 → Fin 4) (x : Fin 2 → Fin 4 → ℝ) :
    vectorMomentumS e (euclidTimeVec E) 2 α x =
      ((e (α 0) : ℂ) * (e (α 1) : ℂ)) * euclidSpectralTwoPoint E x := by
  rw [vectorMomentumS_apply, vectorPolarizationFactor_two, fourMomentumS_two_euclidTimeVec]

theorem vectorMomentumS_two_base_ne_doubleBase {e q : Fin 4 → ℝ}
    {μ ν : Fin 4} (hμ : e μ ≠ 0) (hν : e ν ≠ 0) (hq0 : q 0 ≠ 0) :
    vectorMomentumS e q 2 ![μ, ν] (euclidOrderedBasePoint 2) ≠
      vectorMomentumS e q 2 ![μ, ν] euclidTwoPointDoubleBase := by
  rw [vectorMomentumS_apply, vectorMomentumS_apply, vectorPolarizationFactor_two]
  have h_coeff : (e (![μ, ν] 0) : ℂ) * (e (![μ, ν] 1) : ℂ) ≠ 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hμ) (Complex.ofReal_ne_zero.mpr hν)
  intro h_eq
  exact fourMomentumS_two_base_ne_doubleBase hq0 default (mul_left_cancel₀ h_coeff h_eq)

theorem vectorMomentumTubeTranslationInvariant (e q : Fin 4 → ℝ) :
    TubeTranslationInvariant (vectorMomentumTubeExtension e q) :=
  coeffMomentumTubeTranslationInvariant (vectorPolarizationFactor e) q

theorem vectorMomentumOSTranslationInvariant (e q : Fin 4 → ℝ) :
    OSTranslationInvariant (vectorMomentumS e q) :=
  coeffMomentumOSTranslationInvariant (vectorPolarizationFactor e) q

theorem vectorMomentumW_translationInvariant (e q : Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Fin 4) (a : Fin 4 → ℝ)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x i + a) = f x) :
    vectorMomentumW e q n α f' = vectorMomentumW e q n α f :=
  coeffMomentumW_translationInvariant (vectorPolarizationFactor e) q n α a f f' hf'

theorem vectorMomentumTubeWickHermiticity (e q : Fin 4 → ℝ) :
    TubeWickHermiticity stdStarStructure (vectorMomentumTubeExtension e q) :=
  coeffMomentumTubeWickHermiticity stdStarStructure
    (sum_prod_stdStarStructure_C_mul_vectorPolarizationFactor e) q

theorem vectorMomentumOSHermiticity (e q : Fin 4 → ℝ) :
    OSHermiticity stdStarStructure (vectorMomentumS e q) :=
  coeffMomentumOSHermiticity stdStarStructure
    (sum_prod_stdStarStructure_C_mul_vectorPolarizationFactor e) q

theorem vectorMomentumTubeWeakLocality_one (e q : Fin 4 → ℝ) :
    TubeWeakLocality 1 (vectorMomentumTubeExtension e q) :=
  coeffMomentumTubeWeakLocality (vectorPolarizationFactor_eq_one_pow_mul_rev e) q

theorem vectorMomentumOSSymmetric (e q : Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Fin 4) (x : Fin n → Fin 4 → ℝ)
    (hx : x ∈ orderedEuclidN n) :
    vectorMomentumS e q n α (-(x ∘ Fin.rev)) =
      (1 : ℂ) ^ (n * (n - 1) / 2) * vectorMomentumS e q n (α ∘ Fin.rev) x :=
  coeffMomentumOSSymmetric (vectorPolarizationFactor_eq_one_pow_mul_rev e) q n α x hx

theorem vectorMomentumW_pct (e q : Fin 4 → ℝ) :
    WightmanPCT 1 stdRep (vectorMomentumW e q) :=
  coeffMomentumW_pct_of_sigma_pt_eq_neg_one stdRep stdRep_sigma_pt
    (vectorMomentumTubeWeakLocality_one e q)

theorem vectorMomentumW_forwardConeSpectrumCondition (e : Fin 4 → ℝ)
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    ForwardConeSpectrumCondition (vectorMomentumW e q) :=
  coeffMomentumW_forwardConeSpectrumCondition (vectorPolarizationFactor e) hq

theorem norm_vectorMomentumH_le (e : Fin 4 → ℝ) {q : Fin 4 → ℝ}
    (hq : q ∈ closure forward_light_cone) (n : ℕ) (α : Fin n → Fin 4)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    ‖vectorMomentumH e q n α z‖ ≤ ‖vectorPolarizationFactor e n α‖ :=
  norm_coeffMomentumH_le (vectorPolarizationFactor e) hq n α hz

theorem osScalarRotInvariant_vectorMomentumS_euclidTimeVec (e : Fin 4 → ℝ) (E : ℝ) :
    OSScalarRotInvariant (vectorMomentumS e (euclidTimeVec E)) :=
  osScalarRotInvariant_coeffMomentumS_euclidTimeVec (vectorPolarizationFactor e) E

theorem vectorMomentumW_positivity (e q : Fin 4 → ℝ) :
    Positivity stdStarStructure (vectorMomentumW e q) := by
  intro N F G hG
  let A_even : ℕ → ℂ := fun j =>
    if j % 2 = 0 then
      ∑ α : Fin j → Fin 4,
        vectorPolarizationFactor e j α *
          minkowskiFourier (F j α) (alternatingMomentum j q)
    else 0
  let A_odd : ℕ → ℂ := fun j =>
    if j % 2 = 1 then
      ∑ α : Fin j → Fin 4,
        vectorPolarizationFactor e j α *
          minkowskiFourier (F j α) (-alternatingMomentum j q)
    else 0
  have h_pair : ∀ (j k : ℕ) (α : Fin j → Fin 4) (α' : Fin k → Fin 4),
      (∑ β : Fin j → Fin 4,
        (∏ i, stdStarStructure.C (α i) (β i)) *
          vectorMomentumW e q (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
      (if j % 2 = 0 ∧ k % 2 = 0 then
        (starRingEnd ℂ) (vectorPolarizationFactor e j α *
          minkowskiFourier (F j α) (alternatingMomentum j q)) *
          (vectorPolarizationFactor e k α' *
            minkowskiFourier (F k α') (alternatingMomentum k q))
      else 0) +
      (if j % 2 = 1 ∧ k % 2 = 1 then
        (starRingEnd ℂ) (vectorPolarizationFactor e j α *
          minkowskiFourier (F j α) (-alternatingMomentum j q)) *
          (vectorPolarizationFactor e k α' *
            minkowskiFourier (F k α') (-alternatingMomentum k q))
      else 0) := by
    intro j k α α'
    rw [sum_prod_stdStarStructure_C_mul, vectorMomentumW_apply,
        vectorPolarizationFactor_append, vectorPolarizationFactor_comp_rev,
        fourMomentumW_apply_split_rev_mul q j k (F j α) (F k α')
          (G j k α α') (hG j k α α') default]
    have hstar : (starRingEnd ℂ) (vectorPolarizationFactor e j α) =
        vectorPolarizationFactor e j α := star_vectorPolarizationFactor e j α
    by_cases hj0 : j % 2 = 0 <;> by_cases hk0 : k % 2 = 0
    · simp only [hj0, hk0, and_self, ↓reduceIte, Nat.zero_ne_one, add_zero,
        map_mul, hstar]
      ring
    · simp [hj0, hk0]
    · simp [hj0, hk0]
    · have hj1 : j % 2 = 1 := by omega
      have hk1 : k % 2 = 1 := by omega
      simp only [hj1, hk1, and_self, ↓reduceIte, one_ne_zero, zero_add,
        map_mul, hstar]
      ring
  have h_term : ∀ j k : ℕ,
      (∑ α : Fin j → Fin 4, ∑ α' : Fin k → Fin 4, ∑ β : Fin j → Fin 4,
        (∏ i, stdStarStructure.C (α i) (β i)) *
          vectorMomentumW e q (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
      (starRingEnd ℂ) (A_even j) * A_even k +
        (starRingEnd ℂ) (A_odd j) * A_odd k := by
    intro j k
    simp_rw [h_pair j k, Finset.sum_add_distrib]
    dsimp [A_even, A_odd]
    by_cases hj0 : j % 2 = 0 <;> by_cases hk0 : k % 2 = 0
    · simp only [hj0, hk0, and_self, ↓reduceIte, Nat.zero_ne_one,
        Finset.sum_const_zero, map_zero, zero_mul, add_zero, map_sum,
        ← Finset.sum_mul, ← Finset.mul_sum]
    · simp [hj0, hk0]
    · simp [hj0, hk0]
    · have hj1 : j % 2 = 1 := by omega
      have hk1 : k % 2 = 1 := by omega
      simp only [hj1, hk1, and_self, ↓reduceIte, one_ne_zero,
        Finset.sum_const_zero, map_zero, zero_mul, zero_add, map_sum,
        ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [h_term, Finset.sum_add_distrib,
      sum_star_mul_eq_normSq (Finset.range (N + 1)) A_even,
      sum_star_mul_eq_normSq (Finset.range (N + 1)) A_odd]
  have h_nonneg : 0 ≤
      Complex.normSq (∑ j ∈ Finset.range (N + 1), A_even j) +
        Complex.normSq (∑ j ∈ Finset.range (N + 1), A_odd j) :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  exact_mod_cast h_nonneg

def osConfigToUnit (A : OSConfig ι) : OSConfig Unit :=
  ⟨A.1, (default, A.2.2)⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigToUnit_fst (A : OSConfig ι) : (osConfigToUnit A).1 = A.1 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigToUnit_snd_snd (A : OSConfig ι) : (osConfigToUnit A).2.2 = A.2.2 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigToUnit_timeShift (τ : ℝ) (hτ : 0 ≤ τ) (A : OSConfig ι) :
    osConfigToUnit (osConfigTimeShift τ hτ A) =
      osConfigTimeShift τ hτ (osConfigToUnit A) := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigToUnit_osVacuumConfig :
    osConfigToUnit (osVacuumConfig ι) = osVacuumConfig Unit := rfl

@[simp]
lemma vectorPolarizationFactor_osConfigTimeShift (e : Fin 4 → ℝ)
    (τ : ℝ) (hτ : 0 ≤ τ) (A : OSConfig (Fin 4)) :
    vectorPolarizationFactor e (osConfigTimeShift τ hτ A).1
      (osConfigTimeShift τ hτ A).2.1 =
      vectorPolarizationFactor e A.1 A.2.1 := rfl

theorem osKernel_vectorMomentumS_eq (e q : Fin 4 → ℝ) (A B : OSConfig (Fin 4)) :
    osKernel stdStarStructure (vectorMomentumS e q) A B =
      star (vectorPolarizationFactor e A.1 A.2.1) *
        vectorPolarizationFactor e B.1 B.2.1 *
        osKernel trivialStarStructure (fourMomentumS q)
          (osConfigToUnit A) (osConfigToUnit B) := by
  unfold osKernel
  rw [sum_prod_stdStarStructure_C_mul A.1 A.2.1, Fintype.sum_unique]
  have h_triv :
      (∏ i : Fin (osConfigToUnit A).1,
        trivialStarStructure.C ((osConfigToUnit A).2.1 i) ((default : Fin A.1 → Unit) i)) =
        1 := Finset.prod_eq_one (fun _ _ => rfl)
  rw [h_triv, one_mul]
  change vectorPolarizationFactor e (A.1 + B.1) (osConcatIdx A.1 B.1 A.2.1 B.2.1) *
      fourMomentumS q (A.1 + B.1) default
        (osConcatPoint A.1 B.1 A.2.2.val B.2.2.val) =
    star (vectorPolarizationFactor e A.1 A.2.1) *
      vectorPolarizationFactor e B.1 B.2.1 *
      fourMomentumS q (A.1 + B.1)
        (osConcatIdx A.1 B.1 default (osConfigToUnit B).2.1)
        (osConcatPoint A.1 B.1 A.2.2.val B.2.2.val)
  have h_idx :
      osConcatIdx A.1 B.1 (default : Fin A.1 → Unit) (osConfigToUnit B).2.1 = default :=
    Subsingleton.elim _ _
  rw [h_idx, vectorPolarizationFactor_osConcatIdx, star_vectorPolarizationFactor, mul_assoc]

theorem vectorMomentumOSReflectionPositive (e q : Fin 4 → ℝ) :
    OSReflectionPositive stdStarStructure (vectorMomentumS e q) := by
  intro Ψ
  unfold osPreInner Finsupp.sum
  simp_rw [osKernel_vectorMomentumS_eq, osKernel_fourMomentumS_eq]
  let f_even : OSConfig (Fin 4) → ℂ := fun A =>
    Ψ A * vectorPolarizationFactor e A.1 A.2.1 *
      fourMomentumEvenConfigTerm q (osConfigToUnit A)
  let f_odd : OSConfig (Fin 4) → ℂ := fun A =>
    Ψ A * vectorPolarizationFactor e A.1 A.2.1 *
      fourMomentumOddConfigTerm q (osConfigToUnit A)
  have h_split : ∀ A B : OSConfig (Fin 4),
      star (Ψ A) * Ψ B *
        (star (vectorPolarizationFactor e A.1 A.2.1) *
          vectorPolarizationFactor e B.1 B.2.1 *
          (star (fourMomentumEvenConfigTerm q (osConfigToUnit A)) *
            fourMomentumEvenConfigTerm q (osConfigToUnit B) +
          star (fourMomentumOddConfigTerm q (osConfigToUnit A)) *
            fourMomentumOddConfigTerm q (osConfigToUnit B))) =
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

noncomputable def vectorMomentumOSData (e q : Fin 4 → ℝ) :
    OSReflectionPositiveData stdRep stdStarStructure where
  𝒮 := vectorMomentumS e q
  hermiticity := vectorMomentumOSHermiticity e q
  positivity := vectorMomentumOSReflectionPositive e q

@[simp]
lemma vectorMomentumOSData_S (e q : Fin 4 → ℝ) :
    (vectorMomentumOSData e q).𝒮 = vectorMomentumS e q := rfl

theorem vectorMomentumOSDiagonalKernelBounded (e : Fin 4 → ℝ)
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) :
    OSDiagonalKernelBounded stdStarStructure (vectorMomentumS e q) := by
  intro A
  rcases fourMomentumOSDiagonalKernelBounded hq0 (osConfigToUnit A) with ⟨C, hC⟩
  refine ⟨‖vectorPolarizationFactor e A.1 A.2.1‖ ^ 2 * C, fun τ hτ => ?_⟩
  rw [osKernel_vectorMomentumS_eq, vectorPolarizationFactor_osConfigTimeShift,
      star_vectorPolarizationFactor, osConfigToUnit_timeShift]
  rw [norm_mul, norm_mul, ← sq]
  exact mul_le_mul_of_nonneg_left (hC τ hτ) (sq_nonneg _)

theorem vectorMomentumOSContraction (e : Fin 4 → ℝ)
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0) :
    OSContractionCondition (vectorMomentumOSData e q) :=
  osContractionCondition_of_diagonalKernelBounded (vectorMomentumOSData e q)
    (vectorMomentumOSTranslationInvariant e q)
    (vectorMomentumOSDiagonalKernelBounded e hq0)

theorem vectorMomentumOSDiagonalKernelBounded_of_mem_closure_forward_light_cone
    (e : Fin 4 → ℝ) {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    OSDiagonalKernelBounded stdStarStructure (vectorMomentumS e q) :=
  vectorMomentumOSDiagonalKernelBounded e
    (zero_apply_nonneg_of_mem_closure_forward_light_cone hq)

theorem vectorMomentumOSContraction_of_mem_closure_forward_light_cone
    (e : Fin 4 → ℝ) {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    OSContractionCondition (vectorMomentumOSData e q) :=
  vectorMomentumOSContraction e
    (zero_apply_nonneg_of_mem_closure_forward_light_cone hq)

theorem vectorMomentumOSTimeCluster (e : Fin 4 → ℝ)
    {q : Fin 4 → ℝ} (hq0 : 0 < q 0) :
    OSTimeClusterDecomposition (vectorMomentumOSData e q) := by
  intro A B
  change Tendsto
    (fun τ : ℝ =>
      osKernel stdStarStructure (vectorMomentumS e q)
        A (osConfigTimeShift (max τ 0) (le_max_right τ 0) B))
    atTop
    (𝓝 (osKernel stdStarStructure (vectorMomentumS e q) A (osVacuumConfig (Fin 4)) *
      osKernel stdStarStructure (vectorMomentumS e q) (osVacuumConfig (Fin 4)) B))
  have h4 := fourMomentumOSTimeCluster hq0 (osConfigToUnit A) (osConfigToUnit B)
  change Tendsto
    (fun τ : ℝ =>
      osKernel trivialStarStructure (fourMomentumS q)
        (osConfigToUnit A)
        (osConfigTimeShift (max τ 0) (le_max_right τ 0) (osConfigToUnit B)))
    atTop
    (𝓝 (osKernel trivialStarStructure (fourMomentumS q)
          (osConfigToUnit A) (osVacuumConfig Unit) *
        osKernel trivialStarStructure (fourMomentumS q)
          (osVacuumConfig Unit) (osConfigToUnit B))) at h4
  have h_lim := h4.const_mul
    (star (vectorPolarizationFactor e A.1 A.2.1) *
      vectorPolarizationFactor e B.1 B.2.1)
  have h_vac : vectorPolarizationFactor e (osVacuumConfig (Fin 4)).1
      (osVacuumConfig (Fin 4)).2.1 = 1 :=
    vectorPolarizationFactor_zero e (osVacuumConfig (Fin 4)).2.1
  have h_target :
      (star (vectorPolarizationFactor e A.1 A.2.1) *
        vectorPolarizationFactor e B.1 B.2.1) *
        (osKernel trivialStarStructure (fourMomentumS q)
          (osConfigToUnit A) (osVacuumConfig Unit) *
        osKernel trivialStarStructure (fourMomentumS q)
          (osVacuumConfig Unit) (osConfigToUnit B)) =
      osKernel stdStarStructure (vectorMomentumS e q) A (osVacuumConfig (Fin 4)) *
        osKernel stdStarStructure (vectorMomentumS e q) (osVacuumConfig (Fin 4)) B := by
    rw [osKernel_vectorMomentumS_eq e q A (osVacuumConfig (Fin 4)),
        osKernel_vectorMomentumS_eq e q (osVacuumConfig (Fin 4)) B,
        osConfigToUnit_osVacuumConfig, h_vac, star_one, mul_one, one_mul]
    ring
  rw [h_target] at h_lim
  refine h_lim.congr (fun τ => ?_)
  rw [osKernel_vectorMomentumS_eq, vectorPolarizationFactor_osConfigTimeShift,
      osConfigToUnit_timeShift]

theorem vectorMomentumOSTimeCluster_of_mem_closure_forward_light_cone
    (e : Fin 4 → ℝ) {q : Fin 4 → ℝ}
    (hq : q ∈ closure forward_light_cone) (hne : q ≠ 0) :
    OSTimeClusterDecomposition (vectorMomentumOSData e q) :=
  vectorMomentumOSTimeCluster e
    (zero_apply_pos_of_mem_closure_forward_light_cone hq hne)

theorem vectorMomentum_master (e : Fin 4 → ℝ) {E : ℝ} (hE : 0 ≤ E) :
    (∀ (α : Fin 2 → Fin 4) (z : Fin 2 → Fin 4 → ℂ),
      vectorMomentumH e (euclidTimeVec E) 2 α z =
        ((e (α 0) : ℂ) * (e (α 1) : ℂ)) * spectralTwoPointTube E z) ∧
    (∀ (α : Fin 2 → Fin 4) (x : Fin 2 → Fin 4 → ℝ),
      vectorMomentumS e (euclidTimeVec E) 2 α x =
        ((e (α 0) : ℂ) * (e (α 1) : ℂ)) * euclidSpectralTwoPoint E x) ∧
    TubeTranslationInvariant (vectorMomentumTubeExtension e (euclidTimeVec E)) ∧
    OSTranslationInvariant (vectorMomentumS e (euclidTimeVec E)) ∧
    TubeWickHermiticity stdStarStructure
      (vectorMomentumTubeExtension e (euclidTimeVec E)) ∧
    OSHermiticity stdStarStructure (vectorMomentumS e (euclidTimeVec E)) ∧
    TubeWeakLocality 1 (vectorMomentumTubeExtension e (euclidTimeVec E)) ∧
    WightmanPCT 1 stdRep (vectorMomentumW e (euclidTimeVec E)) ∧
    ForwardConeSpectrumCondition (vectorMomentumW e (euclidTimeVec E)) ∧
    Positivity stdStarStructure (vectorMomentumW e (euclidTimeVec E)) ∧
    OSReflectionPositive stdStarStructure (vectorMomentumS e (euclidTimeVec E)) ∧
    OSScalarRotInvariant (vectorMomentumS e (euclidTimeVec E)) ∧
    OSDiagonalKernelBounded stdStarStructure (vectorMomentumS e (euclidTimeVec E)) ∧
    OSContractionCondition (vectorMomentumOSData e (euclidTimeVec E)) := by
  have hq : euclidTimeVec E ∈ closure forward_light_cone :=
    euclidTimeVec_mem_closure_forward_light_cone hE
  exact ⟨vectorMomentumH_two_euclidTimeVec e E,
    vectorMomentumS_two_euclidTimeVec e E,
    vectorMomentumTubeTranslationInvariant e (euclidTimeVec E),
    vectorMomentumOSTranslationInvariant e (euclidTimeVec E),
    vectorMomentumTubeWickHermiticity e (euclidTimeVec E),
    vectorMomentumOSHermiticity e (euclidTimeVec E),
    vectorMomentumTubeWeakLocality_one e (euclidTimeVec E),
    vectorMomentumW_pct e (euclidTimeVec E),
    vectorMomentumW_forwardConeSpectrumCondition e hq,
    vectorMomentumW_positivity e (euclidTimeVec E),
    vectorMomentumOSReflectionPositive e (euclidTimeVec E),
    osScalarRotInvariant_vectorMomentumS_euclidTimeVec e E,
    vectorMomentumOSDiagonalKernelBounded_of_mem_closure_forward_light_cone e hq,
    vectorMomentumOSContraction_of_mem_closure_forward_light_cone e hq⟩

abbrev CompactSchwartz (n : ℕ) : Type _ :=
  { f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ //
    HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ) }

def jostCompactSchwartz (n : ℕ) : CompactSchwartz n :=
  ⟨jostSchwartz n, jostBump_complex_hasCompactSupport n⟩

@[simp]
lemma jostCompactSchwartz_val (n : ℕ) :
    (jostCompactSchwartz n).val = jostSchwartz n := rfl

noncomputable def momentumWavepacketFun (n : ℕ) (p : Fin n → Fin 4 → ℝ)
    (x : Fin n → Fin 4 → ℝ) : ℂ :=
  (∫ y : Fin n → Fin 4 → ℝ, jostSchwartz n y)⁻¹ *
    (jostSchwartz n x *
      Complex.exp (Complex.I * ((∑ k : Fin n, minkowskiInner (p k) (x k) : ℝ) : ℂ)))

lemma momentumWavepacketFun_contDiff (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (momentumWavepacketFun n p) := by
  have h_phase : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin n → Fin 4 → ℝ =>
        Complex.exp (Complex.I * ((∑ k : Fin n, minkowskiInner (p k) (x k) : ℝ) : ℂ))) :=
    Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (minkowskiPhaseCLM n p).contDiff))
  exact contDiff_const.mul ((jostBump_complex_contDiff n).mul h_phase)

lemma momentumWavepacketFun_hasCompactSupport (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    HasCompactSupport (momentumWavepacketFun n p) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (jostBump_complex_hasCompactSupport n).isCompact (fun x hx => ?_)
  rw [Function.mem_support] at hx
  have h_jost : jostSchwartz n x ≠ 0 := by
    intro h0
    apply hx
    simp [momentumWavepacketFun, h0]
  exact subset_tsupport _ h_jost

noncomputable def momentumWavepacketSchwartz (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  (momentumWavepacketFun_hasCompactSupport n p).toSchwartzMap
    (momentumWavepacketFun_contDiff n p)

@[simp]
lemma momentumWavepacketSchwartz_apply (n : ℕ) (p : Fin n → Fin 4 → ℝ)
    (x : Fin n → Fin 4 → ℝ) :
    momentumWavepacketSchwartz n p x = momentumWavepacketFun n p x := rfl

noncomputable def momentumWavepacketCompactSchwartz (n : ℕ)
    (p : Fin n → Fin 4 → ℝ) : CompactSchwartz n :=
  ⟨momentumWavepacketSchwartz n p, momentumWavepacketFun_hasCompactSupport n p⟩

@[simp]
lemma momentumWavepacketCompactSchwartz_val (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    (momentumWavepacketCompactSchwartz n p).val = momentumWavepacketSchwartz n p := rfl

@[simp]
theorem minkowskiFourier_momentumWavepacketSchwartz_self (n : ℕ)
    (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier (momentumWavepacketSchwartz n p) p = 1 := by
  unfold minkowskiFourier
  have h_eq : (fun x : Fin n → Fin 4 → ℝ =>
      momentumWavepacketSchwartz n p x *
        Complex.exp (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ)))) =
    fun x => (∫ y : Fin n → Fin 4 → ℝ, jostSchwartz n y)⁻¹ * jostSchwartz n x := by
    ext x
    change (∫ y : Fin n → Fin 4 → ℝ, jostSchwartz n y)⁻¹ *
        (jostSchwartz n x *
          Complex.exp (Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((∑ k, minkowskiInner (p k) (x k) : ℝ) : ℂ))) = _
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  rw [h_eq, MeasureTheory.integral_const_mul,
      inv_mul_cancel₀ (integral_jostSchwartz_ne_zero n)]

@[simp]
theorem integral_momentumWavepacketSchwartz_zero (n : ℕ) :
    (∫ x : Fin n → Fin 4 → ℝ, momentumWavepacketSchwartz n 0 x) = 1 := by
  rw [← minkowskiFourier_eval_zero_n]
  exact minkowskiFourier_momentumWavepacketSchwartz_self n 0

@[simp]
lemma momentumWavepacketSchwartz_zero_eval_zero :
    momentumWavepacketSchwartz 0 0 0 = 1 := by
  rw [← minkowskiFourier_fin0 (momentumWavepacketSchwartz 0 0) 0]
  exact minkowskiFourier_momentumWavepacketSchwartz_self 0 0

def wightmanConcatFun (j k : ℕ) (f : CompactSchwartz j) (g : CompactSchwartz k)
    (x : Fin (j + k) → Fin 4 → ℝ) : ℂ :=
  (starRingEnd ℂ) (f.val (fun i => x (Fin.castAdd k (Fin.rev i)))) *
    g.val (fun i => x (Fin.natAdd j i))

lemma wightmanConcatFun_contDiff (j k : ℕ)
    (f : CompactSchwartz j) (g : CompactSchwartz k) :
    ContDiff ℝ (⊤ : ℕ∞) (wightmanConcatFun j k f g) := by
  have h_left : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin (j + k) → Fin 4 → ℝ =>
        (fun i : Fin j => x (Fin.castAdd k (Fin.rev i)))) :=
    contDiff_pi.mpr
      (fun i => contDiff_apply ℝ (fun _ => Fin 4 → ℝ) (Fin.castAdd k (Fin.rev i)))
  have h_right : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin (j + k) → Fin 4 → ℝ =>
        (fun i : Fin k => x (Fin.natAdd j i))) :=
    contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ => Fin 4 → ℝ) (Fin.natAdd j i))
  exact (Complex.conjCLE.contDiff.comp (f.val.smooth'.comp h_left)).mul
    (g.val.smooth'.comp h_right)

lemma wightmanConcatFun_hasCompactSupport (j k : ℕ)
    (f : CompactSchwartz j) (g : CompactSchwartz k) :
    HasCompactSupport (wightmanConcatFun j k f g) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((f.property.isCompact.prod g.property.isCompact).image
      (continuous_finAppendRevEquiv j k)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  have h_left_ne : f.val (fun i => x (Fin.castAdd k (Fin.rev i))) ≠ 0 := by
    intro h0
    apply hx
    simp [wightmanConcatFun, h0]
  have h_right_ne : g.val (fun i => x (Fin.natAdd j i)) ≠ 0 := by
    intro h0
    apply hx
    simp [wightmanConcatFun, h0]
  refine ⟨((fun i => x (Fin.castAdd k (Fin.rev i))), (fun i => x (Fin.natAdd j i))),
    ⟨subset_tsupport _ h_left_ne, subset_tsupport _ h_right_ne⟩, ?_⟩
  exact (finAppendRevEquiv j k).toEquiv.right_inv x

noncomputable def wightmanConcatSchwartz (j k : ℕ)
    (f : CompactSchwartz j) (g : CompactSchwartz k) :
    SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ :=
  (wightmanConcatFun_hasCompactSupport j k f g).toSchwartzMap
    (wightmanConcatFun_contDiff j k f g)

@[simp]
lemma wightmanConcatSchwartz_apply (j k : ℕ)
    (f : CompactSchwartz j) (g : CompactSchwartz k)
    (x : Fin (j + k) → Fin 4 → ℝ) :
    wightmanConcatSchwartz j k f g x =
      (starRingEnd ℂ) (f.val (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        g.val (fun i => x (Fin.natAdd j i)) := rfl

lemma integral_wightmanConcatSchwartz (j k : ℕ)
    (f : CompactSchwartz j) (g : CompactSchwartz k) :
    (∫ x : Fin (j + k) → Fin 4 → ℝ, wightmanConcatSchwartz j k f g x) =
      star (∫ y : Fin j → Fin 4 → ℝ, f.val y) *
        (∫ z : Fin k → Fin 4 → ℝ, g.val z) := by
  have h_eq : (fun x : Fin (j + k) → Fin 4 → ℝ => wightmanConcatSchwartz j k f g x) =
      fun x => ((fun y => (starRingEnd ℂ) (f.val y))
        (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        ((fun z => g.val z) (fun i => x (Fin.natAdd j i))) := rfl
  rw [h_eq, integral_split_rev_mul j k
      (fun y => (starRingEnd ℂ) (f.val y)) (fun z => g.val z),
      integral_conj, ← Complex.star_def]

abbrev WightmanConfig (ι : Type*) : Type _ :=
  Σ n : ℕ, (Fin n → ι) × CompactSchwartz n

noncomputable def wightmanBaseConfig (n : ℕ) (α : Fin n → ι) : WightmanConfig ι :=
  ⟨n, (α, momentumWavepacketCompactSchwartz n 0)⟩

noncomputable def wightmanMomentumConfig (n : ℕ) (α : Fin n → ι)
    (p : Fin n → Fin 4 → ℝ) : WightmanConfig ι :=
  ⟨n, (α, momentumWavepacketCompactSchwartz n p)⟩

noncomputable def wightmanVacuumConfig (ι : Type*) : WightmanConfig ι :=
  wightmanBaseConfig 0 Fin.elim0

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanBaseConfig_fst (n : ℕ) (α : Fin n → ι) :
    (wightmanBaseConfig n α).1 = n := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanBaseConfig_snd_fst (n : ℕ) (α : Fin n → ι) :
    (wightmanBaseConfig n α).2.1 = α := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanBaseConfig_snd_snd (n : ℕ) (α : Fin n → ι) :
    (wightmanBaseConfig n α).2.2 = momentumWavepacketCompactSchwartz n 0 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanVacuumConfig_fst :
    (wightmanVacuumConfig ι).1 = 0 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanVacuumConfig_snd_snd :
    (wightmanVacuumConfig ι).2.2 = momentumWavepacketCompactSchwartz 0 0 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma integral_wightmanBaseConfig (n : ℕ) (α : Fin n → ι) :
    (∫ y : Fin (wightmanBaseConfig n α).1 → Fin 4 → ℝ,
      (wightmanBaseConfig n α).2.2.val y) = 1 :=
  integral_momentumWavepacketSchwartz_zero n

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma integral_wightmanVacuumConfig :
    (∫ y : Fin (wightmanVacuumConfig ι).1 → Fin 4 → ℝ,
      (wightmanVacuumConfig ι).2.2.val y) = 1 :=
  integral_momentumWavepacketSchwartz_zero 0

noncomputable def wightmanKernel {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (A B : WightmanConfig ι) : ℂ :=
  ∑ β : Fin A.1 → ι,
    (∏ i : Fin A.1, S.C (A.2.1 i) (β i)) *
      W (A.1 + B.1) (osConcatIdx A.1 B.1 β B.2.1)
        (wightmanConcatSchwartz A.1 B.1 A.2.2 B.2.2)

noncomputable def wightmanPreInner {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (Ψ Φ : WightmanConfig ι →₀ ℂ) : ℂ :=
  Ψ.sum fun A cA => Φ.sum fun B cB => star cA * cB * wightmanKernel S W A B

def WightmanKernelHermiticity {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) : Prop :=
  ∀ A B : WightmanConfig ι, star (wightmanKernel S W B A) = wightmanKernel S W A B

def WightmanKernelPositive {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) : Prop :=
  ∀ Ψ : WightmanConfig ι →₀ ℂ, 0 ≤ (wightmanPreInner S W Ψ Ψ).re

structure WightmanPositiveData (R : HolomorphicLorentzRep ι) (S : StarStructure R) where
  W : WightmanFamily ι
  hermiticity : WightmanKernelHermiticity S W
  positivity : WightmanKernelPositive S W

lemma wightmanPreInner_conj_symm {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Ψ Φ : WightmanConfig ι →₀ ℂ) :
    star (wightmanPreInner S WData.W Φ Ψ) = wightmanPreInner S WData.W Ψ Φ := by
  unfold wightmanPreInner
  rw [Finsupp.sum_comm]
  rw [star_finsuppSum]
  refine Finsupp.sum_congr (fun A _ => ?_)
  change star (Φ.sum fun B cB => star cB * Ψ A * wightmanKernel S WData.W B A) =
    Φ.sum fun B cB => star (Ψ A) * cB * wightmanKernel S WData.W A B
  rw [star_finsuppSum]
  refine Finsupp.sum_congr (fun B _ => ?_)
  change star (star (Φ B) * Ψ A * wightmanKernel S WData.W B A) =
    star (Ψ A) * Φ B * wightmanKernel S WData.W A B
  rw [star_mul', star_mul', star_star, WData.hermiticity A B]
  ring

lemma wightmanPreInner_add_left {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Ψ₁ Ψ₂ Φ : WightmanConfig ι →₀ ℂ) :
    wightmanPreInner S WData.W (Ψ₁ + Ψ₂) Φ =
      wightmanPreInner S WData.W Ψ₁ Φ + wightmanPreInner S WData.W Ψ₂ Φ := by
  unfold wightmanPreInner
  rw [Finsupp.sum_add_index']
  · intro A
    simp
  · intro A c₁ c₂
    simp [add_mul, Finsupp.sum_add]

lemma wightmanPreInner_smul_left {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Ψ Φ : WightmanConfig ι →₀ ℂ) (c : ℂ) :
    wightmanPreInner S WData.W (c • Ψ) Φ =
      star c * wightmanPreInner S WData.W Ψ Φ := by
  unfold wightmanPreInner
  rw [Finsupp.sum_smul_index]
  · rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr (fun A _ => ?_)
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr (fun B _ => ?_)
    rw [star_mul']
    ring
  · intro A
    simp

@[ext]
structure WightmanPreHilbertSpace {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) where
  ofFinsupp ::
  toFinsupp : WightmanConfig ι →₀ ℂ

namespace WightmanPreHilbertSpace

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  (WData : WightmanPositiveData R S)

instance : Zero (WightmanPreHilbertSpace WData) := ⟨⟨0⟩⟩
instance : Add (WightmanPreHilbertSpace WData) := ⟨fun x y => ⟨x.1 + y.1⟩⟩
instance : Neg (WightmanPreHilbertSpace WData) := ⟨fun x => ⟨-x.1⟩⟩
instance : Sub (WightmanPreHilbertSpace WData) := ⟨fun x y => ⟨x.1 - y.1⟩⟩
instance {M : Type*} [SMul M (WightmanConfig ι →₀ ℂ)] :
    SMul M (WightmanPreHilbertSpace WData) :=
  ⟨fun c x => ⟨c • x.1⟩⟩

@[simp] lemma toFinsupp_zero : (0 : WightmanPreHilbertSpace WData).toFinsupp = 0 := rfl
@[simp] lemma toFinsupp_add (x y : WightmanPreHilbertSpace WData) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
@[simp] lemma toFinsupp_neg (x : WightmanPreHilbertSpace WData) :
    (-x).toFinsupp = -x.toFinsupp := rfl
@[simp] lemma toFinsupp_sub (x y : WightmanPreHilbertSpace WData) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl
@[simp] lemma toFinsupp_smul {M : Type*} [SMul M (WightmanConfig ι →₀ ℂ)]
    (c : M) (x : WightmanPreHilbertSpace WData) :
    (c • x).toFinsupp = c • x.toFinsupp := rfl

instance : AddCommGroup (WightmanPreHilbertSpace WData) :=
  Function.Injective.addCommGroup toFinsupp (fun _ _ => WightmanPreHilbertSpace.ext)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℂ (WightmanPreHilbertSpace WData) :=
  Function.Injective.module ℂ ⟨⟨toFinsupp, rfl⟩, fun _ _ => rfl⟩
    (fun _ _ => WightmanPreHilbertSpace.ext) (fun _ _ => rfl)

def equivFinsupp : WightmanPreHilbertSpace WData ≃ₗ[ℂ] (WightmanConfig ι →₀ ℂ) where
  toFun := toFinsupp
  invFun := ofFinsupp
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable instance : PreInnerProductSpace.Core ℂ (WightmanPreHilbertSpace WData) where
  inner Ψ Φ := wightmanPreInner S WData.W Ψ.toFinsupp Φ.toFinsupp
  conj_inner_symm Ψ Φ := wightmanPreInner_conj_symm WData Ψ.toFinsupp Φ.toFinsupp
  re_inner_nonneg Ψ := WData.positivity Ψ.toFinsupp
  add_left Ψ₁ Ψ₂ Φ := wightmanPreInner_add_left WData Ψ₁.toFinsupp Ψ₂.toFinsupp Φ.toFinsupp
  smul_left Ψ Φ c := wightmanPreInner_smul_left WData Ψ.toFinsupp Φ.toFinsupp c

noncomputable instance : SeminormedAddCommGroup (WightmanPreHilbertSpace WData) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

noncomputable instance : InnerProductSpace ℂ (WightmanPreHilbertSpace WData) :=
  InnerProductSpace.ofCore _

@[simp]
lemma inner_def (Ψ Φ : WightmanPreHilbertSpace WData) :
    ⟪Ψ, Φ⟫_ℂ = wightmanPreInner S WData.W Ψ.toFinsupp Φ.toFinsupp := rfl

end WightmanPreHilbertSpace

noncomputable def wightmanBasisPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : WightmanConfig ι) :
    WightmanPreHilbertSpace WData :=
  ⟨Finsupp.single A 1⟩

noncomputable def wightmanVacuumPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) : WightmanPreHilbertSpace WData :=
  wightmanBasisPre WData (wightmanVacuumConfig ι)

@[simp]
lemma inner_wightmanBasisPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A B : WightmanConfig ι) :
    ⟪wightmanBasisPre WData A, wightmanBasisPre WData B⟫_ℂ =
      wightmanKernel S WData.W A B := by
  change wightmanPreInner S WData.W (Finsupp.single A 1) (Finsupp.single B 1) =
    wightmanKernel S WData.W A B
  unfold wightmanPreInner
  simp

theorem wightmanPreHilbert_cauchy_schwarz {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Ψ Φ : WightmanPreHilbertSpace WData) :
    ‖⟪Ψ, Φ⟫_ℂ‖ ≤ ‖Ψ‖ * ‖Φ‖ :=
  norm_inner_le_norm Ψ Φ

lemma wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Ψ : WightmanPreHilbertSpace WData) :
    Ψ = Ψ.toFinsupp.sum (fun A c => c • wightmanBasisPre WData A) := by
  apply WightmanPreHilbertSpace.ext
  have h_map : (Ψ.toFinsupp.sum (fun A c => c • wightmanBasisPre WData A)).toFinsupp =
      Ψ.toFinsupp.sum (fun A c => c • (wightmanBasisPre WData A).toFinsupp) :=
    map_finsuppSum (WightmanPreHilbertSpace.equivFinsupp WData).toLinearMap Ψ.toFinsupp
      (fun A c => c • wightmanBasisPre WData A)
  rw [h_map]
  have h_single : (fun (A : WightmanConfig ι) (c : ℂ) =>
      c • (wightmanBasisPre WData A).toFinsupp) =
      fun A c => Finsupp.single A c := by
    ext A c B
    simp [wightmanBasisPre]
  rw [h_single, Finsupp.sum_single]

abbrev WightmanHilbert {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) : Type _ :=
  UniformSpace.Completion (WightmanPreHilbertSpace WData)

noncomputable def toWightmanHilbert {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) :
    WightmanPreHilbertSpace WData →L[ℂ] WightmanHilbert WData :=
  UniformSpace.Completion.toComplL

@[simp]
lemma inner_toWightmanHilbert {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Ψ Φ : WightmanPreHilbertSpace WData) :
    ⟪toWightmanHilbert WData Ψ, toWightmanHilbert WData Φ⟫_ℂ = ⟪Ψ, Φ⟫_ℂ :=
  UniformSpace.Completion.inner_coe Ψ Φ

@[simp]
lemma norm_toWightmanHilbert {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Ψ : WightmanPreHilbertSpace WData) :
    ‖toWightmanHilbert WData Ψ‖ = ‖Ψ‖ :=
  UniformSpace.Completion.norm_coe Ψ

noncomputable def wightmanBasis {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A : WightmanConfig ι) : WightmanHilbert WData :=
  toWightmanHilbert WData (wightmanBasisPre WData A)

noncomputable def wightmanVacuum {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) : WightmanHilbert WData :=
  toWightmanHilbert WData (wightmanVacuumPre WData)

@[simp]
lemma inner_wightmanBasis {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (A B : WightmanConfig ι) :
    ⟪wightmanBasis WData A, wightmanBasis WData B⟫_ℂ =
      wightmanKernel S WData.W A B := by
  dsimp [wightmanBasis]
  rw [inner_toWightmanHilbert, inner_wightmanBasisPre]

theorem wightmanHilbert_cauchy_schwarz {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (Ψ Φ : WightmanHilbert WData) :
    ‖⟪Ψ, Φ⟫_ℂ‖ ≤ ‖Ψ‖ * ‖Φ‖ :=
  norm_inner_le_norm Ψ Φ

lemma completion_coe_eq_of_inner_eq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E}
    (hxy : ⟪x, y⟫_ℂ = ⟪x, x⟫_ℂ) (hyx : ⟪y, x⟫_ℂ = ⟪x, x⟫_ℂ)
    (hyy : ⟪y, y⟫_ℂ = ⟪x, x⟫_ℂ) :
    (UniformSpace.Completion.toComplL : E →L[ℂ] UniformSpace.Completion E) x =
      (UniformSpace.Completion.toComplL : E →L[ℂ] UniformSpace.Completion E) y := by
  have h_norm :
      ‖(UniformSpace.Completion.toComplL : E →L[ℂ] UniformSpace.Completion E) (x - y)‖ =
        ‖x - y‖ :=
    UniformSpace.Completion.norm_coe (x - y)
  rw [← sub_eq_zero, ← norm_eq_zero, ← map_sub, h_norm,
      norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
      hxy, hyx, hyy, sub_self, map_zero, Real.sqrt_zero]

theorem wightmanKernel_eq_vladimirovKernel_mul_integral
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {W : WightmanFamily ι} (hspec : ZeroMomentumSpectrumCondition W)
    (A B : WightmanConfig ι) :
    wightmanKernel S W A B =
      star (∫ y : Fin A.1 → Fin 4 → ℝ, A.2.2.val y) *
        (∫ z : Fin B.1 → Fin 4 → ℝ, B.2.2.val z) *
        vladimirovKernel S W A.1 B.1 A.2.1 B.2.1 := by
  rcases A with ⟨j, α, f⟩
  rcases B with ⟨k, α', g⟩
  unfold wightmanKernel vladimirovKernel osConcatIdx
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [W_n_eq_vladimirov_H_zero_mul_integral hspec (j + k)
      (Fin.append (β ∘ Fin.rev) α') (wightmanConcatSchwartz j k f g),
      integral_wightmanConcatSchwartz]
  ring

theorem wightmanKernel_eq_osKernel_mul_integral
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {𝒮 : SchwingerFamily ι} {W : WightmanFamily ι} (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = vladimirovSchwinger W n α x)
    (A B : WightmanConfig ι) :
    wightmanKernel S W A B =
      star (∫ y : Fin A.1 → Fin 4 → ℝ, A.2.2.val y) *
        (∫ z : Fin B.1 → Fin 4 → ℝ, B.2.2.val z) *
        osKernel S 𝒮 (osIndexedBaseConfig A.1 A.2.1) (osIndexedBaseConfig B.1 B.2.1) := by
  rw [wightmanKernel_eq_vladimirovKernel_mul_integral S hspec A B,
      osKernel_eq_vladimirovKernel_of_schwinger_eq S hspec h_schw]
  rfl

noncomputable def osConfigToWightmanConfig (A : OSConfig ι) : WightmanConfig ι :=
  wightmanBaseConfig A.1 A.2.1

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigToWightmanConfig_fst (A : OSConfig ι) :
    (osConfigToWightmanConfig A).1 = A.1 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigToWightmanConfig_snd_fst (A : OSConfig ι) :
    (osConfigToWightmanConfig A).2.1 = A.2.1 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma integral_osConfigToWightmanConfig (A : OSConfig ι) :
    (∫ y : Fin (osConfigToWightmanConfig A).1 → Fin 4 → ℝ,
      (osConfigToWightmanConfig A).2.2.val y) = 1 :=
  integral_momentumWavepacketSchwartz_zero A.1

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigToWightmanConfig_osVacuumConfig :
    osConfigToWightmanConfig (osVacuumConfig ι) = wightmanVacuumConfig ι := rfl

theorem wightmanKernel_osConfigToWightmanConfig_eq_osKernel
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {𝒮 : SchwingerFamily ι} {W : WightmanFamily ι} (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = vladimirovSchwinger W n α x)
    (A B : OSConfig ι) :
    wightmanKernel S W (osConfigToWightmanConfig A) (osConfigToWightmanConfig B) =
      osKernel S 𝒮 A B := by
  rw [wightmanKernel_eq_vladimirovKernel_mul_integral S hspec,
      osKernel_eq_vladimirovKernel_of_schwinger_eq S hspec h_schw,
      integral_osConfigToWightmanConfig, integral_osConfigToWightmanConfig,
      star_one, mul_one, one_mul]
  rfl

theorem wightmanKernelHermiticity_of_osData
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    WightmanKernelHermiticity S W := by
  intro A B
  rw [wightmanKernel_eq_osKernel_mul_integral S hspec h_schw B A,
      wightmanKernel_eq_osKernel_mul_integral S hspec h_schw A B,
      star_mul', star_mul', star_star,
      osKernel_conj_symm S D.𝒮 D.hermiticity
        (osIndexedBaseConfig A.1 A.2.1) (osIndexedBaseConfig B.1 B.2.1)]
  ring

noncomputable def wightmanToOSPreVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Ψ : WightmanConfig ι →₀ ℂ) :
    OSPreHilbertSpace D :=
  Ψ.sum fun A cA =>
    (cA * ∫ y : Fin A.1 → Fin 4 → ℝ, A.2.2.val y) •
      osBasisPre D (osIndexedBaseConfig A.1 A.2.1)

theorem inner_wightmanToOSPreVec_eq_wightmanPreInner
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (Ψ Φ : WightmanConfig ι →₀ ℂ) :
    ⟪wightmanToOSPreVec D Ψ, wightmanToOSPreVec D Φ⟫_ℂ =
      wightmanPreInner S W Ψ Φ := by
  unfold wightmanToOSPreVec wightmanPreInner Finsupp.sum
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  dsimp only
  rw [inner_smul_left, inner_smul_right, inner_osBasisPre,
      wightmanKernel_eq_osKernel_mul_integral S hspec h_schw A B,
      ← Complex.star_def, star_mul']
  ring

theorem wightmanKernelPositive_of_osData
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    WightmanKernelPositive S W := by
  intro Ψ
  rw [← inner_wightmanToOSPreVec_eq_wightmanPreInner D hspec h_schw Ψ Ψ]
  exact D.positivity (wightmanToOSPreVec D Ψ).toFinsupp

noncomputable def wightmanPositiveDataOfOSData
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    WightmanPositiveData R S where
  W := W
  hermiticity := wightmanKernelHermiticity_of_osData D hspec h_schw
  positivity := wightmanKernelPositive_of_osData D hspec h_schw

@[simp]
lemma wightmanPositiveDataOfOSData_W
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    (wightmanPositiveDataOfOSData D W hspec h_schw).W = W := rfl

noncomputable def osToWightmanPreLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    OSPreHilbertSpace D →ₗ[ℂ]
      WightmanPreHilbertSpace (wightmanPositiveDataOfOSData D W hspec h_schw) :=
  (Finsupp.lsum ℂ (fun A =>
    LinearMap.toSpanSingleton ℂ
      (WightmanPreHilbertSpace (wightmanPositiveDataOfOSData D W hspec h_schw))
      (wightmanBasisPre (wightmanPositiveDataOfOSData D W hspec h_schw)
        (osConfigToWightmanConfig A)))).comp
    (OSPreHilbertSpace.equivFinsupp D).toLinearMap

@[simp]
lemma osToWightmanPreLM_osBasisPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (A : OSConfig ι) :
    osToWightmanPreLM D W hspec h_schw (osBasisPre D A) =
      wightmanBasisPre (wightmanPositiveDataOfOSData D W hspec h_schw)
        (osConfigToWightmanConfig A) := by
  dsimp [osToWightmanPreLM, osBasisPre, OSPreHilbertSpace.equivFinsupp]
  simp

theorem inner_osToWightmanPreLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (Ψ Φ : OSPreHilbertSpace D) :
    ⟪osToWightmanPreLM D W hspec h_schw Ψ,
      osToWightmanPreLM D W hspec h_schw Φ⟫_ℂ = ⟪Ψ, Φ⟫_ℂ := by
  let L := osToWightmanPreLM D W hspec h_schw
  have hL : ∀ X : OSPreHilbertSpace D,
      L X = ∑ A ∈ X.toFinsupp.support, X.toFinsupp A • L (osBasisPre D A) := by
    intro X
    conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D X]
    rw [map_finsuppSum]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl (fun A _ => L.map_smul _ _)
  have hX : ∀ X : OSPreHilbertSpace D,
      X = ∑ A ∈ X.toFinsupp.support, X.toFinsupp A • osBasisPre D A := by
    intro X
    conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D X]
    rfl
  rw [hL Ψ, hL Φ]
  conv_rhs => rw [hX Ψ, hX Φ]
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [inner_smul_left, inner_smul_left, inner_sum, inner_sum]
  congr 1
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [inner_smul_right, inner_smul_right, osToWightmanPreLM_osBasisPre,
      osToWightmanPreLM_osBasisPre, inner_wightmanBasisPre, inner_osBasisPre,
      wightmanPositiveDataOfOSData_W,
      wightmanKernel_osConfigToWightmanConfig_eq_osKernel S hspec h_schw A B]

theorem norm_osToWightmanPreLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (Ψ : OSPreHilbertSpace D) :
    ‖osToWightmanPreLM D W hspec h_schw Ψ‖ = ‖Ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_osToWightmanPreLM D W hspec h_schw Ψ Ψ]

noncomputable def osToWightmanPreCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    OSPreHilbertSpace D →L[ℂ]
      WightmanPreHilbertSpace (wightmanPositiveDataOfOSData D W hspec h_schw) :=
  (osToWightmanPreLM D W hspec h_schw).mkContinuous 1 (fun Ψ => by
    rw [one_mul, norm_osToWightmanPreLM D W hspec h_schw Ψ])

noncomputable def osToWightmanHilbertCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    OSHilbert D →L[ℂ]
      WightmanHilbert (wightmanPositiveDataOfOSData D W hspec h_schw) :=
  (osToWightmanPreCLM D W hspec h_schw).completion

@[simp]
lemma osToWightmanHilbertCLM_toOSHilbert
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (Ψ : OSPreHilbertSpace D) :
    osToWightmanHilbertCLM D W hspec h_schw (toOSHilbert D Ψ) =
      toWightmanHilbert (wightmanPositiveDataOfOSData D W hspec h_schw)
        (osToWightmanPreLM D W hspec h_schw Ψ) :=
  ContinuousLinearMap.completion_apply_coe (osToWightmanPreCLM D W hspec h_schw) Ψ

@[simp]
lemma osToWightmanHilbertCLM_osBasis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (A : OSConfig ι) :
    osToWightmanHilbertCLM D W hspec h_schw (osBasis D A) =
      wightmanBasis (wightmanPositiveDataOfOSData D W hspec h_schw)
        (osConfigToWightmanConfig A) := by
  dsimp [osBasis, wightmanBasis]
  rw [osToWightmanHilbertCLM_toOSHilbert, osToWightmanPreLM_osBasisPre]

@[simp]
lemma osToWightmanHilbertCLM_osVacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    osToWightmanHilbertCLM D W hspec h_schw (osVacuum D) =
      wightmanVacuum (wightmanPositiveDataOfOSData D W hspec h_schw) :=
  osToWightmanHilbertCLM_osBasis D W hspec h_schw (osVacuumConfig ι)

theorem inner_osToWightmanHilbertCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (x y : OSHilbert D) :
    ⟪osToWightmanHilbertCLM D W hspec h_schw x,
      osToWightmanHilbertCLM D W hspec h_schw y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ Φ =>
    change ⟪osToWightmanHilbertCLM D W hspec h_schw (toOSHilbert D Ψ),
        osToWightmanHilbertCLM D W hspec h_schw (toOSHilbert D Φ)⟫_ℂ =
      ⟪toOSHilbert D Ψ, toOSHilbert D Φ⟫_ℂ
    rw [osToWightmanHilbertCLM_toOSHilbert, osToWightmanHilbertCLM_toOSHilbert,
        inner_toWightmanHilbert, inner_toOSHilbert,
        inner_osToWightmanPreLM D W hspec h_schw Ψ Φ]

theorem norm_osToWightmanHilbertCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (x : OSHilbert D) :
    ‖osToWightmanHilbertCLM D W hspec h_schw x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_osToWightmanHilbertCLM D W hspec h_schw x x]

noncomputable def wightmanToOSPreLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    WightmanPreHilbertSpace (wightmanPositiveDataOfOSData D W hspec h_schw) →ₗ[ℂ]
      OSPreHilbertSpace D :=
  (Finsupp.lsum ℂ (fun A =>
    LinearMap.toSpanSingleton ℂ (OSPreHilbertSpace D)
      ((∫ y : Fin A.1 → Fin 4 → ℝ, A.2.2.val y) •
        osBasisPre D (osIndexedBaseConfig A.1 A.2.1)))).comp
    (WightmanPreHilbertSpace.equivFinsupp
      (wightmanPositiveDataOfOSData D W hspec h_schw)).toLinearMap

@[simp]
lemma wightmanToOSPreLM_wightmanBasisPre
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (A : WightmanConfig ι) :
    wightmanToOSPreLM D W hspec h_schw
      (wightmanBasisPre (wightmanPositiveDataOfOSData D W hspec h_schw) A) =
      (∫ y : Fin A.1 → Fin 4 → ℝ, A.2.2.val y) •
        osBasisPre D (osIndexedBaseConfig A.1 A.2.1) := by
  dsimp [wightmanToOSPreLM, wightmanBasisPre, WightmanPreHilbertSpace.equivFinsupp]
  simp

theorem inner_wightmanToOSPreLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (Ψ Φ : WightmanPreHilbertSpace (wightmanPositiveDataOfOSData D W hspec h_schw)) :
    ⟪wightmanToOSPreLM D W hspec h_schw Ψ,
      wightmanToOSPreLM D W hspec h_schw Φ⟫_ℂ = ⟪Ψ, Φ⟫_ℂ := by
  let WData := wightmanPositiveDataOfOSData D W hspec h_schw
  let L := wightmanToOSPreLM D W hspec h_schw
  have hL : ∀ X : WightmanPreHilbertSpace WData,
      L X = ∑ A ∈ X.toFinsupp.support, X.toFinsupp A • L (wightmanBasisPre WData A) := by
    intro X
    conv_lhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData X]
    rw [map_finsuppSum]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl (fun A _ => L.map_smul _ _)
  have hX : ∀ X : WightmanPreHilbertSpace WData,
      X = ∑ A ∈ X.toFinsupp.support, X.toFinsupp A • wightmanBasisPre WData A := by
    intro X
    conv_lhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData X]
    rfl
  rw [hL Ψ, hL Φ]
  conv_rhs => rw [hX Ψ, hX Φ]
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [inner_smul_left, inner_smul_left, inner_sum, inner_sum]
  congr 1
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [inner_smul_right, inner_smul_right, wightmanToOSPreLM_wightmanBasisPre,
      wightmanToOSPreLM_wightmanBasisPre, inner_smul_left, inner_smul_right,
      inner_osBasisPre, inner_wightmanBasisPre, wightmanPositiveDataOfOSData_W,
      wightmanKernel_eq_osKernel_mul_integral S hspec h_schw A B, ← Complex.star_def]
  ring

theorem norm_wightmanToOSPreLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (Ψ : WightmanPreHilbertSpace (wightmanPositiveDataOfOSData D W hspec h_schw)) :
    ‖wightmanToOSPreLM D W hspec h_schw Ψ‖ = ‖Ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_wightmanToOSPreLM D W hspec h_schw Ψ Ψ]

noncomputable def wightmanToOSPreCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    WightmanPreHilbertSpace (wightmanPositiveDataOfOSData D W hspec h_schw) →L[ℂ]
      OSPreHilbertSpace D :=
  (wightmanToOSPreLM D W hspec h_schw).mkContinuous 1 (fun Ψ => by
    rw [one_mul, norm_wightmanToOSPreLM D W hspec h_schw Ψ])

noncomputable def wightmanToOSHilbertCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    WightmanHilbert (wightmanPositiveDataOfOSData D W hspec h_schw) →L[ℂ]
      OSHilbert D :=
  (wightmanToOSPreCLM D W hspec h_schw).completion

@[simp]
lemma wightmanToOSHilbertCLM_toWightmanHilbert
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (Ψ : WightmanPreHilbertSpace (wightmanPositiveDataOfOSData D W hspec h_schw)) :
    wightmanToOSHilbertCLM D W hspec h_schw
      (toWightmanHilbert (wightmanPositiveDataOfOSData D W hspec h_schw) Ψ) =
      toOSHilbert D (wightmanToOSPreLM D W hspec h_schw Ψ) :=
  ContinuousLinearMap.completion_apply_coe (wightmanToOSPreCLM D W hspec h_schw) Ψ

@[simp]
lemma wightmanToOSHilbertCLM_wightmanBasis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (A : WightmanConfig ι) :
    wightmanToOSHilbertCLM D W hspec h_schw
      (wightmanBasis (wightmanPositiveDataOfOSData D W hspec h_schw) A) =
      (∫ y : Fin A.1 → Fin 4 → ℝ, A.2.2.val y) •
        osBasis D (osIndexedBaseConfig A.1 A.2.1) := by
  dsimp [wightmanBasis, osBasis]
  rw [wightmanToOSHilbertCLM_toWightmanHilbert, wightmanToOSPreLM_wightmanBasisPre,
      (toOSHilbert D).map_smul]

@[simp]
lemma wightmanToOSHilbertCLM_wightmanVacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    wightmanToOSHilbertCLM D W hspec h_schw
      (wightmanVacuum (wightmanPositiveDataOfOSData D W hspec h_schw)) =
      osVacuum D := by
  unfold wightmanVacuum wightmanVacuumPre
  rw [← wightmanBasis, wightmanToOSHilbertCLM_wightmanBasis,
      integral_wightmanVacuumConfig, one_smul]
  rfl

theorem osBasis_eq_osIndexedBaseConfig_of_vladimirov
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (A : OSConfig ι) :
    osBasis D A = osBasis D (osIndexedBaseConfig A.1 A.2.1) := by
  refine completion_coe_eq_of_inner_eq ?_ ?_ ?_
  · rw [inner_osBasisPre, inner_osBasisPre,
        osKernel_eq_vladimirovKernel_of_schwinger_eq S hspec h_schw,
        osKernel_eq_vladimirovKernel_of_schwinger_eq S hspec h_schw]
    rfl
  · rw [inner_osBasisPre, inner_osBasisPre,
        osKernel_eq_vladimirovKernel_of_schwinger_eq S hspec h_schw,
        osKernel_eq_vladimirovKernel_of_schwinger_eq S hspec h_schw]
    rfl
  · rw [inner_osBasisPre, inner_osBasisPre,
        osKernel_eq_vladimirovKernel_of_schwinger_eq S hspec h_schw,
        osKernel_eq_vladimirovKernel_of_schwinger_eq S hspec h_schw]
    rfl

theorem wightmanBasis_eq_integral_smul_wightmanBaseConfig
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (A : WightmanConfig ι) :
    wightmanBasis (wightmanPositiveDataOfOSData D W hspec h_schw) A =
      (∫ y : Fin A.1 → Fin 4 → ℝ, A.2.2.val y) •
        wightmanBasis (wightmanPositiveDataOfOSData D W hspec h_schw)
          (wightmanBaseConfig A.1 A.2.1) := by
  let WData := wightmanPositiveDataOfOSData D W hspec h_schw
  have h_eq :
      toWightmanHilbert WData (wightmanBasisPre WData A) =
        toWightmanHilbert WData
          ((∫ y : Fin A.1 → Fin 4 → ℝ, A.2.2.val y) •
            wightmanBasisPre WData (wightmanBaseConfig A.1 A.2.1)) := by
    refine completion_coe_eq_of_inner_eq ?_ ?_ ?_
    · rw [inner_smul_right, inner_wightmanBasisPre, inner_wightmanBasisPre,
          wightmanPositiveDataOfOSData_W,
          wightmanKernel_eq_vladimirovKernel_mul_integral S hspec A
            (wightmanBaseConfig A.1 A.2.1),
          wightmanKernel_eq_vladimirovKernel_mul_integral S hspec A A,
          integral_wightmanBaseConfig, mul_one]
      dsimp only [wightmanBaseConfig]
      ring
    · rw [inner_smul_left, inner_wightmanBasisPre, inner_wightmanBasisPre,
          wightmanPositiveDataOfOSData_W,
          wightmanKernel_eq_vladimirovKernel_mul_integral S hspec
            (wightmanBaseConfig A.1 A.2.1) A,
          wightmanKernel_eq_vladimirovKernel_mul_integral S hspec A A,
          ← Complex.star_def, integral_wightmanBaseConfig, star_one, one_mul]
      dsimp only [wightmanBaseConfig]
      ring
    · rw [inner_smul_left, inner_smul_right, inner_wightmanBasisPre, inner_wightmanBasisPre,
          wightmanPositiveDataOfOSData_W,
          wightmanKernel_eq_vladimirovKernel_mul_integral S hspec
            (wightmanBaseConfig A.1 A.2.1) (wightmanBaseConfig A.1 A.2.1),
          wightmanKernel_eq_vladimirovKernel_mul_integral S hspec A A,
          ← Complex.star_def, integral_wightmanBaseConfig, star_one, one_mul, one_mul]
      dsimp only [wightmanBaseConfig]
      ring
  dsimp [wightmanBasis]
  rw [h_eq, (toWightmanHilbert WData).map_smul]

theorem wightmanToOSHilbertCLM_osToWightmanHilbertCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (x : OSHilbert D) :
    wightmanToOSHilbertCLM D W hspec h_schw
      (osToWightmanHilbertCLM D W hspec h_schw x) = x := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change wightmanToOSHilbertCLM D W hspec h_schw
      (osToWightmanHilbertCLM D W hspec h_schw (toOSHilbert D Ψ)) = toOSHilbert D Ψ
    have h_expand : toOSHilbert D Ψ =
        ∑ A ∈ Ψ.toFinsupp.support, Ψ.toFinsupp A • osBasis D A := by
      conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
      rw [map_finsuppSum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl (fun A _ => (toOSHilbert D).map_smul _ _)
    rw [h_expand, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [map_smul, map_smul, osToWightmanHilbertCLM_osBasis,
        wightmanToOSHilbertCLM_wightmanBasis,
        integral_osConfigToWightmanConfig, one_smul]
    dsimp only [osConfigToWightmanConfig, wightmanBaseConfig]
    rw [← osBasis_eq_osIndexedBaseConfig_of_vladimirov D hspec h_schw A]

theorem osToWightmanHilbertCLM_wightmanToOSHilbertCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (y : WightmanHilbert (wightmanPositiveDataOfOSData D W hspec h_schw)) :
    osToWightmanHilbertCLM D W hspec h_schw
      (wightmanToOSHilbertCLM D W hspec h_schw y) = y := by
  let WData := wightmanPositiveDataOfOSData D W hspec h_schw
  induction y using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osToWightmanHilbertCLM D W hspec h_schw
      (wightmanToOSHilbertCLM D W hspec h_schw (toWightmanHilbert WData Ψ)) =
        toWightmanHilbert WData Ψ
    have h_expand : toWightmanHilbert WData Ψ =
        ∑ A ∈ Ψ.toFinsupp.support, Ψ.toFinsupp A • wightmanBasis WData A := by
      conv_lhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ]
      rw [map_finsuppSum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl (fun A _ => (toWightmanHilbert WData).map_smul _ _)
    rw [h_expand, map_sum, map_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [map_smul, map_smul, wightmanToOSHilbertCLM_wightmanBasis, map_smul,
        osToWightmanHilbertCLM_osBasis]
    dsimp [osConfigToWightmanConfig, osIndexedBaseConfig]
    rw [← wightmanBasis_eq_integral_smul_wightmanBaseConfig D W hspec h_schw A]

noncomputable def vladimirovOSWightmanLinearIsometryEquiv
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    OSHilbert D ≃ₗᵢ[ℂ]
      WightmanHilbert (wightmanPositiveDataOfOSData D W hspec h_schw) where
  toFun := osToWightmanHilbertCLM D W hspec h_schw
  map_add' := (osToWightmanHilbertCLM D W hspec h_schw).map_add
  map_smul' := (osToWightmanHilbertCLM D W hspec h_schw).map_smul
  invFun := wightmanToOSHilbertCLM D W hspec h_schw
  left_inv := wightmanToOSHilbertCLM_osToWightmanHilbertCLM D W hspec h_schw
  right_inv := osToWightmanHilbertCLM_wightmanToOSHilbertCLM D W hspec h_schw
  norm_map' := norm_osToWightmanHilbertCLM D W hspec h_schw

@[simp]
theorem vladimirovOSWightmanLinearIsometryEquiv_osVacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    vladimirovOSWightmanLinearIsometryEquiv D W hspec h_schw (osVacuum D) =
      wightmanVacuum (wightmanPositiveDataOfOSData D W hspec h_schw) :=
  osToWightmanHilbertCLM_osVacuum D W hspec h_schw

@[simp]
theorem vladimirovOSWightmanLinearIsometryEquiv_symm_wightmanVacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    (vladimirovOSWightmanLinearIsometryEquiv D W hspec h_schw).symm
      (wightmanVacuum (wightmanPositiveDataOfOSData D W hspec h_schw)) =
      osVacuum D :=
  wightmanToOSHilbertCLM_wightmanVacuum D W hspec h_schw

noncomputable def vacWightmanData (R : HolomorphicLorentzRep ι) (S : StarStructure R) :
    WightmanPositiveData R S :=
  wightmanPositiveDataOfOSData (vacOSData R S) vacW vacZeroMomentumSpectrumCondition
    (fun n α x _ => by rw [vladimirovSchwinger_vacW]; rfl)

noncomputable def vacOSWightmanLinearIsometryEquiv
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) :
    OSHilbert (vacOSData R S) ≃ₗᵢ[ℂ] WightmanHilbert (vacWightmanData R S) :=
  vladimirovOSWightmanLinearIsometryEquiv (vacOSData R S) vacW vacZeroMomentumSpectrumCondition
    (fun n α x _ => by rw [vladimirovSchwinger_vacW]; rfl)

@[simp]
theorem vacOSWightmanLinearIsometryEquiv_osVacuum
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) :
    vacOSWightmanLinearIsometryEquiv R S (osVacuum (vacOSData R S)) =
      wightmanVacuum (vacWightmanData R S) :=
  vladimirovOSWightmanLinearIsometryEquiv_osVacuum (vacOSData R S) vacW
    vacZeroMomentumSpectrumCondition
    (fun n α x _ => by rw [vladimirovSchwinger_vacW]; rfl)

noncomputable def z2FreeWightmanData :
    WightmanPositiveData trivialRep trivialStarStructure :=
  wightmanPositiveDataOfOSData z2FreeOSData z2FreeW
    (momentZeroMomentumSpectrumCondition z2FreeCoeff)
    (fun n α x _ => by
      change z2FreeS n α x = vladimirovSchwinger (momentW z2FreeCoeff) n α x
      rw [vladimirovSchwinger_momentW]
      rfl)

noncomputable def z2FreeOSWightmanLinearIsometryEquiv :
    OSHilbert z2FreeOSData ≃ₗᵢ[ℂ] WightmanHilbert z2FreeWightmanData :=
  vladimirovOSWightmanLinearIsometryEquiv z2FreeOSData z2FreeW
    (momentZeroMomentumSpectrumCondition z2FreeCoeff)
    (fun n α x _ => by
      change z2FreeS n α x = vladimirovSchwinger (momentW z2FreeCoeff) n α x
      rw [vladimirovSchwinger_momentW]
      rfl)

noncomputable def fourMomentumEvenWightmanTerm (q : Fin 4 → ℝ)
    (A : WightmanConfig Unit) : ℂ :=
  if A.1 % 2 = 0 then
    minkowskiFourier A.2.2.val (alternatingMomentum A.1 q)
  else 0

noncomputable def fourMomentumOddWightmanTerm (q : Fin 4 → ℝ)
    (A : WightmanConfig Unit) : ℂ :=
  if A.1 % 2 = 1 then
    minkowskiFourier A.2.2.val (-alternatingMomentum A.1 q)
  else 0

theorem wightmanKernel_fourMomentumW_eq (q : Fin 4 → ℝ)
    (A B : WightmanConfig Unit) :
    wightmanKernel trivialStarStructure (fourMomentumW q) A B =
      star (fourMomentumEvenWightmanTerm q A) * fourMomentumEvenWightmanTerm q B +
        star (fourMomentumOddWightmanTerm q A) * fourMomentumOddWightmanTerm q B := by
  rcases A with ⟨j, α, f⟩
  rcases B with ⟨k, α', g⟩
  unfold wightmanKernel fourMomentumEvenWightmanTerm fourMomentumOddWightmanTerm
  simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
    Finset.prod_const_one, one_mul]
  rw [fourMomentumW_apply_split_rev_mul q j k f.val g.val
      (wightmanConcatSchwartz j k f g) (fun _ => rfl)]
  by_cases hj0 : j % 2 = 0 <;> by_cases hk0 : k % 2 = 0
  · simp [hj0, hk0]
  · simp [hj0, hk0]
  · simp [hj0, hk0]
  · have hj1 : j % 2 = 1 := by omega
    have hk1 : k % 2 = 1 := by omega
    simp [hj1, hk1]

theorem fourMomentumWightmanHermiticity (q : Fin 4 → ℝ) :
    WightmanKernelHermiticity trivialStarStructure (fourMomentumW q) := by
  intro A B
  rw [wightmanKernel_fourMomentumW_eq, wightmanKernel_fourMomentumW_eq,
      star_add, star_mul', star_mul', star_star, star_star]
  ring

theorem fourMomentumWightmanPositive (q : Fin 4 → ℝ) :
    WightmanKernelPositive trivialStarStructure (fourMomentumW q) := by
  intro Ψ
  unfold wightmanPreInner Finsupp.sum
  simp_rw [wightmanKernel_fourMomentumW_eq]
  let f_even : WightmanConfig Unit → ℂ := fun A =>
    Ψ A * fourMomentumEvenWightmanTerm q A
  let f_odd : WightmanConfig Unit → ℂ := fun A =>
    Ψ A * fourMomentumOddWightmanTerm q A
  have h_split : ∀ A B : WightmanConfig Unit,
      star (Ψ A) * Ψ B *
        (star (fourMomentumEvenWightmanTerm q A) * fourMomentumEvenWightmanTerm q B +
          star (fourMomentumOddWightmanTerm q A) * fourMomentumOddWightmanTerm q B) =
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

noncomputable def fourMomentumWightmanData (q : Fin 4 → ℝ) :
    WightmanPositiveData trivialRep trivialStarStructure where
  W := fourMomentumW q
  hermiticity := fourMomentumWightmanHermiticity q
  positivity := fourMomentumWightmanPositive q

@[simp]
lemma fourMomentumWightmanData_W (q : Fin 4 → ℝ) :
    (fourMomentumWightmanData q).W = fourMomentumW q := rfl

@[simp]
lemma fourMomentumEvenWightmanTerm_wightmanVacuumConfig (q : Fin 4 → ℝ) :
    fourMomentumEvenWightmanTerm q (wightmanVacuumConfig Unit) = 1 := by
  unfold fourMomentumEvenWightmanTerm wightmanVacuumConfig wightmanBaseConfig
  dsimp only [momentumWavepacketCompactSchwartz_val]
  rw [ite_eq_left rfl, minkowskiFourier_fin0, momentumWavepacketSchwartz_zero_eval_zero]

@[simp]
lemma fourMomentumOddWightmanTerm_wightmanVacuumConfig (q : Fin 4 → ℝ) :
    fourMomentumOddWightmanTerm q (wightmanVacuumConfig Unit) = 0 := by
  unfold fourMomentumOddWightmanTerm wightmanVacuumConfig wightmanBaseConfig
  simp

noncomputable def fourMomentumWightmanOneParticleConfig (q : Fin 4 → ℝ) :
    WightmanConfig Unit :=
  wightmanMomentumConfig 1 default (-alternatingMomentum 1 q)

@[simp]
lemma fourMomentumEvenWightmanTerm_oneParticleConfig (q : Fin 4 → ℝ) :
    fourMomentumEvenWightmanTerm q (fourMomentumWightmanOneParticleConfig q) = 0 := by
  unfold fourMomentumEvenWightmanTerm fourMomentumWightmanOneParticleConfig
    wightmanMomentumConfig
  simp

@[simp]
lemma fourMomentumOddWightmanTerm_oneParticleConfig (q : Fin 4 → ℝ) :
    fourMomentumOddWightmanTerm q (fourMomentumWightmanOneParticleConfig q) = 1 := by
  unfold fourMomentumOddWightmanTerm fourMomentumWightmanOneParticleConfig
    wightmanMomentumConfig
  dsimp only [momentumWavepacketCompactSchwartz_val]
  rw [ite_eq_left rfl, minkowskiFourier_momentumWavepacketSchwartz_self]

noncomputable def fourMomentumWightmanOneParticlePre (q : Fin 4 → ℝ) :
    WightmanPreHilbertSpace (fourMomentumWightmanData q) :=
  wightmanBasisPre (fourMomentumWightmanData q)
    (fourMomentumWightmanOneParticleConfig q)

noncomputable def fourMomentumWightmanOneParticle (q : Fin 4 → ℝ) :
    WightmanHilbert (fourMomentumWightmanData q) :=
  toWightmanHilbert (fourMomentumWightmanData q)
    (fourMomentumWightmanOneParticlePre q)

@[simp]
lemma inner_wightmanBasisPre_fourMomentumWightmanData (q : Fin 4 → ℝ)
    (A B : WightmanConfig Unit) :
    ⟪wightmanBasisPre (fourMomentumWightmanData q) A,
      wightmanBasisPre (fourMomentumWightmanData q) B⟫_ℂ =
      star (fourMomentumEvenWightmanTerm q A) * fourMomentumEvenWightmanTerm q B +
        star (fourMomentumOddWightmanTerm q A) * fourMomentumOddWightmanTerm q B := by
  rw [inner_wightmanBasisPre, fourMomentumWightmanData_W, wightmanKernel_fourMomentumW_eq]

@[simp]
lemma inner_wightmanVacuumPre_fourMomentumWightmanData_wightmanBasisPre
    (q : Fin 4 → ℝ) (A : WightmanConfig Unit) :
    ⟪wightmanVacuumPre (fourMomentumWightmanData q),
      wightmanBasisPre (fourMomentumWightmanData q) A⟫_ℂ =
      fourMomentumEvenWightmanTerm q A := by
  unfold wightmanVacuumPre
  rw [inner_wightmanBasisPre_fourMomentumWightmanData]
  simp

@[simp]
lemma inner_wightmanBasisPre_wightmanVacuumPre_fourMomentumWightmanData
    (q : Fin 4 → ℝ) (A : WightmanConfig Unit) :
    ⟪wightmanBasisPre (fourMomentumWightmanData q) A,
      wightmanVacuumPre (fourMomentumWightmanData q)⟫_ℂ =
      star (fourMomentumEvenWightmanTerm q A) := by
  unfold wightmanVacuumPre
  rw [inner_wightmanBasisPre_fourMomentumWightmanData]
  simp

@[simp]
lemma inner_wightmanVacuumPre_fourMomentumWightmanData_self (q : Fin 4 → ℝ) :
    ⟪wightmanVacuumPre (fourMomentumWightmanData q),
      wightmanVacuumPre (fourMomentumWightmanData q)⟫_ℂ = 1 := by
  change ⟪wightmanVacuumPre (fourMomentumWightmanData q),
    wightmanBasisPre (fourMomentumWightmanData q) (wightmanVacuumConfig Unit)⟫_ℂ = 1
  rw [inner_wightmanVacuumPre_fourMomentumWightmanData_wightmanBasisPre]
  simp

@[simp]
lemma inner_fourMomentumWightmanOneParticlePre_wightmanBasisPre
    (q : Fin 4 → ℝ) (A : WightmanConfig Unit) :
    ⟪fourMomentumWightmanOneParticlePre q,
      wightmanBasisPre (fourMomentumWightmanData q) A⟫_ℂ =
      fourMomentumOddWightmanTerm q A := by
  unfold fourMomentumWightmanOneParticlePre
  rw [inner_wightmanBasisPre_fourMomentumWightmanData]
  simp

@[simp]
lemma inner_wightmanBasisPre_fourMomentumWightmanOneParticlePre
    (q : Fin 4 → ℝ) (A : WightmanConfig Unit) :
    ⟪wightmanBasisPre (fourMomentumWightmanData q) A,
      fourMomentumWightmanOneParticlePre q⟫_ℂ =
      star (fourMomentumOddWightmanTerm q A) := by
  unfold fourMomentumWightmanOneParticlePre
  rw [inner_wightmanBasisPre_fourMomentumWightmanData]
  simp

@[simp]
lemma inner_wightmanVacuumPre_fourMomentumWightmanOneParticlePre (q : Fin 4 → ℝ) :
    ⟪wightmanVacuumPre (fourMomentumWightmanData q),
      fourMomentumWightmanOneParticlePre q⟫_ℂ = 0 := by
  unfold fourMomentumWightmanOneParticlePre
  rw [inner_wightmanVacuumPre_fourMomentumWightmanData_wightmanBasisPre]
  simp

@[simp]
lemma inner_fourMomentumWightmanOneParticlePre_wightmanVacuumPre (q : Fin 4 → ℝ) :
    ⟪fourMomentumWightmanOneParticlePre q,
      wightmanVacuumPre (fourMomentumWightmanData q)⟫_ℂ = 0 := by
  unfold wightmanVacuumPre
  rw [inner_fourMomentumWightmanOneParticlePre_wightmanBasisPre]
  simp

@[simp]
lemma inner_fourMomentumWightmanOneParticlePre_self (q : Fin 4 → ℝ) :
    ⟪fourMomentumWightmanOneParticlePre q,
      fourMomentumWightmanOneParticlePre q⟫_ℂ = 1 := by
  change ⟪fourMomentumWightmanOneParticlePre q,
    wightmanBasisPre (fourMomentumWightmanData q)
      (fourMomentumWightmanOneParticleConfig q)⟫_ℂ = 1
  rw [inner_fourMomentumWightmanOneParticlePre_wightmanBasisPre]
  simp

@[simp]
theorem inner_wightmanVacuum_fourMomentumWightmanData_self (q : Fin 4 → ℝ) :
    ⟪wightmanVacuum (fourMomentumWightmanData q),
      wightmanVacuum (fourMomentumWightmanData q)⟫_ℂ = 1 := by
  dsimp [wightmanVacuum]
  rw [inner_toWightmanHilbert, inner_wightmanVacuumPre_fourMomentumWightmanData_self]

@[simp]
theorem norm_wightmanVacuum_fourMomentumWightmanData (q : Fin 4 → ℝ) :
    ‖wightmanVacuum (fourMomentumWightmanData q)‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_wightmanVacuum_fourMomentumWightmanData_self]
  simp

@[simp]
theorem inner_wightmanVacuum_fourMomentumWightmanData_wightmanBasis
    (q : Fin 4 → ℝ) (A : WightmanConfig Unit) :
    ⟪wightmanVacuum (fourMomentumWightmanData q),
      wightmanBasis (fourMomentumWightmanData q) A⟫_ℂ =
      fourMomentumEvenWightmanTerm q A := by
  dsimp [wightmanVacuum, wightmanBasis]
  rw [inner_toWightmanHilbert, inner_wightmanVacuumPre_fourMomentumWightmanData_wightmanBasisPre]

@[simp]
theorem inner_fourMomentumWightmanOneParticle_wightmanBasis
    (q : Fin 4 → ℝ) (A : WightmanConfig Unit) :
    ⟪fourMomentumWightmanOneParticle q,
      wightmanBasis (fourMomentumWightmanData q) A⟫_ℂ =
      fourMomentumOddWightmanTerm q A := by
  dsimp [fourMomentumWightmanOneParticle, wightmanBasis]
  rw [inner_toWightmanHilbert, inner_fourMomentumWightmanOneParticlePre_wightmanBasisPre]

@[simp]
theorem inner_wightmanVacuum_fourMomentumWightmanOneParticle (q : Fin 4 → ℝ) :
    ⟪wightmanVacuum (fourMomentumWightmanData q),
      fourMomentumWightmanOneParticle q⟫_ℂ = 0 := by
  dsimp [wightmanVacuum, fourMomentumWightmanOneParticle]
  rw [inner_toWightmanHilbert, inner_wightmanVacuumPre_fourMomentumWightmanOneParticlePre]

@[simp]
theorem inner_fourMomentumWightmanOneParticle_wightmanVacuum (q : Fin 4 → ℝ) :
    ⟪fourMomentumWightmanOneParticle q,
      wightmanVacuum (fourMomentumWightmanData q)⟫_ℂ = 0 := by
  dsimp [wightmanVacuum, fourMomentumWightmanOneParticle]
  rw [inner_toWightmanHilbert, inner_fourMomentumWightmanOneParticlePre_wightmanVacuumPre]

@[simp]
theorem inner_fourMomentumWightmanOneParticle_self (q : Fin 4 → ℝ) :
    ⟪fourMomentumWightmanOneParticle q,
      fourMomentumWightmanOneParticle q⟫_ℂ = 1 := by
  dsimp [fourMomentumWightmanOneParticle]
  rw [inner_toWightmanHilbert, inner_fourMomentumWightmanOneParticlePre_self]

@[simp]
theorem norm_fourMomentumWightmanOneParticle (q : Fin 4 → ℝ) :
    ‖fourMomentumWightmanOneParticle q‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_fourMomentumWightmanOneParticle_self]
  simp

theorem wightmanBasis_fourMomentumWightmanData_eq (q : Fin 4 → ℝ)
    (A : WightmanConfig Unit) :
    wightmanBasis (fourMomentumWightmanData q) A =
      fourMomentumEvenWightmanTerm q A • wightmanVacuum (fourMomentumWightmanData q) +
        fourMomentumOddWightmanTerm q A • fourMomentumWightmanOneParticle q := by
  let WData := fourMomentumWightmanData q
  have h_eq : toWightmanHilbert WData (wightmanBasisPre WData A) =
      toWightmanHilbert WData
        (fourMomentumEvenWightmanTerm q A • wightmanVacuumPre WData +
          fourMomentumOddWightmanTerm q A • fourMomentumWightmanOneParticlePre q) := by
    refine completion_coe_eq_of_inner_eq ?_ ?_ ?_
    · rw [inner_add_right, inner_smul_right, inner_smul_right,
          inner_wightmanBasisPre_wightmanVacuumPre_fourMomentumWightmanData,
          inner_wightmanBasisPre_fourMomentumWightmanOneParticlePre,
          inner_wightmanBasisPre_fourMomentumWightmanData,
          mul_comm (fourMomentumEvenWightmanTerm q A),
          mul_comm (fourMomentumOddWightmanTerm q A)]
    · rw [inner_add_left, inner_smul_left, inner_smul_left,
          inner_wightmanVacuumPre_fourMomentumWightmanData_wightmanBasisPre,
          inner_fourMomentumWightmanOneParticlePre_wightmanBasisPre,
          inner_wightmanBasisPre_fourMomentumWightmanData, ← Complex.star_def]
    · rw [inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_wightmanVacuumPre_fourMomentumWightmanData_self,
          inner_wightmanVacuumPre_fourMomentumWightmanOneParticlePre,
          inner_fourMomentumWightmanOneParticlePre_wightmanVacuumPre,
          inner_fourMomentumWightmanOneParticlePre_self,
          inner_wightmanBasisPre_fourMomentumWightmanData, ← Complex.star_def]
      simp only [mul_one, mul_zero, add_zero, zero_add]
  dsimp [wightmanBasis, wightmanVacuum, fourMomentumWightmanOneParticle] at h_eq ⊢
  rw [h_eq, map_add, (toWightmanHilbert WData).map_smul,
      (toWightmanHilbert WData).map_smul]

theorem fourMomentumWightmanHilbert_eq_vacuum_add_oneParticle (q : Fin 4 → ℝ)
    (Φ : WightmanHilbert (fourMomentumWightmanData q)) :
    Φ = ⟪wightmanVacuum (fourMomentumWightmanData q), Φ⟫_ℂ •
          wightmanVacuum (fourMomentumWightmanData q) +
        ⟪fourMomentumWightmanOneParticle q, Φ⟫_ℂ •
          fourMomentumWightmanOneParticle q := by
  have h_basis : ∀ A : WightmanConfig Unit,
      wightmanBasis (fourMomentumWightmanData q) A =
        ⟪wightmanVacuum (fourMomentumWightmanData q),
          wightmanBasis (fourMomentumWightmanData q) A⟫_ℂ •
          wightmanVacuum (fourMomentumWightmanData q) +
        ⟪fourMomentumWightmanOneParticle q,
          wightmanBasis (fourMomentumWightmanData q) A⟫_ℂ •
          fourMomentumWightmanOneParticle q := by
    intro A
    rw [inner_wightmanVacuum_fourMomentumWightmanData_wightmanBasis,
        inner_fourMomentumWightmanOneParticle_wightmanBasis]
    exact wightmanBasis_fourMomentumWightmanData_eq q A
  induction Φ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    let WData := fourMomentumWightmanData q
    change toWightmanHilbert WData Ψ =
      ⟪wightmanVacuum WData, toWightmanHilbert WData Ψ⟫_ℂ • wightmanVacuum WData +
      ⟪fourMomentumWightmanOneParticle q, toWightmanHilbert WData Ψ⟫_ℂ •
        fourMomentumWightmanOneParticle q
    have h_expand : toWightmanHilbert WData Ψ =
        ∑ A ∈ Ψ.toFinsupp.support, Ψ.toFinsupp A • wightmanBasis WData A := by
      conv_lhs => rw [wightmanPreHilbert_eq_finsupp_sum_wightmanBasisPre WData Ψ]
      rw [map_finsuppSum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl (fun A _ => (toWightmanHilbert WData).map_smul _ _)
    rw [h_expand, inner_sum, inner_sum, Finset.sum_smul, Finset.sum_smul,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [inner_smul_right, inner_smul_right, mul_smul, mul_smul, ← smul_add, ← h_basis A]

@[simp]
lemma orthogonalTwoLinearIsometryEquiv_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e₀ e₁ : H)
    (h00 : ⟪e₀, e₀⟫_ℂ = 1) (h01 : ⟪e₀, e₁⟫_ℂ = 0)
    (h10 : ⟪e₁, e₀⟫_ℂ = 0) (h11 : ⟪e₁, e₁⟫_ℂ = 1)
    (hn0 : ‖e₀‖ = 1) (hn1 : ‖e₁‖ = 1)
    (h_span : ∀ Φ : H, Φ = ⟪e₀, Φ⟫_ℂ • e₀ + ⟪e₁, Φ⟫_ℂ • e₁) (Φ : H) :
    orthogonalTwoLinearIsometryEquiv e₀ e₁ h00 h01 h10 h11 hn0 hn1 h_span Φ =
      WithLp.toLp 2 ![⟪e₀, Φ⟫_ℂ, ⟪e₁, Φ⟫_ℂ] := rfl

@[simp]
lemma orthogonalTwoLinearIsometryEquiv_symm_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e₀ e₁ : H)
    (h00 : ⟪e₀, e₀⟫_ℂ = 1) (h01 : ⟪e₀, e₁⟫_ℂ = 0)
    (h10 : ⟪e₁, e₀⟫_ℂ = 0) (h11 : ⟪e₁, e₁⟫_ℂ = 1)
    (hn0 : ‖e₀‖ = 1) (hn1 : ‖e₁‖ = 1)
    (h_span : ∀ Φ : H, Φ = ⟪e₀, Φ⟫_ℂ • e₀ + ⟪e₁, Φ⟫_ℂ • e₁)
    (v : EuclideanSpace ℂ (Fin 2)) :
    (orthogonalTwoLinearIsometryEquiv e₀ e₁ h00 h01 h10 h11 hn0 hn1 h_span).symm v =
      v.ofLp 0 • e₀ + v.ofLp 1 • e₁ := rfl

noncomputable def fourMomentumWightmanHilbertLinearIsometryEquiv (q : Fin 4 → ℝ) :
    WightmanHilbert (fourMomentumWightmanData q) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  orthogonalTwoLinearIsometryEquiv
    (wightmanVacuum (fourMomentumWightmanData q))
    (fourMomentumWightmanOneParticle q)
    (inner_wightmanVacuum_fourMomentumWightmanData_self q)
    (inner_wightmanVacuum_fourMomentumWightmanOneParticle q)
    (inner_fourMomentumWightmanOneParticle_wightmanVacuum q)
    (inner_fourMomentumWightmanOneParticle_self q)
    (norm_wightmanVacuum_fourMomentumWightmanData q)
    (norm_fourMomentumWightmanOneParticle q)
    (fourMomentumWightmanHilbert_eq_vacuum_add_oneParticle q)

noncomputable def fourMomentumOSWightmanLinearIsometryEquiv (q : Fin 4 → ℝ) :
    OSHilbert (fourMomentumOSData q) ≃ₗᵢ[ℂ]
      WightmanHilbert (fourMomentumWightmanData q) :=
  (fourMomentumHilbertLinearIsometryEquiv q).trans
    (fourMomentumWightmanHilbertLinearIsometryEquiv q).symm

@[simp]
theorem fourMomentumOSWightmanLinearIsometryEquiv_osVacuum (q : Fin 4 → ℝ) :
    fourMomentumOSWightmanLinearIsometryEquiv q (osVacuum (fourMomentumOSData q)) =
      wightmanVacuum (fourMomentumWightmanData q) := by
  dsimp [fourMomentumOSWightmanLinearIsometryEquiv,
    fourMomentumHilbertLinearIsometryEquiv,
    fourMomentumWightmanHilbertLinearIsometryEquiv]
  simp

@[simp]
theorem fourMomentumOSWightmanLinearIsometryEquiv_oneParticle (q : Fin 4 → ℝ) :
    fourMomentumOSWightmanLinearIsometryEquiv q (fourMomentumOneParticle q) =
      fourMomentumWightmanOneParticle q := by
  dsimp [fourMomentumOSWightmanLinearIsometryEquiv,
    fourMomentumHilbertLinearIsometryEquiv,
    fourMomentumWightmanHilbertLinearIsometryEquiv]
  simp

@[simp]
theorem fourMomentumOSWightmanLinearIsometryEquiv_symm_wightmanVacuum (q : Fin 4 → ℝ) :
    (fourMomentumOSWightmanLinearIsometryEquiv q).symm
      (wightmanVacuum (fourMomentumWightmanData q)) =
      osVacuum (fourMomentumOSData q) := by
  dsimp [fourMomentumOSWightmanLinearIsometryEquiv,
    fourMomentumHilbertLinearIsometryEquiv,
    fourMomentumWightmanHilbertLinearIsometryEquiv]
  simp

@[simp]
theorem fourMomentumOSWightmanLinearIsometryEquiv_symm_oneParticle (q : Fin 4 → ℝ) :
    (fourMomentumOSWightmanLinearIsometryEquiv q).symm
      (fourMomentumWightmanOneParticle q) =
      fourMomentumOneParticle q := by
  dsimp [fourMomentumOSWightmanLinearIsometryEquiv,
    fourMomentumHilbertLinearIsometryEquiv,
    fourMomentumWightmanHilbertLinearIsometryEquiv]
  simp

theorem fourMomentumOSWightmanLinearIsometryEquiv_osBasis
    (q : Fin 4 → ℝ) (A : OSConfig Unit) :
    fourMomentumOSWightmanLinearIsometryEquiv q (osBasis (fourMomentumOSData q) A) =
      fourMomentumEvenConfigTerm q A • wightmanVacuum (fourMomentumWightmanData q) +
        fourMomentumOddConfigTerm q A • fourMomentumWightmanOneParticle q := by
  rw [osBasis_fourMomentumOSData_eq, map_add, map_smul, map_smul,
      fourMomentumOSWightmanLinearIsometryEquiv_osVacuum,
      fourMomentumOSWightmanLinearIsometryEquiv_oneParticle]

theorem fourMomentumOSWightmanLinearIsometryEquiv_symm_wightmanBasis
    (q : Fin 4 → ℝ) (A : WightmanConfig Unit) :
    (fourMomentumOSWightmanLinearIsometryEquiv q).symm
      (wightmanBasis (fourMomentumWightmanData q) A) =
      fourMomentumEvenWightmanTerm q A • osVacuum (fourMomentumOSData q) +
        fourMomentumOddWightmanTerm q A • fourMomentumOneParticle q := by
  rw [wightmanBasis_fourMomentumWightmanData_eq, map_add, map_smul, map_smul,
      fourMomentumOSWightmanLinearIsometryEquiv_symm_wightmanVacuum,
      fourMomentumOSWightmanLinearIsometryEquiv_symm_oneParticle]

theorem fourMomentumOSWightman_twoPointTubePropagator_bridge
    {q : Fin 4 → ℝ} (hq0 : 0 ≤ q 0)
    (htrans : OSTranslationInvariant (fourMomentumOSData q).𝒮)
    (α : Fin 2 → Unit) (z : Fin 2 → Fin 4 → ℂ) :
    (fourMomentumOSSpectralDecomposition hq0).twoPointTubePropagator htrans
      ((fourMomentumOSWightmanLinearIsometryEquiv q).symm
        (fourMomentumWightmanOneParticle q))
      ((fourMomentumOSWightmanLinearIsometryEquiv q).symm
        (fourMomentumWightmanOneParticle q))
      0 z =
      fourMomentumH (euclidTimeVec (q 0)) 2 α z := by
  rw [fourMomentumOSWightmanLinearIsometryEquiv_symm_oneParticle]
  exact fourMomentumOSSpectralDecomposition_twoPointTubePropagator_oneParticle_zero_eq_fourMomentumH
    hq0 htrans α z

theorem wightmanKernel_multiMomentumW_eq (m : ℕ) (w : Fin m → ℝ)
    (q : Fin m → Fin 4 → ℝ) (A B : WightmanConfig Unit) :
    wightmanKernel trivialStarStructure (multiMomentumW m w q) A B =
      ∑ r : Fin m, (w r : ℂ) *
        wightmanKernel trivialStarStructure (fourMomentumW (q r)) A B := by
  rcases A with ⟨j, α, f⟩
  rcases B with ⟨k, α', g⟩
  unfold wightmanKernel
  simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
    Finset.prod_const_one, one_mul, multiMomentumW_apply]

theorem wightmanPreInner_multiMomentumW_eq (m : ℕ) (w : Fin m → ℝ)
    (q : Fin m → Fin 4 → ℝ) (Ψ Φ : WightmanConfig Unit →₀ ℂ) :
    wightmanPreInner trivialStarStructure (multiMomentumW m w q) Ψ Φ =
      ∑ r : Fin m, (w r : ℂ) *
        wightmanPreInner trivialStarStructure (fourMomentumW (q r)) Ψ Φ := by
  unfold wightmanPreInner Finsupp.sum
  simp_rw [wightmanKernel_multiMomentumW_eq, Finset.mul_sum]
  rw [sum_sum_sum_fin_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
  ring

theorem multiMomentumWightmanHermiticity (m : ℕ) (w : Fin m → ℝ)
    (q : Fin m → Fin 4 → ℝ) :
    WightmanKernelHermiticity trivialStarStructure (multiMomentumW m w q) := by
  intro A B
  rw [wightmanKernel_multiMomentumW_eq, wightmanKernel_multiMomentumW_eq, star_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, fourMomentumWightmanHermiticity (q r) A B]

theorem multiMomentumWightmanPositive {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ r : Fin m, 0 ≤ w r) (q : Fin m → Fin 4 → ℝ) :
    WightmanKernelPositive trivialStarStructure (multiMomentumW m w q) := by
  intro Ψ
  rw [wightmanPreInner_multiMomentumW_eq, Complex.re_sum]
  refine Finset.sum_nonneg (fun r _ => ?_)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hw r) (fourMomentumWightmanPositive (q r) Ψ)

noncomputable def multiMomentumWightmanData {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ r : Fin m, 0 ≤ w r) (q : Fin m → Fin 4 → ℝ) :
    WightmanPositiveData trivialRep trivialStarStructure where
  W := multiMomentumW m w q
  hermiticity := multiMomentumWightmanHermiticity m w q
  positivity := multiMomentumWightmanPositive hw q

@[simp]
lemma multiMomentumWightmanData_W {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ r : Fin m, 0 ≤ w r) (q : Fin m → Fin 4 → ℝ) :
    (multiMomentumWightmanData hw q).W = multiMomentumW m w q := rfl

def wightmanConfigToUnit (A : WightmanConfig ι) : WightmanConfig Unit :=
  ⟨A.1, (default, A.2.2)⟩

theorem wightmanKernel_vectorMomentumW_eq (e q : Fin 4 → ℝ)
    (A B : WightmanConfig (Fin 4)) :
    wightmanKernel stdStarStructure (vectorMomentumW e q) A B =
      star (vectorPolarizationFactor e A.1 A.2.1) *
        vectorPolarizationFactor e B.1 B.2.1 *
        wightmanKernel trivialStarStructure (fourMomentumW q)
          (wightmanConfigToUnit A) (wightmanConfigToUnit B) := by
  unfold wightmanKernel
  rw [sum_prod_stdStarStructure_C_mul A.1 A.2.1, Fintype.sum_unique]
  have h_triv :
      (∏ i : Fin (wightmanConfigToUnit A).1,
        trivialStarStructure.C ((wightmanConfigToUnit A).2.1 i)
          ((default : Fin A.1 → Unit) i)) =
        1 := Finset.prod_eq_one (fun _ _ => rfl)
  rw [h_triv, one_mul]
  change vectorPolarizationFactor e (A.1 + B.1) (osConcatIdx A.1 B.1 A.2.1 B.2.1) *
      fourMomentumW q (A.1 + B.1) default
        (wightmanConcatSchwartz A.1 B.1 A.2.2 B.2.2) =
    star (vectorPolarizationFactor e A.1 A.2.1) *
      vectorPolarizationFactor e B.1 B.2.1 *
      fourMomentumW q (A.1 + B.1)
        (osConcatIdx A.1 B.1 default (wightmanConfigToUnit B).2.1)
        (wightmanConcatSchwartz A.1 B.1 A.2.2 B.2.2)
  have h_idx :
      osConcatIdx A.1 B.1 (default : Fin A.1 → Unit)
        (wightmanConfigToUnit B).2.1 = default :=
    Subsingleton.elim _ _
  rw [h_idx, vectorPolarizationFactor_osConcatIdx, star_vectorPolarizationFactor, mul_assoc]

theorem vectorMomentumWightmanHermiticity (e q : Fin 4 → ℝ) :
    WightmanKernelHermiticity stdStarStructure (vectorMomentumW e q) := by
  intro A B
  rw [wightmanKernel_vectorMomentumW_eq, wightmanKernel_vectorMomentumW_eq,
      star_mul', star_mul', star_star, star_vectorPolarizationFactor,
      fourMomentumWightmanHermiticity q (wightmanConfigToUnit A) (wightmanConfigToUnit B)]
  ring

theorem vectorMomentumWightmanPositive (e q : Fin 4 → ℝ) :
    WightmanKernelPositive stdStarStructure (vectorMomentumW e q) := by
  intro Ψ
  unfold wightmanPreInner Finsupp.sum
  simp_rw [wightmanKernel_vectorMomentumW_eq, wightmanKernel_fourMomentumW_eq]
  let f_even : WightmanConfig (Fin 4) → ℂ := fun A =>
    Ψ A * vectorPolarizationFactor e A.1 A.2.1 *
      fourMomentumEvenWightmanTerm q (wightmanConfigToUnit A)
  let f_odd : WightmanConfig (Fin 4) → ℂ := fun A =>
    Ψ A * vectorPolarizationFactor e A.1 A.2.1 *
      fourMomentumOddWightmanTerm q (wightmanConfigToUnit A)
  have h_split : ∀ A B : WightmanConfig (Fin 4),
      star (Ψ A) * Ψ B *
        (star (vectorPolarizationFactor e A.1 A.2.1) *
          vectorPolarizationFactor e B.1 B.2.1 *
          (star (fourMomentumEvenWightmanTerm q (wightmanConfigToUnit A)) *
            fourMomentumEvenWightmanTerm q (wightmanConfigToUnit B) +
          star (fourMomentumOddWightmanTerm q (wightmanConfigToUnit A)) *
            fourMomentumOddWightmanTerm q (wightmanConfigToUnit B))) =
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

noncomputable def vectorMomentumWightmanData (e q : Fin 4 → ℝ) :
    WightmanPositiveData stdRep stdStarStructure where
  W := vectorMomentumW e q
  hermiticity := vectorMomentumWightmanHermiticity e q
  positivity := vectorMomentumWightmanPositive e q

@[simp]
lemma vectorMomentumWightmanData_W (e q : Fin 4 → ℝ) :
    (vectorMomentumWightmanData e q).W = vectorMomentumW e q := rfl

theorem phaseC_os_wightman_hilbert_bridge_master
    (q : Fin 4 → ℝ) {E : ℝ} (hE : 0 ≤ E) (e : Fin 4 → ℝ) :
    (fourMomentumOSWightmanLinearIsometryEquiv q
        (osVacuum (fourMomentumOSData q)) =
      wightmanVacuum (fourMomentumWightmanData q)) ∧
    (fourMomentumOSWightmanLinearIsometryEquiv q
        (fourMomentumOneParticle q) =
      fourMomentumWightmanOneParticle q) ∧
    (∀ x y : OSHilbert (fourMomentumOSData q),
      ⟪fourMomentumOSWightmanLinearIsometryEquiv q x,
        fourMomentumOSWightmanLinearIsometryEquiv q y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
    (∀ (α : Fin 2 → Unit) (z : Fin 2 → Fin 4 → ℂ),
      (fourMomentumOSSpectralDecomposition
          (by simpa [euclidTimeVec] using hE)).twoPointTubePropagator
        (fourMomentumOSTranslationInvariant (euclidTimeVec E))
        ((fourMomentumOSWightmanLinearIsometryEquiv (euclidTimeVec E)).symm
          (fourMomentumWightmanOneParticle (euclidTimeVec E)))
        ((fourMomentumOSWightmanLinearIsometryEquiv (euclidTimeVec E)).symm
          (fourMomentumWightmanOneParticle (euclidTimeVec E)))
        0 z =
        fourMomentumH (euclidTimeVec E) 2 α z) ∧
    WightmanKernelHermiticity stdStarStructure (vectorMomentumW e q) ∧
    WightmanKernelPositive stdStarStructure (vectorMomentumW e q) := by
  have hE0 : 0 ≤ euclidTimeVec E 0 := by simpa [euclidTimeVec] using hE
  have h_bridge : ∀ (α : Fin 2 → Unit) (z : Fin 2 → Fin 4 → ℂ),
      (fourMomentumOSSpectralDecomposition hE0).twoPointTubePropagator
        (fourMomentumOSTranslationInvariant (euclidTimeVec E))
        ((fourMomentumOSWightmanLinearIsometryEquiv (euclidTimeVec E)).symm
          (fourMomentumWightmanOneParticle (euclidTimeVec E)))
        ((fourMomentumOSWightmanLinearIsometryEquiv (euclidTimeVec E)).symm
          (fourMomentumWightmanOneParticle (euclidTimeVec E)))
        0 z =
        fourMomentumH (euclidTimeVec E) 2 α z := by
    intro α z
    have h_eq :=
      fourMomentumOSWightman_twoPointTubePropagator_bridge hE0
        (fourMomentumOSTranslationInvariant (euclidTimeVec E)) α z
    have h_vec : euclidTimeVec (euclidTimeVec E 0) = euclidTimeVec E := by
      ext μ
      fin_cases μ <;> simp [euclidTimeVec]
    rwa [h_vec] at h_eq
  exact ⟨fourMomentumOSWightmanLinearIsometryEquiv_osVacuum q,
    fourMomentumOSWightmanLinearIsometryEquiv_oneParticle q,
    fun x y => (fourMomentumOSWightmanLinearIsometryEquiv q).inner_map_map x y,
    h_bridge,
    vectorMomentumWightmanHermiticity e q,
    vectorMomentumWightmanPositive e q⟩

lemma complex_integral_nonneg {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {g : X → ℂ} (_hg : Integrable g ν) (hnn : ∀ x : X, 0 ≤ g x) :
    0 ≤ ∫ x : X, g x ∂ν := by
  have h_int_eq : (∫ x : X, g x ∂ν) = ∫ x : X, ((g x).re : ℂ) ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x =>
      Complex.ext rfl (Complex.nonneg_iff.mp (hnn x)).2.symm))
  rw [h_int_eq, integral_complex_ofReal]
  have h_re_nn : 0 ≤ ∫ x : X, (g x).re ∂ν :=
    integral_nonneg (fun x => (Complex.nonneg_iff.mp (hnn x)).1)
  exact_mod_cast h_re_nn

noncomputable def continuousMomentumMeasureFamily
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    ForwardConeSpectralMeasureFamily Unit where
  A _ := A₀
  instMeas _ := inferInstance
  μ _ := μ
  instSFinite _ := inferInstance
  ρ n _ a := if n % 2 = 0 then (w a : ℂ) else 0
  integrable_ρ n _ := by
    by_cases hn : n % 2 = 0
    · simp only [ite_eq_left hn]
      exact Complex.ofRealCLM.integrable_comp hw_int
    · simp only [ite_eq_right hn]
      exact integrable_zero _ _ _
  p n _ a := if n % 2 = 0 then alternatingMomentum n (q a) else 0
  measurable_p n _ := by
    by_cases hn : n % 2 = 0
    · simp only [ite_eq_left hn]
      refine Measurable.of_eval (fun i => ?_)
      unfold alternatingMomentum
      split_ifs
      · exact hq_meas
      · exact hq_meas.neg
    · simp only [ite_eq_right hn]
      exact measurable_const
  mem_forwardCone n _ a := by
    by_cases hn : n % 2 = 0
    · rw [ite_eq_left hn]
      exact alternatingMomentum_mem_forwardConeSpectralRegion n hn (hq_cone a)
    · rw [ite_eq_right hn]
      exact zero_mem_forwardConeSpectralRegion n

noncomputable def continuousMomentumW
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    WightmanFamily Unit :=
  (continuousMomentumMeasureFamily μ hw_int hq_meas hq_cone).toWightmanFamily

noncomputable def continuousMomentumH
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    ∀ n : ℕ, (Fin n → Unit) → (Fin n → Fin 4 → ℂ) → ℂ :=
  (continuousMomentumMeasureFamily μ hw_int hq_meas hq_cone).H

noncomputable def continuousMomentumTubeExtension
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    TubeExtension (continuousMomentumW μ hw_int hq_meas hq_cone) :=
  (continuousMomentumMeasureFamily μ hw_int hq_meas hq_cone).toTubeExtension

noncomputable def continuousMomentumS
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    SchwingerFamily Unit :=
  (continuousMomentumMeasureFamily μ hw_int hq_meas hq_cone).toSchwingerFamily

@[simp]
theorem continuousMomentumTubeExtension_H
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    (continuousMomentumTubeExtension μ hw_int hq_meas hq_cone).H =
      continuousMomentumH μ hw_int hq_meas hq_cone := rfl

theorem integrable_continuousMomentumW_term
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone)
    (n : ℕ) (α : Fin n → Unit) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    Integrable (fun a : A₀ => (w a : ℂ) * fourMomentumW (q a) n α f) μ := by
  let F := continuousMomentumMeasureFamily μ hw_int hq_meas hq_cone
  have h_int : Integrable (fun a : A₀ => F.ρ n α a * minkowskiFourier f (F.p n α a)) μ :=
    F.integrable_ρ_mul_minkowskiFourier n α f
  refine h_int.congr (Filter.Eventually.of_forall (fun a => ?_))
  dsimp [F, continuousMomentumMeasureFamily]
  rw [fourMomentumW_apply]
  split_ifs <;> simp

theorem continuousMomentumW_apply_eq_integral_fourMomentumW
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone)
    (n : ℕ) (α : Fin n → Unit) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    continuousMomentumW μ hw_int hq_meas hq_cone n α f =
      ∫ a : A₀, (w a : ℂ) * fourMomentumW (q a) n α f ∂μ := by
  unfold continuousMomentumW
  rw [ForwardConeSpectralMeasureFamily.toWightmanFamily_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp [continuousMomentumMeasureFamily]
  rw [fourMomentumW_apply]
  split_ifs <;> simp

theorem integrable_continuousMomentumH_term
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone)
    (n : ℕ) (α : Fin n → Unit) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ closed_forward_tube_n n) :
    Integrable (fun a : A₀ => (w a : ℂ) * fourMomentumH (q a) n α z) μ := by
  let F := continuousMomentumMeasureFamily μ hw_int hq_meas hq_cone
  have h_int : Integrable (fun a : A₀ => F.ρ n α a * vladimirov_kernel n z (F.p n α a)) μ :=
    F.integrable_ρ_mul_kernel_of_closed_forward_tube n α hz
  refine h_int.congr (Filter.Eventually.of_forall (fun a => ?_))
  dsimp [F, continuousMomentumMeasureFamily]
  unfold fourMomentumH
  split_ifs <;> simp

theorem continuousMomentumH_eq_integral_fourMomentumH
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone)
    (n : ℕ) (α : Fin n → Unit) (z : Fin n → Fin 4 → ℂ) :
    continuousMomentumH μ hw_int hq_meas hq_cone n α z =
      ∫ a : A₀, (w a : ℂ) * fourMomentumH (q a) n α z ∂μ := by
  unfold continuousMomentumH ForwardConeSpectralMeasureFamily.H
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp [continuousMomentumMeasureFamily]
  unfold fourMomentumH
  split_ifs <;> simp

theorem continuousMomentumS_apply_eq_integral_fourMomentumS
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone)
    (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ) :
    continuousMomentumS μ hw_int hq_meas hq_cone n α x =
      ∫ a : A₀, (w a : ℂ) * fourMomentumS (q a) n α x ∂μ :=
  continuousMomentumH_eq_integral_fourMomentumH μ hw_int hq_meas hq_cone n α
    (wickEmbedN n x)

@[simp]
theorem continuousMomentumH_zero
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone)
    (α : Fin 0 → Unit) (z : Fin 0 → Fin 4 → ℂ) :
    continuousMomentumH μ hw_int hq_meas hq_cone 0 α z =
      ((∫ a : A₀, w a ∂μ : ℝ) : ℂ) := by
  rw [continuousMomentumH_eq_integral_fourMomentumH]
  simp [integral_complex_ofReal]

@[simp]
theorem continuousMomentumS_zero
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone)
    (α : Fin 0 → Unit) (x : Fin 0 → Fin 4 → ℝ) :
    continuousMomentumS μ hw_int hq_meas hq_cone 0 α x =
      ((∫ a : A₀, w a ∂μ : ℝ) : ℂ) :=
  continuousMomentumH_zero μ hw_int hq_meas hq_cone α (wickEmbedN 0 x)

theorem continuousMomentumS_vacuumNormalized_iff
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    OSVacuumNormalized (continuousMomentumS μ hw_int hq_meas hq_cone) ↔
      ∫ a : A₀, w a ∂μ = 1 := by
  unfold OSVacuumNormalized
  rw [continuousMomentumS_zero]
  exact_mod_cast Iff.rfl

theorem continuousMomentumW_forwardConeSpectrumCondition
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    ForwardConeSpectrumCondition
      (continuousMomentumW μ hw_int hq_meas hq_cone) :=
  (continuousMomentumMeasureFamily μ hw_int hq_meas hq_cone).forwardConeSpectrumCondition

theorem continuousMomentumTubeTranslationInvariant
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    TubeTranslationInvariant
      (continuousMomentumTubeExtension μ hw_int hq_meas hq_cone) :=
  (continuousMomentumMeasureFamily μ hw_int hq_meas hq_cone).tubeTranslationInvariant

theorem continuousMomentumOSTranslationInvariant
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    OSTranslationInvariant (continuousMomentumS μ hw_int hq_meas hq_cone) :=
  schwingerFromTube_translation_invariant
    (continuousMomentumTubeExtension μ hw_int hq_meas hq_cone)
    (continuousMomentumTubeTranslationInvariant μ hw_int hq_meas hq_cone)

theorem continuousMomentumTubeWickHermiticity
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    TubeWickHermiticity trivialStarStructure
      (continuousMomentumTubeExtension μ hw_int hq_meas hq_cone) := by
  intro n α z _hz _hstar
  simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
    Finset.prod_const_one, one_mul, continuousMomentumTubeExtension_H]
  rw [continuousMomentumH_eq_integral_fourMomentumH,
      continuousMomentumH_eq_integral_fourMomentumH,
      Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp only
  rw [← Complex.star_def, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, star_fourMomentumH_eq, Subsingleton.elim α (default ∘ Fin.rev)]

theorem continuousMomentumOSHermiticity
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    OSHermiticity trivialStarStructure
      (continuousMomentumS μ hw_int hq_meas hq_cone) :=
  schwingerFromTube_os_hermiticity trivialStarStructure
    (continuousMomentumTubeExtension μ hw_int hq_meas hq_cone)
    (continuousMomentumTubeWickHermiticity μ hw_int hq_meas hq_cone)

theorem continuousMomentumTubeWeakLocality_one
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    TubeWeakLocality 1
      (continuousMomentumTubeExtension μ hw_int hq_meas hq_cone) := by
  intro n α z hz
  rw [one_pow, one_mul]
  change continuousMomentumH μ hw_int hq_meas hq_cone n α (-(z ∘ Fin.rev)) =
    continuousMomentumH μ hw_int hq_meas hq_cone n (α ∘ Fin.rev) z
  rw [continuousMomentumH_eq_integral_fourMomentumH,
      continuousMomentumH_eq_integral_fourMomentumH]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  have ha := fourMomentumTubeWeakLocality_one (q a) n α z hz
  rw [one_pow, one_mul] at ha
  exact congrArg ((w a : ℂ) * ·) ha

theorem continuousMomentumOSSymmetric
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone)
    (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ)
    (hx : x ∈ orderedEuclidN n) :
    continuousMomentumS μ hw_int hq_meas hq_cone n α (-(x ∘ Fin.rev)) =
      (1 : ℂ) ^ (n * (n - 1) / 2) *
        continuousMomentumS μ hw_int hq_meas hq_cone n (α ∘ Fin.rev) x :=
  schwingerFromTube_weakLocality
    (continuousMomentumTubeExtension μ hw_int hq_meas hq_cone)
    (continuousMomentumTubeWeakLocality_one μ hw_int hq_meas hq_cone) n α x hx

theorem continuousMomentumW_pct
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    WightmanPCT 1 trivialRep (continuousMomentumW μ hw_int hq_meas hq_cone) :=
  wightman_pct_trivialRep_of_tube
    (continuousMomentumTubeExtension μ hw_int hq_meas hq_cone)
    (continuousMomentumTubeTranslationInvariant μ hw_int hq_meas hq_cone)
    (continuousMomentumTubeWeakLocality_one μ hw_int hq_meas hq_cone)

theorem continuousMomentumW_positivity
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ) (hw_nn : ∀ a : A₀, 0 ≤ w a)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    Positivity trivialStarStructure
      (continuousMomentumW μ hw_int hq_meas hq_cone) := by
  intro N F G hG
  have h_pair : ∀ j k : ℕ,
      (∑ α : Fin j → Unit, ∑ α' : Fin k → Unit, ∑ β : Fin j → Unit,
        (∏ i : Fin j, trivialStarStructure.C (α i) (β i)) *
          continuousMomentumW μ hw_int hq_meas hq_cone (j + k)
            (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
      ∫ a : A₀, (w a : ℂ) *
        (∑ α : Fin j → Unit, ∑ α' : Fin k → Unit, ∑ β : Fin j → Unit,
          (∏ i : Fin j, trivialStarStructure.C (α i) (β i)) *
            fourMomentumW (q a) (j + k)
              (Fin.append (β ∘ Fin.rev) α') (G j k α α')) ∂μ := by
    intro j k
    simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
      Finset.prod_const_one, one_mul,
      continuousMomentumW_apply_eq_integral_fourMomentumW]
  simp_rw [h_pair]
  have h_int_pair : ∀ j k : ℕ,
      Integrable (fun a : A₀ => (w a : ℂ) *
        (∑ α : Fin j → Unit, ∑ α' : Fin k → Unit, ∑ β : Fin j → Unit,
          (∏ i : Fin j, trivialStarStructure.C (α i) (β i)) *
            fourMomentumW (q a) (j + k)
              (Fin.append (β ∘ Fin.rev) α') (G j k α α'))) μ := by
    intro j k
    simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
      Finset.prod_const_one, one_mul]
    exact integrable_continuousMomentumW_term μ hw_int hq_meas hq_cone
      (j + k) (Fin.append (default ∘ Fin.rev) default) (G j k default default)
  have h_inner_sum : ∀ j ∈ Finset.range (N + 1),
      (∑ k ∈ Finset.range (N + 1),
        ∫ a : A₀, (w a : ℂ) *
          (∑ α : Fin j → Unit, ∑ α' : Fin k → Unit, ∑ β : Fin j → Unit,
            (∏ i : Fin j, trivialStarStructure.C (α i) (β i)) *
              fourMomentumW (q a) (j + k)
                (Fin.append (β ∘ Fin.rev) α') (G j k α α')) ∂μ) =
      ∫ a : A₀, ∑ k ∈ Finset.range (N + 1), (w a : ℂ) *
        (∑ α : Fin j → Unit, ∑ α' : Fin k → Unit, ∑ β : Fin j → Unit,
          (∏ i : Fin j, trivialStarStructure.C (α i) (β i)) *
            fourMomentumW (q a) (j + k)
              (Fin.append (β ∘ Fin.rev) α') (G j k α α')) ∂μ :=
    fun j _ => (integral_finsetSum (Finset.range (N + 1))
      (fun k _ => h_int_pair j k)).symm
  rw [Finset.sum_congr rfl h_inner_sum,
      ← integral_finsetSum (Finset.range (N + 1)) (fun j _ =>
        integrable_finsetSum (Finset.range (N + 1)) (fun k _ => h_int_pair j k))]
  have h_int_total :
      Integrable (fun a : A₀ => ∑ j ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.range (N + 1), (w a : ℂ) *
          (∑ α : Fin j → Unit, ∑ α' : Fin k → Unit, ∑ β : Fin j → Unit,
            (∏ i : Fin j, trivialStarStructure.C (α i) (β i)) *
              fourMomentumW (q a) (j + k)
                (Fin.append (β ∘ Fin.rev) α') (G j k α α'))) μ :=
    integrable_finsetSum (Finset.range (N + 1)) (fun j _ =>
      integrable_finsetSum (Finset.range (N + 1)) (fun k _ => h_int_pair j k))
  refine complex_integral_nonneg h_int_total (fun a => ?_)
  simp_rw [← Finset.mul_sum]
  have h_wa : (0 : ℂ) ≤ (w a : ℂ) := by exact_mod_cast hw_nn a
  exact mul_nonneg h_wa (fourMomentumW_positivity (q a) N F G hG)

theorem integrable_osKernel_continuousMomentumS_term
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone)
    (A B : OSConfig Unit) :
    Integrable (fun a : A₀ =>
      (w a : ℂ) * osKernel trivialStarStructure (fourMomentumS (q a)) A B) μ := by
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  unfold osKernel
  simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
    Finset.prod_const_one, one_mul, fourMomentumS_apply]
  have h_ord : osConcatPoint j k x y ∈ orderedEuclidN (j + k) :=
    osConcatPoint_mem_orderedEuclidN j k hx hy
  have hz_cl : wickEmbedN (j + k) (osConcatPoint j k x y) ∈
      closed_forward_tube_n (j + k) :=
    forward_tube_n_subset_closed_forward_tube_n (j + k)
      (wickEmbedN_mem_forward_tube_n (j + k) h_ord)
  exact integrable_continuousMomentumH_term μ hw_int hq_meas hq_cone
    (j + k) (osConcatIdx j k default α') hz_cl

theorem osKernel_continuousMomentumS_eq
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone)
    (A B : OSConfig Unit) :
    osKernel trivialStarStructure
        (continuousMomentumS μ hw_int hq_meas hq_cone) A B =
      ∫ a : A₀, (w a : ℂ) *
        osKernel trivialStarStructure (fourMomentumS (q a)) A B ∂μ := by
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  unfold osKernel
  simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
    Finset.prod_const_one, one_mul,
    continuousMomentumS_apply_eq_integral_fourMomentumS]

theorem osPreInner_continuousMomentumS_eq
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone)
    (Ψ Φ : OSConfig Unit →₀ ℂ) :
    osPreInner trivialStarStructure
        (continuousMomentumS μ hw_int hq_meas hq_cone) Ψ Φ =
      ∫ a : A₀, (w a : ℂ) *
        osPreInner trivialStarStructure (fourMomentumS (q a)) Ψ Φ ∂μ := by
  unfold osPreInner Finsupp.sum
  simp_rw [osKernel_continuousMomentumS_eq μ hw_int hq_meas hq_cone]
  have h_pull_inner : ∀ A ∈ Ψ.support, ∀ B ∈ Φ.support,
      star (Ψ A) * Φ B *
        (∫ a : A₀, (w a : ℂ) *
          osKernel trivialStarStructure (fourMomentumS (q a)) A B ∂μ) =
      ∫ a : A₀, (w a : ℂ) *
        (star (Ψ A) * Φ B *
          osKernel trivialStarStructure (fourMomentumS (q a)) A B) ∂μ := by
    intro A _ B _
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun a => by ring))
  have h_sum1 : ∀ A ∈ Ψ.support,
      (∑ B ∈ Φ.support, star (Ψ A) * Φ B *
        (∫ a : A₀, (w a : ℂ) *
          osKernel trivialStarStructure (fourMomentumS (q a)) A B ∂μ)) =
      ∫ a : A₀, ∑ B ∈ Φ.support, (w a : ℂ) *
        (star (Ψ A) * Φ B *
          osKernel trivialStarStructure (fourMomentumS (q a)) A B) ∂μ := by
    intro A hA
    rw [Finset.sum_congr rfl (fun B hB => h_pull_inner A hA B hB),
        ← integral_finsetSum Φ.support (fun B _ => ?_)]
    have h_int := (integrable_osKernel_continuousMomentumS_term
      μ hw_int hq_meas hq_cone A B).const_mul (star (Ψ A) * Φ B)
    refine h_int.congr (Filter.Eventually.of_forall (fun a => ?_))
    dsimp only
    ring
  rw [Finset.sum_congr rfl h_sum1,
      ← integral_finsetSum Ψ.support (fun A _ => ?_)]
  · refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
    dsimp only
    simp_rw [← Finset.mul_sum]
  · refine integrable_finsetSum Φ.support (fun B _ => ?_)
    have h_int := (integrable_osKernel_continuousMomentumS_term
      μ hw_int hq_meas hq_cone A B).const_mul (star (Ψ A) * Φ B)
    refine h_int.congr (Filter.Eventually.of_forall (fun a => ?_))
    dsimp only
    ring

theorem integrable_osPreInner_fourMomentumS_self
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone)
    (Ψ : OSConfig Unit →₀ ℂ) :
    Integrable (fun a : A₀ => (w a : ℂ) *
      osPreInner trivialStarStructure (fourMomentumS (q a)) Ψ Ψ) μ := by
  unfold osPreInner Finsupp.sum
  have h_eq : (fun a : A₀ => (w a : ℂ) *
      ∑ A ∈ Ψ.support, ∑ B ∈ Ψ.support, star (Ψ A) * Ψ B *
        osKernel trivialStarStructure (fourMomentumS (q a)) A B) =
      fun a : A₀ => ∑ A ∈ Ψ.support, ∑ B ∈ Ψ.support,
        (star (Ψ A) * Ψ B) * ((w a : ℂ) *
          osKernel trivialStarStructure (fourMomentumS (q a)) A B) := by
    ext a
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => by ring))
  rw [h_eq]
  exact integrable_finsetSum Ψ.support (fun A _ =>
    integrable_finsetSum Ψ.support (fun B _ =>
      (integrable_osKernel_continuousMomentumS_term
        μ hw_int hq_meas hq_cone A B).const_mul (star (Ψ A) * Ψ B)))

theorem continuousMomentumOSReflectionPositive
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ) (hw_nn : ∀ a : A₀, 0 ≤ w a)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    OSReflectionPositive trivialStarStructure
      (continuousMomentumS μ hw_int hq_meas hq_cone) := by
  intro Ψ
  rw [osPreInner_continuousMomentumS_eq μ hw_int hq_meas hq_cone]
  have h_int := Complex.reCLM.integrable_comp
    (integrable_osPreInner_fourMomentumS_self μ hw_int hq_meas hq_cone Ψ)
  have h_re_int :
      (∫ a : A₀, (w a : ℂ) *
        osPreInner trivialStarStructure (fourMomentumS (q a)) Ψ Ψ ∂μ).re =
      ∫ a : A₀, ((w a : ℂ) *
        osPreInner trivialStarStructure (fourMomentumS (q a)) Ψ Ψ).re ∂μ :=
    (Complex.reCLM.integral_comp_comm
      (integrable_osPreInner_fourMomentumS_self μ hw_int hq_meas hq_cone Ψ)).symm
  rw [h_re_int]
  refine integral_nonneg (fun a => ?_)
  dsimp only
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hw_nn a) (fourMomentumOSReflectionPositive (q a) Ψ)


end

end QFT
