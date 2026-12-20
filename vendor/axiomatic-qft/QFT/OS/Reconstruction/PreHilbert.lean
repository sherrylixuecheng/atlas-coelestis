import QFT.Wightman.BHW
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.LinearMapCompletion
import QFT.OS.Reconstruction.Semigroup

namespace QFT
open Geometry Geometry.PolarDecomposition MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff InnerProductSpace

def euclidInner (x y : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, x μ * y μ

lemma euclidInner_explicit (x y : Fin 4 → ℝ) :
    euclidInner x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [euclidInner, Fin.sum_univ_four]

lemma euclidInner_comm (x y : Fin 4 → ℝ) :
    euclidInner x y = euclidInner y x := by
  rw [euclidInner_explicit, euclidInner_explicit]
  ring

lemma euclidInner_add_left (x y z : Fin 4 → ℝ) :
    euclidInner (x + y) z = euclidInner x z + euclidInner y z := by
  simp only [euclidInner_explicit, Pi.add_apply]
  ring

lemma euclidInner_add_right (x y z : Fin 4 → ℝ) :
    euclidInner x (y + z) = euclidInner x y + euclidInner x z := by
  simp only [euclidInner_explicit, Pi.add_apply]
  ring

lemma euclidInner_smul_left (c : ℝ) (x y : Fin 4 → ℝ) :
    euclidInner (c • x) y = c * euclidInner x y := by
  simp only [euclidInner_explicit, Pi.smul_apply, smul_eq_mul]
  ring

lemma euclidInner_smul_right (c : ℝ) (x y : Fin 4 → ℝ) :
    euclidInner x (c • y) = c * euclidInner x y := by
  simp only [euclidInner_explicit, Pi.smul_apply, smul_eq_mul]
  ring

@[simp]
lemma euclidInner_neg_left (x y : Fin 4 → ℝ) :
    euclidInner (-x) y = -euclidInner x y := by
  simp only [euclidInner_explicit, Pi.neg_apply]
  ring

@[simp]
lemma euclidInner_neg_right (x y : Fin 4 → ℝ) :
    euclidInner x (-y) = -euclidInner x y := by
  simp only [euclidInner_explicit, Pi.neg_apply]
  ring

@[simp]
lemma euclidInner_zero_left (y : Fin 4 → ℝ) :
    euclidInner 0 y = 0 := by
  simp [euclidInner_explicit]

@[simp]
lemma euclidInner_zero_right (x : Fin 4 → ℝ) :
    euclidInner x 0 = 0 := by
  simp [euclidInner_explicit]

lemma euclidInner_self_nonneg (x : Fin 4 → ℝ) :
    0 ≤ euclidInner x x := by
  rw [euclidInner_explicit]
  nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1),
    mul_self_nonneg (x 2), mul_self_nonneg (x 3)]

lemma euclidInner_self_eq_zero_iff (x : Fin 4 → ℝ) :
    euclidInner x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [euclidInner_explicit] at h
    have s0 := mul_self_nonneg (x 0)
    have s1 := mul_self_nonneg (x 1)
    have s2 := mul_self_nonneg (x 2)
    have s3 := mul_self_nonneg (x 3)
    have h0 : x 0 = 0 := mul_self_eq_zero.mp (by linarith)
    have h1 : x 1 = 0 := mul_self_eq_zero.mp (by linarith)
    have h2 : x 2 = 0 := mul_self_eq_zero.mp (by linarith)
    have h3 : x 3 = 0 := mul_self_eq_zero.mp (by linarith)
    ext μ
    fin_cases μ
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · rintro rfl
    exact euclidInner_zero_left 0

def euclidTimeReflect (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ => if μ = 0 then -x 0 else x μ

@[simp]
lemma euclidTimeReflect_zero_coord (x : Fin 4 → ℝ) :
    euclidTimeReflect x 0 = -x 0 := rfl

lemma euclidTimeReflect_of_ne_zero (x : Fin 4 → ℝ) {μ : Fin 4} (hμ : μ ≠ 0) :
    euclidTimeReflect x μ = x μ := by
  dsimp [euclidTimeReflect]
  rw [ite_eq_right hμ]

@[simp]
lemma euclidTimeReflect_involutive (x : Fin 4 → ℝ) :
    euclidTimeReflect (euclidTimeReflect x) = x := by
  ext μ
  fin_cases μ <;> simp [euclidTimeReflect]

@[simp]
lemma euclidTimeReflect_zero :
    euclidTimeReflect 0 = 0 := by
  ext μ
  fin_cases μ <;> simp [euclidTimeReflect]

lemma euclidTimeReflect_add (x y : Fin 4 → ℝ) :
    euclidTimeReflect (x + y) = euclidTimeReflect x + euclidTimeReflect y := by
  ext μ
  fin_cases μ <;> simp [euclidTimeReflect, add_comm]

lemma euclidTimeReflect_sub (x y : Fin 4 → ℝ) :
    euclidTimeReflect (x - y) = euclidTimeReflect x - euclidTimeReflect y := by
  ext μ
  fin_cases μ <;> simp [euclidTimeReflect, sub_eq_add_neg, add_comm]

lemma euclidTimeReflect_neg (x : Fin 4 → ℝ) :
    euclidTimeReflect (-x) = -euclidTimeReflect x := by
  ext μ
  fin_cases μ <;> simp [euclidTimeReflect]

lemma euclidTimeReflect_smul (c : ℝ) (x : Fin 4 → ℝ) :
    euclidTimeReflect (c • x) = c • euclidTimeReflect x := by
  ext μ
  fin_cases μ <;> simp [euclidTimeReflect]

lemma euclidInner_euclidTimeReflect (x y : Fin 4 → ℝ) :
    euclidInner (euclidTimeReflect x) (euclidTimeReflect y) = euclidInner x y := by
  simp only [euclidInner_explicit, euclidTimeReflect, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  ring

def euclidTimeReflectN (n : ℕ) (x : Fin n → Fin 4 → ℝ) : Fin n → Fin 4 → ℝ :=
  fun i => euclidTimeReflect (x i)

def euclidTimeReflectRev (n : ℕ) (x : Fin n → Fin 4 → ℝ) : Fin n → Fin 4 → ℝ :=
  fun i => euclidTimeReflect (x (Fin.rev i))

@[simp]
lemma euclidTimeReflectN_involutive (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    euclidTimeReflectN n (euclidTimeReflectN n x) = x := by
  ext i μ
  exact congrFun (euclidTimeReflect_involutive (x i)) μ

@[simp]
lemma euclidTimeReflectRev_involutive (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    euclidTimeReflectRev n (euclidTimeReflectRev n x) = x := by
  ext i μ
  dsimp [euclidTimeReflectRev]
  rw [Fin.rev_rev]
  exact congrFun (euclidTimeReflect_involutive (x i)) μ

def wickEmbed (x : Fin 4 → ℝ) : Fin 4 → ℂ :=
  fun μ => if μ = 0 then (x 0 : ℂ) * Complex.I else (x μ : ℂ)

@[simp]
lemma wickEmbed_zero_coord (x : Fin 4 → ℝ) :
    wickEmbed x 0 = (x 0 : ℂ) * Complex.I := rfl

lemma wickEmbed_of_ne_zero (x : Fin 4 → ℝ) {μ : Fin 4} (hμ : μ ≠ 0) :
    wickEmbed x μ = (x μ : ℂ) := by
  dsimp [wickEmbed]
  rw [ite_eq_right hμ]

@[simp]
lemma wickEmbed_re (x : Fin 4 → ℝ) (μ : Fin 4) :
    (wickEmbed x μ).re = if μ = 0 then 0 else x μ := by
  fin_cases μ <;> simp [wickEmbed]

@[simp]
lemma wickEmbed_im (x : Fin 4 → ℝ) (μ : Fin 4) :
    (wickEmbed x μ).im = if μ = 0 then x 0 else 0 := by
  fin_cases μ <;> simp [wickEmbed]

@[simp]
lemma wickEmbed_zero :
    wickEmbed 0 = 0 := by
  ext μ
  fin_cases μ <;> simp [wickEmbed]

lemma wickEmbed_add (x y : Fin 4 → ℝ) :
    wickEmbed (x + y) = wickEmbed x + wickEmbed y := by
  ext μ
  fin_cases μ <;> simp [wickEmbed, add_mul]

lemma wickEmbed_sub (x y : Fin 4 → ℝ) :
    wickEmbed (x - y) = wickEmbed x - wickEmbed y := by
  ext μ
  fin_cases μ <;> simp [wickEmbed, sub_mul]

lemma wickEmbed_neg (x : Fin 4 → ℝ) :
    wickEmbed (-x) = -wickEmbed x := by
  ext μ
  fin_cases μ <;> simp [wickEmbed]

lemma wickEmbed_smul (c : ℝ) (x : Fin 4 → ℝ) :
    wickEmbed (c • x) = c • wickEmbed x := by
  ext μ
  fin_cases μ <;> simp [wickEmbed, Complex.real_smul, mul_assoc]

lemma wickEmbed_injective : Function.Injective wickEmbed := by
  intro x y h
  ext μ
  fin_cases μ
  · have h0 := congrArg Complex.im (congrFun h 0)
    simpa [wickEmbed] using h0
  · have h1 := congrArg Complex.re (congrFun h 1)
    simpa [wickEmbed] using h1
  · have h2 := congrArg Complex.re (congrFun h 2)
    simpa [wickEmbed] using h2
  · have h3 := congrArg Complex.re (congrFun h 3)
    simpa [wickEmbed] using h3

noncomputable def wickEmbedCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := wickEmbed
      map_add' := wickEmbed_add
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        exact wickEmbed_smul c x }

lemma continuous_wickEmbed : Continuous wickEmbed :=
  wickEmbedCLM.continuous

lemma minkowskiInnerC_wickEmbed (x y : Fin 4 → ℝ) :
    minkowskiInnerC (wickEmbed x) (wickEmbed y) = -(euclidInner x y : ℂ) := by
  dsimp [minkowskiInnerC, wickEmbed]
  rw [euclidInner_explicit]
  push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    (x 0 : ℂ) * Complex.I * ((y 0 : ℂ) * Complex.I) -
        (x 1 : ℂ) * (y 1 : ℂ) - (x 2 : ℂ) * (y 2 : ℂ) - (x 3 : ℂ) * (y 3 : ℂ)
      = (x 0 : ℂ) * (y 0 : ℂ) * (Complex.I * Complex.I) -
        (x 1 : ℂ) * (y 1 : ℂ) - (x 2 : ℂ) * (y 2 : ℂ) - (x 3 : ℂ) * (y 3 : ℂ) := by ring
    _ = -((x 0 : ℂ) * (y 0 : ℂ) + (x 1 : ℂ) * (y 1 : ℂ) +
        (x 2 : ℂ) * (y 2 : ℂ) + (x 3 : ℂ) * (y 3 : ℂ)) := by rw [hI2]; ring

lemma star_wickEmbed (x : Fin 4 → ℝ) :
    (fun μ => star (wickEmbed x μ)) = wickEmbed (euclidTimeReflect x) := by
  ext μ
  fin_cases μ <;> simp [wickEmbed, euclidTimeReflect]

lemma conjTranspose_vec_to_spinor_wickEmbed (x : Fin 4 → ℝ) :
    (vec_to_spinor (wickEmbed x))ᴴ = vec_to_spinor (wickEmbed (euclidTimeReflect x)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vec_to_spinor, wickEmbed, euclidTimeReflect, sigma_0, sigma_1, sigma_2, sigma_3,
      Matrix.conjTranspose_apply]

lemma det_vec_to_spinor_wickEmbed (x : Fin 4 → ℝ) :
    (vec_to_spinor (wickEmbed x)).det = -(euclidInner x x : ℂ) := by
  rw [vec_to_spinor_det]
  have h : (wickEmbed x 0) ^ 2 - (wickEmbed x 1) ^ 2 -
      (wickEmbed x 2) ^ 2 - (wickEmbed x 3) ^ 2 =
      minkowskiInnerC (wickEmbed x) (wickEmbed x) := by
    dsimp [minkowskiInnerC]
    ring
  rw [h, minkowskiInnerC_wickEmbed]

def wickEmbedN (n : ℕ) (x : Fin n → Fin 4 → ℝ) : Fin n → Fin 4 → ℂ :=
  fun i => wickEmbed (x i)

@[simp]
lemma wickEmbedN_apply (n : ℕ) (x : Fin n → Fin 4 → ℝ) (i : Fin n) :
    wickEmbedN n x i = wickEmbed (x i) := rfl

@[simp]
lemma wickEmbedN_zero (n : ℕ) :
    wickEmbedN n 0 = 0 := by
  ext i μ
  exact congrFun wickEmbed_zero μ

lemma wickEmbedN_add (n : ℕ) (x y : Fin n → Fin 4 → ℝ) :
    wickEmbedN n (x + y) = wickEmbedN n x + wickEmbedN n y := by
  ext i μ
  exact congrFun (wickEmbed_add (x i) (y i)) μ

lemma wickEmbedN_sub (n : ℕ) (x y : Fin n → Fin 4 → ℝ) :
    wickEmbedN n (x - y) = wickEmbedN n x - wickEmbedN n y := by
  ext i μ
  exact congrFun (wickEmbed_sub (x i) (y i)) μ

lemma wickEmbedN_neg (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    wickEmbedN n (-x) = -wickEmbedN n x := by
  ext i μ
  exact congrFun (wickEmbed_neg (x i)) μ

lemma wickEmbedN_smul (n : ℕ) (c : ℝ) (x : Fin n → Fin 4 → ℝ) :
    wickEmbedN n (c • x) = c • wickEmbedN n x := by
  ext i μ
  exact congrFun (wickEmbed_smul c (x i)) μ

lemma wickEmbedN_injective (n : ℕ) : Function.Injective (wickEmbedN n) := by
  intro x y h
  ext i μ
  have hi := congrFun h i
  exact congrFun (wickEmbed_injective hi) μ

noncomputable def wickEmbedNCLM (n : ℕ) :
    (Fin n → Fin 4 → ℝ) →L[ℝ] (Fin n → Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := wickEmbedN n
      map_add' := wickEmbedN_add n
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        exact wickEmbedN_smul n c x }

lemma continuous_wickEmbedN (n : ℕ) : Continuous (wickEmbedN n) :=
  (wickEmbedNCLM n).continuous

lemma wickEmbedN_comp_rev (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    wickEmbedN n (x ∘ Fin.rev) = (wickEmbedN n x) ∘ Fin.rev := rfl

lemma star_wickEmbedN (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    (fun i μ => star (wickEmbedN n x i μ)) = wickEmbedN n (euclidTimeReflectN n x) := by
  ext i μ
  exact congrFun (star_wickEmbed (x i)) μ

lemma wickEmbedN_euclidTimeReflectRev (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    wickEmbedN n (euclidTimeReflectRev n x) =
      fun i μ => star (wickEmbedN n x (Fin.rev i) μ) := by
  ext i μ
  exact (congrFun (star_wickEmbed (x (Fin.rev i))) μ).symm

def euclidPosTime : Set (Fin 4 → ℝ) :=
  { x | 0 < x 0 }

def orderedEuclidN (n : ℕ) : Set (Fin n → Fin 4 → ℝ) :=
  { x | ∀ (i : Fin n) (hi : i.val + 1 < n), x i 0 < x ⟨i.val + 1, hi⟩ 0 }

def posOrderedEuclidN (n : ℕ) : Set (Fin n → Fin 4 → ℝ) :=
  { x | (∀ i : Fin n, 0 < x i 0) ∧ x ∈ orderedEuclidN n }

lemma posOrderedEuclidN_subset_orderedEuclidN (n : ℕ) :
    posOrderedEuclidN n ⊆ orderedEuclidN n :=
  fun _ hx => hx.2

lemma isOpen_euclidPosTime : IsOpen euclidPosTime :=
  isOpen_lt continuous_const (continuous_apply 0)

lemma convex_euclidPosTime : Convex ℝ euclidPosTime := by
  intro x hx y hy a b ha hb hab
  change 0 < a * x 0 + b * y 0
  have hx0 : 0 < x 0 := hx
  have hy0 : 0 < y 0 := hy
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : 0 < a * x 0 := mul_pos ha_pos hx0
    have h2 : 0 ≤ b * y 0 := mul_nonneg hb (le_of_lt hy0)
    linarith

lemma wickEmbed_sub_neg_im (x y : Fin 4 → ℝ) :
    (fun μ : Fin 4 => -((wickEmbed x - wickEmbed y) μ).im) =
      fun μ : Fin 4 => if μ = 0 then y 0 - x 0 else 0 := by
  ext μ
  fin_cases μ <;> simp [wickEmbed]

lemma wickEmbed_sub_neg_im_mem_forward_light_cone_iff (x y : Fin 4 → ℝ) :
    (fun μ : Fin 4 => -((wickEmbed x - wickEmbed y) μ).im) ∈ forward_light_cone ↔
      x 0 < y 0 := by
  rw [wickEmbed_sub_neg_im]
  dsimp [forward_light_cone]
  rw [minkowskiInner_explicit]
  simp only [ ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, sub_zero]
  constructor
  · rintro ⟨h1, _⟩
    linarith
  · intro h
    have hpos : 0 < y 0 - x 0 := sub_pos.mpr h
    exact ⟨hpos, mul_pos hpos hpos⟩

theorem wickEmbedN_mem_forward_tube_n_iff (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    wickEmbedN n x ∈ forward_tube_n n ↔ x ∈ orderedEuclidN n := by
  dsimp [forward_tube_n, orderedEuclidN, wickEmbedN]
  constructor
  · intro hx i hi
    exact (wickEmbed_sub_neg_im_mem_forward_light_cone_iff (x i) (x ⟨i.val + 1, hi⟩)).mp (hx i hi)
  · intro hx i hi
    exact (wickEmbed_sub_neg_im_mem_forward_light_cone_iff (x i) (x ⟨i.val + 1, hi⟩)).mpr (hx i hi)

lemma wickEmbedN_mem_forward_tube_n (n : ℕ) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) :
    wickEmbedN n x ∈ forward_tube_n n :=
  (wickEmbedN_mem_forward_tube_n_iff n x).mpr hx

lemma wickEmbedN_mem_extended_tube_n (n : ℕ) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) :
    wickEmbedN n x ∈ extended_tube_n n := by
  dsimp [extended_tube_n]
  rw [Set.mem_iUnion]
  refine ⟨1, wickEmbedN n x, wickEmbedN_mem_forward_tube_n n hx, ?_⟩
  exact one_smul _ _

lemma isOpen_orderedEuclidN (n : ℕ) : IsOpen (orderedEuclidN n) := by
  have h_eq : orderedEuclidN n = (wickEmbedN n) ⁻¹' (forward_tube_n n) := by
    ext x
    exact (wickEmbedN_mem_forward_tube_n_iff n x).symm
  rw [h_eq]
  exact (forward_tube_n_isOpen n).preimage (continuous_wickEmbedN n)

lemma convex_orderedEuclidN (n : ℕ) : Convex ℝ (orderedEuclidN n) := by
  intro x hx y hy a b ha hb hab i hi
  change a * x i 0 + b * y i 0 < a * x ⟨i.val + 1, hi⟩ 0 + b * y ⟨i.val + 1, hi⟩ 0
  have hxi : x i 0 < x ⟨i.val + 1, hi⟩ 0 := hx i hi
  have hyi : y i 0 < y ⟨i.val + 1, hi⟩ 0 := hy i hi
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * x i 0 < a * x ⟨i.val + 1, hi⟩ 0 := mul_lt_mul_of_pos_left hxi ha_pos
    have h2 : b * y i 0 ≤ b * y ⟨i.val + 1, hi⟩ 0 := mul_le_mul_of_nonneg_left (le_of_lt hyi) hb
    linarith

lemma isOpen_posOrderedEuclidN (n : ℕ) : IsOpen (posOrderedEuclidN n) := by
  have h_pos : IsOpen {x : Fin n → Fin 4 → ℝ | ∀ i : Fin n, 0 < x i 0} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i =>
      isOpen_lt continuous_const ((continuous_apply 0).comp (continuous_apply i)))
  exact h_pos.inter (isOpen_orderedEuclidN n)

lemma convex_posOrderedEuclidN (n : ℕ) : Convex ℝ (posOrderedEuclidN n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, convex_orderedEuclidN n hx.2 hy.2 ha hb hab⟩
  exact convex_euclidPosTime (hx.1 i) (hy.1 i) ha hb hab

def euclidOrderedBasePoint (n : ℕ) : Fin n → Fin 4 → ℝ :=
  fun i μ => if μ = 0 then (i.val : ℝ) + 1 else 0

lemma euclidOrderedBasePoint_mem_posOrderedEuclidN (n : ℕ) :
    euclidOrderedBasePoint n ∈ posOrderedEuclidN n := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · dsimp [euclidOrderedBasePoint]
    positivity
  · dsimp [euclidOrderedBasePoint]
    have hlt : (i.val : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self i.val
    linarith

lemma euclidOrderedBasePoint_mem_orderedEuclidN (n : ℕ) :
    euclidOrderedBasePoint n ∈ orderedEuclidN n :=
  (euclidOrderedBasePoint_mem_posOrderedEuclidN n).2

lemma orderedEuclidN_nonempty (n : ℕ) : (orderedEuclidN n).Nonempty :=
  ⟨euclidOrderedBasePoint n, euclidOrderedBasePoint_mem_orderedEuclidN n⟩

lemma posOrderedEuclidN_nonempty (n : ℕ) : (posOrderedEuclidN n).Nonempty :=
  ⟨euclidOrderedBasePoint n, euclidOrderedBasePoint_mem_posOrderedEuclidN n⟩

lemma shift_mem_orderedEuclidN (n : ℕ) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) (a : Fin 4 → ℝ) :
    (fun i => x i + a) ∈ orderedEuclidN n := by
  intro i hi
  simp only [Pi.add_apply]
  linarith [hx i hi]

lemma neg_rev_mem_orderedEuclidN (n : ℕ) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) :
    (-(x ∘ Fin.rev)) ∈ orderedEuclidN n := by
  rw [← wickEmbedN_mem_forward_tube_n_iff]
  rw [wickEmbedN_neg, wickEmbedN_comp_rev]
  exact neg_rev_mem_forward_tube_n n (wickEmbedN n x) (wickEmbedN_mem_forward_tube_n n hx)

lemma neg_rev_mem_orderedEuclidN_iff (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    (-(x ∘ Fin.rev)) ∈ orderedEuclidN n ↔ x ∈ orderedEuclidN n := by
  constructor
  · intro h
    have h' := neg_rev_mem_orderedEuclidN n h
    have h_inv : -((-(x ∘ Fin.rev)) ∘ Fin.rev) = x := by
      ext i μ
      simp [Fin.rev_rev]
    rwa [h_inv] at h'
  · exact neg_rev_mem_orderedEuclidN n

lemma euclidTimeReflectRev_mem_orderedEuclidN (n : ℕ) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) :
    euclidTimeReflectRev n x ∈ orderedEuclidN n := by
  intro i hi
  dsimp [euclidTimeReflectRev, euclidTimeReflect]
  have h_neg : (-(x ∘ Fin.rev)) i 0 < (-(x ∘ Fin.rev)) ⟨i.val + 1, hi⟩ 0 :=
    neg_rev_mem_orderedEuclidN n hx i hi
  simpa using h_neg

lemma euclidTimeReflectRev_mem_orderedEuclidN_iff (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    euclidTimeReflectRev n x ∈ orderedEuclidN n ↔ x ∈ orderedEuclidN n := by
  constructor
  · intro h
    have h' := euclidTimeReflectRev_mem_orderedEuclidN n h
    rwa [euclidTimeReflectRev_involutive] at h'
  · exact euclidTimeReflectRev_mem_orderedEuclidN n

lemma wickEmbedN_euclidTimeReflectN_mem_backward_tube_n (n : ℕ)
    {x : Fin n → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN n) :
    wickEmbedN n (euclidTimeReflectN n x) ∈ backward_tube_n n := by
  have h_rev : euclidTimeReflectRev n x ∈ orderedEuclidN n :=
    euclidTimeReflectRev_mem_orderedEuclidN n hx
  have h_fwd : wickEmbedN n (euclidTimeReflectRev n x) ∈ forward_tube_n n :=
    wickEmbedN_mem_forward_tube_n n h_rev
  have h_bwd := rev_mem_backward_tube_n n (wickEmbedN n (euclidTimeReflectRev n x)) h_fwd
  have h_eq : (wickEmbedN n (euclidTimeReflectRev n x)) ∘ Fin.rev =
      wickEmbedN n (euclidTimeReflectN n x) := by
    ext i μ
    dsimp [wickEmbedN, euclidTimeReflectRev, euclidTimeReflectN]
    rw [Fin.rev_rev]
  rwa [h_eq] at h_bwd

lemma wickEmbedN_euclidTimeReflectN_mem_extended_tube_n (n : ℕ)
    {x : Fin n → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN n) :
    wickEmbedN n (euclidTimeReflectN n x) ∈ extended_tube_n n :=
  backward_tube_subset_extended_tube_n n
    (wickEmbedN_euclidTimeReflectN_mem_backward_tube_n n hx)

lemma wickEmbed_eq_coeReal_of_time_zero {x : Fin 4 → ℝ} (hx : x 0 = 0) :
    wickEmbed x = fun μ => (x μ : ℂ) := by
  ext μ
  fin_cases μ
  · simp [wickEmbed, hx]
  · simp [wickEmbed]
  · simp [wickEmbed]
  · simp [wickEmbed]

lemma wickEmbedN_eq_coeReal_of_time_zero (n : ℕ) {x : Fin n → Fin 4 → ℝ}
    (hx : ∀ i, x i 0 = 0) :
    wickEmbedN n x = coeReal n x := by
  ext i μ
  exact congrFun (wickEmbed_eq_coeReal_of_time_zero (hx i)) μ

lemma is_spacelike_of_time_zero_ne_zero {v : Fin 4 → ℝ}
    (hv0 : v 0 = 0) (hv : v ≠ 0) :
    is_spacelike v := by
  dsimp [is_spacelike]
  rw [minkowskiInner_explicit, hv0]
  have h_sum_pos : 0 < v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    by_contra h_le
    push Not at h_le
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    apply hv
    ext μ
    fin_cases μ
    · exact hv0
    · exact h1
    · exact h2
    · exact h3
  linarith

lemma equal_time_mem_jost_points_n (n : ℕ) {x : Fin n → Fin 4 → ℝ}
    (hx0 : ∀ i : Fin n, x i 0 = 0)
    (h_hull : (0 : Fin 4 → ℝ) ∉ jost_convex_hull n x) :
    x ∈ jost_points_n n := by
  intro v hv
  have hv0 : v 0 = 0 := by
    have h_diff_zero : ∀ w ∈ jost_differences_n n x, w 0 = 0 := by
      rintro w ⟨i, hi, rfl⟩
      simp [hx0]
    have h_sub : jost_differences_n n x ⊆ {w : Fin 4 → ℝ | w 0 = 0} := h_diff_zero
    have h_conv : Convex ℝ {w : Fin 4 → ℝ | w 0 = 0} := by
      intro a ha b hb c d _ _ _
      change c * a 0 + d * b 0 = 0
      rw [ha, hb]
      ring
    exact convexHull_min h_sub h_conv hv
  have hv_ne : v ≠ 0 := fun h_eq => h_hull (h_eq ▸ hv)
  exact is_spacelike_of_time_zero_ne_zero hv0 hv_ne

lemma wickEmbedN_equal_time_mem_extended_tube_n {n : ℕ} (hn : 1 < n)
    {x : Fin n → Fin 4 → ℝ} (hx0 : ∀ i : Fin n, x i 0 = 0)
    (h_hull : (0 : Fin 4 → ℝ) ∉ jost_convex_hull n x) :
    wickEmbedN n x ∈ extended_tube_n n := by
  rw [wickEmbedN_eq_coeReal_of_time_zero n hx0]
  exact (jost_theorem n x hn).mp (equal_time_mem_jost_points_n n hx0 h_hull)

noncomputable def su2ToSL2CHom : SU2 →* SL2C where
  toFun := su2ToSL2C
  map_one' := by
    apply Subtype.ext
    rfl
  map_mul' U V := by
    apply Subtype.ext
    rfl

@[simp]
lemma su2ToSL2CHom_apply (U : SU2) : su2ToSL2CHom U = su2ToSL2C U := rfl

@[simp]
lemma su2ToSL2C_one : su2ToSL2C 1 = 1 := su2ToSL2CHom.map_one

@[simp]
lemma su2ToSL2C_mul (U V : SU2) :
    su2ToSL2C (U * V) = su2ToSL2C U * su2ToSL2C V :=
  su2ToSL2CHom.map_mul U V

@[simp]
lemma su2ToSL2C_inv (U : SU2) :
    su2ToSL2C U⁻¹ = (su2ToSL2C U)⁻¹ :=
  su2ToSL2CHom.map_inv U

lemma su2_conjTranspose_eq_adjugate (U : SU2) :
    U.valᴴ = U.val.adjugate := by
  have h_unit : star U.val * U.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.property).1
  have h_det : U.val.det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2
  calc
    U.valᴴ = star U.val * 1 := (Matrix.mul_one _).symm
    _ = star U.val * (U.val * U.val.adjugate) := by
      rw [Matrix.mul_adjugate, h_det, one_smul]
    _ = (star U.val * U.val) * U.val.adjugate := (Matrix.mul_assoc _ _ _).symm
    _ = U.val.adjugate := by rw [h_unit, Matrix.one_mul]

lemma su2_transpose_conjTranspose_eq_adjugate_transpose (V : SU2) :
    (V.valᵀ)ᴴ = (V.valᵀ).adjugate := by
  have h1 : (V.valᵀ)ᴴ = (V.valᴴ)ᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [h1, su2_conjTranspose_eq_adjugate V, Matrix.adjugate_transpose]

def wickUnembed (z : Fin 4 → ℂ) : Fin 4 → ℝ :=
  fun μ => if μ = 0 then (z 0).im else (z μ).re

@[simp]
lemma wickUnembed_wickEmbed (x : Fin 4 → ℝ) :
    wickUnembed (wickEmbed x) = x := by
  ext μ
  fin_cases μ <;> simp [wickUnembed, wickEmbed]

lemma vec_to_spinor_wick_condition_iff (z : Fin 4 → ℂ) :
    (vec_to_spinor z)ᴴ = -(vec_to_spinor z).adjugate ↔
      wickEmbed (wickUnembed z) = z := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, adjugate_fin_two,
      of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
      vec_to_spinor_apply_00, vec_to_spinor_apply_01,
      vec_to_spinor_apply_10, vec_to_spinor_apply_11,
      star_add, star_sub, star_mul, Complex.star_def, Complex.conj_I] at h00 h01 h10 h11
    have hz0 : (starRingEnd ℂ) (z 0) = -z 0 := by linear_combination (h00 + h11) / 2
    have hz3 : (starRingEnd ℂ) (z 3) = z 3 := by linear_combination (h00 - h11) / 2
    have hz1 : (starRingEnd ℂ) (z 1) = z 1 := by linear_combination (h01 + h10) / 2
    have hz2 : (starRingEnd ℂ) (z 2) = z 2 := by
      have hI : (starRingEnd ℂ) (z 2) * Complex.I = z 2 * Complex.I := by
        linear_combination (h10 - h01) / 2
      have hI' := congrArg (· * Complex.I) hI
      simpa [mul_assoc, Complex.I_mul_I] using hI'
    ext μ
    fin_cases μ
    · dsimp [wickEmbed, wickUnembed]
      apply Complex.ext
      · have hre := congrArg Complex.re hz0
        simp at hre ⊢
        linarith
      · simp
    · dsimp [wickEmbed, wickUnembed]
      apply Complex.ext
      · simp
      · have him := congrArg Complex.im hz1
        simp at him ⊢
        linarith
    · dsimp [wickEmbed, wickUnembed]
      apply Complex.ext
      · simp
      · have him := congrArg Complex.im hz2
        simp at him ⊢
        linarith
    · dsimp [wickEmbed, wickUnembed]
      apply Complex.ext
      · simp
      · have him := congrArg Complex.im hz3
        simp at him ⊢
        linarith
  · intro hz
    rw [← hz]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vec_to_spinor, wickEmbed, adjugate_fin_two, sigma_0, sigma_1, sigma_2, sigma_3,
        Matrix.conjTranspose_apply] <;> ring

lemma vec_to_spinor_wickEmbed_conjTranspose (x : Fin 4 → ℝ) :
    (vec_to_spinor (wickEmbed x))ᴴ = -(vec_to_spinor (wickEmbed x)).adjugate := by
  rw [vec_to_spinor_wick_condition_iff, wickUnembed_wickEmbed]

lemma spinorPhi_su2_preserves_wick (U V : SU2) (x : Fin 4 → ℝ) :
    wickEmbed (wickUnembed (spinorPhi (su2ToSL2C U, su2ToSL2C V) • wickEmbed x)) =
      spinorPhi (su2ToSL2C U, su2ToSL2C V) • wickEmbed x := by
  rw [← vec_to_spinor_wick_condition_iff]
  have h_act : vec_to_spinor (spinorPhi (su2ToSL2C U, su2ToSL2C V) • wickEmbed x) =
      U.val * vec_to_spinor (wickEmbed x) * V.valᵀ := by
    change vec_to_spinor (spinorPhi_matrix (su2ToSL2C U) (su2ToSL2C V) *ᵥ wickEmbed x) = _
    rw [spinorPhi_matrix_mulVec]
    simp [spinor_action, vec_to_spinor_right_inv, su2ToSL2C]
  rw [h_act]
  have hX := vec_to_spinor_wickEmbed_conjTranspose x
  have h_adj : (U.val * vec_to_spinor (wickEmbed x) * V.valᵀ).adjugate =
      (V.valᵀ).adjugate * ((vec_to_spinor (wickEmbed x)).adjugate * U.val.adjugate) := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
  calc
    (U.val * vec_to_spinor (wickEmbed x) * V.valᵀ)ᴴ
      = (V.valᵀ)ᴴ * (vec_to_spinor (wickEmbed x))ᴴ * U.valᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (V.valᵀ).adjugate * (-(vec_to_spinor (wickEmbed x)).adjugate) * U.val.adjugate := by
        rw [su2_transpose_conjTranspose_eq_adjugate_transpose V, hX,
          su2_conjTranspose_eq_adjugate U]
    _ = -((V.valᵀ).adjugate * ((vec_to_spinor (wickEmbed x)).adjugate * U.val.adjugate)) := by
        simp [Matrix.mul_assoc]
    _ = -(U.val * vec_to_spinor (wickEmbed x) * V.valᵀ).adjugate := by
        rw [h_adj]

noncomputable def euclidRotApply (U V : SU2) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  wickUnembed (spinorPhi (su2ToSL2C U, su2ToSL2C V) • wickEmbed x)

@[simp]
theorem wickEmbed_euclidRotApply (U V : SU2) (x : Fin 4 → ℝ) :
    wickEmbed (euclidRotApply U V x) =
      spinorPhi (su2ToSL2C U, su2ToSL2C V) • wickEmbed x :=
  spinorPhi_su2_preserves_wick U V x

@[simp]
lemma euclidRotApply_one (x : Fin 4 → ℝ) :
    euclidRotApply 1 1 x = x := by
  apply wickEmbed_injective
  rw [wickEmbed_euclidRotApply]
  have h1 : (su2ToSL2C 1, su2ToSL2C 1) = (1 : SL2C × SL2C) := by
    ext <;> rfl
  rw [h1, map_one]
  exact Matrix.one_mulVec (wickEmbed x)

lemma euclidRotApply_mul (U₁ U₂ V₁ V₂ : SU2) (x : Fin 4 → ℝ) :
    euclidRotApply (U₁ * U₂) (V₁ * V₂) x =
      euclidRotApply U₁ V₁ (euclidRotApply U₂ V₂ x) := by
  apply wickEmbed_injective
  rw [wickEmbed_euclidRotApply, wickEmbed_euclidRotApply, wickEmbed_euclidRotApply]
  have h_mul : (su2ToSL2C (U₁ * U₂), su2ToSL2C (V₁ * V₂)) =
      (su2ToSL2C U₁, su2ToSL2C V₁) * (su2ToSL2C U₂, su2ToSL2C V₂) := by
    ext <;> rfl
  rw [h_mul, map_mul]
  exact (Matrix.mulVec_mulVec (wickEmbed x) _ _).symm

@[simp]
lemma euclidRotApply_inv_self (U V : SU2) (x : Fin 4 → ℝ) :
    euclidRotApply U⁻¹ V⁻¹ (euclidRotApply U V x) = x := by
  rw [← euclidRotApply_mul, inv_mul_cancel, inv_mul_cancel, euclidRotApply_one]

@[simp]
lemma euclidRotApply_self_inv (U V : SU2) (x : Fin 4 → ℝ) :
    euclidRotApply U V (euclidRotApply U⁻¹ V⁻¹ x) = x := by
  rw [← euclidRotApply_mul, mul_inv_cancel, mul_inv_cancel, euclidRotApply_one]

lemma euclidRotApply_add (U V : SU2) (x y : Fin 4 → ℝ) :
    euclidRotApply U V (x + y) = euclidRotApply U V x + euclidRotApply U V y := by
  apply wickEmbed_injective
  rw [wickEmbed_euclidRotApply, wickEmbed_add, wickEmbed_add,
    wickEmbed_euclidRotApply, wickEmbed_euclidRotApply]
  exact Matrix.mulVec_add _ _ _

lemma euclidRotApply_smul (U V : SU2) (c : ℝ) (x : Fin 4 → ℝ) :
    euclidRotApply U V (c • x) = c • euclidRotApply U V x := by
  apply wickEmbed_injective
  rw [wickEmbed_euclidRotApply, wickEmbed_smul, wickEmbed_smul, wickEmbed_euclidRotApply]
  change (spinorPhi (su2ToSL2C U, su2ToSL2C V)).val.val *ᵥ ((c : ℂ) • wickEmbed x) =
    (c : ℂ) • ((spinorPhi (su2ToSL2C U, su2ToSL2C V)).val.val *ᵥ wickEmbed x)
  exact Matrix.mulVec_smul _ _ _

noncomputable def euclidRotLM (U V : SU2) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := euclidRotApply U V
  map_add' := euclidRotApply_add U V
  map_smul' c v := by
    simp only [RingHom.id_apply]
    exact euclidRotApply_smul U V c v

theorem euclidInner_euclidRotApply (U V : SU2) (x y : Fin 4 → ℝ) :
    euclidInner (euclidRotApply U V x) (euclidRotApply U V y) = euclidInner x y := by
  apply Complex.ofReal_injective
  rw [← neg_inj]
  rw [← minkowskiInnerC_wickEmbed, ← minkowskiInnerC_wickEmbed]
  rw [wickEmbed_euclidRotApply, wickEmbed_euclidRotApply]
  exact complex_lorentz_preserves_inner_pair
    (spinorPhi (su2ToSL2C U, su2ToSL2C V)) (wickEmbed x) (wickEmbed y)

noncomputable def euclidRotOfSU2 (U V : SU2) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν => euclidRotLM U V (Pi.single ν 1) μ

lemma euclidRotOfSU2_mulVec (U V : SU2) (x : Fin 4 → ℝ) :
    (euclidRotOfSU2 U V).mulVec x = euclidRotApply U V x := by
  have hx : x = ∑ ν : Fin 4, x ν • Pi.single ν (1 : ℝ) := by
    ext μ
    simp [Finset.sum_apply, Pi.single_apply]
  change (euclidRotOfSU2 U V).mulVec x = euclidRotLM U V x
  conv_rhs => rw [hx]
  rw [map_sum]
  ext μ
  rw [Finset.sum_apply]
  dsimp [Matrix.mulVec, dotProduct, euclidRotOfSU2]
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

@[simp]
theorem wickEmbed_euclidRotOfSU2_mulVec (U V : SU2) (x : Fin 4 → ℝ) :
    wickEmbed ((euclidRotOfSU2 U V).mulVec x) =
      spinorPhi (su2ToSL2C U, su2ToSL2C V) • wickEmbed x := by
  rw [euclidRotOfSU2_mulVec, wickEmbed_euclidRotApply]

@[simp]
lemma euclidRotOfSU2_one :
    euclidRotOfSU2 1 1 = 1 := by
  ext μ ν
  have h := congrFun (euclidRotOfSU2_mulVec 1 1 (Pi.single ν 1)) μ
  rw [euclidRotApply_one] at h
  have h1 : (euclidRotOfSU2 1 1).mulVec (Pi.single ν 1) μ = euclidRotOfSU2 1 1 μ ν := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h1] at h
  rw [h, Matrix.one_apply]
  simp [Pi.single_apply]

lemma euclidRotOfSU2_mul (U₁ U₂ V₁ V₂ : SU2) :
    euclidRotOfSU2 (U₁ * U₂) (V₁ * V₂) =
      euclidRotOfSU2 U₁ V₁ * euclidRotOfSU2 U₂ V₂ := by
  apply Matrix.ext_of_mulVec_single
  intro ν
  rw [← Matrix.mulVec_mulVec, euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec,
    euclidRotOfSU2_mulVec, euclidRotApply_mul]

lemma euclidRotOfSU2_transpose_mul_self (U V : SU2) :
    (euclidRotOfSU2 U V)ᵀ * euclidRotOfSU2 U V = 1 := by
  ext μ ν
  rw [Matrix.mul_apply]
  have h_inner := euclidInner_euclidRotApply U V (Pi.single μ 1) (Pi.single ν 1)
  dsimp [euclidInner, euclidRotOfSU2, euclidRotLM] at h_inner ⊢
  rw [h_inner]
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]

lemma euclidRotOfSU2_mul_transpose_self (U V : SU2) :
    euclidRotOfSU2 U V * (euclidRotOfSU2 U V)ᵀ = 1 :=
  mul_eq_one_comm.mpr (euclidRotOfSU2_transpose_mul_self U V)

noncomputable def euclidAct (a : Fin 4 → ℝ) (U V : SU2) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (euclidRotOfSU2 U V).mulVec x + a

noncomputable def euclidRotN (n : ℕ) (U V : SU2) (x : Fin n → Fin 4 → ℝ) :
    Fin n → Fin 4 → ℝ :=
  fun i => (euclidRotOfSU2 U V).mulVec (x i)

@[simp]
lemma wickEmbedN_euclidRotN (n : ℕ) (U V : SU2) (x : Fin n → Fin 4 → ℝ) :
    wickEmbedN n (euclidRotN n U V x) =
      spinorPhi (su2ToSL2C U, su2ToSL2C V) • wickEmbedN n x := by
  ext i μ
  exact congrFun (wickEmbed_euclidRotOfSU2_mulVec U V (x i)) μ

def negOneSU2 : SU2 :=
  ⟨-1, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨by rw [Matrix.mem_unitaryGroup_iff]; simp,
     by rw [Matrix.det_fin_two]; simp⟩⟩

@[simp]
lemma su2ToSL2C_negOneSU2 :
    su2ToSL2C negOneSU2 = (-1 : SL2C) := by
  apply Subtype.ext
  rfl

@[simp]
lemma euclidRotApply_negOne_one (x : Fin 4 → ℝ) :
    euclidRotApply negOneSU2 1 x = -x := by
  apply wickEmbed_injective
  rw [wickEmbed_euclidRotApply, wickEmbed_neg, su2ToSL2C_negOneSU2, su2ToSL2C_one]
  exact spinorPT_smul_vec (wickEmbed x)

@[simp]
lemma euclidRotApply_one_negOne (x : Fin 4 → ℝ) :
    euclidRotApply 1 negOneSU2 x = -x := by
  apply wickEmbed_injective
  rw [wickEmbed_euclidRotApply, wickEmbed_neg, su2ToSL2C_one, su2ToSL2C_negOneSU2,
    spinorPhi_one_neg_one]
  exact spinorPT_smul_vec (wickEmbed x)

@[simp]
lemma euclidRotApply_negOne_negOne (x : Fin 4 → ℝ) :
    euclidRotApply negOneSU2 negOneSU2 x = x := by
  have h1 : negOneSU2 * 1 = negOneSU2 := mul_one _
  have h2 : (1 : SU2) * negOneSU2 = negOneSU2 := one_mul _
  have h' := euclidRotApply_mul negOneSU2 1 1 negOneSU2 x
  rw [h1, h2] at h'
  rw [h', euclidRotApply_one_negOne, euclidRotApply_negOne_one, neg_neg]

lemma boostHalfSL2C_unitary (θ : ℝ) :
    (boostHalfSL2C θ).val * star (boostHalfSL2C θ).val = 1 := by
  rw [boostHalfSL2C_val θ, Matrix.star_eq_conjTranspose]
  have h1 : (starRingEnd ℂ) (Complex.exp (-(Complex.I * (θ : ℂ) / 2))) =
      Complex.exp (Complex.I * (θ : ℂ) / 2) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  have h2 : (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ) / 2)) =
      Complex.exp (-(Complex.I * (θ : ℂ) / 2)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      h1, h2, complex_exp_identity_3, complex_exp_identity_4]

noncomputable def boostHalfSU2 (θ : ℝ) : SU2 :=
  ⟨(boostHalfSL2C θ).val,
   Matrix.mem_specialUnitaryGroup_iff.mpr
     ⟨Matrix.mem_unitaryGroup_iff.mpr (boostHalfSL2C_unitary θ),
      (boostHalfSL2C θ).property⟩⟩

@[simp]
lemma su2ToSL2C_boostHalfSU2 (θ : ℝ) :
    su2ToSL2C (boostHalfSU2 θ) = boostHalfSL2C θ := by
  apply Subtype.ext
  rfl

theorem euclidRotApply_boostHalfSU2 (θ : ℝ) (x : Fin 4 → ℝ) :
    euclidRotApply (boostHalfSU2 θ) (boostHalfSU2 θ) x =
      ![Real.cos θ * x 0 - Real.sin θ * x 3,
        x 1,
        x 2,
        Real.sin θ * x 0 + Real.cos θ * x 3] := by
  apply wickEmbed_injective
  rw [wickEmbed_euclidRotApply, su2ToSL2C_boostHalfSU2]
  change (spinorPhi (boostHalfSL2C θ, boostHalfSL2C θ)).val.val *ᵥ wickEmbed x = _
  rw [spinorPhi_boost_val, ← spinorPhi_boost_matrix, spinorPhi_boost_mulVec]
  ext μ
  fin_cases μ
  · dsimp [wickEmbed]
    push_cast
    ring_nf
  · dsimp [wickEmbed]
  · dsimp [wickEmbed]
  · dsimp [wickEmbed]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def TubeWickHermiticity {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {W : WightmanFamily ι} (E : TubeExtension W) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
    z ∈ forward_tube_n n →
    (fun i μ => star (z (Fin.rev i) μ)) ∈ forward_tube_n n →
    star (E.H n α z) =
      ∑ β : Fin n → ι,
        (∏ i, S.C (α i) (β i)) * E.H n (β ∘ Fin.rev) (fun i μ => star (z (Fin.rev i) μ))

noncomputable def schwingerFromTube {W : WightmanFamily ι} (E : TubeExtension W)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) : ℂ :=
  E.H n α (wickEmbedN n x)

noncomputable def vladimirovSchwinger (W : WightmanFamily ι)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) : ℂ :=
  vladimirov_H W n α (wickEmbedN n x)

@[simp]
lemma schwingerFromTube_vladimirov (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) :
    schwingerFromTube (vladimirovTubeExtension R W hspec hP) n α x =
      vladimirovSchwinger W n α x := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirovSchwinger_eq_zero_eval {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) :
    vladimirovSchwinger W n α x = vladimirov_H W n α 0 :=
  vladimirov_H_eq_zero_eval hspec n α (wickEmbedN n x)

omit [Fintype ι] [DecidableEq ι] in
theorem schwingerFromTube_contDiffOn {W : WightmanFamily ι} (E : TubeExtension W)
    (n : ℕ) (α : Fin n → ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (schwingerFromTube E n α) (orderedEuclidN n) := by
  have h_holo : ContDiffOn ℂ (⊤ : ℕ∞) (E.H n α) (forward_tube_n n) :=
    (E.analytic n α).contDiffOn (forward_tube_n_isOpen n).uniqueDiffOn
  have h_real : ContDiffOn ℝ (⊤ : ℕ∞) (E.H n α) (forward_tube_n n) :=
    h_holo.restrict_scalars ℝ
  have h_wick : ContDiffOn ℝ (⊤ : ℕ∞) (wickEmbedN n) (orderedEuclidN n) :=
    (wickEmbedNCLM n).contDiff.contDiffOn
  exact h_real.comp h_wick (fun x hx => wickEmbedN_mem_forward_tube_n n hx)

theorem vladimirovSchwinger_contDiffOn (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (n : ℕ) (α : Fin n → ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (vladimirovSchwinger W n α) (orderedEuclidN n) :=
  schwingerFromTube_contDiffOn (vladimirovTubeExtension R W hspec hP) n α

omit [Fintype ι] [DecidableEq ι] in
theorem schwingerFromTube_translation_invariant {W : WightmanFamily ι} (E : TubeExtension W)
    (htrans : TubeTranslationInvariant E) (n : ℕ) (α : Fin n → ι)
    (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n) (a : Fin 4 → ℝ) :
    schwingerFromTube E n α (fun i => x i + a) = schwingerFromTube E n α x := by
  dsimp [schwingerFromTube]
  have h_add : wickEmbedN n (fun i => x i + a) =
      fun i => wickEmbedN n x i + wickEmbed a := by
    ext i μ
    exact congrFun (wickEmbed_add (x i) a) μ
  rw [h_add]
  exact htrans n α (wickEmbedN n x) (wickEmbed a) (wickEmbedN_mem_forward_tube_n n hx)

lemma vladimirov_tubeTranslationInvariant (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) :
    TubeTranslationInvariant (vladimirovTubeExtension R W hspec hP) := by
  intro n α z a _hz
  change vladimirov_H W n α (fun i => z i + a) = vladimirov_H W n α z
  rw [vladimirov_H_eq_zero_eval hspec n α (fun i => z i + a),
      vladimirov_H_eq_zero_eval hspec n α z]

omit [Fintype ι] [DecidableEq ι] in
theorem vladimirovSchwinger_translation_invariant {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W) (n : ℕ) (α : Fin n → ι)
    (x : Fin n → Fin 4 → ℝ) (a : Fin 4 → ℝ) :
    vladimirovSchwinger W n α (fun i => x i + a) = vladimirovSchwinger W n α x := by
  rw [vladimirovSchwinger_eq_zero_eval hspec, vladimirovSchwinger_eq_zero_eval hspec]

theorem schwingerFromTube_euclidCovariant (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (n : ℕ) (U V : SU2) (x : Fin n → Fin 4 → ℝ)
    (hx : x ∈ orderedEuclidN n) (hRx : euclidRotN n U V x ∈ orderedEuclidN n)
    (α : Fin n → ι) :
    schwingerFromTube E n α (euclidRotN n U V x) =
      ∑ β : Fin n → ι,
        (∏ i, R.σ (su2ToSL2C U, su2ToSL2C V) (α i) (β i)) *
          schwingerFromTube E n β x := by
  have h_ccov : ComplexCovariant R E := complex_covariance_of_real R W E h_cov
  dsimp [schwingerFromTube]
  rw [wickEmbedN_euclidRotN]
  have hz : wickEmbedN n x ∈ forward_tube_n n := wickEmbedN_mem_forward_tube_n n hx
  have hRz : spinorPhi (su2ToSL2C U, su2ToSL2C V) • wickEmbedN n x ∈ forward_tube_n n := by
    rw [← wickEmbedN_euclidRotN]
    exact wickEmbedN_mem_forward_tube_n n hRx
  exact h_ccov n (su2ToSL2C U) (su2ToSL2C V) (wickEmbedN n x) hz hRz α

theorem vladimirovSchwinger_euclidCovariant (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (n : ℕ) (U V : SU2) (x : Fin n → Fin 4 → ℝ) (α : Fin n → ι) :
    vladimirovSchwinger W n α (euclidRotN n U V x) =
      ∑ β : Fin n → ι,
        (∏ i, R.σ (su2ToSL2C U, su2ToSL2C V) (α i) (β i)) *
          vladimirovSchwinger W n β x := by
  dsimp [vladimirovSchwinger]
  exact vladimirov_H_complexCovariant_all R W hspec hP n
    (su2ToSL2C U) (su2ToSL2C V)
    (wickEmbedN n (euclidRotN n U V x)) (wickEmbedN n x) α

theorem schwingerFromTube_os_hermiticity {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {W : WightmanFamily ι} (E : TubeExtension W) (hherm : TubeWickHermiticity S E)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n) :
    star (schwingerFromTube E n α x) =
      ∑ β : Fin n → ι,
        (∏ i, S.C (α i) (β i)) *
          schwingerFromTube E n (β ∘ Fin.rev) (euclidTimeReflectRev n x) := by
  dsimp [schwingerFromTube]
  rw [wickEmbedN_euclidTimeReflectRev]
  have hz : wickEmbedN n x ∈ forward_tube_n n := wickEmbedN_mem_forward_tube_n n hx
  have h_star_z : (fun i μ => star (wickEmbedN n x (Fin.rev i) μ)) ∈ forward_tube_n n := by
    rw [← wickEmbedN_euclidTimeReflectRev]
    exact wickEmbedN_mem_forward_tube_n n (euclidTimeReflectRev_mem_orderedEuclidN n hx)
  exact hherm n α (wickEmbedN n x) hz h_star_z

omit [Fintype ι] [DecidableEq ι] in
theorem schwingerFromTube_weakLocality {W : WightmanFamily ι} {η : ℂ}
    (E : TubeExtension W) (hloc : TubeWeakLocality η E)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n) :
    schwingerFromTube E n α (-(x ∘ Fin.rev)) =
      η ^ (n * (n - 1) / 2) * schwingerFromTube E n (α ∘ Fin.rev) x := by
  dsimp [schwingerFromTube]
  rw [wickEmbedN_neg, wickEmbedN_comp_rev]
  exact hloc n α (wickEmbedN n x) (wickEmbedN_mem_forward_tube_n n hx)

theorem schwingerFromTube_pct {W : WightmanFamily ι} {η : ℂ}
    (R : HolomorphicLorentzRep ι) (E : TubeExtension W) (hpct : TubePCT η R E)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n) :
    schwingerFromTube E n α (-(x ∘ Fin.rev)) =
      η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι,
          (∏ i, R.σ (-1, 1) (α i) (β i)) * schwingerFromTube E n (β ∘ Fin.rev) x := by
  dsimp [schwingerFromTube]
  rw [wickEmbedN_neg, wickEmbedN_comp_rev]
  exact hpct n α (wickEmbedN n x) (wickEmbedN_mem_forward_tube_n n hx)

theorem vladimirovSchwinger_weakLocality_iff (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    {η : ℂ} (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) :
    WeakLocality η W ↔
      ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ orderedEuclidN n →
        vladimirovSchwinger W n α (-(x ∘ Fin.rev)) =
          η ^ (n * (n - 1) / 2) * vladimirovSchwinger W n (α ∘ Fin.rev) x := by
  refine (jost_theorem_vladimirov R W hspec hP).trans ?_
  constructor
  · intro h_tloc n α x hx
    exact schwingerFromTube_weakLocality (vladimirovTubeExtension R W hspec hP) h_tloc n α x hx
  · intro h_euclid n α z _hz
    have hx := euclidOrderedBasePoint_mem_orderedEuclidN n
    have h_base := h_euclid n α (euclidOrderedBasePoint n) hx
    dsimp [vladimirovSchwinger] at h_base
    change vladimirov_H W n α (-(z ∘ Fin.rev)) =
      η ^ (n * (n - 1) / 2) * vladimirov_H W n (α ∘ Fin.rev) z
    rw [vladimirov_H_eq_zero_eval hspec n α (-(z ∘ Fin.rev)),
        vladimirov_H_eq_zero_eval hspec n (α ∘ Fin.rev) z]
    rw [vladimirov_H_eq_zero_eval hspec n α
          (wickEmbedN n (-(euclidOrderedBasePoint n ∘ Fin.rev))),
        vladimirov_H_eq_zero_eval hspec n (α ∘ Fin.rev)
          (wickEmbedN n (euclidOrderedBasePoint n))] at h_base
    exact h_base

theorem vladimirovSchwinger_pct_theorem (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    {η : ℂ} (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (hloc : WeakLocality η W)
    (n : ℕ) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n) (α : Fin n → ι) :
    vladimirovSchwinger W n α (-(x ∘ Fin.rev)) =
      η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι,
          (∏ i, R.σ (-1, 1) (α i) (β i)) *
            vladimirovSchwinger W n (β ∘ Fin.rev) x := by
  dsimp [vladimirovSchwinger]
  rw [wickEmbedN_neg, wickEmbedN_comp_rev]
  exact vladimirov_tube_pct_theorem R W hspec hP hloc n
    (wickEmbedN n x) (wickEmbedN_mem_forward_tube_n n hx) α

theorem schwingerFromTube_spin_parity_selection (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) (E : TubeExtension W) (h_cov : TubeCovariant R E)
    {ε : ℂ} (hε : R.HasSpinParity ε)
    (n : ℕ) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n) (α : Fin n → ι) :
    schwingerFromTube E n α x = ε ^ n * schwingerFromTube E n α x :=
  tube_spin_parity_selection R W E h_cov ε hε n
    (wickEmbedN n x) (wickEmbedN_mem_forward_tube_n n hx) α

theorem schwingerFromTube_eq_zero_of_odd_fermion (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (hε : R.HasSpinParity (-1))
    (n : ℕ) (hn : Odd n) (x : Fin n → Fin 4 → ℝ) (hx : x ∈ orderedEuclidN n)
    (α : Fin n → ι) :
    schwingerFromTube E n α x = 0 :=
  tube_eq_zero_of_odd_fermion R W E h_cov hε n hn
    (wickEmbedN n x) (wickEmbedN_mem_forward_tube_n n hx) α

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev SchwingerFamily (ι : Type*) : Type _ :=
  ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℝ) → ℂ

omit [Fintype ι] [DecidableEq ι] in
lemma schwinger_congr_n (𝒮 : SchwingerFamily ι) {n m : ℕ} (h : n = m)
    (α : Fin m → ι) (x : Fin m → Fin 4 → ℝ) :
    𝒮 n (α ∘ finCongr h) (x ∘ finCongr h) = 𝒮 m α x := by
  subst h
  rfl

def osConcatPoint (j k : ℕ) (x : Fin j → Fin 4 → ℝ) (y : Fin k → Fin 4 → ℝ) :
    Fin (j + k) → Fin 4 → ℝ :=
  Fin.append (euclidTimeReflectRev j x) y

def osConcatIdx (j k : ℕ) (β : Fin j → ι) (α' : Fin k → ι) : Fin (j + k) → ι :=
  Fin.append (β ∘ Fin.rev) α'

@[simp]
lemma osConcatPoint_castAdd (j k : ℕ) (x : Fin j → Fin 4 → ℝ) (y : Fin k → Fin 4 → ℝ)
    (i : Fin j) :
    osConcatPoint j k x y (Fin.castAdd k i) = euclidTimeReflect (x (Fin.rev i)) := by
  simp [osConcatPoint, euclidTimeReflectRev]

@[simp]
lemma osConcatPoint_natAdd (j k : ℕ) (x : Fin j → Fin 4 → ℝ) (y : Fin k → Fin 4 → ℝ)
    (i : Fin k) :
    osConcatPoint j k x y (Fin.natAdd j i) = y i := by
  simp [osConcatPoint]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConcatIdx_castAdd (j k : ℕ) (β : Fin j → ι) (α' : Fin k → ι) (i : Fin j) :
    osConcatIdx j k β α' (Fin.castAdd k i) = β (Fin.rev i) := by
  simp [osConcatIdx]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConcatIdx_natAdd (j k : ℕ) (β : Fin j → ι) (α' : Fin k → ι) (i : Fin k) :
    osConcatIdx j k β α' (Fin.natAdd j i) = α' i := by
  simp [osConcatIdx]

lemma fin_append_apply_lt {α : Type*} {j k : ℕ} (u : Fin j → α) (v : Fin k → α)
    (i : Fin (j + k)) (hi : i.val < j) :
    Fin.append u v i = u ⟨i.val, hi⟩ := by
  have h_eq : i = Fin.castAdd k ⟨i.val, hi⟩ := by
    ext
    rfl
  conv_lhs => rw [h_eq]
  exact Fin.append_left u v ⟨i.val, hi⟩

lemma fin_append_apply_ge {α : Type*} {j k : ℕ} (u : Fin j → α) (v : Fin k → α)
    (i : Fin (j + k)) (hi : j ≤ i.val) :
    Fin.append u v i = v ⟨i.val - j, Nat.sub_lt_left_of_lt_add hi i.isLt⟩ := by
  have h_eq : i = Fin.natAdd j ⟨i.val - j, Nat.sub_lt_left_of_lt_add hi i.isLt⟩ := by
    ext
    dsimp
    omega
  conv_lhs => rw [h_eq]
  exact Fin.append_right u v ⟨i.val - j, Nat.sub_lt_left_of_lt_add hi i.isLt⟩

theorem osConcatPoint_mem_orderedEuclidN (j k : ℕ)
    {x : Fin j → Fin 4 → ℝ} (hx : x ∈ posOrderedEuclidN j)
    {y : Fin k → Fin 4 → ℝ} (hy : y ∈ posOrderedEuclidN k) :
    osConcatPoint j k x y ∈ orderedEuclidN (j + k) := by
  intro i hi
  dsimp [osConcatPoint]
  have h_left_ord : euclidTimeReflectRev j x ∈ orderedEuclidN j :=
    euclidTimeReflectRev_mem_orderedEuclidN j hx.2
  by_cases h1 : i.val + 1 < j
  · have h0 : i.val < j := by omega
    rw [fin_append_apply_lt _ _ i h0, fin_append_apply_lt _ _ ⟨i.val + 1, hi⟩ h1]
    exact h_left_ord ⟨i.val, h0⟩ h1
  · by_cases h0 : i.val < j
    · have h_ge : j ≤ (⟨i.val + 1, hi⟩ : Fin (j + k)).val := by
        dsimp
        omega
      rw [fin_append_apply_lt _ _ i h0, fin_append_apply_ge _ _ ⟨i.val + 1, hi⟩ h_ge]
      have h_neg : euclidTimeReflectRev j x ⟨i.val, h0⟩ 0 < 0 := by
        dsimp [euclidTimeReflectRev, euclidTimeReflect]
        linarith [hx.1 (Fin.rev ⟨i.val, h0⟩)]
      have h_pos : 0 < y ⟨i.val + 1 - j, Nat.sub_lt_left_of_lt_add h_ge hi⟩ 0 :=
        hy.1 _
      linarith
    · have h_ge0 : j ≤ i.val := by omega
      have h_ge1 : j ≤ (⟨i.val + 1, hi⟩ : Fin (j + k)).val := by
        dsimp
        omega
      rw [fin_append_apply_ge _ _ i h_ge0, fin_append_apply_ge _ _ ⟨i.val + 1, hi⟩ h_ge1]
      have h_sub_lt : i.val - j + 1 < k := by omega
      have h_idx_eq : (⟨i.val + 1 - j, Nat.sub_lt_left_of_lt_add h_ge1 hi⟩ : Fin k) =
          ⟨i.val - j + 1, h_sub_lt⟩ := by
        ext
        dsimp
        omega
      rw [h_idx_eq]
      exact hy.2 ⟨i.val - j, Nat.sub_lt_left_of_lt_add h_ge0 i.isLt⟩ h_sub_lt

lemma fin_append_rev_finCongr {α : Type*} (j k : ℕ) (u : Fin k → α) (v : Fin j → α) :
    (Fin.append u v ∘ Fin.rev) ∘ finCongr (Nat.add_comm j k) =
      Fin.append (v ∘ Fin.rev) (u ∘ Fin.rev) := by
  ext i
  simp only [Function.comp_apply]
  by_cases hi : i.val < j
  · rw [fin_append_apply_lt _ _ i hi]
    have h_rev_ge : k ≤ (Fin.rev (finCongr (Nat.add_comm j k) i)).val := by
      dsimp [Fin.rev, finCongr]
      omega
    rw [fin_append_apply_ge _ _ (Fin.rev (finCongr (Nat.add_comm j k) i)) h_rev_ge]
    have h_idx : (⟨(Fin.rev (finCongr (Nat.add_comm j k) i)).val - k,
        Nat.sub_lt_left_of_lt_add h_rev_ge
          (Fin.rev (finCongr (Nat.add_comm j k) i)).isLt⟩ : Fin j) =
        Fin.rev ⟨i.val, hi⟩ := by
      ext
      dsimp [Fin.rev, finCongr]
      omega
    rw [h_idx]
    rfl
  · have h_ge : j ≤ i.val := by omega
    rw [fin_append_apply_ge _ _ i h_ge]
    have h_rev_lt : (Fin.rev (finCongr (Nat.add_comm j k) i)).val < k := by
      dsimp [Fin.rev, finCongr]
      omega
    rw [fin_append_apply_lt _ _ (Fin.rev (finCongr (Nat.add_comm j k) i)) h_rev_lt]
    have h_idx : (⟨(Fin.rev (finCongr (Nat.add_comm j k) i)).val, h_rev_lt⟩ : Fin k) =
        Fin.rev ⟨i.val - j, Nat.sub_lt_left_of_lt_add h_ge i.isLt⟩ := by
      ext
      dsimp [Fin.rev, finCongr]
      omega
    rw [h_idx]
    rfl

lemma euclidTimeReflectRev_osConcatPoint (j k : ℕ)
    (x : Fin j → Fin 4 → ℝ) (y : Fin k → Fin 4 → ℝ) :
    euclidTimeReflectRev (k + j) (osConcatPoint k j y x) ∘ finCongr (Nat.add_comm j k) =
      osConcatPoint j k x y := by
  have h1 : euclidTimeReflectRev (k + j) (osConcatPoint k j y x) =
      Fin.append (euclidTimeReflect ∘ euclidTimeReflectRev k y)
        (euclidTimeReflect ∘ x) ∘ Fin.rev := by
    ext m μ
    dsimp [euclidTimeReflectRev, osConcatPoint]
    by_cases hm : (Fin.rev m).val < k
    · rw [fin_append_apply_lt _ _ (Fin.rev m) hm, fin_append_apply_lt _ _ (Fin.rev m) hm]
      rfl
    · have h_ge : k ≤ (Fin.rev m).val := by omega
      rw [fin_append_apply_ge _ _ (Fin.rev m) h_ge, fin_append_apply_ge _ _ (Fin.rev m) h_ge]
      rfl
  rw [h1, fin_append_rev_finCongr]
  dsimp [osConcatPoint]
  congr 1
  ext i μ
  simp [euclidTimeReflectRev, Fin.rev_rev]

omit [Fintype ι] [DecidableEq ι] in
lemma osConcatIdx_rev_finCongr (j k : ℕ) (α : Fin j → ι) (β' : Fin k → ι) :
    (osConcatIdx k j β' α ∘ Fin.rev) ∘ finCongr (Nat.add_comm j k) =
      osConcatIdx j k α β' := by
  dsimp [osConcatIdx]
  rw [fin_append_rev_finCongr]
  congr 1
  ext i
  simp [Fin.rev_rev]

def osConcatIdxEquiv (k j : ℕ) : ((Fin k → ι) × (Fin j → ι)) ≃ (Fin (k + j) → ι) where
  toFun p := osConcatIdx k j p.1 p.2
  invFun δ := (fun i => δ (Fin.castAdd j (Fin.rev i)), fun i => δ (Fin.natAdd k i))
  left_inv p := by
    ext i
    · simp [Fin.rev_rev]
    · simp
  right_inv δ := by
    ext m
    dsimp
    by_cases hm : m.val < k
    · have h_eq : m = Fin.castAdd j ⟨m.val, hm⟩ := by ext; rfl
      rw [h_eq, osConcatIdx_castAdd, Fin.rev_rev]
    · have h_ge : k ≤ m.val := by omega
      have h_eq : m = Fin.natAdd k ⟨m.val - k, Nat.sub_lt_left_of_lt_add h_ge m.isLt⟩ := by
        ext; dsimp; omega
      rw [h_eq, osConcatIdx_natAdd]

omit [Fintype ι] [DecidableEq ι] in
lemma prod_osConcatIdx (k j : ℕ) (F : ι → ι → ℂ)
    (γ δL : Fin k → ι) (α β : Fin j → ι) :
    (∏ m : Fin (k + j), F (osConcatIdx k j γ α m) (osConcatIdx k j δL β m)) =
      (∏ i : Fin k, F (γ i) (δL i)) * (∏ r : Fin j, F (α r) (β r)) := by
  rw [Fin.prod_univ_add]
  congr 1
  · simp only [osConcatIdx_castAdd]
    exact Equiv.prod_comp Fin.revPerm (fun i => F (γ i) (δL i))
  · simp only [osConcatIdx_natAdd]

lemma starStructure_map_star_mul_self {R : HolomorphicLorentzRep ι} (S : StarStructure R) :
    S.C.map star * S.C = 1 :=
  mul_eq_one_comm.mp S.involutive

lemma sum_prod_star_C_mul_C {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (k : ℕ) (α' δL : Fin k → ι) :
    (∑ γ : Fin k → ι, ∏ i : Fin k, star (S.C (α' i) (γ i)) * S.C (γ i) (δL i)) =
      if α' = δL then 1 else 0 := by
  have h_ps := (Fintype.prod_sum
    (fun (i : Fin k) (c : ι) => star (S.C (α' i) c) * S.C c (δL i))).symm
  rw [h_ps]
  have h_mat : ∀ i : Fin k,
      (∑ c : ι, star (S.C (α' i) c) * S.C c (δL i)) =
        (S.C.map star * S.C) (α' i) (δL i) := by
    intro i
    simp [Matrix.mul_apply]
  simp_rw [h_mat, starStructure_map_star_mul_self S]
  by_cases h : α' = δL
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, α' i ≠ δL i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Matrix.one_apply_ne hi

def OSConfig (ι : Type*) : Type _ :=
  Σ n : ℕ, (Fin n → ι) × posOrderedEuclidN n

def osVacuumConfig (ι : Type*) : OSConfig ι :=
  ⟨0, (Fin.elim0, ⟨euclidOrderedBasePoint 0, euclidOrderedBasePoint_mem_posOrderedEuclidN 0⟩)⟩

def osKernel {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (𝒮 : SchwingerFamily ι) (A B : OSConfig ι) : ℂ :=
  ∑ β : Fin A.1 → ι,
    (∏ i : Fin A.1, S.C (A.2.1 i) (β i)) *
      𝒮 (A.1 + B.1) (osConcatIdx A.1 B.1 β B.2.1)
        (osConcatPoint A.1 B.1 A.2.2.val B.2.2.val)

def OSHermiticity {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (𝒮 : SchwingerFamily ι) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ orderedEuclidN n →
    star (𝒮 n α x) =
      ∑ β : Fin n → ι,
        (∏ i : Fin n, S.C (α i) (β i)) *
          𝒮 n (β ∘ Fin.rev) (euclidTimeReflectRev n x)

theorem osKernel_conj_symm {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (𝒮 : SchwingerFamily ι) (hherm : OSHermiticity S 𝒮)
    (A B : OSConfig ι) :
    star (osKernel S 𝒮 B A) = osKernel S 𝒮 A B := by
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  unfold osKernel
  dsimp only
  rw [star_sum]
  have h_ord : osConcatPoint k j y x ∈ orderedEuclidN (k + j) :=
    osConcatPoint_mem_orderedEuclidN k j hy hx
  have h_term : ∀ γ : Fin k → ι,
      star ((∏ i : Fin k, S.C (α' i) (γ i)) *
        𝒮 (k + j) (osConcatIdx k j γ α) (osConcatPoint k j y x)) =
      ∑ δL : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin k, star (S.C (α' i) (γ i)) * S.C (γ i) (δL i)) *
          ((∏ r : Fin j, S.C (α r) (β r)) *
            𝒮 (j + k) (osConcatIdx j k β δL) (osConcatPoint j k x y)) := by
    intro γ
    rw [star_mul', star_prod, hherm (k + j) (osConcatIdx k j γ α) (osConcatPoint k j y x) h_ord]
    rw [← (osConcatIdxEquiv k j).sum_comp]
    rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun δL _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    dsimp [osConcatIdxEquiv]
    rw [prod_osConcatIdx k j (fun a b => S.C a b) γ δL α β]
    have h_schw :
        𝒮 (k + j) (osConcatIdx k j δL β ∘ Fin.rev)
          (euclidTimeReflectRev (k + j) (osConcatPoint k j y x)) =
        𝒮 (j + k) (osConcatIdx j k β δL) (osConcatPoint j k x y) := by
      rw [← schwinger_congr_n 𝒮 (Nat.add_comm j k)]
      rw [osConcatIdx_rev_finCongr, euclidTimeReflectRev_osConcatPoint]
    rw [h_schw]
    have h_prod_mul :
        (∏ x : Fin k, star (S.C (α' x) (γ x))) * (∏ i : Fin k, S.C (γ i) (δL i)) =
          ∏ i : Fin k, star (S.C (α' i) (γ i)) * S.C (γ i) (δL i) :=
      (Finset.prod_mul_distrib (s := Finset.univ)
        (f := fun i : Fin k => star (S.C (α' i) (γ i)))
        (g := fun i : Fin k => S.C (γ i) (δL i))).symm
    calc (∏ x : Fin k, star (S.C (α' x) (γ x))) *
          (((∏ i : Fin k, S.C (γ i) (δL i)) * ∏ r : Fin j, S.C (α r) (β r)) *
            𝒮 (j + k) (osConcatIdx j k β δL) (osConcatPoint j k x y))
      _ = ((∏ x : Fin k, star (S.C (α' x) (γ x))) * (∏ i : Fin k, S.C (γ i) (δL i))) *
            ((∏ r : Fin j, S.C (α r) (β r)) *
              𝒮 (j + k) (osConcatIdx j k β δL) (osConcatPoint j k x y)) := by ring
      _ = (∏ i : Fin k, star (S.C (α' i) (γ i)) * S.C (γ i) (δL i)) *
            ((∏ r : Fin j, S.C (α r) (β r)) *
              𝒮 (j + k) (osConcatIdx j k β δL) (osConcatPoint j k x y)) := by rw [h_prod_mul]
  simp_rw [h_term]
  rw [Finset.sum_comm]
  have h_collapse : ∀ δL : Fin k → ι,
      (∑ γ : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin k, star (S.C (α' i) (γ i)) * S.C (γ i) (δL i)) *
          ((∏ r : Fin j, S.C (α r) (β r)) *
            𝒮 (j + k) (osConcatIdx j k β δL) (osConcatPoint j k x y))) =
      (if α' = δL then 1 else 0) *
        ∑ β : Fin j → ι,
          (∏ r : Fin j, S.C (α r) (β r)) *
            𝒮 (j + k) (osConcatIdx j k β δL) (osConcatPoint j k x y) := by
    intro δL
    rw [Finset.sum_comm]
    have h_inner : ∀ β : Fin j → ι,
        (∑ γ : Fin k → ι,
          (∏ i : Fin k, star (S.C (α' i) (γ i)) * S.C (γ i) (δL i)) *
            ((∏ r : Fin j, S.C (α r) (β r)) *
              𝒮 (j + k) (osConcatIdx j k β δL) (osConcatPoint j k x y))) =
        (if α' = δL then 1 else 0) *
          ((∏ r : Fin j, S.C (α r) (β r)) *
            𝒮 (j + k) (osConcatIdx j k β δL) (osConcatPoint j k x y)) := by
      intro β
      rw [← Finset.sum_mul, sum_prod_star_C_mul_C S k α' δL]
    simp_rw [h_inner, ← Finset.mul_sum]
  simp_rw [h_collapse]
  simp

def osPreInner {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (𝒮 : SchwingerFamily ι) (Ψ Φ : OSConfig ι →₀ ℂ) : ℂ :=
  Ψ.sum fun A cA => Φ.sum fun B cB => star cA * cB * osKernel S 𝒮 A B

def OSReflectionPositive {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (𝒮 : SchwingerFamily ι) : Prop :=
  ∀ Ψ : OSConfig ι →₀ ℂ, 0 ≤ (osPreInner S 𝒮 Ψ Ψ).re

def OSTranslationInvariant (𝒮 : SchwingerFamily ι) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ orderedEuclidN n → ∀ a : Fin 4 → ℝ,
    𝒮 n α (fun i => x i + a) = 𝒮 n α x

def EuclidRotCovariant (R : HolomorphicLorentzRep ι) (𝒮 : SchwingerFamily ι) : Prop :=
  ∀ (n : ℕ) (U V : SU2) (x : Fin n → Fin 4 → ℝ),
    x ∈ orderedEuclidN n → euclidRotN n U V x ∈ orderedEuclidN n →
    ∀ α : Fin n → ι,
    𝒮 n α (euclidRotN n U V x) =
      ∑ β : Fin n → ι,
        (∏ i : Fin n, R.σ (su2ToSL2C U, su2ToSL2C V) (α i) (β i)) * 𝒮 n β x

structure OSAxioms (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (η : ℂ) (𝒮 : SchwingerFamily ι) : Prop where
  os0_smooth : ∀ (n : ℕ) (α : Fin n → ι),
    ContDiffOn ℝ (⊤ : ℕ∞) (𝒮 n α) (orderedEuclidN n)
  os1_translation : OSTranslationInvariant 𝒮
  os1_rotation : EuclidRotCovariant R 𝒮
  os2_hermiticity : OSHermiticity S 𝒮
  os2_positivity : OSReflectionPositive S 𝒮
  os3_symmetry : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ orderedEuclidN n →
    𝒮 n α (-(x ∘ Fin.rev)) =
      η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι,
          (∏ i : Fin n, R.σ (-1, 1) (α i) (β i)) * 𝒮 n (β ∘ Fin.rev) x

theorem OSAxioms.of_scalar_symmetry {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hPT : R.HasPTScalar 1)
    (os0 : ∀ (n : ℕ) (α : Fin n → ι),
      ContDiffOn ℝ (⊤ : ℕ∞) (𝒮 n α) (orderedEuclidN n))
    (os1_t : OSTranslationInvariant 𝒮)
    (os1_r : EuclidRotCovariant R 𝒮)
    (os2_h : OSHermiticity S 𝒮)
    (os2_p : OSReflectionPositive S 𝒮)
    (os3_s : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n →
      𝒮 n α (-(x ∘ Fin.rev)) = η ^ (n * (n - 1) / 2) * 𝒮 n (α ∘ Fin.rev) x) :
    OSAxioms R S η 𝒮 where
  os0_smooth := os0
  os1_translation := os1_t
  os1_rotation := os1_r
  os2_hermiticity := os2_h
  os2_positivity := os2_p
  os3_symmetry n α x hx := by
    rw [os3_s n α x hx]
    congr 1
    have h_prod : ∀ β : Fin n → ι,
        (∏ i : Fin n, R.σ (-1, 1) (α i) (β i)) = if α = β then 1 else 0 := by
      intro β
      rw [hPT]
      by_cases hab : α = β
      · subst hab
        simp only [↓reduceIte, one_smul, Matrix.one_apply_eq, Finset.prod_const_one]
      · rw [ite_eq_right hab]
        obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
          by_contra hc
          push Not at hc
          exact hab (funext hc)
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [one_smul, Matrix.one_apply_ne hi]
    simp_rw [h_prod]
    simp

theorem schwingerFromTube_osAxioms (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (htrans : TubeTranslationInvariant E) (hcov : TubeCovariant R E)
    (hherm : TubeWickHermiticity S E) (hpct : TubePCT η R E)
    (hpos : OSReflectionPositive S (schwingerFromTube E)) :
    OSAxioms R S η (schwingerFromTube E) where
  os0_smooth := schwingerFromTube_contDiffOn E
  os1_translation := schwingerFromTube_translation_invariant E htrans
  os1_rotation := schwingerFromTube_euclidCovariant R W E hcov
  os2_hermiticity := schwingerFromTube_os_hermiticity S E hherm
  os2_positivity := hpos
  os3_symmetry := schwingerFromTube_pct R E hpct

structure OSReflectionPositiveData (R : HolomorphicLorentzRep ι) (S : StarStructure R) where
  𝒮 : SchwingerFamily ι
  hermiticity : OSHermiticity S 𝒮
  positivity : OSReflectionPositive S 𝒮

def OSAxioms.toReflectionPositiveData {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι} (hOS : OSAxioms R S η 𝒮) :
    OSReflectionPositiveData R S where
  𝒮 := 𝒮
  hermiticity := hOS.os2_hermiticity
  positivity := hOS.os2_positivity

lemma osPreInner_conj_symm {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Ψ Φ : OSConfig ι →₀ ℂ) :
    star (osPreInner S D.𝒮 Φ Ψ) = osPreInner S D.𝒮 Ψ Φ := by
  unfold osPreInner
  rw [Finsupp.sum_comm]
  rw [star_finsuppSum]
  refine Finsupp.sum_congr (fun A _ => ?_)
  change star (Φ.sum fun B cB => star cB * Ψ A * osKernel S D.𝒮 B A) =
    Φ.sum fun B cB => star (Ψ A) * cB * osKernel S D.𝒮 A B
  rw [star_finsuppSum]
  refine Finsupp.sum_congr (fun B _ => ?_)
  change star (star (Φ B) * Ψ A * osKernel S D.𝒮 B A) =
    star (Ψ A) * Φ B * osKernel S D.𝒮 A B
  rw [star_mul', star_mul', star_star, osKernel_conj_symm S D.𝒮 D.hermiticity A B]
  ring

lemma osPreInner_add_left {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Ψ₁ Ψ₂ Φ : OSConfig ι →₀ ℂ) :
    osPreInner S D.𝒮 (Ψ₁ + Ψ₂) Φ = osPreInner S D.𝒮 Ψ₁ Φ + osPreInner S D.𝒮 Ψ₂ Φ := by
  unfold osPreInner
  rw [Finsupp.sum_add_index']
  · intro A
    simp
  · intro A c₁ c₂
    simp [add_mul, Finsupp.sum_add]

lemma osPreInner_smul_left {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Ψ Φ : OSConfig ι →₀ ℂ) (c : ℂ) :
    osPreInner S D.𝒮 (c • Ψ) Φ = star c * osPreInner S D.𝒮 Ψ Φ := by
  unfold osPreInner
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
structure OSPreHilbertSpace {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) where
  ofFinsupp ::
  toFinsupp : OSConfig ι →₀ ℂ

namespace OSPreHilbertSpace

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  (D : OSReflectionPositiveData R S)

instance : Zero (OSPreHilbertSpace D) := ⟨⟨0⟩⟩
instance : Add (OSPreHilbertSpace D) := ⟨fun x y => ⟨x.1 + y.1⟩⟩
instance : Neg (OSPreHilbertSpace D) := ⟨fun x => ⟨-x.1⟩⟩
instance : Sub (OSPreHilbertSpace D) := ⟨fun x y => ⟨x.1 - y.1⟩⟩
instance {M : Type*} [SMul M (OSConfig ι →₀ ℂ)] : SMul M (OSPreHilbertSpace D) :=
  ⟨fun c x => ⟨c • x.1⟩⟩

@[simp] lemma toFinsupp_zero : (0 : OSPreHilbertSpace D).toFinsupp = 0 := rfl
@[simp] lemma toFinsupp_add (x y : OSPreHilbertSpace D) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
@[simp] lemma toFinsupp_neg (x : OSPreHilbertSpace D) :
    (-x).toFinsupp = -x.toFinsupp := rfl
@[simp] lemma toFinsupp_sub (x y : OSPreHilbertSpace D) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl
@[simp] lemma toFinsupp_smul {M : Type*} [SMul M (OSConfig ι →₀ ℂ)]
    (c : M) (x : OSPreHilbertSpace D) :
    (c • x).toFinsupp = c • x.toFinsupp := rfl

instance : AddCommGroup (OSPreHilbertSpace D) :=
  Function.Injective.addCommGroup toFinsupp (fun _ _ => OSPreHilbertSpace.ext)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℂ (OSPreHilbertSpace D) :=
  Function.Injective.module ℂ ⟨⟨toFinsupp, rfl⟩, fun _ _ => rfl⟩
    (fun _ _ => OSPreHilbertSpace.ext) (fun _ _ => rfl)

def equivFinsupp : OSPreHilbertSpace D ≃ₗ[ℂ] (OSConfig ι →₀ ℂ) where
  toFun := toFinsupp
  invFun := ofFinsupp
  left_inv x := by cases x; rfl
  right_inv f := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : PreInnerProductSpace.Core ℂ (OSPreHilbertSpace D) where
  inner Ψ Φ := osPreInner S D.𝒮 Ψ.toFinsupp Φ.toFinsupp
  conj_inner_symm Ψ Φ := osPreInner_conj_symm D Ψ.toFinsupp Φ.toFinsupp
  re_inner_nonneg Ψ := D.positivity Ψ.toFinsupp
  add_left Ψ₁ Ψ₂ Φ := osPreInner_add_left D Ψ₁.toFinsupp Ψ₂.toFinsupp Φ.toFinsupp
  smul_left Ψ Φ c := osPreInner_smul_left D Ψ.toFinsupp Φ.toFinsupp c

instance : SeminormedAddCommGroup (OSPreHilbertSpace D) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ (OSPreHilbertSpace D) :=
  InnerProductSpace.ofCore _

@[simp]
lemma inner_def (Ψ Φ : OSPreHilbertSpace D) :
    ⟪Ψ, Φ⟫_ℂ = osPreInner S D.𝒮 Ψ.toFinsupp Φ.toFinsupp := rfl

end OSPreHilbertSpace

def osBasisPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (A : OSConfig ι) : OSPreHilbertSpace D :=
  ⟨Finsupp.single A 1⟩

def osVacuumPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) : OSPreHilbertSpace D :=
  osBasisPre D (osVacuumConfig ι)

@[simp]
lemma inner_osBasisPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (A B : OSConfig ι) :
    ⟪osBasisPre D A, osBasisPre D B⟫_ℂ = osKernel S D.𝒮 A B := by
  change osPreInner S D.𝒮 (Finsupp.single A 1) (Finsupp.single B 1) = osKernel S D.𝒮 A B
  unfold osPreInner
  simp

theorem osPreHilbert_cauchy_schwarz {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Ψ Φ : OSPreHilbertSpace D) :
    ‖⟪Ψ, Φ⟫_ℂ‖ ≤ ‖Ψ‖ * ‖Φ‖ :=
  norm_inner_le_norm Ψ Φ

abbrev OSSepQuotient {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) : Type _ :=
  SeparationQuotient (OSPreHilbertSpace D)

abbrev OSHilbert {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) : Type _ :=
  UniformSpace.Completion (OSPreHilbertSpace D)

def toOSHilbert {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) : OSPreHilbertSpace D →L[ℂ] OSHilbert D :=
  UniformSpace.Completion.toComplL

@[simp]
lemma inner_toOSHilbert {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Ψ Φ : OSPreHilbertSpace D) :
    ⟪toOSHilbert D Ψ, toOSHilbert D Φ⟫_ℂ = ⟪Ψ, Φ⟫_ℂ :=
  UniformSpace.Completion.inner_coe Ψ Φ

@[simp]
lemma norm_toOSHilbert {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (Ψ : OSPreHilbertSpace D) :
    ‖toOSHilbert D Ψ‖ = ‖Ψ‖ :=
  UniformSpace.Completion.norm_coe Ψ

def osBasis {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (A : OSConfig ι) : OSHilbert D :=
  toOSHilbert D (osBasisPre D A)

def osVacuum {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) : OSHilbert D :=
  toOSHilbert D (osVacuumPre D)

@[simp]
lemma inner_osBasis {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (A B : OSConfig ι) :
    ⟪osBasis D A, osBasis D B⟫_ℂ = osKernel S D.𝒮 A B := by
  dsimp [osBasis]
  rw [inner_toOSHilbert, inner_osBasisPre]

def osLiftConfigMap {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (g : OSConfig ι → OSConfig ι) :
    OSPreHilbertSpace D →ₗ[ℂ] OSPreHilbertSpace D :=
  (OSPreHilbertSpace.equivFinsupp D).symm.toLinearMap.comp
    ((Finsupp.lmapDomain ℂ ℂ g).comp (OSPreHilbertSpace.equivFinsupp D).toLinearMap)

@[simp]
lemma toFinsupp_osLiftConfigMap {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (g : OSConfig ι → OSConfig ι)
    (Ψ : OSPreHilbertSpace D) :
    (osLiftConfigMap D g Ψ).toFinsupp = Finsupp.mapDomain g Ψ.toFinsupp := rfl

@[simp]
lemma osLiftConfigMap_id {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) :
    osLiftConfigMap D id = LinearMap.id := by
  ext Ψ : 1
  apply OSPreHilbertSpace.ext
  simp

lemma osLiftConfigMap_comp {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (g₁ g₂ : OSConfig ι → OSConfig ι) :
    osLiftConfigMap D (g₁ ∘ g₂) = (osLiftConfigMap D g₁).comp (osLiftConfigMap D g₂) := by
  ext Ψ : 1
  apply OSPreHilbertSpace.ext
  simp only [osLiftConfigMap, LinearMap.comp_apply]
  exact Finsupp.mapDomain_comp

@[simp]
lemma osLiftConfigMap_osBasisPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (g : OSConfig ι → OSConfig ι) (A : OSConfig ι) :
    osLiftConfigMap D g (osBasisPre D A) = osBasisPre D (g A) := by
  apply OSPreHilbertSpace.ext
  simp [osBasisPre]

lemma inner_osLiftConfigMap {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (g₁ g₂ : OSConfig ι → OSConfig ι)
    (Ψ Φ : OSPreHilbertSpace D) :
    ⟪osLiftConfigMap D g₁ Ψ, osLiftConfigMap D g₂ Φ⟫_ℂ =
      Ψ.toFinsupp.sum fun A cA =>
        Φ.toFinsupp.sum fun B cB =>
          star cA * cB * osKernel S D.𝒮 (g₁ A) (g₂ B) := by
  rw [OSPreHilbertSpace.inner_def, toFinsupp_osLiftConfigMap, toFinsupp_osLiftConfigMap]
  unfold osPreInner
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  refine Finsupp.sum_congr (fun A _ => ?_)
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by ring)]

def euclidTimeVec (τ : ℝ) : Fin 4 → ℝ :=
  fun μ => if μ = 0 then τ else 0

@[simp]
lemma euclidTimeVec_zero : euclidTimeVec 0 = 0 := by
  ext μ
  simp [euclidTimeVec]

lemma euclidTimeVec_add (τ₁ τ₂ : ℝ) :
    euclidTimeVec (τ₁ + τ₂) = euclidTimeVec τ₁ + euclidTimeVec τ₂ := by
  ext μ
  by_cases hμ : μ = 0 <;> simp [euclidTimeVec, hμ]

lemma euclidTimeVec_smul (c τ : ℝ) :
    c • euclidTimeVec τ = euclidTimeVec (c * τ) := by
  ext μ
  by_cases hμ : μ = 0 <;> simp [euclidTimeVec, hμ]

@[simp]
lemma euclidTimeReflect_euclidTimeVec (τ : ℝ) :
    euclidTimeReflect (euclidTimeVec τ) = -euclidTimeVec τ := by
  ext μ
  fin_cases μ <;> simp [euclidTimeReflect, euclidTimeVec]

@[simp]
lemma euclidInner_euclidTimeVec_right (x : Fin 4 → ℝ) (τ : ℝ) :
    euclidInner x (euclidTimeVec τ) = x 0 * τ := by
  simp [euclidInner_explicit, euclidTimeVec]

lemma timeShift_mem_posOrderedEuclidN (n : ℕ) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ posOrderedEuclidN n) {τ : ℝ} (hτ : 0 ≤ τ) :
    (fun i => x i + euclidTimeVec τ) ∈ posOrderedEuclidN n := by
  refine ⟨fun i => ?_, shift_mem_orderedEuclidN n hx.2 (euclidTimeVec τ)⟩
  simp only [Pi.add_apply, euclidTimeVec, ↓reduceIte]
  linarith [hx.1 i]

def osConfigTimeShift (τ : ℝ) (hτ : 0 ≤ τ) (A : OSConfig ι) : OSConfig ι :=
  ⟨A.1, (A.2.1, ⟨fun i => A.2.2.val i + euclidTimeVec τ,
    timeShift_mem_posOrderedEuclidN A.1 A.2.2.property hτ⟩)⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigTimeShift_zero (A : OSConfig ι) :
    osConfigTimeShift 0 le_rfl A = A := by
  rcases A with ⟨n, α, x, hx⟩
  dsimp [osConfigTimeShift]
  congr 2
  ext i μ
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma osConfigTimeShift_add (τ₁ τ₂ : ℝ) (h₁ : 0 ≤ τ₁) (h₂ : 0 ≤ τ₂) (A : OSConfig ι) :
    osConfigTimeShift (τ₁ + τ₂) (add_nonneg h₁ h₂) A =
      osConfigTimeShift τ₁ h₁ (osConfigTimeShift τ₂ h₂ A) := by
  rcases A with ⟨n, α, x, hx⟩
  dsimp [osConfigTimeShift]
  congr 2
  ext i μ
  simp [euclidTimeVec_add, add_assoc, add_comm (euclidTimeVec τ₁ μ)]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma osConfigTimeShift_vacuum (τ : ℝ) (hτ : 0 ≤ τ) :
    osConfigTimeShift τ hτ (osVacuumConfig ι) = osVacuumConfig ι := by
  dsimp [osConfigTimeShift, osVacuumConfig]
  congr 2
  ext i μ
  exact Fin.elim0 i

lemma osConcatPoint_timeShift_add (j k : ℕ) (x : Fin j → Fin 4 → ℝ) (y : Fin k → Fin 4 → ℝ)
    (τ : ℝ) :
    (fun m => osConcatPoint j k (fun i => x i + euclidTimeVec τ) y m + euclidTimeVec τ) =
      osConcatPoint j k x (fun i => y i + euclidTimeVec τ) := by
  ext m μ
  by_cases hm : m.val < j
  · have h_eq : m = Fin.castAdd k ⟨m.val, hm⟩ := by ext; rfl
    rw [h_eq, osConcatPoint_castAdd, osConcatPoint_castAdd]
    rw [euclidTimeReflect_add, euclidTimeReflect_euclidTimeVec]
    simp
  · have h_ge : j ≤ m.val := by omega
    have h_eq : m = Fin.natAdd j ⟨m.val - j, Nat.sub_lt_left_of_lt_add h_ge m.isLt⟩ := by
      ext; dsimp; omega
    rw [h_eq, osConcatPoint_natAdd, osConcatPoint_natAdd]

theorem osKernel_timeShift_symm {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (𝒮 : SchwingerFamily ι) (htrans : OSTranslationInvariant 𝒮)
    (τ : ℝ) (hτ : 0 ≤ τ) (A B : OSConfig ι) :
    osKernel S 𝒮 (osConfigTimeShift τ hτ A) B =
      osKernel S 𝒮 A (osConfigTimeShift τ hτ B) := by
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  dsimp [osKernel, osConfigTimeShift]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  congr 1
  have h_ord : osConcatPoint j k (fun i => x i + euclidTimeVec τ) y ∈ orderedEuclidN (j + k) :=
    osConcatPoint_mem_orderedEuclidN j k (timeShift_mem_posOrderedEuclidN j hx hτ) hy
  rw [← htrans (j + k) (osConcatIdx j k β α')
    (osConcatPoint j k (fun i => x i + euclidTimeVec τ) y) h_ord (euclidTimeVec τ)]
  rw [osConcatPoint_timeShift_add]

def osTimeShiftLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (τ : ℝ) (hτ : 0 ≤ τ) :
    OSPreHilbertSpace D →ₗ[ℂ] OSPreHilbertSpace D :=
  osLiftConfigMap D (osConfigTimeShift τ hτ)

@[simp]
lemma osTimeShiftLM_zero {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) :
    osTimeShiftLM D 0 le_rfl = LinearMap.id := by
  dsimp [osTimeShiftLM]
  have h_id : osConfigTimeShift 0 le_rfl = (id : OSConfig ι → OSConfig ι) := by
    ext A
    exact osConfigTimeShift_zero A
  rw [h_id, osLiftConfigMap_id]

lemma osTimeShiftLM_add {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (τ₁ τ₂ : ℝ) (h₁ : 0 ≤ τ₁) (h₂ : 0 ≤ τ₂) :
    osTimeShiftLM D (τ₁ + τ₂) (add_nonneg h₁ h₂) =
      (osTimeShiftLM D τ₁ h₁).comp (osTimeShiftLM D τ₂ h₂) := by
  dsimp [osTimeShiftLM]
  have h_comp : osConfigTimeShift (τ₁ + τ₂) (add_nonneg h₁ h₂) =
      (osConfigTimeShift τ₁ h₁ : OSConfig ι → OSConfig ι) ∘ osConfigTimeShift τ₂ h₂ := by
    ext A
    exact osConfigTimeShift_add τ₁ τ₂ h₁ h₂ A
  rw [h_comp, osLiftConfigMap_comp]

@[simp]
lemma osTimeShiftLM_vacuumPre {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (τ : ℝ) (hτ : 0 ≤ τ) :
    osTimeShiftLM D τ hτ (osVacuumPre D) = osVacuumPre D := by
  dsimp [osTimeShiftLM, osVacuumPre]
  rw [osLiftConfigMap_osBasisPre, osConfigTimeShift_vacuum]

theorem osTimeShiftLM_isSymmetric {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    (osTimeShiftLM D τ hτ).IsSymmetric := by
  intro Ψ Φ
  unfold osTimeShiftLM
  have hL := inner_osLiftConfigMap D (osConfigTimeShift τ hτ) id Ψ Φ
  have hR := inner_osLiftConfigMap D id (osConfigTimeShift τ hτ) Ψ Φ
  rw [osLiftConfigMap_id, LinearMap.id_apply] at hL hR
  rw [hL, hR]
  refine Finsupp.sum_congr (fun A _ => Finsupp.sum_congr (fun B _ => ?_))
  rw [id_eq, id_eq, osKernel_timeShift_symm S D.𝒮 htrans τ hτ A B]

theorem inner_osTimeShiftLM_self_eq_norm_sq_half
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (τ : ℝ) (hτ : 0 ≤ τ) (Ψ : OSPreHilbertSpace D) :
    ⟪osTimeShiftLM D τ hτ Ψ, Ψ⟫_ℂ = (‖osTimeShiftLM D (τ / 2) (by linarith) Ψ‖ ^ 2 : ℂ) := by
  have h_half : 0 ≤ τ / 2 := by linarith
  have h_eq : osTimeShiftLM D τ hτ Ψ =
      osTimeShiftLM D (τ / 2) h_half (osTimeShiftLM D (τ / 2) h_half Ψ) := by
    rw [← LinearMap.comp_apply, ← osTimeShiftLM_add D (τ / 2) (τ / 2) h_half h_half]
    congr 2
    ring
  rw [h_eq, osTimeShiftLM_isSymmetric D htrans (τ / 2) h_half]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (osTimeShiftLM D (τ / 2) h_half Ψ)

theorem osTimeShiftLM_re_inner_nonneg {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (τ : ℝ) (hτ : 0 ≤ τ) (Ψ : OSPreHilbertSpace D) :
    0 ≤ RCLike.re ⟪osTimeShiftLM D τ hτ Ψ, Ψ⟫_ℂ := by
  rw [inner_osTimeShiftLM_self_eq_norm_sq_half D htrans τ hτ Ψ]
  have h_re : RCLike.re (‖osTimeShiftLM D (τ / 2) (by linarith) Ψ‖ ^ 2 : ℂ) =
      ‖osTimeShiftLM D (τ / 2) (by linarith) Ψ‖ ^ 2 := by
    norm_cast
  rw [h_re]
  exact sq_nonneg _

theorem norm_sq_osTimeShiftLM_le {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (τ : ℝ) (hτ : 0 ≤ τ) (Ψ : OSPreHilbertSpace D) :
    ‖osTimeShiftLM D τ hτ Ψ‖ ^ 2 ≤
      ‖Ψ‖ * ‖osTimeShiftLM D (2 * τ) (by linarith) Ψ‖ := by
  have h2τ : 0 ≤ 2 * τ := by linarith
  have h_id : ‖osTimeShiftLM D τ hτ Ψ‖ ^ 2 =
      RCLike.re ⟪Ψ, osTimeShiftLM D (2 * τ) h2τ Ψ⟫_ℂ := by
    rw [← osTimeShiftLM_isSymmetric D htrans (2 * τ) h2τ Ψ Ψ]
    rw [inner_osTimeShiftLM_self_eq_norm_sq_half D htrans (2 * τ) h2τ Ψ]
    have h_eq : osTimeShiftLM D (2 * τ / 2) (by linarith) Ψ = osTimeShiftLM D τ hτ Ψ := by
      congr 2
      ring
    rw [h_eq]
    norm_cast
  rw [h_id]
  calc RCLike.re ⟪Ψ, osTimeShiftLM D (2 * τ) h2τ Ψ⟫_ℂ
    _ ≤ ‖⟪Ψ, osTimeShiftLM D (2 * τ) h2τ Ψ⟫_ℂ‖ := RCLike.re_le_norm _
    _ ≤ ‖Ψ‖ * ‖osTimeShiftLM D (2 * τ) h2τ Ψ‖ := norm_inner_le_norm _ _

theorem norm_pow_two_pow_osTimeShiftLM_le {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (m : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) (Ψ : OSPreHilbertSpace D) :
    ‖osTimeShiftLM D τ hτ Ψ‖ ^ (2 ^ m) ≤
      ‖Ψ‖ ^ (2 ^ m - 1) *
        ‖osTimeShiftLM D ((2 : ℝ) ^ m * τ) (mul_nonneg (by positivity) hτ) Ψ‖ := by
  induction m generalizing τ with
  | zero =>
    simp
  | succ m ih =>
    have h2τ : 0 ≤ 2 * τ := by linarith
    have h_step := norm_sq_osTimeShiftLM_le D htrans τ hτ Ψ
    have h_pow : (‖osTimeShiftLM D τ hτ Ψ‖ ^ 2) ^ (2 ^ m) ≤
        (‖Ψ‖ * ‖osTimeShiftLM D (2 * τ) h2τ Ψ‖) ^ (2 ^ m) :=
      pow_le_pow_left₀ (by positivity) h_step (2 ^ m)
    rw [← pow_mul, mul_comm 2 (2 ^ m), ← pow_succ, mul_pow] at h_pow
    have h_ih := ih (2 * τ) h2τ
    have h_mul := mul_le_mul_of_nonneg_left h_ih (pow_nonneg (norm_nonneg Ψ) (2 ^ m))
    refine le_trans h_pow (le_trans h_mul ?_)
    rw [← mul_assoc, ← pow_add]
    have h_exp : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
      have h_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    rw [h_exp]
    have h_time : osTimeShiftLM D ((2 : ℝ) ^ m * (2 * τ)) (mul_nonneg (by positivity) h2τ) Ψ =
        osTimeShiftLM D ((2 : ℝ) ^ (m + 1) * τ) (mul_nonneg (by positivity) hτ) Ψ := by
      congr 2
      ring
    rw [h_time]

def OSContractionCondition {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) : Prop :=
  ∀ (τ : ℝ) (hτ : 0 ≤ τ) (Ψ : OSPreHilbertSpace D),
    ‖osTimeShiftLM D τ hτ Ψ‖ ≤ ‖Ψ‖

def osTimeShiftPreCLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    OSPreHilbertSpace D →L[ℂ] OSPreHilbertSpace D :=
  (osTimeShiftLM D τ hτ).mkContinuous 1 (fun Ψ => by simpa using hcontr τ hτ Ψ)

@[simp]
lemma osTimeShiftPreCLM_apply {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (τ : ℝ) (hτ : 0 ≤ τ) (Ψ : OSPreHilbertSpace D) :
    osTimeShiftPreCLM D hcontr τ hτ Ψ = osTimeShiftLM D τ hτ Ψ := rfl

def osContractionSemigroup {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    OSHilbert D →L[ℂ] OSHilbert D :=
  (osTimeShiftPreCLM D hcontr τ hτ).completion

@[simp]
lemma osContractionSemigroup_toOSHilbert {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (τ : ℝ) (hτ : 0 ≤ τ) (Ψ : OSPreHilbertSpace D) :
    osContractionSemigroup D hcontr τ hτ (toOSHilbert D Ψ) =
      toOSHilbert D (osTimeShiftLM D τ hτ Ψ) :=
  ContinuousLinearMap.completion_apply_coe (osTimeShiftPreCLM D hcontr τ hτ) Ψ

@[simp]
theorem osContractionSemigroup_zero {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D) :
    osContractionSemigroup D hcontr 0 le_rfl = ContinuousLinearMap.id ℂ (OSHilbert D) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osContractionSemigroup D hcontr 0 le_rfl (toOSHilbert D Ψ) = toOSHilbert D Ψ
    rw [osContractionSemigroup_toOSHilbert, osTimeShiftLM_zero, LinearMap.id_apply]

theorem osContractionSemigroup_add {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (τ₁ τ₂ : ℝ) (h₁ : 0 ≤ τ₁) (h₂ : 0 ≤ τ₂) :
    osContractionSemigroup D hcontr (τ₁ + τ₂) (add_nonneg h₁ h₂) =
      (osContractionSemigroup D hcontr τ₁ h₁).comp (osContractionSemigroup D hcontr τ₂ h₂) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osContractionSemigroup D hcontr (τ₁ + τ₂) (add_nonneg h₁ h₂) (toOSHilbert D Ψ) =
      osContractionSemigroup D hcontr τ₁ h₁
        (osContractionSemigroup D hcontr τ₂ h₂ (toOSHilbert D Ψ))
    rw [osContractionSemigroup_toOSHilbert, osContractionSemigroup_toOSHilbert,
        osContractionSemigroup_toOSHilbert, osTimeShiftLM_add, LinearMap.comp_apply]

@[simp]
theorem osContractionSemigroup_vacuum {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    osContractionSemigroup D hcontr τ hτ (osVacuum D) = osVacuum D := by
  dsimp [osVacuum]
  rw [osContractionSemigroup_toOSHilbert, osTimeShiftLM_vacuumPre]

theorem norm_osContractionSemigroup_le {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (τ : ℝ) (hτ : 0 ≤ τ) (x : OSHilbert D) :
    ‖osContractionSemigroup D hcontr τ hτ x‖ ≤ ‖x‖ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change ‖osContractionSemigroup D hcontr τ hτ (toOSHilbert D Ψ)‖ ≤ ‖toOSHilbert D Ψ‖
    rw [osContractionSemigroup_toOSHilbert, norm_toOSHilbert, norm_toOSHilbert]
    exact hcontr τ hτ Ψ

theorem opNorm_osContractionSemigroup_le_one {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    ‖osContractionSemigroup D hcontr τ hτ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    simpa using norm_osContractionSemigroup_le D hcontr τ hτ x)

theorem osContractionSemigroup_isSymmetric {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D) (τ : ℝ) (hτ : 0 ≤ τ) :
    (osContractionSemigroup D hcontr τ hτ : OSHilbert D →ₗ[ℂ] OSHilbert D).IsSymmetric := by
  intro x y
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ Φ =>
    change ⟪osContractionSemigroup D hcontr τ hτ (toOSHilbert D Ψ), toOSHilbert D Φ⟫_ℂ =
      ⟪toOSHilbert D Ψ, osContractionSemigroup D hcontr τ hτ (toOSHilbert D Φ)⟫_ℂ
    rw [osContractionSemigroup_toOSHilbert, osContractionSemigroup_toOSHilbert,
        inner_toOSHilbert, inner_toOSHilbert]
    exact osTimeShiftLM_isSymmetric D htrans τ hτ Ψ Φ

theorem osContractionSemigroup_isPositive {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D) (τ : ℝ) (hτ : 0 ≤ τ) :
    (osContractionSemigroup D hcontr τ hτ : OSHilbert D →ₗ[ℂ] OSHilbert D).IsPositive := by
  refine ⟨osContractionSemigroup_isSymmetric D htrans hcontr τ hτ, fun x => ?_⟩
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change 0 ≤ RCLike.re ⟪osContractionSemigroup D hcontr τ hτ (toOSHilbert D Ψ), toOSHilbert D Ψ⟫_ℂ
    rw [osContractionSemigroup_toOSHilbert, inner_toOSHilbert]
    exact osTimeShiftLM_re_inner_nonneg D htrans τ hτ Ψ

def euclidSpatialVec (a : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cons 0 a

@[simp]
lemma euclidSpatialVec_zero_apply (a : Fin 3 → ℝ) :
    euclidSpatialVec a 0 = 0 := rfl

@[simp]
lemma euclidSpatialVec_zero : euclidSpatialVec 0 = 0 := by
  ext μ
  fin_cases μ <;> rfl

lemma euclidSpatialVec_add (a b : Fin 3 → ℝ) :
    euclidSpatialVec (a + b) = euclidSpatialVec a + euclidSpatialVec b := by
  ext μ
  refine Fin.cases ?_ ?_ μ
  · simp [euclidSpatialVec]
  · intro i
    simp [euclidSpatialVec]

@[simp]
lemma euclidTimeReflect_euclidSpatialVec_eq (a : Fin 3 → ℝ) :
    euclidTimeReflect (euclidSpatialVec a) = euclidSpatialVec a := by
  ext μ
  fin_cases μ <;> simp [euclidTimeReflect, euclidSpatialVec]

lemma spatialShift_mem_posOrderedEuclidN (n : ℕ) {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ posOrderedEuclidN n) (a : Fin 3 → ℝ) :
    (fun i => x i + euclidSpatialVec a) ∈ posOrderedEuclidN n := by
  refine ⟨fun i => ?_, shift_mem_orderedEuclidN n hx.2 (euclidSpatialVec a)⟩
  simp only [Pi.add_apply, euclidSpatialVec_zero_apply, add_zero]
  exact hx.1 i

def osConfigSpatialShift (a : Fin 3 → ℝ) (A : OSConfig ι) : OSConfig ι :=
  ⟨A.1, (A.2.1, ⟨fun i => A.2.2.val i + euclidSpatialVec a,
    spatialShift_mem_posOrderedEuclidN A.1 A.2.2.property a⟩)⟩

lemma osConcatPoint_spatialShift (j k : ℕ) (x : Fin j → Fin 4 → ℝ) (y : Fin k → Fin 4 → ℝ)
    (a : Fin 3 → ℝ) :
    osConcatPoint j k (fun i => x i + euclidSpatialVec a) (fun i => y i + euclidSpatialVec a) =
      fun m => osConcatPoint j k x y m + euclidSpatialVec a := by
  ext m μ
  by_cases hm : m.val < j
  · have h_eq : m = Fin.castAdd k ⟨m.val, hm⟩ := by ext; rfl
    rw [h_eq, osConcatPoint_castAdd, Pi.add_apply, osConcatPoint_castAdd]
    rw [euclidTimeReflect_add, euclidTimeReflect_euclidSpatialVec_eq]
    rfl
  · have h_ge : j ≤ m.val := by omega
    have h_eq : m = Fin.natAdd j ⟨m.val - j, Nat.sub_lt_left_of_lt_add h_ge m.isLt⟩ := by
      ext; dsimp; omega
    rw [h_eq, osConcatPoint_natAdd, Pi.add_apply, osConcatPoint_natAdd]
    rfl

theorem osKernel_spatialShift_invariant {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (𝒮 : SchwingerFamily ι) (htrans : OSTranslationInvariant 𝒮)
    (a : Fin 3 → ℝ) (A B : OSConfig ι) :
    osKernel S 𝒮 (osConfigSpatialShift a A) (osConfigSpatialShift a B) =
      osKernel S 𝒮 A B := by
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  dsimp [osKernel, osConfigSpatialShift]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  congr 1
  rw [osConcatPoint_spatialShift]
  exact htrans (j + k) (osConcatIdx j k β α') (osConcatPoint j k x y)
    (osConcatPoint_mem_orderedEuclidN j k hx hy) (euclidSpatialVec a)

def osSpatialTranslateLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (a : Fin 3 → ℝ) :
    OSPreHilbertSpace D →ₗ[ℂ] OSPreHilbertSpace D :=
  osLiftConfigMap D (osConfigSpatialShift a)

theorem inner_osSpatialTranslateLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (a : Fin 3 → ℝ) (Ψ Φ : OSPreHilbertSpace D) :
    ⟪osSpatialTranslateLM D a Ψ, osSpatialTranslateLM D a Φ⟫_ℂ = ⟪Ψ, Φ⟫_ℂ := by
  unfold osSpatialTranslateLM
  rw [inner_osLiftConfigMap D (osConfigSpatialShift a) (osConfigSpatialShift a) Ψ Φ,
      OSPreHilbertSpace.inner_def]
  unfold osPreInner
  refine Finsupp.sum_congr (fun A _ => Finsupp.sum_congr (fun B _ => ?_))
  rw [osKernel_spatialShift_invariant S D.𝒮 htrans a A B]

theorem norm_osSpatialTranslateLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (a : Fin 3 → ℝ) (Ψ : OSPreHilbertSpace D) :
    ‖osSpatialTranslateLM D a Ψ‖ = ‖Ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_osSpatialTranslateLM D htrans a Ψ Ψ]

def osSpatialTranslatePreCLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (a : Fin 3 → ℝ) :
    OSPreHilbertSpace D →L[ℂ] OSPreHilbertSpace D :=
  (osSpatialTranslateLM D a).mkContinuous 1 (fun Ψ => by
    rw [one_mul, norm_osSpatialTranslateLM D htrans a Ψ])

def osSpatialTranslate {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (a : Fin 3 → ℝ) :
    OSHilbert D →L[ℂ] OSHilbert D :=
  (osSpatialTranslatePreCLM D htrans a).completion

@[simp]
lemma osSpatialTranslate_toOSHilbert {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (a : Fin 3 → ℝ) (Ψ : OSPreHilbertSpace D) :
    osSpatialTranslate D htrans a (toOSHilbert D Ψ) =
      toOSHilbert D (osSpatialTranslateLM D a Ψ) :=
  ContinuousLinearMap.completion_apply_coe (osSpatialTranslatePreCLM D htrans a) Ψ

theorem inner_osSpatialTranslate {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (a : Fin 3 → ℝ) (x y : OSHilbert D) :
    ⟪osSpatialTranslate D htrans a x, osSpatialTranslate D htrans a y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ Φ =>
    change ⟪osSpatialTranslate D htrans a (toOSHilbert D Ψ),
        osSpatialTranslate D htrans a (toOSHilbert D Φ)⟫_ℂ =
      ⟪toOSHilbert D Ψ, toOSHilbert D Φ⟫_ℂ
    rw [osSpatialTranslate_toOSHilbert, osSpatialTranslate_toOSHilbert,
        inner_toOSHilbert, inner_toOSHilbert, inner_osSpatialTranslateLM D htrans a Ψ Φ]

omit [Fintype ι] [DecidableEq ι] in
lemma osConfigSpatialShift_comm_osConfigTimeShift
    (a : Fin 3 → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) :
    osConfigSpatialShift (ι := ι) a ∘ osConfigTimeShift τ hτ =
      osConfigTimeShift τ hτ ∘ osConfigSpatialShift a := by
  ext (A : OSConfig ι) : 1
  simp only [Function.comp_apply, osConfigSpatialShift, osConfigTimeShift]
  refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Subtype.ext ?_)))
  ext i μ
  simp only [Pi.add_apply]
  ring

theorem osSpatialTranslate_comm_osContractionSemigroup
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D) (a : Fin 3 → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) :
    (osSpatialTranslate D htrans a).comp (osContractionSemigroup D hcontr τ hτ) =
      (osContractionSemigroup D hcontr τ hτ).comp (osSpatialTranslate D htrans a) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osSpatialTranslate D htrans a (osContractionSemigroup D hcontr τ hτ (toOSHilbert D Ψ)) =
      osContractionSemigroup D hcontr τ hτ (osSpatialTranslate D htrans a (toOSHilbert D Ψ))
    rw [osContractionSemigroup_toOSHilbert, osSpatialTranslate_toOSHilbert,
        osSpatialTranslate_toOSHilbert, osContractionSemigroup_toOSHilbert]
    congr 1
    dsimp [osSpatialTranslateLM, osTimeShiftLM]
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← osLiftConfigMap_comp, ← osLiftConfigMap_comp,
        osConfigSpatialShift_comm_osConfigTimeShift]

def su2Conj (U : SU2) : SU2 :=
  ⟨(U⁻¹).valᵀ, by
    have hUinv := Matrix.mem_specialUnitaryGroup_iff.mp (U⁻¹).property
    have h_unit' : (U⁻¹).valᴴ * (U⁻¹).val = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hUinv.1
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by rw [Matrix.det_transpose, hUinv.2]⟩
    change (U⁻¹).valᵀ * ((U⁻¹).valᵀ)ᴴ = 1
    have h_ct : ((U⁻¹).valᵀ)ᴴ = ((U⁻¹).valᴴ)ᵀ := (Matrix.conjTranspose_transpose (U⁻¹).val).symm
    rw [h_ct, ← Matrix.transpose_mul, h_unit', Matrix.transpose_one]⟩

@[simp]
lemma su2Conj_val_transpose (U : SU2) :
    (su2Conj U).valᵀ = (U⁻¹).val :=
  Matrix.transpose_transpose (U⁻¹).val

lemma vec_to_spinor_wickEmbed_euclidTimeVec (τ : ℝ) :
    vec_to_spinor (wickEmbed (euclidTimeVec τ)) =
      (Complex.I * (τ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vec_to_spinor, wickEmbed, euclidTimeVec, mul_comm]

theorem euclidRotApply_su2Conj_euclidTimeVec (U : SU2) (τ : ℝ) :
    euclidRotApply U (su2Conj U) (euclidTimeVec τ) = euclidTimeVec τ := by
  apply wickEmbed_injective
  rw [wickEmbed_euclidRotApply]
  have h_act : vec_to_spinor (spinorPhi (su2ToSL2C U, su2ToSL2C (su2Conj U)) •
      wickEmbed (euclidTimeVec τ)) =
      U.val * vec_to_spinor (wickEmbed (euclidTimeVec τ)) * (su2Conj U).valᵀ := by
    change vec_to_spinor (spinorPhi_matrix (su2ToSL2C U) (su2ToSL2C (su2Conj U)) *ᵥ
      wickEmbed (euclidTimeVec τ)) = _
    rw [spinorPhi_matrix_mulVec]
    simp [spinor_action, vec_to_spinor_right_inv, su2ToSL2C]
  have h_eq : vec_to_spinor (spinorPhi (su2ToSL2C U, su2ToSL2C (su2Conj U)) •
      wickEmbed (euclidTimeVec τ)) = vec_to_spinor (wickEmbed (euclidTimeVec τ)) := by
    rw [h_act, su2Conj_val_transpose, vec_to_spinor_wickEmbed_euclidTimeVec]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hU : U.val * (U⁻¹).val = 1 := by
      change (U * U⁻¹).val = 1
      rw [mul_inv_cancel]
      rfl
    rw [hU]
  simpa only [spinor_to_vec_left_inv] using congrArg spinor_to_vec h_eq

@[simp]
theorem euclidRotApply_su2Conj_time (U : SU2) (x : Fin 4 → ℝ) :
    euclidRotApply U (su2Conj U) x 0 = x 0 := by
  have h1 : euclidRotApply U (su2Conj U) x 0 =
      euclidInner (euclidRotApply U (su2Conj U) x) (euclidTimeVec 1) := by
    rw [euclidInner_euclidTimeVec_right, mul_one]
  rw [h1]
  conv_lhs => rw [← euclidRotApply_su2Conj_euclidTimeVec U 1]
  rw [euclidInner_euclidRotApply, euclidInner_euclidTimeVec_right, mul_one]

theorem euclidTimeReflect_euclidRotApply_su2Conj (U : SU2) (x : Fin 4 → ℝ) :
    euclidTimeReflect (euclidRotApply U (su2Conj U) x) =
      euclidRotApply U (su2Conj U) (euclidTimeReflect x) := by
  have h_decomp : ∀ y : Fin 4 → ℝ,
      euclidTimeReflect y = y + (-2 * y 0) • euclidTimeVec 1 := by
    intro y
    ext μ
    fin_cases μ
    · simp [euclidTimeReflect, euclidTimeVec]; ring
    all_goals simp [euclidTimeReflect, euclidTimeVec]
  rw [h_decomp, h_decomp, euclidRotApply_add, euclidRotApply_smul,
      euclidRotApply_su2Conj_euclidTimeVec, euclidRotApply_su2Conj_time]

theorem euclidRotN_su2Conj_mem_posOrderedEuclidN (n : ℕ) (U : SU2)
    {x : Fin n → Fin 4 → ℝ} (hx : x ∈ posOrderedEuclidN n) :
    euclidRotN n U (su2Conj U) x ∈ posOrderedEuclidN n := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · dsimp [euclidRotN]
    rw [euclidRotOfSU2_mulVec, euclidRotApply_su2Conj_time]
    exact hx.1 i
  · dsimp [euclidRotN]
    rw [euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec,
        euclidRotApply_su2Conj_time, euclidRotApply_su2Conj_time]
    exact hx.2 i hi

def osConfigPointRot (U : SU2) (A : OSConfig ι) : OSConfig ι :=
  ⟨A.1, (A.2.1, ⟨euclidRotN A.1 U (su2Conj U) A.2.2.val,
    euclidRotN_su2Conj_mem_posOrderedEuclidN A.1 U A.2.2.property⟩)⟩

lemma osConcatPoint_euclidRotN_su2Conj (j k : ℕ) (U : SU2)
    (x : Fin j → Fin 4 → ℝ) (y : Fin k → Fin 4 → ℝ) :
    osConcatPoint j k (euclidRotN j U (su2Conj U) x) (euclidRotN k U (su2Conj U) y) =
      euclidRotN (j + k) U (su2Conj U) (osConcatPoint j k x y) := by
  ext m μ
  by_cases hm : m.val < j
  · have h_eq : m = Fin.castAdd k ⟨m.val, hm⟩ := by ext; rfl
    rw [h_eq, osConcatPoint_castAdd]
    change euclidTimeReflect (euclidRotOfSU2 U (su2Conj U) *ᵥ x (Fin.rev ⟨m.val, hm⟩)) μ =
      (euclidRotOfSU2 U (su2Conj U) *ᵥ osConcatPoint j k x y (Fin.castAdd k ⟨m.val, hm⟩)) μ
    rw [osConcatPoint_castAdd, euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec,
        euclidTimeReflect_euclidRotApply_su2Conj]
  · have h_ge : j ≤ m.val := by omega
    have h_eq : m = Fin.natAdd j ⟨m.val - j, Nat.sub_lt_left_of_lt_add h_ge m.isLt⟩ := by
      ext; dsimp; omega
    rw [h_eq, osConcatPoint_natAdd]
    change (euclidRotOfSU2 U (su2Conj U) *ᵥ y ⟨m.val - j, _⟩) μ =
      (euclidRotOfSU2 U (su2Conj U) *ᵥ osConcatPoint j k x y (Fin.natAdd j ⟨m.val - j, _⟩)) μ
    rw [osConcatPoint_natAdd]

def OSScalarRotInvariant (𝒮 : SchwingerFamily ι) : Prop :=
  ∀ (n : ℕ) (U : SU2) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ orderedEuclidN n →
    𝒮 n α (euclidRotN n U (su2Conj U) x) = 𝒮 n α x

theorem osKernel_pointRot_invariant {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (𝒮 : SchwingerFamily ι) (hrot : OSScalarRotInvariant 𝒮)
    (U : SU2) (A B : OSConfig ι) :
    osKernel S 𝒮 (osConfigPointRot U A) (osConfigPointRot U B) =
      osKernel S 𝒮 A B := by
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  dsimp [osKernel, osConfigPointRot]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  congr 1
  rw [osConcatPoint_euclidRotN_su2Conj]
  exact hrot (j + k) U (osConcatIdx j k β α') (osConcatPoint j k x y)
    (osConcatPoint_mem_orderedEuclidN j k hx hy)

def osSpatialRotLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (U : SU2) :
    OSPreHilbertSpace D →ₗ[ℂ] OSPreHilbertSpace D :=
  osLiftConfigMap D (osConfigPointRot U)

theorem inner_osSpatialRotLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSScalarRotInvariant D.𝒮)
    (U : SU2) (Ψ Φ : OSPreHilbertSpace D) :
    ⟪osSpatialRotLM D U Ψ, osSpatialRotLM D U Φ⟫_ℂ = ⟪Ψ, Φ⟫_ℂ := by
  unfold osSpatialRotLM
  rw [inner_osLiftConfigMap D (osConfigPointRot U) (osConfigPointRot U) Ψ Φ,
      OSPreHilbertSpace.inner_def]
  unfold osPreInner
  refine Finsupp.sum_congr (fun A _ => Finsupp.sum_congr (fun B _ => ?_))
  rw [osKernel_pointRot_invariant S D.𝒮 hrot U A B]

theorem norm_osSpatialRotLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSScalarRotInvariant D.𝒮)
    (U : SU2) (Ψ : OSPreHilbertSpace D) :
    ‖osSpatialRotLM D U Ψ‖ = ‖Ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_osSpatialRotLM D hrot U Ψ Ψ]

def osSpatialRotPreCLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSScalarRotInvariant D.𝒮) (U : SU2) :
    OSPreHilbertSpace D →L[ℂ] OSPreHilbertSpace D :=
  (osSpatialRotLM D U).mkContinuous 1 (fun Ψ => by
    rw [one_mul, norm_osSpatialRotLM D hrot U Ψ])

def osSpatialRot {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSScalarRotInvariant D.𝒮) (U : SU2) :
    OSHilbert D →L[ℂ] OSHilbert D :=
  (osSpatialRotPreCLM D hrot U).completion

@[simp]
lemma osSpatialRot_toOSHilbert {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSScalarRotInvariant D.𝒮)
    (U : SU2) (Ψ : OSPreHilbertSpace D) :
    osSpatialRot D hrot U (toOSHilbert D Ψ) =
      toOSHilbert D (osSpatialRotLM D U Ψ) :=
  ContinuousLinearMap.completion_apply_coe (osSpatialRotPreCLM D hrot U) Ψ

theorem inner_osSpatialRot {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSScalarRotInvariant D.𝒮)
    (U : SU2) (x y : OSHilbert D) :
    ⟪osSpatialRot D hrot U x, osSpatialRot D hrot U y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ Φ =>
    change ⟪osSpatialRot D hrot U (toOSHilbert D Ψ),
        osSpatialRot D hrot U (toOSHilbert D Φ)⟫_ℂ =
      ⟪toOSHilbert D Ψ, toOSHilbert D Φ⟫_ℂ
    rw [osSpatialRot_toOSHilbert, osSpatialRot_toOSHilbert,
        inner_toOSHilbert, inner_toOSHilbert, inner_osSpatialRotLM D hrot U Ψ Φ]

omit [Fintype ι] [DecidableEq ι] in
lemma osConfigPointRot_comm_osConfigTimeShift
    (U : SU2) (τ : ℝ) (hτ : 0 ≤ τ) :
    osConfigPointRot (ι := ι) U ∘ osConfigTimeShift τ hτ =
      osConfigTimeShift τ hτ ∘ osConfigPointRot U := by
  ext (A : OSConfig ι) : 1
  simp only [Function.comp_apply, osConfigPointRot, osConfigTimeShift]
  refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Subtype.ext ?_)))
  ext i μ
  dsimp [euclidRotN]
  rw [euclidRotOfSU2_mulVec, euclidRotApply_add, euclidRotApply_su2Conj_euclidTimeVec,
      ← euclidRotOfSU2_mulVec]
  rfl

theorem osSpatialRot_comm_osContractionSemigroup
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hrot : OSScalarRotInvariant D.𝒮)
    (hcontr : OSContractionCondition D) (U : SU2) (τ : ℝ) (hτ : 0 ≤ τ) :
    (osSpatialRot D hrot U).comp (osContractionSemigroup D hcontr τ hτ) =
      (osContractionSemigroup D hcontr τ hτ).comp (osSpatialRot D hrot U) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osSpatialRot D hrot U (osContractionSemigroup D hcontr τ hτ (toOSHilbert D Ψ)) =
      osContractionSemigroup D hcontr τ hτ (osSpatialRot D hrot U (toOSHilbert D Ψ))
    rw [osContractionSemigroup_toOSHilbert, osSpatialRot_toOSHilbert,
        osSpatialRot_toOSHilbert, osContractionSemigroup_toOSHilbert]
    congr 1
    dsimp [osSpatialRotLM, osTimeShiftLM]
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← osLiftConfigMap_comp, ← osLiftConfigMap_comp,
        osConfigPointRot_comm_osConfigTimeShift]

def rightHalfPlane : Set ℂ := {z : ℂ | 0 ≤ z.re}

def openRightHalfPlane : Set ℂ := {z : ℂ | 0 < z.re}

lemma zero_mem_rightHalfPlane : (0 : ℂ) ∈ rightHalfPlane := by
  simp [rightHalfPlane]

lemma add_mem_rightHalfPlane {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ rightHalfPlane) (h₂ : z₂ ∈ rightHalfPlane) :
    z₁ + z₂ ∈ rightHalfPlane := by
  simp only [rightHalfPlane, Set.mem_ofPred_eq, Complex.add_re] at h₁ h₂ ⊢
  linarith

lemma ofReal_mem_rightHalfPlane {τ : ℝ} (hτ : 0 ≤ τ) :
    (τ : ℂ) ∈ rightHalfPlane := by
  simpa [rightHalfPlane] using hτ

lemma star_mem_rightHalfPlane {z : ℂ} (hz : z ∈ rightHalfPlane) :
    star z ∈ rightHalfPlane := by
  simpa [rightHalfPlane] using hz

lemma mul_I_mem_rightHalfPlane (t : ℝ) :
    Complex.I * (t : ℂ) ∈ rightHalfPlane := by
  simp [rightHalfPlane]

lemma add_mul_I_mem_rightHalfPlane {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    (τ : ℂ) + Complex.I * (t : ℂ) ∈ rightHalfPlane :=
  add_mem_rightHalfPlane (ofReal_mem_rightHalfPlane hτ) (mul_I_mem_rightHalfPlane t)

structure OSHolomorphicSemigroup {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D) where
  Z : ∀ z : ℂ, z ∈ rightHalfPlane → (OSHilbert D →L[ℂ] OSHilbert D)
  real_eq : ∀ (τ : ℝ) (hτ : 0 ≤ τ),
    Z (τ : ℂ) (ofReal_mem_rightHalfPlane hτ) = osContractionSemigroup D hcontr τ hτ
  map_add : ∀ (z₁ z₂ : ℂ) (h₁ : z₁ ∈ rightHalfPlane) (h₂ : z₂ ∈ rightHalfPlane),
    Z (z₁ + z₂) (add_mem_rightHalfPlane h₁ h₂) = (Z z₁ h₁).comp (Z z₂ h₂)
  vacuum : ∀ (z : ℂ) (hz : z ∈ rightHalfPlane),
    Z z hz (osVacuum D) = osVacuum D
  contraction : ∀ (z : ℂ) (hz : z ∈ rightHalfPlane) (x : OSHilbert D),
    ‖Z z hz x‖ ≤ ‖x‖
  adjoint_symm : ∀ (z : ℂ) (hz : z ∈ rightHalfPlane) (x y : OSHilbert D),
    ⟪Z z hz x, y⟫_ℂ = ⟪x, Z (star z) (star_mem_rightHalfPlane hz) y⟫_ℂ
  comm_spatial : ∀ (htrans : OSTranslationInvariant D.𝒮) (a : Fin 3 → ℝ)
    (z : ℂ) (hz : z ∈ rightHalfPlane),
    (osSpatialTranslate D htrans a).comp (Z z hz) =
      (Z z hz).comp (osSpatialTranslate D htrans a)

namespace OSHolomorphicSemigroup

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}

@[simp]
theorem map_zero (ℰ : OSHolomorphicSemigroup D hcontr) :
    ℰ.Z 0 zero_mem_rightHalfPlane = ContinuousLinearMap.id ℂ (OSHilbert D) := by
  have h := ℰ.real_eq 0 le_rfl
  simpa using h.trans (osContractionSemigroup_zero D hcontr)

theorem opNorm_le_one (ℰ : OSHolomorphicSemigroup D hcontr)
    (z : ℂ) (hz : z ∈ rightHalfPlane) :
    ‖ℰ.Z z hz‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    simpa using ℰ.contraction z hz x)

theorem decomp_real_imag (ℰ : OSHolomorphicSemigroup D hcontr)
    (τ : ℝ) (hτ : 0 ≤ τ) (t : ℝ) :
    ℰ.Z ((τ : ℂ) + Complex.I * (t : ℂ)) (add_mul_I_mem_rightHalfPlane hτ t) =
      (osContractionSemigroup D hcontr τ hτ).comp
        (ℰ.Z (Complex.I * (t : ℂ)) (mul_I_mem_rightHalfPlane t)) := by
  rw [ℰ.map_add (τ : ℂ) (Complex.I * (t : ℂ)) (ofReal_mem_rightHalfPlane hτ)
      (mul_I_mem_rightHalfPlane t), ℰ.real_eq]

def realTimeUnitary (ℰ : OSHolomorphicSemigroup D hcontr) (t : ℝ) :
    OSHilbert D →L[ℂ] OSHilbert D :=
  ℰ.Z (Complex.I * (t : ℂ)) (mul_I_mem_rightHalfPlane t)

@[simp]
theorem realTimeUnitary_zero (ℰ : OSHolomorphicSemigroup D hcontr) :
    ℰ.realTimeUnitary 0 = ContinuousLinearMap.id ℂ (OSHilbert D) := by
  unfold realTimeUnitary
  have h0 : Complex.I * ((0 : ℝ) : ℂ) = 0 := by simp
  have h_congr : ℰ.Z (Complex.I * ((0 : ℝ) : ℂ)) (mul_I_mem_rightHalfPlane 0) =
      ℰ.Z 0 zero_mem_rightHalfPlane := by
    congr 1
  rw [h_congr, ℰ.map_zero]

theorem realTimeUnitary_add (ℰ : OSHolomorphicSemigroup D hcontr) (t₁ t₂ : ℝ) :
    ℰ.realTimeUnitary (t₁ + t₂) =
      (ℰ.realTimeUnitary t₁).comp (ℰ.realTimeUnitary t₂) := by
  unfold realTimeUnitary
  have h_eq : Complex.I * ((t₁ + t₂ : ℝ) : ℂ) =
      Complex.I * (t₁ : ℂ) + Complex.I * (t₂ : ℂ) := by
    push_cast; ring
  have h_congr : ℰ.Z (Complex.I * ((t₁ + t₂ : ℝ) : ℂ)) (mul_I_mem_rightHalfPlane (t₁ + t₂)) =
      ℰ.Z (Complex.I * (t₁ : ℂ) + Complex.I * (t₂ : ℂ))
        (add_mem_rightHalfPlane (mul_I_mem_rightHalfPlane t₁) (mul_I_mem_rightHalfPlane t₂)) := by
    congr 1
  rw [h_congr, ℰ.map_add]

@[simp]
theorem realTimeUnitary_vacuum (ℰ : OSHolomorphicSemigroup D hcontr) (t : ℝ) :
    ℰ.realTimeUnitary t (osVacuum D) = osVacuum D :=
  ℰ.vacuum _ _

theorem realTimeUnitary_neg_comp (ℰ : OSHolomorphicSemigroup D hcontr) (t : ℝ) :
    (ℰ.realTimeUnitary (-t)).comp (ℰ.realTimeUnitary t) =
      ContinuousLinearMap.id ℂ (OSHilbert D) := by
  rw [← ℰ.realTimeUnitary_add, neg_add_cancel, ℰ.realTimeUnitary_zero]

theorem realTimeUnitary_comp_neg (ℰ : OSHolomorphicSemigroup D hcontr) (t : ℝ) :
    (ℰ.realTimeUnitary t).comp (ℰ.realTimeUnitary (-t)) =
      ContinuousLinearMap.id ℂ (OSHilbert D) := by
  rw [← ℰ.realTimeUnitary_add, add_neg_cancel, ℰ.realTimeUnitary_zero]

theorem inner_realTimeUnitary (ℰ : OSHolomorphicSemigroup D hcontr)
    (t : ℝ) (x y : OSHilbert D) :
    ⟪ℰ.realTimeUnitary t x, ℰ.realTimeUnitary t y⟫_ℂ = ⟪x, y⟫_ℂ := by
  unfold realTimeUnitary
  rw [ℰ.adjoint_symm]
  have h_star : star (Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) := by
    simp [Complex.conj_I, mul_comm]
  have h_congr : ℰ.Z (star (Complex.I * (t : ℂ)))
      (star_mem_rightHalfPlane (mul_I_mem_rightHalfPlane t)) =
      ℰ.realTimeUnitary (-t) := by
    unfold realTimeUnitary
    congr 1
  rw [h_congr]
  change ⟪x, ((ℰ.realTimeUnitary (-t)).comp (ℰ.realTimeUnitary t)) y⟫_ℂ = ⟪x, y⟫_ℂ
  rw [ℰ.realTimeUnitary_neg_comp, ContinuousLinearMap.id_apply]

@[simp]
theorem norm_realTimeUnitary (ℰ : OSHolomorphicSemigroup D hcontr)
    (t : ℝ) (x : OSHilbert D) :
    ‖ℰ.realTimeUnitary t x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      ℰ.inner_realTimeUnitary t x x]

end OSHolomorphicSemigroup

def spatialPart (a : Fin 4 → ℝ) : Fin 3 → ℝ :=
  fun i => a i.succ

@[simp]
lemma spatialPart_zero : spatialPart 0 = 0 := rfl

@[simp]
lemma spatialPart_add (a b : Fin 4 → ℝ) :
    spatialPart (a + b) = spatialPart a + spatialPart b := rfl

@[simp]
lemma spatialPart_euclidSpatialVec (a : Fin 3 → ℝ) :
    spatialPart (euclidSpatialVec a) = a := by
  ext i
  simp [spatialPart, euclidSpatialVec]


end

end QFT
