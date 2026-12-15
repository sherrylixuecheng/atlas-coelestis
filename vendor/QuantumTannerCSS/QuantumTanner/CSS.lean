import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto

namespace QuantumTanner
open Matrix Module
noncomputable section

abbrev F := ZMod 2
abbrev Word (I : Type*) := I → F
abbrev Code (I : Type*) := Submodule F (Word I)

variable {I : Type*} [Fintype I]

def weight (x : Word I) : ℕ := (Finset.univ.filter (fun i => x i ≠ 0)).card

def bitWeight (t : F) : ℕ := if t ≠ 0 then 1 else 0

@[simp] theorem bitWeight_zero : bitWeight 0 = 0 := by simp [bitWeight]

theorem weight_sum (x : Word I) : weight x = ∑ i, bitWeight (x i) :=
  (Finset.sum_boole (R := ℕ) (fun i => x i ≠ 0) Finset.univ).symm

theorem weight_le_length (x : Word I) : weight x ≤ Fintype.card I :=
  Finset.card_le_univ _

theorem weight_eq_zero {x : Word I} : weight x = 0 ↔ x = 0 := by
  simp [weight, Finset.filter_eq_empty_iff, funext_iff]

abbrev pairing (I : Type*) [Fintype I] : LinearMap.BilinForm F (Word I) :=
  dotProductBilin F F

theorem pairing_nondegenerate : (pairing I).Nondegenerate := by
  constructor
  · exact dotProduct_eq_zero
  · exact fun v h => dotProduct_eq_zero v fun w => (dotProduct_comm v w).trans (h w)

def dual (C : Code I) : Code I := (pairing I).orthogonal C

theorem mem_dual {C : Code I} {x : Word I} : x ∈ dual C ↔ ∀ y ∈ C, y ⬝ᵥ x = 0 := Iff.rfl

@[simp] theorem dual_dual (C : Code I) : dual (dual C) = C :=
  LinearMap.BilinForm.orthogonal_orthogonal (B := pairing I) pairing_nondegenerate
    (fun x y h => (dotProduct_comm y x).trans h) C

theorem finrank_dual (C : Code I) :
    finrank F (dual C) = Fintype.card I - finrank F C := by
  rw [dual, LinearMap.BilinForm.finrank_orthogonal pairing_nondegenerate, finrank_pi]

theorem dual_sup (C D : Code I) : dual (C ⊔ D) = dual C ⊓ dual D := by
  ext x
  constructor
  · intro h
    exact ⟨fun _ hy => h _ ((le_sup_left : C ≤ C ⊔ D) hy), fun _ hy => h _ ((le_sup_right : D ≤ C ⊔ D) hy)⟩
  · rintro ⟨hc, hd⟩ y hy
    have hk : C ⊔ D ≤ LinearMap.ker (pairing I x) :=
      sup_le (fun z hz => (dotProduct_comm x z).trans (hc z hz))
        (fun z hz => (dotProduct_comm x z).trans (hd z hz))
    exact (dotProduct_comm y x).trans (hk hy)

theorem dual_inf (C D : Code I) : dual (C ⊓ D) = dual C ⊔ dual D := by
  rw [← dual_dual (dual C ⊔ dual D), dual_sup, dual_dual, dual_dual]

/-- The minimum of the realized weights. The empty set has value zero. -/
def minWeight (S : Set (Word I)) : ℕ := sInf (weight '' S)

theorem minWeight_le {S : Set (Word I)} {x : Word I} (h : x ∈ S) :
    minWeight S ≤ weight x := Nat.sInf_le ⟨x, h, rfl⟩

theorem minWeight_attained {S : Set (Word I)} (h : S.Nonempty) :
    ∃ x ∈ S, weight x = minWeight S := Nat.sInf_mem (h.image weight)

def classicalDistance (C : Code I) := minWeight {x | x ∈ C ∧ x ≠ 0}

/-- X and Z denote the two stabilizer row spaces. -/
structure CSS (I : Type*) [Fintype I] where
  X : Code I
  Z : Code I
  commute : X ≤ dual Z

namespace CSS
variable (C : CSS I)

def logicalSubspace := C.X.comap (dual C.Z).subtype
def dimension := finrank F ((dual C.Z) ⧸ C.logicalSubspace)
def dX := minWeight {x | x ∈ dual C.Z ∧ x ∉ C.X}
def dZ := minWeight {z | z ∈ dual C.X ∧ z ∉ C.Z}

theorem dimension_eq : C.dimension = Fintype.card I - finrank F C.X - finrank F C.Z := by
  have h := C.logicalSubspace.finrank_quotient_add_finrank
  have he := (Submodule.comapSubtypeEquivOfLe C.commute).finrank_eq
  change finrank F C.logicalSubspace = finrank F C.X at he
  rw [he, finrank_dual] at h
  change C.dimension + _ = _ at h
  omega
end CSS

def rowSpace {R : Type*} (H : Matrix R I F) : Code I := Submodule.span F (Set.range H)

theorem rowSpace_le_dual_iff {R S : Type*} (H : Matrix R I F) (K : Matrix S I F) :
    rowSpace H ≤ dual (rowSpace K) ↔ H * K.transpose = 0 := by
  rw [rowSpace, Submodule.span_le]
  constructor
  · intro h
    ext r s
    exact (dotProduct_comm (H r) (K s)).trans
      (h (Set.mem_range_self r) _ (Submodule.subset_span (Set.mem_range_self s)))
  · rintro h _ ⟨r, rfl⟩ y hy
    have hk : rowSpace K ≤ LinearMap.ker (pairing I (H r)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨s, rfl⟩
      exact congrFun (congrFun h r) s
    exact (dotProduct_comm y (H r)).trans (hk hy)

def ofMatrices {R S : Type*} (H : Matrix R I F) (K : Matrix S I F)
    (h : H * K.transpose = 0) : CSS I :=
  ⟨rowSpace H, rowSpace K, (rowSpace_le_dual_iff H K).mpr h⟩

theorem dimension_ofMatrices {R S : Type*} [Finite R] [Finite S]
    (H : Matrix R I F) (K : Matrix S I F) (h : H * K.transpose = 0) :
    (ofMatrices H K h).dimension = Fintype.card I - H.rank - K.rank := by
  rw [CSS.dimension_eq, H.rank_eq_finrank_span_row, K.rank_eq_finrank_span_row]
  rfl

def checkWeight {R : Type*} (H : Matrix R I F) (r : R) := weight (H r)
def qubitDegree {R S : Type*} [Fintype R] [Fintype S]
    (H : Matrix R I F) (K : Matrix S I F) (i : I) :=
  weight (fun r => H r i) + weight (fun s => K s i)

structure Presentation where
  Q : Type
  RX : Type
  RZ : Type
  [fq : Fintype Q]
  [fx : Fintype RX]
  [fz : Fintype RZ]
  HX : Matrix RX Q F
  HZ : Matrix RZ Q F
  commute : HX * HZ.transpose = 0

attribute [instance] Presentation.fq Presentation.fx Presentation.fz

def AsymptoticallyGoodQLDPC (P : ℕ → Presentation) : Prop :=
  Filter.Tendsto (fun t => Fintype.card (P t).Q) Filter.atTop Filter.atTop ∧
  ∃ (r δ : ℝ) (D : ℕ), 0 < r ∧ 0 < δ ∧ ∀ t,
    let p := P t
    let c := ofMatrices p.HX p.HZ p.commute
    let n : ℝ := Fintype.card p.Q
    r * n ≤ c.dimension ∧ δ * n ≤ c.dX ∧ δ * n ≤ c.dZ ∧
      (∀ i, checkWeight p.HX i ≤ D) ∧ (∀ j, checkWeight p.HZ j ≤ D) ∧
      ∀ q, qubitDegree p.HX p.HZ q ≤ D

end
end QuantumTanner
