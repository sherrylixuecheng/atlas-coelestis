module
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Field

/-! The two-stage FK/uniform-cycle law on a finite labelled graph. -/
@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
abbrev Bit := ZMod 2
abbrev Bits (E : Type*) := E → Bit

structure Graph (V E : Type*) where
  src : E → V
  dst : E → V

variable {V E : Type*} [Fintype E]

def incident (G : Graph V E) : Matrix V E Bit := fun x e =>
  (if x = G.src e then 1 else 0) + (if x = G.dst e then 1 else 0)

def openSpace (η : Finset E) : Submodule Bit (Bits E) where
  carrier := {s | ∀ e ∉ η, s e = 0}
  zero_mem' := by simp
  add_mem' := by intro s t hs ht e he; simp [hs e he,ht e he]
  smul_mem' := by intro a s h e he; simp [h e he]

def cycles (G : Graph V E) (η : Finset E) : Submodule Bit (Bits E) :=
  LinearMap.ker (incident G).mulVecLin ⊓ openSpace η

/-- Quotient by the identifications across all occupied edges. Isolated vertices
are included as singleton components. -/
def Component (G : Graph V E) (η : Finset E) := Quot (fun a b => ∃ e ∈ η, G.src e = a ∧ G.dst e = b)

def clusters (G : Graph V E) (η : Finset E) := Nat.card (Component G η)

def bondFactor (p : E → ℝ) (η : Finset E) (e : E) := if e ∈ η then p e else 1-p e
def weight (G : Graph V E) (p : E → ℝ) (η : Finset E) : ℝ :=
  2 ^ clusters G η * ∏ e, bondFactor p η e
def partition (G : Graph V E) (p : E → ℝ) := ∑ η : Finset E, weight G p η
def graphLaw (G : Graph V E) (p : E → ℝ) (η : Finset E) := weight G p η / partition G p
def admissible (p : E → ℝ) := ∀ e, 0 ≤ p e ∧ p e ≤ 1

def parameter (w : E → ℝ) (e : E) := 2 * Real.exp (-w e) / (1 + Real.exp (-w e))
omit [Fintype E] in
theorem parameter_mem {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) : admissible (parameter w) := by
  intro e
  have hx := Real.exp_pos (-w e)
  have upper : Real.exp (-w e) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hw e])
  exact ⟨by unfold parameter; positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem weight_nonneg (G : Graph V E) {p : E → ℝ} (hp : admissible p) (η : Finset E) :
    0 ≤ weight G p η := by
  apply mul_nonneg (by positivity)
  exact Finset.prod_nonneg fun e _ => by
    unfold bondFactor; split <;> linarith [(hp e).1,(hp e).2]

theorem partition_pos (G : Graph V E) {p : E → ℝ} (hp : admissible p) : 0 < partition G p := by
  let η := Finset.univ.filter fun e => p e = 1
  apply Finset.sum_pos' (fun t _ => weight_nonneg G hp t)
  refine ⟨η,Finset.mem_univ _,mul_pos (by positivity) (Finset.prod_pos fun e _ => ?_)⟩
  by_cases h : p e = 1
  · simp [bondFactor,η,h]
  · simp only [bondFactor,η,Finset.mem_filter,Finset.mem_univ,true_and,h,ite_false]
    exact sub_pos.mpr (lt_of_le_of_ne (hp e).2 h)

theorem graphLaw_nonneg (G : Graph V E) {p : E → ℝ} (hp : admissible p) (η) : 0 ≤ graphLaw G p η :=
  div_nonneg (weight_nonneg G hp η) (partition_pos G hp).le
theorem graphLaw_sum (G : Graph V E) {p : E → ℝ} (hp : admissible p) : ∑ η, graphLaw G p η = 1 := by
  simp only [graphLaw,← Finset.sum_div]
  exact div_self (partition_pos G hp).ne'

def uniform {X : Type*} [Finite X] (A : X → Prop) : ℝ := (Nat.card {x // A x} : ℝ) / Nat.card X
theorem uniform_nonneg {X : Type*} [Finite X] (A : X → Prop) : 0 ≤ uniform A := by
  unfold uniform; positivity
theorem uniform_le_one {X : Type*} [Finite X] [Nonempty X] (A : X → Prop) : uniform A ≤ 1 := by
  apply (div_le_one (by exact_mod_cast (Nat.card_pos : 0 < Nat.card X))).mpr
  exact_mod_cast Nat.card_le_card_of_injective (Subtype.val : {x // A x} → X) Subtype.val_injective
theorem uniform_mono {X : Type*} [Finite X] {A B : X → Prop} (h : ∀ x, A x → B x) :
    uniform A ≤ uniform B := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective (fun x : {x // A x} => (⟨x.1,h _ x.2⟩ : {x // B x}))
    (by intro x y e; exact Subtype.ext (congrArg (fun z : {x // B x} => z.val) e))

def restricted (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (η : Finset E) :=
  H.comp (cycles G η).subtype
def windRank (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (η : Finset E) :=
  Module.finrank Bit (LinearMap.range (restricted G H η))
def nullRate (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (η : Finset E) : ℝ :=
  uniform fun s : cycles G η => H s = 0
def normalizer (G : Graph V E) (p : E → ℝ) (H : Bits E →ₗ[Bit] Bits (Fin 4)) :=
  ∑ η, graphLaw G p η * nullRate G H η

theorem rank_le_four (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (η) : windRank G H η ≤ 4 := by
  simpa [windRank,Module.finrank_pi] using (LinearMap.range (restricted G H η)).finrank_le

theorem nullRate_eq (G : Graph V E) (H : Bits E →ₗ[Bit] Bits (Fin 4)) (η) :
    nullRate G H η = 1 / (2:ℝ) ^ windRank G H η := by
  let f := restricted G H η
  change (Nat.card (LinearMap.ker f) : ℝ) / Nat.card (cycles G η) = _
  rw [Module.natCard_eq_pow_finrank (K:=Bit) (V:=LinearMap.ker f),
    Module.natCard_eq_pow_finrank (K:=Bit) (V:=cycles G η),Nat.card_zmod,
    ← f.finrank_range_add_finrank_ker, pow_add]
  push_cast
  change _ = 1 / (2:ℝ)^Module.finrank Bit (LinearMap.range f)
  field_simp

theorem rank_normalizer (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) :
    normalizer G p H = ∑ η, graphLaw G p η / (2:ℝ) ^ windRank G H η ∧
    1/16 ≤ normalizer G p H := by
  refine ⟨by simp [normalizer,nullRate_eq,div_eq_mul_inv],?_⟩
  calc
    (1:ℝ)/16 = (∑ η, graphLaw G p η) * (1/16) := by rw [graphLaw_sum G hp,one_mul]
    _ = _ := Finset.sum_mul ..
    _ ≤ _ := Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left (by
      rw [nullRate_eq]
      apply one_div_le_one_div_of_le (by positivity)
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (rank_le_four G H η)).trans (by norm_num))
      (graphLaw_nonneg G hp η)

/-- The numerator is measured in the joint law before conditioning. -/
def conditioned (G : Graph V E) (p : E → ℝ) (H : Bits E →ₗ[Bit] Bits (Fin 4))
    (A : Bits E → Prop) :=
  (∑ η, graphLaw G p η * uniform (fun s : cycles G η => H s = 0 ∧ A s)) / normalizer G p H
def graphEvent (G : Graph V E) (p : E → ℝ) (B : Finset E → Prop) :=
  ∑ η, if B η then graphLaw G p η else 0

theorem conditioned_event (G : Graph V E) {p : E → ℝ} (hp : admissible p)
    (H : Bits E →ₗ[Bit] Bits (Fin 4)) (A : Bits E → Prop) (B : Finset E → Prop)
    (implies : ∀ η (s : cycles G η), H s = 0 → A s → B η) :
    conditioned G p H A ≤ graphEvent G p B / normalizer G p H := by
  apply div_le_div_of_nonneg_right _ ((by norm_num : (0:ℝ) ≤ 1/16).trans (rank_normalizer G hp H).2)
  apply Finset.sum_le_sum
  intro η _
  by_cases h : B η
  · simpa only [ite_eq_left h] using mul_le_of_le_one_right (graphLaw_nonneg G hp η)
      (uniform_le_one (fun s : cycles G η => H s = 0 ∧ A s))
  · have none : IsEmpty {s : cycles G η // H s = 0 ∧ A s} :=
      ⟨fun s => h (implies η s.1 s.2.1 s.2.2)⟩
    simp [h,uniform]

end
end PaperA.FK
