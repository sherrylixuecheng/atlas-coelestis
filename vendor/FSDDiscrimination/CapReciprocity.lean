import OperationalFrontier

 
noncomputable section
set_option linter.unusedSectionVars false
open Matrix FiniteRecords
open scoped ComplexOrder
namespace WordDecisions

variable {X I H : Type*} [Fintype X] [Fintype H] [DecidableEq H]

def scale (c : ℝ) (A : Mat H) : Mat H := (c : ℂ) • A
def mass (A : Mat H) := ev 1 A
def physical (A : X → Mat H) := (∀ x, (A x).PosSemidef) ∧ ∑ x, mass (A x) = 1
def cert (A : X → Mat H) (Y : Mat H) (c : ℝ) :=
  (∀ x, (Y - A x).PosSemidef) ∧ mass Y = c
def observable (O : Mat H) := ((1:Mat H)-O).PosSemidef ∧ ((1:Mat H)+O).PosSemidef

def bias (a : X → ℝ) (A : X → Mat H) (O : Mat H) : ℝ := ∑ x, a x * ev O (A x)
def reaches (a : I → X → ℝ) (A : X → Mat H) (b : I → ℝ) :=
  ∀ i, (∃ O, observable O ∧ bias (a i) A O = b i) ∧
    ∀ O, observable O → bias (a i) A O ≤ b i

def capBody (a : I → X → ℝ) (c : ℝ) (b : I → ℝ) :=
  ∃ (A : X → Mat H) (Y : Mat H), physical A ∧ cert A Y c ∧ reaches a A b

theorem scale_pos {A : Mat H} (ha : A.PosSemidef) {s : ℝ} (hs : 0≤s) :
    (scale s A).PosSemidef := by
  unfold scale
  rw [← spectralRep ha.1, ← rep_scale]
  exact (rep_pos_iff _ _).mpr (fun i => mul_nonneg hs (ha.eigenvalues_nonneg i))

theorem ev_rightScale (O A : Mat H) (s : ℝ) : ev O (scale s A) = s * ev O A := by
  simp [scale, ev, Matrix.mul_smul, trace_smul]

theorem mass_slack (Y A : Mat H) (t : ℝ) : mass (scale t (Y-A))=t*(mass Y-mass A) := by
  simp only [mass,ev_rightScale,ev_sub_right]

theorem negativeObs {O : Mat H} (h : observable O) : observable (-O) := by
  simpa [observable,sub_eq_add_neg, add_comm, and_comm] using h

theorem biasNeg (a : X → ℝ) (A : X → Mat H) (O : Mat H) :
    bias a A (-O) = -bias a A O := by
  simp [bias, ev, neg_mul, Finset.sum_neg_distrib]

def mate (Y : Mat H) (A : X → Mat H) (u : ℝ) (x : X) := scale u (Y - A x)

theorem biasMate (a : X → ℝ) (ha : ∑ x, a x = 0) (A : X → Mat H) (Y O : Mat H) (u : ℝ) :
    bias a (mate Y A u) O = u * bias a A (-O) := by
  rw [biasNeg]
  simp only [bias,mate,ev_rightScale,ev_sub_right]
  have q : (∑ x, a x * ev O Y) = 0 := by rw [← Finset.sum_mul,ha,zero_mul]
  calc
    (∑ x, a x * (u * (ev O Y - ev O (A x)))) =
      u * ((∑ x, a x * ev O Y) - ∑ x, a x * ev O (A x)) := by
        rw [← Finset.sum_sub_distrib,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [q]; ring

theorem mateForward {a : I → X → ℝ} (ha : ∀ i, ∑ x, a i x = 0)
    {A : X → Mat H} {Y : Mat H} {b : I → ℝ} {c u : ℝ} (hu : 0<u)
    (hn : u*((Fintype.card X : ℝ)*c-1)=1) (hA : physical A)
    (hY : cert A Y c) (hb : reaches a A b) :
    physical (mate Y A u) ∧ cert (mate Y A u) (scale u Y) (u*c) ∧
    reaches a (mate Y A u) (fun i => u*b i) := by
  obtain ⟨hp,hnorm⟩ := hA
  obtain ⟨hdom,htr⟩ := hY
  refine ⟨⟨fun x => scale_pos (hdom x) hu.le, ?_⟩,⟨?_,?_⟩,?_⟩
  · simp only [mate, mass_slack, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, htr, hnorm, hn]
  · intro x
    have eq : scale u Y - mate Y A u x = scale u (A x) := by
      simp [scale,mate,smul_sub]
    rw [eq]
    exact scale_pos (hp x) hu.le
  · simp only [mass,ev_rightScale] at htr ⊢
    rw [htr]
  · intro i
    obtain ⟨⟨O,hO,he⟩,hmax⟩ := hb i
    refine ⟨⟨-O,negativeObs hO,?_⟩,?_⟩
    · rw [biasMate _ (ha i), neg_neg,he]
    · intro R hR
      rw [biasMate _ (ha i)]
      exact mul_le_mul_of_nonneg_left (hmax (-R) (negativeObs hR)) hu.le

 
theorem capReciprocity {a : I → X → ℝ} (ha : ∀ i, ∑ x, a i x = 0)
    (b : I → ℝ) (c u : ℝ) (hu : 0<u) (hn : u*((Fintype.card X : ℝ)*c-1)=1) :
    capBody (H:=H) a c b ↔ capBody (H:=H) a (u*c) (fun i => u*b i) := by
  constructor
  · rintro ⟨A,Y,hA,hY,hb⟩
    exact ⟨_,_,mateForward ha hu hn hA hY hb⟩
  · rintro ⟨A,Y,hA,hY,hb⟩
    have hu' : 0 < u⁻¹ := inv_pos.mpr hu
    have hr : u⁻¹*((Fintype.card X : ℝ)*(u*c)-1)=1 := by
      field_simp
      linarith [show (Fintype.card X : ℝ)*(u*c)-1=u by linarith only [hn]]
    obtain ⟨h₁,h₂,h₃⟩ := mateForward ha hu' hr hA hY hb
    refine ⟨mate Y A u⁻¹,scale u⁻¹ Y,h₁,?_,?_⟩
    · simpa [← mul_assoc,hu.ne'] using h₂
    · simpa [← mul_assoc,hu.ne'] using h₃

structure POVM (X H : Type*) [Fintype X] [Fintype H] [DecidableEq H] where
  effect : X → Mat H
  psd : ∀ x, (effect x).PosSemidef
  complete : ∑ x, effect x = 1

 
theorem measurementBound (A : X → Mat H) (Y : Mat H) (c : ℝ)
    (h : cert A Y c) (M : POVM X H) : ∑ x, ev (M.effect x) (A x) ≤ c := by
  calc
    (∑ x, ev (M.effect x) (A x)) ≤ ∑ x, ev (M.effect x) Y := by
      apply Finset.sum_le_sum
      intro x _
      have hp := ev_nonneg (M.psd x) (h.1 x)
      rw [ev_sub_right] at hp
      linarith
    _ = c := by
      have aux (s : Finset X) : (∑ x ∈ s, ev (M.effect x) Y) = ev (∑ x ∈ s, M.effect x) Y := by
        classical
        induction s using Finset.induction_on with
        | empty => simp [ev]
        | insert i s hI ih => simp [hI,ih,ev_add]
      rw [aux,M.complete]
      exact h.2

#print axioms capReciprocity
#print axioms measurementBound
end WordDecisions
