import OptimalContacts

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
set_option linter.unusedSectionVars false
namespace Recovery
variable {X I H J K:Type*} [Fintype X] [Fintype I] [Fintype H] [DecidableEq H]

def gain (w:I→ℝ) (s:I→X→ℝ) (O:I→Mat H) (t:ℝ) (x:X) : Mat H :=
  scale (1-t) 1+∑i,scale (t*w i*s i x) (O i)

def score (A:X→Mat H) (M:POVM X H) : ℝ := ∑x,ev (M.effect x) (A x)

theorem payoff (A:X→Mat H) (h:physical A) (w:I→ℝ) (s:I→X→ℝ) (O:I→Mat H) (t:ℝ) :
    (∑x,ev (gain w s O t x) (A x))=1-t+t*∑i,w i*bias (s i) A (O i) := by
  have each (i:I) (x:X) :
      t*w i*s i x*ev (O i) (A x)=(t*w i)*(s i x*ev (O i) (A x)) := by ring
  simp only [gain,ev_add,ev_sumL,scale,ev_scale,Finset.sum_add_distrib,each,←Finset.mul_sum]
  change (1-t)*(∑x,mass (A x))+(∑x,∑i,_) = _
  rw [h.2,Finset.sum_comm]
  simp only [←Finset.mul_sum, bias, Finset.mul_sum]; ring

theorem operatorDecoder (A:X→Mat H) (h:physical A) (w:I→ℝ) (s:I→X→ℝ) (O:I→Mat H)
    (t:ℝ) (F:X→Mat H) (p:∀x,(F x).PosSemidef) (total:∑x,F x=1)
    (dom:∀x,(F x-gain w s O t x).PosSemidef) : ∃ M:POVM X H,
      1-score A M ≤ t*(1-∑i,w i*bias (s i) A (O i)) := by
  refine ⟨⟨F,p,total⟩,?_⟩
  have lo:=Finset.sum_le_sum (s:=Finset.univ) (fun x _ => ev_le_of_dom (dom x) (h.1 x))
  rw [payoff A h] at lo
  change 1-(∑x,ev (F x) (A x))≤_
  linarith

def squares [Fintype J] (B:J→Mat H) : Mat H := ∑j,(B j)ᴴ*B j

theorem squaresPos [Fintype J] (B:J→Mat H) : (squares B).PosSemidef :=
  psdSum _ (fun j => Matrix.posSemidef_conjTranspose_mul_self (B j))

theorem sosDecoder [Fintype J] [Fintype K] (A:X→Mat H) (h:physical A)
    (w:I→ℝ) (s:I→X→ℝ) (O:I→Mat H) (t:ℝ)
    (B:X→J→Mat H) (C:X→K→Mat H) (total:∑x,squares (B x)=1)
    (difference:∀x,squares (B x)-squares (C x)=gain w s O t x) : ∃ M:POVM X H,
      1-score A M ≤ t*(1-∑i,w i*bias (s i) A (O i)) := by
  apply operatorDecoder A h w s O t (fun x => squares (B x)) (fun x => squaresPos _) total
  intro x;rw [←difference,sub_sub_cancel];exact squaresPos _

def contrast (s:X→ℝ) (A:X→Mat H) : Mat H := ∑x,scale (s x) (A x)

theorem biasContrast (s:X→ℝ) (A:X→Mat H) (O:Mat H) : bias s A O=ev O (contrast s A) := by
  simp only [bias,contrast,evSumRight, ev_rightScale]

theorem contrastHerm (s:X→ℝ) (A:X→Mat H) (h:physical A) : (contrast s A).IsHermitian := by
  unfold contrast;change (∑x,scale (s x) (A x))ᴴ=_
  simp only [Matrix.conjTranspose_sum,fun x => (hermScale (s x) (h.1 x).1).eq]

theorem chooseSign (A:X→Mat H) (h:physical A) (s:I→X→ℝ) :
    ∃ O:I→Mat H, (∀i, (O i).IsHermitian ∧ O i*O i=1 ∧ observable (O i)) ∧
    ∀ i P, observable P → bias (s i) A P≤bias (s i) A (O i) := by
  classical
  choose O hO using fun i => optimalSign (contrast (s i) A) (contrastHerm _ _ h)
  refine ⟨O,fun i => ⟨(hO i).1,(hO i).2.1,(hO i).2.2.1,(hO i).2.2.2.1⟩,?_⟩
  intro i P hp
  simp only [biasContrast]
  exact (hO i).2.2.2.2 P hp.1 hp.2

theorem optimalDecoderSound [Nonempty X] (A:X→Mat H) (h:physical A)
    (w:I→ℝ) (s:I→X→ℝ) (t:ℝ)
    (op : ∀ O:I→Mat H, (∀i,(O i).IsHermitian ∧ O i*O i=1) →
      ∃ F:X→Mat H,(∀x,(F x).PosSemidef) ∧ (∑x,F x)=1 ∧
        ∀x,(F x-gain w s O t x).PosSemidef) :
    ∃ (O:I→Mat H) (M:POVM X H),
      (∀i,observable (O i) ∧ ∀ P,observable P → bias (s i) A P ≤ bias (s i) A (O i)) ∧
      (∀ N:POVM X H,score A N≤score A M) ∧
      1-score A M ≤ t*(1-∑i,w i*bias (s i) A (O i)) := by
  obtain ⟨O,hO,hopt⟩:=chooseSign A h s
  obtain ⟨F,hpos,hsum,hdom⟩:=op O (fun i => ⟨(hO i).1,(hO i).2.1⟩)
  obtain ⟨N,hN⟩:=operatorDecoder A h w s O t F hpos hsum hdom
  obtain ⟨M,hM⟩:=optimalPOVM A
  refine ⟨O,M,fun i => ⟨(hO i).2.2,hopt i⟩,hM,?_⟩
  have upper : score A N≤score A M:=hM N
  linarith

#print axioms operatorDecoder
#print axioms sosDecoder
#print axioms optimalDecoderSound
end Recovery
