import PGMFactorization

noncomputable section
open Matrix FiniteRecords
open scoped ComplexOrder
namespace WordDecisions
set_option linter.unusedSectionVars false

variable {X I H : Type*} [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]

theorem evSumR (s : X → ℝ) (B : X → Mat H) (O : Mat H) :
    ev O (∑ x,scale (s x) (B x))=bias s B O := by
  unfold bias
  rw [evSym,ev_sumL]
  apply Finset.sum_congr rfl
  intro x _
  rw [scale,ev_scale,evSym]

theorem optimalInvolution (s : X → ℝ) (A : X → Mat H) (hA : physical A) (b : ℝ)
    (hb : (∃ O,observable O ∧ bias s A O=b) ∧ ∀ O,observable O → bias s A O≤b) :
    ∃ O : Mat H,O.IsHermitian ∧ O*O=1 ∧ bias s A O=b := by
  let Δ := ∑ x,scale (s x) (A x)
  have hD : Δ.IsHermitian := by
    change (∑x,scale (s x) (A x))ᴴ=_
    simp [Δ,Matrix.conjTranspose_sum,scale,Matrix.conjTranspose_smul,fun x => (hA.1 x).1.eq]
  obtain ⟨S,her,inv,z,p,opt⟩ := optimalSign Δ hD
  obtain ⟨⟨O,hO,he⟩,bound⟩ := hb
  refine ⟨S,her,inv,le_antisymm (bound S ⟨z,p⟩) ?_⟩
  rw [←he,←evSumR,←evSumR]
  exact opt O hO.1 hO.2

 
theorem commonPGM (a : I → X → ℝ) (A : X → Mat H) (hA : physical A)
    (b : I → ℝ) (hb : reaches a A b) :
    ∃ F : POVM X H, ∀ i, (b i)^2 ≤
      ∑ x, ∑ y, (a i x*a i y)*ev (F.effect y) (A x) := by
  classical
  obtain ⟨T,F,hT,hn,hfac⟩ := pgmFactorization A hA
  let B := fun x => T*F.effect x*T
  have tf (x:X) : T*B x*T=A x := by rw [←hfac x]; unfold B; noncomm_ring
  have gram (x y:X) : ev (B y) (B x)=ev (F.effect y) (A x) := by
    change ev (T*F.effect y*T) (B x)=_
    rw [evSand,tf]
  refine ⟨F,?_⟩
  intro i
  obtain ⟨O,hO,hInv,score⟩:=optimalInvolution (a i) A hA (b i) (hb i)
  let Δ := ∑ x,scale (a i x) (B x)
  have hD : Δ.IsHermitian := by
    change (∑x,scale (a i x) (B x))ᴴ=_
    simp [Δ,Matrix.conjTranspose_sum,scale,Matrix.conjTranspose_smul,
      fun x => (hermSand hT (F.psd x).1).eq,B]
  have hs : ev O (T*Δ*T)=b i := by
    rw [←score,←evSumR]
    apply congrArg (ev O)
    simp only [Δ, Finset.mul_sum,Finset.sum_mul,scale, Matrix.mul_smul,Matrix.smul_mul,tf]
  have main := binarySandwichPGM hT hO hD hInv hn
  rw [hs] at main
  calc (b i)^2 ≤ ev Δ Δ := main
       _ = ∑ x, ∑ y, (a i x*a i y)*ev (F.effect y) (A x) := by
         unfold Δ
         rw [evSumR]
         unfold bias
         simp only [ev_sumL,scale,ev_scale,Finset.mul_sum,gram]
         apply Finset.sum_congr rfl
         intro x _
         apply Finset.sum_congr rfl
         intro y _
         ring

 
theorem cataloguePlane [DecidableEq X] (a : I → X → ℝ) (A : X → Mat H) (hA : physical A)
    (b : I → ℝ) (hb : reaches a A b) (w : I → ℝ) (hw : ∀i,0≤w i) (α β : ℝ)
    (pointwise : ∀ x y, (∑ i,w i*(a i x*a i y)) ≤ α+if x=y then β else 0) :
    ∃ F : POVM X H, (∑ i,w i*(b i)^2) ≤ α+β*∑ x,ev (F.effect x) (A x) := by
  classical
  obtain ⟨F,hF⟩ := commonPGM a A hA b hb
  let J := fun x y => ev (F.effect y) (A x)
  have pos (x y:X) : 0≤J x y := ev_nonneg (F.psd y) (hA.1 x)
  have one : (∑ x,∑ y,J x y)=1 := by
    change (∑ x,∑ y,ev (F.effect y) (A x))=1
    simp only [←ev_sumL,F.complete]
    exact hA.2
  refine ⟨F,?_⟩
  calc
    (∑ i,w i*(b i)^2) ≤ ∑ i,w i*(∑ x,∑ y,(a i x*a i y)*J x y) := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hF i) (hw i))
    _ = ∑ x,∑ y,(∑ i,w i*(a i x*a i y))*J x y := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ ≤ ∑ x,∑ y,(α+if x=y then β else 0)*J x y := by
      exact Finset.sum_le_sum (fun x _ => Finset.sum_le_sum
        (fun y _ => mul_le_mul_of_nonneg_right (pointwise x y) (pos x y)))
    _ = _ := by
      simp only [add_mul,Finset.sum_add_distrib,←Finset.mul_sum,ite_mul,zero_mul,
        Finset.sum_ite_eq,Finset.mem_univ,if_true,one,mul_one,J]

#print axioms commonPGM
#print axioms cataloguePlane
end WordDecisions
