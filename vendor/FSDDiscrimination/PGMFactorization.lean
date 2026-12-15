import Mathlib.Analysis.Matrix.Order
import PGMCore

noncomputable section
open Matrix FiniteRecords
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace WordDecisions
set_option linter.unusedSectionVars false

variable {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]

theorem psdSum (A : X → Mat H) (hA : ∀x,(A x).PosSemidef) : (∑ x,A x).PosSemidef := by
  classical
  refine Finset.sum_induction _ _ (fun a b ha hb => ha.add hb) Matrix.PosSemidef.zero ?_
  exact fun x _ => hA x

theorem kernelFromTotal (A : X → Mat H) (hp : ∀ x,(A x).PosSemidef)
    (Q : Mat H) (hq : (∑ x,A x)*Q=0) (x : X) : A x*Q=0 := by
  classical
  ext i j
  let v : H → ℂ := fun k => Q k j
  let φ := fun M : Mat H => star v ⬝ᵥ (M *ᵥ v)
  have sm (s : Finset X) : φ (∑ u ∈ s,A u)=∑ u ∈ s,φ (A u) := by
    induction s using Finset.induction_on with
    | empty => simp [φ]
    | insert y s hy ih => simp [hy,φ,Matrix.add_mulVec,dotProduct_add] at ih ⊢; exact ih
  have hz : (∑ u,A u) *ᵥ v=0 := by
    funext k
    exact congrArg (fun M : Mat H => M k j) hq
  have sumZero : ∑ u,φ (A u)=0 := by rw [← sm]; simp [φ,hz]
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => (hp u).dotProduct_mulVec_nonneg v)).mp sumZero x (Finset.mem_univ x)
  exact congrFun (((hp x).dotProduct_mulVec_zero_iff (x := v)).mp each) i

theorem psdSand {M B : Mat H} (hm : M.PosSemidef) (hb : B.IsHermitian) :
    (B*M*B).PosSemidef := by simpa only [hb.eq] using hm.conjTranspose_mul_mul_same B

 
theorem pgmFactorization [Nonempty X] (A : X → Mat H) (hp : physical A) :
    ∃ (T : Mat H) (F : POVM X H), T.IsHermitian ∧ ev (T*T) (T*T)=1 ∧
      ∀ x, (T*T)*F.effect x*(T*T)=A x := by
  classical
  let S := ∑ x,A x
  have hS : S.PosSemidef := psdSum _ hp.1
  let U := hS.1.eigenvectorUnitary
  let l := hS.1.eigenvalues
  let k := fun i => Real.sqrt (l i)
  let p := fun i => if k i=0 then (0:ℝ) else 1
  let R := rep U k
  let Z := rep U (fun i => (k i)⁻¹)
  let P := rep U p
  let Q := rep U (fun i => 1-p i)
  have eig : rep U l=S := spectralRep hS.1
  have ksq i : k i*k i=l i := Real.mul_self_sqrt (hS.eigenvalues_nonneg i)
  have kpos i : 0≤k i := Real.sqrt_nonneg _
  have hR : R.PosSemidef := (rep_pos_iff _ _).mpr kpos
  have hZ : Z.IsHermitian := rep_herm _ _
  have hP : P.IsHermitian := rep_herm _ _
  have qpos : Q.PosSemidef := (rep_pos_iff _ _).mpr (fun i => by dsimp [p]; split <;> norm_num)
  have addPQ : P+Q=1 := by
    rw [show P+Q=rep U (fun i => p i+(1-p i)) from (rep_add _ _ _).symm]
    simpa using rep_one U
  have rr : R*R=S := by unfold R; rw [← rep_mul]; simpa only [ksq] using eig
  have rz : R*Z=P := by
    unfold R Z P
    rw [←rep_mul]
    apply congrArg (rep U)
    funext i
    by_cases h:k i=0 <;> simp [p,h]
  have zr : Z*R=P := by
    unfold R Z P
    rw [←rep_mul]
    apply congrArg (rep U)
    funext i
    by_cases h:k i=0 <;> simp [p,h]
  have zsz : Z*S*Z=P := by
    rw [←rr]
    calc
      _ = (Z*R)*(R*Z) := by noncomm_ring
      _ = P := by rw [zr,rz]; unfold P; rw [←rep_mul]; apply congrArg (rep U); funext i; by_cases h:k i=0 <;> simp [p,h]
  have rq : R*Q=0 := by
    unfold R Q
    rw [←rep_mul]
    have f : (fun i => k i * (1-p i))=fun _ => 0 := by funext i; by_cases h:k i=0 <;> simp [p,h]
    rw [f]
    simp [rep]
  have sq : S*Q=0 := by rw [←rr,mul_assoc,rq,mul_zero]
  have aq (x:X) : A x*Q=0 := kernelFromTotal A hp.1 Q sq x
  have pa (x:X) : P*A x=A x := by
    have e := congrArg Matrix.conjTranspose (aq x)
    rw [Matrix.conjTranspose_mul,qpos.1.eq,(hp.1 x).1.eq,Matrix.conjTranspose_zero] at e
    calc P*A x = (P+Q)*A x := by rw [add_mul,e,add_zero]
         _ = _ := by rw [addPQ,one_mul]
  have ap (x:X) : A x*P=A x := by
    simpa only [Matrix.conjTranspose_mul,hP.eq,(hp.1 x).1.eq] using congrArg Matrix.conjTranspose (pa x)
  let x₀ : X := Classical.arbitrary X
  let F : POVM X H :=
    { effect := fun x => Z*A x*Z + if x=x₀ then Q else 0
      psd := fun x => (psdSand (hp.1 x) hZ).add (by split <;> first | exact qpos | exact Matrix.PosSemidef.zero)
      complete := by
        rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]
        change Z*S*Z+_=_
        simpa [zsz] using addPQ }
  refine ⟨CFC.sqrt R,F,(CFC.sqrt_nonneg R).isSelfAdjoint,?_,?_⟩
  · rw [CFC.sqrt_mul_sqrt_self R hR.nonneg]
    change (trace (R*R)).re=1
    rw [rr]
    have h := hp.2
    simpa [S,mass,ev,trace_sum,Complex.re_sum] using h
  · intro x
    rw [CFC.sqrt_mul_sqrt_self R hR.nonneg]
    change R*(Z*A x*Z + if x=x₀ then Q else 0)*R=A x
    rw [mul_add,add_mul,show R*(Z*A x*Z)*R=(R*Z)*A x*(Z*R) by noncomm_ring,rz,zr,pa,ap]
    by_cases h:x=x₀ <;> simp [h,rq]
#print axioms pgmFactorization
end WordDecisions
