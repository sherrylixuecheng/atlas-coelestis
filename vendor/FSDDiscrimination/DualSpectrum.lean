import SupportBudget

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
namespace Recovery
variable {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]

def unsharp (M:POVM X H) : Mat H := 1-∑x,M.effect x*M.effect x

theorem unsharpPos (M:POVM X H) : (unsharp M).PosSemidef := by
  have each (x:X) : (M.effect x - M.effect x*M.effect x).PosSemidef := by
    let U:=(M.psd x).1.eigenvectorUnitary
    let l:=(M.psd x).1.eigenvalues
    have he:rep U l=M.effect x:=spectralRep (M.psd x).1
    have h1:=effectComplement M x
    rw [←he,←rep_one U,←rep_sub,rep_pos_iff] at h1
    rw [←he,←rep_mul,←rep_sub,rep_pos_iff]
    intro i
    nlinarith only [mul_nonneg ((M.psd x).eigenvalues_nonneg i) (h1 i)]
  have h:= psdSum _ each
  simpa only [Finset.sum_sub_distrib,M.complete,unsharp] using h

theorem dualOperatorBound [Nonempty X] (A:X→Mat H) (ha:physical A) (M:POVM X H) (Y:Mat H)
    (cap:cert A Y (∑x,ev (M.effect x) (A x))) (δ:ℝ) (hδ:0≤δ)
    (floorY:(Y-scale δ 1).PosSemidef) :
    (Y+Y+scale (1-mass Y-δ) 1-∑x,A x).PosSemidef := by
  classical
  let m:=M.effect
  let B:=unsharp M
  let L:=∑x,(1-m x)*A x*(1-m x)
  let C:=∑x,m x*Y*m x
  let S:=∑x,A x
  have hy : Y.IsHermitian := by
    let j:=Classical.arbitrary X
    have h:=((cap.1 j).add (ha.1 j)).1
    rwa [sub_add_cancel] at h
  have aM (x:X) : A x*m x=Y*m x := (sub_eq_zero.mp (by rw [←sub_mul];exact optimalContact A M Y cap x)).symm
  have ma (x:X) : m x*A x=m x*Y := by
    simpa only [m,Matrix.conjTranspose_mul,(M.psd x).1.eq,hy.eq,(ha.1 x).1.eq] using
      congrArg Matrix.conjTranspose (aM x)
  have complete : ∑x,m x=1:=M.complete
  have expansion : L=S-Y-Y+C := by
    have term (x:X) : (1-m x)*A x*(1-m x)=A x-m x*Y-Y*m x+m x*Y*m x := by
      rw [show (1-m x)*A x*(1-m x)=A x-m x*A x-A x*m x+(m x*A x)*m x by noncomm_ring,
        ma,aM]
    simp only [L,term,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,
      ←Finset.mul_sum,complete,mul_one,one_mul,S,C]
  have cMass : mass C=ev (∑x,m x*m x) Y := by
    unfold C mass
    rw [evSumRight,ev_sumL]
    apply Finset.sum_congr rfl; intro x _
    rw [←evSand,mul_one]
  have bScore : ev B Y=mass Y-mass C := by
    change ev (1-∑x,m x*m x) Y=_
    rw [ev_sub,cMass];rfl
  have sMass : mass S=1 := by
    unfold S mass; rw [evSumRight];exact ha.2
  have lMass : mass L=1-mass Y-ev B Y := by
    rw [expansion]
    simp only [mass,ev_add_right,ev_sub_right] at sMass ⊢
    rw [bScore]; unfold mass at *; linarith
  have lpos : L.PosSemidef := psdSum _ (fun x =>
    psdSand (ha.1 x) (Matrix.isHermitian_one.sub (M.psd x).1))
  have bpos : B.PosSemidef:=unsharpPos M
  have bl := ev_nonneg bpos floorY
  rw [ev_sub_right,ev_rightScale,evSym B 1] at bl
  have bl' : 0≤ev B Y-δ*mass B:=bl
  have residual := mass_le_scalar L lpos
  have k := scale_pos (mass_le_scalar B bpos) hδ
  have q := scale_pos (A:=(1:Mat H)) Matrix.PosSemidef.one bl'
  have cpos := psdSum _ (fun x => psdSand floorY (M.psd x).1)
  have ceq : (∑x,m x*(Y-scale δ 1)*m x)=C-scale δ (1-B) := by
    change _ = C - (δ:ℂ) • (1-(1-∑x,m x*m x))
    simp only [sub_sub_cancel,scale,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,
      Finset.sum_sub_distrib,Finset.smul_sum,C]
  change (∑x,m x*(Y-scale δ 1)*m x).PosSemidef at cpos
  rw [ceq] at cpos
  have tot:=((residual.add cpos).add k).add q
  convert tot using 1
  change Y+Y+scale (1-mass Y-δ) 1-S=
    scale (mass L) 1-L+(C-scale δ (1-B))+scale δ (scale (mass B) 1-B)+
      scale (ev B Y-δ*mass B) 1
  rw [lMass,expansion]
  simp only [scale,Complex.ofReal_sub,Complex.ofReal_mul,smul_sub,smul_smul]
  module

theorem dualFloor [Nonempty X] [Nonempty H] (A:X→Mat H) (ha:physical A) (M:POVM X H) (Y:Mat H)
    (cap:cert A Y (∑x,ev (M.effect x) (A x))) (lam:ℝ)
    (floorA:((∑x,A x)-scale lam 1).PosSemidef) :
    (Y-scale (lam-(1-mass Y)) 1).PosSemidef := by
  classical
  have yPos:Y.PosSemidef := by
    let x:=Classical.arbitrary X
    simpa using (cap.1 x).add (ha.1 x)
  let U:=yPos.1.eigenvectorUnitary
  let l:=yPos.1.eigenvalues
  have he:rep U l=Y:=spectralRep yPos.1
  obtain ⟨i,hi,low⟩:=Finset.exists_min_image Finset.univ l Finset.univ_nonempty
  have dr: (Y-scale (l i) 1).PosSemidef := by
    rw [←he,scale,←rep_const U,←rep_sub,rep_pos_iff]
    intro j;exact sub_nonneg.mpr (low j (Finset.mem_univ _))
  have b:=(dualOperatorBound A ha M Y cap (l i) (yPos.eigenvalues_nonneg i) dr).add floorA
  have c : (Y+Y+scale (1-mass Y-l i) 1-scale lam 1).PosSemidef := by
    convert b using 1; abel
  rw [←he,scale,scale,←rep_add,←rep_const U,←rep_add,←rep_const U,←rep_sub,rep_pos_iff] at c
  rw [←he,scale,←rep_const U,←rep_sub,rep_pos_iff]
  intro j
  have bot:=c i
  change 0≤l i+l i+(1-mass (rep U l)-l i)-lam at bot
  rw [he] at bot
  change 0≤l j-(lam-(1-mass (rep U l)))
  rw [he]
  linarith only [bot,low j (Finset.mem_univ _)]

#print axioms dualOperatorBound
#print axioms dualFloor
end Recovery
