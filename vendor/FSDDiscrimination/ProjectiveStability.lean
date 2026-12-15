import DualSpectrum
import DecoderSoundness

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
namespace Recovery
variable {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]

theorem projectiveOfSmall (A:X→Mat H) (ha:physical A) (M:POVM X H) (Y:Mat H)
    (cap:cert A Y (score A M)) (δ:ℝ) (floorY:(Y-scale δ 1).PosSemidef)
    (small:1-mass Y<δ) :
    ∀x,M.effect x*M.effect x=M.effect x := by
  classical
  have epos:0≤1-mass Y:=by
    rw [cap.2]
    have b:=Finset.sum_nonneg (s:=Finset.univ) (fun x _ => ev_nonneg (effectComplement M x) (ha.1 x))
    simp only [ev_sub,Finset.sum_sub_distrib] at b
    change 0≤(∑x,mass (A x))-score A M at b
    rwa [ha.2] at b
  have hd:0<δ:=lt_of_le_of_lt epos small
  have rb:=rankBudget A ha M Y cap δ floorY
  have lt : (∑ x,((M.effect x).rank:ℝ))<Fintype.card H+1 := by
    by_contra! hr
    have hx:=mul_le_mul_of_nonneg_left (show (1:ℝ)≤(∑x,((M.effect x).rank:ℝ))-Fintype.card H by linarith) hd.le
    nlinarith only [hx,rb,small]
  have ln : (∑x,(M.effect x).rank)<Fintype.card H+1 := by exact_mod_cast lt
  have le : (∑x,(M.effect x).rank)≤Fintype.card H:=by omega
  have lr : (∑ x,((M.effect x).rank:ℝ))≤Fintype.card H := by exact_mod_cast le
  have h := excessMass M
  have pos:= ev_nonneg Matrix.PosSemidef.one (excessPos M)
  have z:mass (excess M)=0:=by change 0≤mass (excess M) at pos;linarith
  have p (x:X): (suppProj (M.psd x)-M.effect x).PosSemidef:=
    (supportFacts (M.psd x) (effectComplement M x)).2.2.1
  have sum0 : ∑x,mass (suppProj (M.psd x)-M.effect x)=0 := by
    change (∑x, ev 1 _)=_;rw [←evSumRight,←excess_eq_sum];exact z
  intro x
  have each:= (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    ev_nonneg Matrix.PosSemidef.one (p j))).mp sum0 x (Finset.mem_univ x)
  have sm:=sub_eq_zero.mp (psd_zero_of_mass_zero (p x) each)
  simpa only [←sm] using (supportFacts (M.psd x) (effectComplement M x)).2.2.2.1

theorem projectiveThreshold [Nonempty X] [Nonempty H] [DecidableEq X]
    (A:X→Mat H) (ha:physical A) (M:POVM X H) (opt:∀N:POVM X H,score A N≤score A M)
    (lam:ℝ) (floorA:((∑x,A x)-scale lam 1).PosSemidef) (small: 2*(1-score A M)<lam) :
    ∀x,M.effect x*M.effect x=M.effect x := by
  let Y:=lagrange M A
  have cap:cert A Y (score A M):=attainedDual A ha M opt
  have fl:=dualFloor A ha M Y cap lam floorA
  apply projectiveOfSmall A ha M Y cap _ fl
  rw [cap.2];linarith

theorem scalarComp (Q A:Mat H) (hQ:Q.IsHermitian) (sq:Q*Q=Q) (ha:A.PosSemidef)
    (u:ℝ) (hu:ev Q A≤u) (qp:Q.PosSemidef) : (scale u Q-Q*A*Q).PosSemidef := by
  have h:=mass_le_scalar _ (psdSand ha hQ)
  have hm:mass (Q*A*Q)=ev Q A := by unfold mass;rw [←evSand,mul_one,sq]
  rw [hm] at h
  have hq:=psdSand h hQ
  have extra:=scale_pos qp (sub_nonneg.mpr hu)
  convert hq.add extra using 1
  simp only [mul_sub,sub_mul,scale,Matrix.mul_smul,mul_one,Matrix.smul_mul,sq]
  rw [show Q*(Q*A*Q)*Q=(Q*Q)*A*(Q*Q) by noncomm_ring,sq]
  simp only [scale,Complex.ofReal_sub];module

theorem dualSlackMargin (A:X→Mat H) (ha:physical A) (M:POVM X H) (Y:Mat H)
    (cap:cert A Y (score A M)) (proj:∀x,M.effect x*M.effect x=M.effect x)
    (δ:ℝ) (fl:(Y-scale δ 1).PosSemidef) (x:X) :
    (Y-A x-scale (δ-(1-mass Y)) (1-M.effect x)).PosSemidef := by
  let P:=M.effect x
  let Q:=1-P
  let D:=Y-A x
  have qpos:Q.PosSemidef:=effectComplement M x
  have q2:Q*Q=Q:=by
    change (1-M.effect x)*(1-M.effect x)=1-M.effect x
    simp only [sub_mul,mul_sub,mul_one,one_mul,proj];abel
  have dd:D*P=0:=optimalContact A M Y cap x
  have pd:P*D=0:=by
    simpa only [Matrix.conjTranspose_zero,Matrix.conjTranspose_mul,(cap.1 x).1.eq,
      (M.psd x).1.eq,D,P] using congrArg Matrix.conjTranspose dd
  have fix:Q*D*Q=D:=by
    change (1-P)*D*(1-P)=D
    rw [sub_mul,one_mul,pd,sub_zero,mul_sub,mul_one,dd,sub_zero]
  have ux : ev Q (A x)≤1-mass Y := by
    have h:= Finset.single_le_sum (s:=Finset.univ) (fun j _ =>
      ev_nonneg (effectComplement M j) (ha.1 j)) (Finset.mem_univ x)
    simp only [ev_sub,Finset.sum_sub_distrib] at h
    change mass (A x)-ev (M.effect x) (A x)≤(∑j,mass (A j))-score A M at h
    rw [cap.2,←ha.2]; simpa only [Q,P,ev_sub,mass] using h
  have h1:=scalarComp Q (A x) qpos.1 q2 (ha.1 x) _ ux qpos
  have h2:=psdSand fl qpos.1
  change (D - scale (δ-(1-mass Y)) Q).PosSemidef
  rw [←fix]
  convert h2.add h1 using 1
  simp only [D,mul_sub,sub_mul,scale,Complex.ofReal_sub,Matrix.mul_smul,Matrix.smul_mul,mul_one,q2]
  module

theorem decoderStability [Nonempty X] [Nonempty H] [DecidableEq X]
    (A:X→Mat H) (ha:physical A) (M N:POVM X H) (opt:∀P:POVM X H,score A P≤score A M)
    (lam:ℝ) (fl:((∑x,A x)-scale lam 1).PosSemidef) (small:2*(1-score A M)<lam) :
    (lam-2*(1-score A M))*(∑x,ev (N.effect x) (1-M.effect x))≤score A M-score A N := by
  let Y:=lagrange M A
  have cap:cert A Y (score A M):=attainedDual A ha M opt
  have pr:=projectiveThreshold A ha M opt lam fl small
  have fY:=dualFloor A ha M Y cap lam fl
  have bound:=Finset.sum_nonneg (s:=Finset.univ) (fun x _ =>
    ev_nonneg (N.psd x) (dualSlackMargin A ha M Y cap pr _ fY x))
  simp only [ev_sub_right,ev_rightScale,Finset.sum_sub_distrib,←Finset.mul_sum,←ev_sumL,
    N.complete] at bound
  change 0≤mass Y-score A N-(lam-(1-mass Y)-(1-mass Y))*(ev (1:Mat H) 1-∑x,ev (N.effect x) (M.effect x)) at bound
  simp only [ev_sub_right,Finset.sum_sub_distrib,←ev_sumL,N.complete]
  rw [cap.2] at bound
  linarith

theorem distance_to_projective (M N:POVM X H) (pr:∀x,M.effect x*M.effect x=M.effect x) :
    (∑x,ev (N.effect x-M.effect x) (N.effect x-M.effect x))≤
      2*∑x,ev (N.effect x) (1-M.effect x) := by
  have n:=ev_nonneg Matrix.PosSemidef.one (unsharpPos N)
  have mterm (x:X) : ev (M.effect x) (M.effect x)=mass (M.effect x) := by
    simp [ev,mass,pr]
  have rep (x:X) : ev (M.effect x) (N.effect x)=ev (N.effect x) (M.effect x):=evSym _ _
  simp only [ev_sub_right,ev_sub,rep,mterm,Finset.sum_sub_distrib,←ev_sumL,N.complete]
  have ns:(∑x,ev (N.effect x) (N.effect x))≤mass (1:Mat H) := by
    change 0≤ev 1 (1-∑x,N.effect x*N.effect x) at n
    rw [ev_sub_right,evSumRight] at n
    simpa [ev,mass] using sub_nonneg.mp n
  have sm:(∑x,mass (M.effect x))=mass (1:Mat H):= by
    unfold mass;rw [←evSumRight,M.complete]
  rw [sm]
  change _≤2*(mass (1:Mat H)-_)
  linarith

theorem squaredDistanceStability [Nonempty X] [Nonempty H] [DecidableEq X]
    (A:X→Mat H) (ha:physical A) (M N:POVM X H) (opt:∀P:POVM X H,score A P≤score A M)
    (lam:ℝ) (fl:((∑x,A x)-scale lam 1).PosSemidef) (small:2*(1-score A M)<lam) :
    (lam-2*(1-score A M))*(∑x,ev (N.effect x-M.effect x) (N.effect x-M.effect x))
      ≤2*(score A M-score A N) := by
  have h:=mul_le_mul_of_nonneg_left (distance_to_projective M N (projectiveThreshold A ha M opt lam fl small))
    (sub_nonneg.mpr small.le)
  nlinarith only [h,decoderStability A ha M N opt lam fl small]

theorem uniqueOptimal [Nonempty X] [Nonempty H] [DecidableEq X]
    (A:X→Mat H) (ha:physical A) (M N:POVM X H)
    (opt:∀P:POVM X H,score A P≤score A M) (equalValue:score A M=score A N)
    (lam:ℝ) (fl:((∑x,A x)-scale lam 1).PosSemidef) (small:2*(1-score A M)<lam) :
    ∀x,N.effect x=M.effect x := by
  have b:=squaredDistanceStability A ha M N opt lam fl small
  have h x : (N.effect x-M.effect x).IsHermitian := (N.psd x).1.sub (M.psd x).1
  have a x:=evSquareNonneg (h x)
  have z : (∑x,ev (N.effect x-M.effect x) (N.effect x-M.effect x))=0 := by
    have nz:=Finset.sum_nonneg (s:=Finset.univ) (fun x _ => a x)
    have mp:=sub_pos.mpr small
    have zz:=nonpos_of_mul_nonpos_right (a:=(lam-2*(1-score A M)))
      (b:=∑x,ev (N.effect x-M.effect x) (N.effect x-M.effect x)) (by linarith only [b,equalValue]) mp
    linarith
  intro x
  have each:ev (N.effect x-M.effect x) (N.effect x-M.effect x)=0:=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => a j)).mp z x (Finset.mem_univ x)
  have cp:=Matrix.posSemidef_conjTranspose_mul_self (N.effect x-M.effect x)
  have sz : mass ((N.effect x-M.effect x)ᴴ*(N.effect x-M.effect x))=0 := by
    simpa only [(h x).eq,mass,ev,one_mul] using each
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp (psd_zero_of_mass_zero cp sz))

#print axioms projectiveThreshold
#print axioms dualSlackMargin
#print axioms decoderStability
#print axioms squaredDistanceStability
#print axioms uniqueOptimal
end Recovery
