import Mathlib.Analysis.Matrix.Order
import Attainment

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Recovery

variable {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]

theorem psd_zero_of_mass_zero {A : Mat H} (ha : A.PosSemidef) (hz : mass A=0) : A=0 := by
  classical
  let U := ha.1.eigenvectorUnitary
  let l := ha.1.eigenvalues
  have he : rep U l=A := spectralRep ha.1
  rw [←he,massRep] at hz
  have each (i:H) : l i=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha.eigenvalues_nonneg j)).mp hz i (Finset.mem_univ i)
  rw [←he]
  simp [funext each,rep]

theorem annihilate_of_zero_pairing {M D : Mat H} (hm : M.PosSemidef) (hd : D.PosSemidef)
    (hz : ev M D=0) : D*M=0 := by
  let B := CFC.sqrt M
  let C := CFC.sqrt D
  have hb:B.IsHermitian:=(CFC.sqrt_nonneg M).isSelfAdjoint
  have hc:C.IsHermitian:=(CFC.sqrt_nonneg D).isSelfAdjoint
  have bb:B*B=M:=CFC.sqrt_mul_sqrt_self M hm.nonneg
  have cc:C*C=D:=CFC.sqrt_mul_sqrt_self D hd.nonneg
  have z : B*D*B=0 := by
    apply psd_zero_of_mass_zero (psdSand hd hb)
    unfold mass
    rw [←evSand,mul_one,bb,hz]
  have sz : (C*B)ᴴ*(C*B)=0 := by
    rw [Matrix.conjTranspose_mul,hb.eq,hc.eq]
    rw [show B*C*(C*B)=B*(C*C)*B by noncomm_ring,cc,z]
  have cb := Matrix.conjTranspose_mul_self_eq_zero.mp sz
  rw [←bb,←cc,show C*C*(B*B)=C*(C*B)*B by noncomm_ring,cb,mul_zero,zero_mul]

theorem optimalContact (A : X → Mat H) (M : POVM X H) (Y : Mat H)
    (hY : cert A Y (∑x,ev (M.effect x) (A x))) :
    ∀x,(Y-A x)*M.effect x=0 := by
  classical
  have total : ∑x,ev (M.effect x) (Y-A x)=0 := by
    simp only [ev_sub_right,Finset.sum_sub_distrib,←ev_sumL,M.complete]
    exact sub_eq_zero.mpr hY.2
  intro x
  exact annihilate_of_zero_pairing (M.psd x) (hY.1 x)
    ((Finset.sum_eq_zero_iff_of_nonneg (fun x _ => ev_nonneg (M.psd x) (hY.1 x))).mp
      total x (Finset.mem_univ x))

theorem effectComplement (M : POVM X H) (x:X) : (1-M.effect x).PosSemidef := by
  classical
  have h:=Finset.sum_erase_add (s:=Finset.univ) (f:=M.effect) (Finset.mem_univ x)
  rw [M.complete] at h
  rw [← eq_sub_of_add_eq h]
  apply Finset.sum_induction _ _ (fun a b ha hb => ha.add hb) Matrix.PosSemidef.zero
  exact fun y _ => M.psd y

theorem mass_le_scalar (A:Mat H) (h:A.PosSemidef) :
    (scale (mass A) 1-A).PosSemidef := by
  let U:=h.1.eigenvectorUnitary
  let l:=h.1.eigenvalues
  have he:rep U l=A:=spectralRep h.1
  rw [←he,massRep,scale,←rep_const U,←rep_sub]
  refine (rep_pos_iff _ _).mpr (fun i => sub_nonneg.mpr ?_)
  exact Finset.single_le_sum (fun i _ => h.eigenvalues_nonneg i) (Finset.mem_univ i)

theorem mass_one : mass (1:Mat H)=(Fintype.card H:ℝ) := by simp [mass,ev]

#print axioms optimalContact
#print axioms mass_le_scalar
end Recovery
