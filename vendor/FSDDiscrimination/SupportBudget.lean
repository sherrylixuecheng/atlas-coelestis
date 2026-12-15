import OptimalContacts

noncomputable section
open Matrix FiniteRecords WordDecisions MeasurementGeometry
open scoped ComplexOrder
namespace Recovery
variable {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]

def suppProj {M : Mat H} (hm : M.PosSemidef) : Mat H :=
  rep hm.1.eigenvectorUnitary (fun i => if hm.1.eigenvalues i=0 then 0 else 1)

theorem supportFacts {M : Mat H} (hm : M.PosSemidef) (h1:(1-M).PosSemidef) :
    (suppProj hm).PosSemidef ∧ (1-suppProj hm).PosSemidef ∧
    (suppProj hm-M).PosSemidef ∧ suppProj hm*suppProj hm=suppProj hm ∧
    mass (suppProj hm)=(M.rank:ℝ) ∧ ∃ Z:Mat H, M*Z=suppProj hm := by
  classical
  let U:=hm.1.eigenvectorUnitary
  let l:=hm.1.eigenvalues
  let p:=fun i => if l i=0 then (0:ℝ) else 1
  have he:rep U l=M:=spectralRep hm.1
  have hp:rep U p=suppProj hm:=rfl
  have hu : ∀i,l i≤1 := by
    rw [←he,←rep_one U,←rep_sub,rep_pos_iff] at h1
    exact fun i => sub_nonneg.mp (h1 i)
  rw [←hp]
  refine ⟨(rep_pos_iff _ _).mpr (fun i => by dsimp [p]; split <;> norm_num),?_,?_,?_,?_,?_⟩
  · rw [←rep_one U,←rep_sub,rep_pos_iff]; intro i; dsimp [p]; split <;> norm_num
  · rw [←he,←rep_sub,rep_pos_iff]; intro i; dsimp [p]; split
    next h => rw [h]; norm_num
    next => exact sub_nonneg.mpr (hu i)
  · rw [←rep_mul]; apply congrArg (rep U); funext i; dsimp [p]; split <;> norm_num
  · rw [massRep,hm.1.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
    simp [p,l,Finset.sum_ite]
  · refine ⟨rep U (fun i => (l i)⁻¹),?_⟩
    rw [←he,←rep_mul]; apply congrArg (rep U); funext i
    by_cases h:l i=0 <;> simp [p,h]

def excess (M : POVM X H) : Mat H := ∑x,suppProj (M.psd x)-1

theorem excess_eq_sum (M:POVM X H) :
    excess M=∑x,(suppProj (M.psd x)-M.effect x) := by
  simp only [excess,Finset.sum_sub_distrib,M.complete]

theorem excessPos (M:POVM X H) : (excess M).PosSemidef := by
  rw [excess_eq_sum]
  exact psdSum _ (fun x => (supportFacts (M.psd x) (effectComplement M x)).2.2.1)

theorem excessMass (M:POVM X H) :
    mass (excess M) = (∑ x,((M.effect x).rank:ℝ))-(Fintype.card H:ℝ) := by
  unfold excess mass
  rw [ev_sub_right,evSumRight]
  change (∑x,mass (suppProj (M.psd x)))-mass 1=_
  simp only [fun x => (supportFacts (M.psd x) (effectComplement M x)).2.2.2.2.1,mass_one]

theorem supportBudget (A:X→Mat H) (ha:physical A) (M:POVM X H) (Y:Mat H)
    (cap:cert A Y (∑x,ev (M.effect x) (A x))) :
    1-mass Y = (∑x,ev (1-suppProj (M.psd x)) (A x))+ev (excess M) Y
    ∧ ev (excess M) Y≤1-mass Y := by
  classical
  have zero:=optimalContact A M Y cap
  have supp (x:X) : ev (suppProj (M.psd x)) Y=ev (suppProj (M.psd x)) (A x) := by
    obtain ⟨Z,hz⟩ := (supportFacts (M.psd x) (effectComplement M x)).2.2.2.2.2
    have a : (Y-A x)*suppProj (M.psd x)=0 := by rw [←hz,←mul_assoc,zero,zero_mul]
    have b : ev (Y-A x) (suppProj (M.psd x)) = 0 := by simp [ev,a]
    rw [ev_sub,evSym Y,evSym (A x)] at b
    linarith
  have eq : 1-mass Y = (∑x,ev (1-suppProj (M.psd x)) (A x))+ev (excess M) Y := by
    simp only [excess,ev_sub,Finset.sum_sub_distrib,ev_sumL,supp]
    change 1-mass Y=(∑x,mass (A x))-_+(_-mass Y)
    rw [ha.2]; ring
  refine ⟨eq,?_⟩
  have n:=Finset.sum_nonneg (s:=Finset.univ) (fun x _ =>
    ev_nonneg (supportFacts (M.psd x) (effectComplement M x)).2.1 (ha.1 x))
  linarith

theorem rankBudget (A:X→Mat H) (ha:physical A) (M:POVM X H) (Y:Mat H)
    (cap:cert A Y (∑x,ev (M.effect x) (A x))) (δ:ℝ) (floorY:(Y-scale δ 1).PosSemidef) :
    δ*((∑ x,((M.effect x).rank:ℝ))-(Fintype.card H:ℝ)) ≤ 1-mass Y := by
  have lo:=ev_nonneg (excessPos M) floorY
  rw [ev_sub_right,ev_rightScale,evSym (excess M) 1] at lo
  change 0≤ev (excess M) Y-δ*mass (excess M) at lo
  rw [excessMass] at lo
  linarith only [lo,(supportBudget A ha M Y cap).2]

#print axioms supportBudget
#print axioms rankBudget
end Recovery
