import PGMCatalogue

noncomputable section
open Matrix FiniteRecords
open scoped ComplexOrder
namespace WordDecisions
set_option linter.unusedSectionVars false

variable {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]

theorem massRep (U : Uni H) (f : H → ℝ) : mass (rep U f)=∑ i,f i := by
  simp only [mass,ev,one_mul,rep]
  rw [trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,trace_diagonal,Complex.re_sum]
  simp

theorem projectionTest {L : Mat H} (hL : L.IsHermitian)
    (ht : ∀ P : Mat H, P.PosSemidef → P*P=P → 0≤ev P L) : L.PosSemidef := by
  classical
  let U := hL.eigenvectorUnitary
  let l := hL.eigenvalues
  have he : rep U l=L := spectralRep hL
  rw [←he,rep_pos_iff]
  intro j
  let f := fun i : H => if i=j then (1:ℝ) else 0
  let P := rep U f
  have pos : P.PosSemidef := (rep_pos_iff _ _).mpr (fun i => by dsimp [f]; split <;> norm_num)
  have sq : P*P=P := by
    unfold P; rw [←rep_mul]; apply congrArg (rep U); funext i; by_cases h:i=j <;> simp [f,h]
  have v := ht P pos sq
  rw [←he] at v
  have g : ev P (rep U l)=mass (rep U (fun i => f i*l i)) := by rw [rep_mul]; simp [mass,ev,P]
  rw [g,massRep] at v
  simpa [f,ite_mul] using v

theorem tangentSlope (d q : ℝ) (hyp : ∀ t : ℝ,0<t → t≤1 → t*d+t^2*q ≤ 0) : d≤0 := by
  by_contra! hd
  let L := 1+|q|+d
  have hp : 0<L := by dsimp [L]; positivity
  let t := d/L
  have ht : 0<t := div_pos hd hp
  have h1 : t≤1 := (div_le_one hp).mpr (by dsimp only [L]; linarith [abs_nonneg q])
  have eq : t*L=d := div_mul_cancel₀ _ hp.ne'
  have hq : -q<L := by dsimp only [L]; linarith [neg_le_abs q]
  have hl := mul_lt_mul_of_pos_left hq ht
  rw [eq] at hl
  have hx := hyp t ht h1
  nlinarith only [hx,mul_pos ht (show 0<d+t*q by linarith only [hl])]

def jordan (M A : Mat H) := scale (1/2) (M*A+A*M)
def lagrange (M : POVM X H) (A : X → Mat H) := ∑ x,jordan (M.effect x) (A x)

theorem hermJordan {M A : Mat H} (hm : M.IsHermitian) (ha : A.IsHermitian) :
    (jordan M A).IsHermitian := by
  apply hermScale
  change (M*A+A*M)ᴴ=_
  simp [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,hm.eq,ha.eq,add_comm]

theorem scoreJordan (P M A : Mat H) :
    2*ev P (jordan M A)=ev (P*M) A+ev (M*P) A := by
  rw [jordan,ev_rightScale,ev_add_right]
  have x : ev P (M*A)=ev (P*M) A := by simp [ev,mul_assoc]
  have y : ev P (A*M)=ev (M*P) A := by
    unfold ev
    rw [show P*(A*M)=(P*A)*M by noncomm_ring,trace_mul_cycle]
  rw [x,y]; ring

theorem tangentEffect (P M A : Mat H) (t : ℝ) :
    ev ((1-scale t P)*M*(1-scale t P)) A =
      ev M A-t*(2*ev P (jordan M A))+t^2*ev (P*M*P) A := by
  rw [scoreJordan]
  simp only [sub_mul,mul_sub,one_mul,mul_one,scale,Matrix.smul_mul,Matrix.mul_smul,ev_sub,ev_scale]
  ring

theorem tangentTotal (P : Mat H) (t : ℝ) (hs : P*P=P) :
    (1-scale t P)*(1-scale t P)+scale (2*t-t^2) P=1 := by
  simp only [sub_mul,mul_sub,one_mul,mul_one,scale,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,hs,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  module

def perturbed [DecidableEq X] (M : POVM X H) (k : X) (P : Mat H) (hP : P.PosSemidef)
    (sq : P*P=P) (t : ℝ) (ht : 0<t) (h1 : t≤1) : POVM X H where
  effect x := (1-scale t P)*M.effect x*(1-scale t P) +
    if x=k then scale (2*t-t^2) P else 0
  psd x := (psdSand (M.psd x) (Matrix.isHermitian_one.sub (hermScale t hP.1))).add
    (by split
        · apply scale_pos hP
          nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr h1),ht.le]
        · exact Matrix.PosSemidef.zero)
  complete := by
    rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,M.complete,mul_one]
    simpa using tangentTotal P t sq

theorem evSumRight {J : Type*} [Fintype J] (P : Mat H) (A : J → Mat H) :
    ev P (∑ j,A j)=∑ j,ev P (A j) := by
  rw [evSym,ev_sumL]
  exact Finset.sum_congr rfl fun i _ => evSym _ _

 
theorem attainedDual [DecidableEq X] (A : X → Mat H) (hA : physical A) (M : POVM X H)
    (opt : ∀ N : POVM X H,(∑ x,ev (N.effect x) (A x))≤∑ x,ev (M.effect x) (A x)) :
    cert A (lagrange M A) (∑ x,ev (M.effect x) (A x)) := by
  have yh : (lagrange M A).IsHermitian := by
    change (∑ x,jordan (M.effect x) (A x))ᴴ=_
    simp [lagrange,Matrix.conjTranspose_sum,fun x => (hermJordan (M.psd x).1 (hA.1 x).1).eq]
  constructor
  · intro k
    apply projectionTest (yh.sub (hA.1 k).1)
    intro P hp sq
    let Y := lagrange M A
    let d := 2*(ev P (A k)-ev P Y)
    let q := (∑ x,ev (P*M.effect x*P) (A x))-ev P (A k)
    have der : d≤0 := by
      apply tangentSlope d q
      intro t ht h1
      let N := perturbed M k P hp sq t ht h1
      have h := opt N
      have term x : ev (N.effect x) (A x) =
          (ev (M.effect x) (A x) - t* (2*ev P (jordan (M.effect x) (A x))) +
           t^2*ev (P*M.effect x*P) (A x)) +
           (if x=k then (2*t-t^2)*ev P (A k) else 0) := by
        change ev (_+_) _=_
        rw [ev_add,tangentEffect]
        by_cases hx : x=k
        · subst x; simp only [if_true,scale,ev_scale]
        · simp [hx,ev]
      simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at h
      simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
      have hy : ev P Y=∑ x,ev P (jordan (M.effect x) (A x)) := evSumRight _ _
      dsimp only [d,q]
      rw [hy]
      linarith only [h]
    dsimp only [d,Y] at der
    rw [ev_sub_right]
    linarith only [der]
  · unfold mass lagrange
    rw [evSumRight]
    apply Finset.sum_congr rfl
    intro x _
    have h:=scoreJordan (1:Mat H) (M.effect x) (A x)
    simp only [one_mul,mul_one] at h
    linarith

 
theorem attainedCap [DecidableEq X] (A : X → Mat H) (hA : physical A) (M : POVM X H)
    (opt : ∀ N : POVM X H,(∑ x,ev (N.effect x) (A x))≤∑ x,ev (M.effect x) (A x))
    (c : ℝ) (bound : (∑ x,ev (M.effect x) (A x))≤c) : ∃ Y : Mat H,cert A Y c := by
  let d := ∑ x,ev (M.effect x) (A x)
  let Y := lagrange M A
  let S := ∑ x,A x
  have hd := attainedDual A hA M opt
  have hp := scale_pos (psdSum A hA.1) (sub_nonneg.mpr bound)
  refine ⟨Y+scale (c-d) S,⟨?_,?_⟩⟩
  · intro x
    rw [show Y+scale (c-d) S-A x=(Y-A x)+scale (c-d) S by abel]
    exact (hd.1 x).add hp
  · change ev 1 (_+_)=_
    rw [ev_add_right,ev_rightScale]
    unfold S
    rw [evSumRight]
    change mass Y+(c-d)*(∑ x,mass (A x))=_
    rw [hA.2]
    change mass (lagrange M A)+(c-d)*1=c
    rw [hd.2]
    change d+(c-d)*1=c
    ring

#print axioms attainedCap
#print axioms attainedDual
end WordDecisions
