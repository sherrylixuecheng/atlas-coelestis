import Mathlib.Analysis.Matrix.Order
import YKL
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Matrix FiniteRecords WordDecisions
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace MeasurementGeometry
set_option linter.unusedSectionVars false
variable {X H : Type*} [Fintype X] [Fintype H] [DecidableEq H]

def krausSet : Set (X → Mat H) := {B | (∑x,(B x)ᴴ*B x)=1}

theorem krausNorm {B : X → Mat H} (hb:B∈krausSet) (x:X) (i j:H) : ‖B x i j‖≤1 := by
  have h:=congrArg (fun M : Mat H => (M j j).re) hb
  change ((∑ x,(B x)ᴴ*B x) j j).re = ((1:Mat H) j j).re at h
  have cz (z:ℂ) : star z * z=(Complex.normSq z:ℂ) := Complex.normSq_eq_conj_mul_self.symm
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,cz,
    Complex.re_sum,Complex.ofReal_re,Matrix.one_apply_eq,Complex.one_re] at h
  have outer := Finset.single_le_sum (s:=Finset.univ) (f:=fun x => ∑ i,Complex.normSq (B x i j))
    (fun x _ => Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)) (Finset.mem_univ x)
  have inner := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => Complex.normSq (B x i j))
    (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  rw [h] at outer
  have z:=Complex.sq_norm (B x i j)
  nlinarith only [inner,outer,z,sq_nonneg (‖B x i j‖-1)]

theorem continuous_kraus (x:X) : Continuous (fun B:X→Mat H => (B x)ᴴ*B x) :=
  (continuous_apply x).matrix_conjTranspose.matrix_mul (continuous_apply x)

theorem compactKraus : IsCompact (krausSet (X:=X) (H:=H)) := by
  let s : Set (X → Mat H) := { B | ∀ x i j, B x i j ∈ Metric.closedBall (0:ℂ) 1 }
  have ks : IsCompact s := isCompact_pi_infinite fun _ =>
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply ks.of_isClosed_subset (isClosed_eq (continuous_finsetSum _ (fun x _ => continuous_kraus x)) continuous_const)
  intro B h x i j
  simpa using krausNorm h x i j

def kerMeasurement (B:X → Mat H) (hb:B∈krausSet) : POVM X H :=
  ⟨fun x => (B x)ᴴ*B x,fun _ => Matrix.posSemidef_conjTranspose_mul_self _,hb⟩

theorem factorPOVM (P : POVM X H) : ∃ B:X→Mat H, B∈krausSet ∧ ∀ x,(B x)ᴴ*B x=P.effect x := by
  let B:=fun x => CFC.sqrt (P.effect x)
  have term x : (B x)ᴴ*B x=P.effect x := by
    change star (CFC.sqrt (P.effect x)) * CFC.sqrt (P.effect x) = P.effect x
    rw [(CFC.sqrt_nonneg (P.effect x)).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self (P.effect x) (P.psd x).nonneg]
  exact ⟨B,by change (∑ x,(B x)ᴴ*B x)=1; simp only [term,P.complete],term⟩

 
theorem optimalPOVM [Nonempty X] (A:X→Mat H) : ∃ M:POVM X H, ∀ N:POVM X H,
    (∑x,ev (N.effect x) (A x)) ≤ ∑x,ev (M.effect x) (A x) := by
  classical
  let k : X := Classical.choice inferInstance
  let P : POVM X H :=
    {effect:=fun x => if x=k then 1 else 0
     psd:=fun x => by split <;> first | exact Matrix.PosSemidef.one | exact Matrix.PosSemidef.zero
     complete:=by simp}
  obtain ⟨B,hB,_⟩:=factorPOVM P
  let f : (X→Mat H)→ℝ := fun T => ∑ x,ev ((T x)ᴴ*T x) (A x)
  have hf : Continuous f := continuous_finsetSum _ (fun x _ =>
    Complex.continuous_re.comp (((continuous_kraus x).matrix_mul continuous_const).matrix_trace))
  obtain ⟨T,hT,maxim⟩:=compactKraus.exists_isMaxOn ⟨B,hB⟩ hf.continuousOn
  refine ⟨kerMeasurement T hT,fun N => ?_⟩
  obtain ⟨S,hS,hEq⟩:=factorPOVM N
  have le:=maxim hS
  change (∑x,ev ((S x)ᴴ*S x) (A x)) ≤ ∑x,ev ((T x)ᴴ*T x) (A x) at le
  simpa only [hEq, kerMeasurement] using le

 
theorem physicalCapIff [Nonempty X] [DecidableEq X] (A:X→Mat H) (hA:physical A) (c:ℝ) :
    (∀ M:POVM X H, (∑x,ev (M.effect x) (A x))≤c) ↔ ∃ Y:Mat H,cert A Y c := by
  constructor
  · intro hc
    obtain ⟨P,hP⟩:=optimalPOVM A
    exact attainedCap A hA P hP c (hc P)
  · rintro ⟨Y,hY⟩ P
    exact measurementBound A Y c hY P

def operationalBody {I : Type*} (a:I→X→ℝ) (c:ℝ) (b:I→ℝ) : Prop :=
  ∃ A:X→Mat H, physical A ∧ (∀ M:POVM X H, (∑x,ev (M.effect x) (A x))≤c) ∧ reaches a A b

theorem operationalCapReciprocity {I:Type*} [Nonempty X] [DecidableEq X] (a:I→X→ℝ)
    (ha:∀i, ∑x,a i x=0) (b:I→ℝ) (c u:ℝ) (hu:0<u)
    (hn:u*((Fintype.card X:ℝ)*c-1)=1) :
    operationalBody (H:=H) a c b ↔ operationalBody (H:=H) a (u*c) (fun i => u*b i) := by
  have iffBody (v:ℝ) (z:I→ℝ) : operationalBody (H:=H) a v z ↔ capBody (H:=H) a v z := by
    constructor
    · rintro ⟨A,hA,hd,hz⟩
      obtain ⟨Y,hY⟩:=(physicalCapIff _ hA _).mp hd
      exact ⟨A,Y,hA,hY,hz⟩
    · rintro ⟨A,Y,hA,hY,hz⟩
      exact ⟨A,hA,(physicalCapIff _ hA _).mpr ⟨Y,hY⟩,hz⟩
  rw [iffBody,iffBody]
  exact capReciprocity ha b c u hu hn

#print axioms operationalCapReciprocity
#print axioms optimalPOVM
#print axioms physicalCapIff
end MeasurementGeometry
