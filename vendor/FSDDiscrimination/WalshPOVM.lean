import CapReciprocity

noncomputable section
open Matrix FiniteRecords
open scoped ComplexOrder
namespace WordDecisions
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

variable {X I H : Type*} [Fintype X] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]

theorem scale_sum {J : Type*} [Fintype J] (f : J → ℝ) (A : Mat H) :
    (∑ j, scale (f j) A) = scale (∑ j, f j) A := by
  simp [scale, Finset.sum_smul]
theorem ev_sumL {J : Type*} [Fintype J] (f : J → Mat H) (A : Mat H) :
    ev (∑ i, f i) A = ∑ i, ev (f i) A := by
  simp [ev,Finset.sum_mul,trace_sum,Complex.re_sum]

def hscore (s : I → X → ℝ) (t : I → ℝ) (O : I → Mat H) (x : X) :=
  ∑ i, scale (t i*s i x) (O i)

theorem hermScore (s : I → X → ℝ) (t : I → ℝ) (O : I → Mat H)
    (ho : ∀ i, (O i).IsHermitian) (x : X) : (hscore s t O x).IsHermitian := by
  unfold hscore
  change (∑ i, scale (t i*s i x) (O i))ᴴ = _
  simp [scale, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, fun i => (ho i).eq]

theorem squarePSD {A : Mat H} (h : A.IsHermitian) : (A*A).PosSemidef := by
  simpa only [h.eq] using posSemidef_conjTranspose_mul_self A

theorem scaleProduct (a b : ℝ) (A B : Mat H) :
    scale a A * scale b B = scale (a*b) (A*B) := by
  unfold scale
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_mul]

 
theorem totalScore (s : I → X → ℝ) (t : I → ℝ) (O : I → Mat H)
    (ortho : ∀ i j, ∑ x, s i x*s j x = if i=j then (Fintype.card X : ℝ) else 0)
    (ho : ∀ i, O i*O i=1) :
    (∑ x, hscore s t O x*hscore s t O x) = scale ((Fintype.card X : ℝ)*∑ i, t i^2) 1 := by
  classical
  unfold hscore
  simp only [Finset.sum_mul, Finset.mul_sum, scaleProduct]
  calc
    _ = ∑ i, ∑ j, scale ((t j*t i)*(∑ x, s j x*s i x)) (O j*O i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [scale_sum, Finset.mul_sum]
      apply congrArg (fun z : ℝ => scale z (O j*O i))
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ i, scale ((Fintype.card X : ℝ)*t i^2) (1 : Mat H) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i, ortho, if_pos rfl,ho]
      · rw [show t i*t i*↑(Fintype.card X)=(Fintype.card X : ℝ)*t i^2 by ring]
      · intro j _ hji
        rw [ortho,if_neg hji,mul_zero]
        simp [scale]
      · simp
    _ = _ := by rw [scale_sum]

theorem scoreMean (s : I → X → ℝ) (t : I → ℝ) (O : I → Mat H) (A : X → Mat H) :
    (∑ x, ev (hscore s t O x) (A x)) = ∑ i, t i * bias (s i) A (O i) := by
  simp only [hscore,ev_sumL,scale,ev_scale,bias,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem squareJensen (A : X → Mat H) (hp : physical A) (T : X → Mat H)
    (ht : ∀ x, (T x).IsHermitian) :
    (∑ x, ev (T x) (A x))^2 ≤ ∑ x, ev (T x*T x) (A x) := by
  let m := ∑ x, ev (T x) (A x)
  have h (x : X) : (T x - scale m 1).IsHermitian := by
    apply (ht x).sub
    change ((m:ℂ) • (1:Mat H))ᴴ = _
    simp [scale]
  have h0 (x : X) := ev_nonneg (squarePSD (h x)) (hp.1 x)
  have exp (x : X) : ev ((T x-scale m 1)*(T x-scale m 1)) (A x) =
      ev (T x*T x) (A x) - 2*m*ev (T x) (A x) + m^2*mass (A x) := by
    simp [sub_mul,mul_sub,scale,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      ev_add,ev_sub,ev,mass,Matrix.trace_sub,Matrix.trace_smul,Complex.mul_re]
    <;> ring
  have hg := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => h0 i)
  simp_rw [exp] at hg
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,←Finset.mul_sum,hp.2] at hg
  change m^2 ≤ _
  change 0 ≤ _ - 2*m*m + m^2*1 at hg
  linarith

 
theorem squareScorePOVM (s : I → X → ℝ) (O : I → Mat H) (A : X → Mat H)
    (hA : physical A) (ho : ∀ i, (O i).IsHermitian) (hs : ∀ i, O i*O i=1)
    (ortho : ∀ i j, ∑ x, s i x*s j x = if i=j then (Fintype.card X : ℝ) else 0)
    (t : I → ℝ) (he : ∀ i, bias (s i) A (O i) = t i)
    (hh : 0<∑ i, t i^2) (hn : 0<(Fintype.card X : ℝ)) :
    ∃ P : POVM X H, (∑ i, t i^2)/(Fintype.card X : ℝ) ≤ ∑ x, ev (P.effect x) (A x) := by
  let T := hscore s t O
  let k := ((Fintype.card X : ℝ)*(∑ i, t i^2))⁻¹
  have hk : 0<k := inv_pos.mpr (mul_pos hn hh)
  let P : POVM X H :=
    { effect := fun x => scale k (T x*T x)
      psd := fun x => scale_pos (squarePSD (hermScore s t O ho x)) hk.le
      complete := by
        unfold T
        simp only [scale, ← Finset.smul_sum]
        rw [totalScore s t O ortho hs]
        unfold scale
        rw [smul_smul,← Complex.ofReal_mul]
        have hnum : k*((Fintype.card X : ℝ)*∑ i,t i^2)=1 := inv_mul_cancel₀ (mul_ne_zero hn.ne' hh.ne')
        rw [hnum,Complex.ofReal_one,one_smul] }
  refine ⟨P,?_⟩
  have h := squareJensen A hA T (hermScore s t O ho)
  have hm : (∑ x, ev (T x) (A x)) = ∑ i,t i^2 := by
    rw [scoreMean]
    simp only [he,pow_two]
  rw [hm] at h
  change _ ≤ ∑ x, ev (scale k (T x*T x)) (A x)
  simp only [scale,ev_scale, ← Finset.mul_sum]
  have h' := mul_le_mul_of_nonneg_left h hk.le
  convert h' using 1
  dsimp only [k]
  field_simp
  <;> ring

theorem scoreOptimalPOVM (s : I → X → ℝ) (A : X → Mat H) (hA : physical A)
    (ortho : ∀ i j, ∑ x, s i x*s j x = if i=j then (Fintype.card X : ℝ) else 0)
    (b : I → ℝ) (hb : reaches s A b) (hh : 0<∑ i,b i^2) (hn : 0<(Fintype.card X : ℝ)) :
    ∃ P : POVM X H, (∑ i,b i^2)/(Fintype.card X : ℝ) ≤ ∑ x, ev (P.effect x) (A x) := by
  classical
  let Δ (i : I) : Mat H := ∑ x, scale (s i x) (A x)
  have herm (i : I) : (Δ i).IsHermitian := by
    change (∑ x, scale (s i x) (A x))ᴴ=_
    simp [Δ,scale,Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, fun x => (hA.1 x).1.eq]
  have sumEv (i : I) (O : Mat H) : ev O (Δ i) = bias (s i) A O := by
    simp [Δ,scale,bias,ev,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,Complex.re_sum]
  have h (i : I) : ∃ S : Mat H, S.IsHermitian ∧ S*S=1 ∧ bias (s i) A S=b i := by
    obtain ⟨S,her,inv,z,p,opt⟩ := optimalSign _ (herm i)
    obtain ⟨⟨O,hO,he⟩,bound⟩ := hb i
    refine ⟨S,her,inv,le_antisymm (bound S ⟨z,p⟩) ?_⟩
    rw [←he,←sumEv,←sumEv]
    exact opt O hO.1 hO.2
  choose O hO hinv he using h
  exact squareScorePOVM s O A hA hO hinv ortho b he hh hn

#print axioms scoreOptimalPOVM
#print axioms squareScorePOVM
end WordDecisions
