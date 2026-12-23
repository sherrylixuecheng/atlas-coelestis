import Coelestis.CriticalPhenomena.FSSDefectDomination

open Coelestis.CriticalPhenomena

def twoSiteCuts : FSSCuts (fun _ : Unit => false) (fun _ => true) where
  left := fun _ _ => false
  right := fun _ _ => true
  mirror := fun _ => Equiv.refl _
  through := fun _ => ⟨rfl,rfl⟩
  copies := fun _ _ => Or.inl ⟨rfl,rfl⟩

example : fssDefects (fun _ : Unit => false) (fun _ => true) (id : Bool → Bool) = 1 := by
  simp [fssDefects]

example (u : Bool → ℝ) : (if u false = u true then (1:ℝ) else 0) ≤ 1 := by
  let Z := fun f : Bool → ℝ => if f false = f true then (1:ℝ) else 0
  refine fss_uniform_domination twoSiteCuts ?_ Z ?_ ?_ 1 ?_ u
  · intro f h
    refine ⟨f true, ?_⟩
    funext i
    cases i
    · exact h ()
    · rfl
  · intro f; unfold Z; split <;> norm_num
  · intro f k
    simp [Z, twoSiteCuts]
    split <;> norm_num
  · intro a; simp [Z]

/-! A non-degenerate kernel witness. Two Ising sites `false`, `true` joined by one bond, spins in
`Bool`, one coupling `J = 1` with charge vector `w = (1, −1)`, so the reflection kernel is the
positive-definite `K = [[e, e⁻¹], [e⁻¹, e]]`. Encoding the spin `s` as the `K`-unit vector
`e^{−1/2} δ_s` gives the weight `Z f = 1` on aligned and `Z f = e⁻²` on opposed spins, which is
positive on the nonconstant fields; `fss_kernel_domination` bounds it by its value `1` on
constants. -/

namespace FSSKernelWitness

/-- The `K`-unit vector of a spin. -/
private noncomputable def spinVec (s : Bool) : Fin 2 → ℝ :=
  if s then ![Real.exp (-(1 / 2)), 0] else ![0, Real.exp (-(1 / 2))]

/-- The weight `⟨v(f false), K v(f true)⟩`. -/
private noncomputable def bondWeight (f : Bool → Bool) : ℝ :=
  if f false = f true then 1 else Real.exp (-2)

private lemma half_one_half : Real.exp (-2⁻¹) * (Real.exp 1 * Real.exp (-2⁻¹)) = 1 := by
  rw [← Real.exp_add, ← Real.exp_add]; norm_num

private lemma half_neg_one_half :
    Real.exp (-2⁻¹) * (Real.exp (-1) * Real.exp (-2⁻¹)) = Real.exp (-2) := by
  rw [← Real.exp_add, ← Real.exp_add]; norm_num

example (u : Bool → Bool) : bondWeight u ≤ 1 := by
  refine fss_kernel_domination twoSiteCuts ?_ bondWeight ?_ 1 ?_ ({()} : Finset Unit)
    (fun _ => 1) (fun _ _ => zero_le_one) (fun _ => ![1, -1]) ?_ u
  · intro f h
    refine ⟨f true, ?_⟩
    funext i
    cases i
    · exact h ()
    · rfl
  · intro f; unfold bondWeight; split <;> positivity
  · intro a; simp [bondWeight]
  · intro f k
    refine ⟨spinVec (f false), spinVec (f true), ?_⟩
    cases hf0 : f false <;> cases hf1 : f true <;>
      simp [spinVec, bondWeight, twoSiteCuts, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        hf0, hf1, half_one_half, half_neg_one_half]

/-- The weight is strictly positive on a nonconstant field. -/
example : 0 < bondWeight id ∧ bondWeight id < 1 := by
  have hId : bondWeight id = Real.exp (-2) := by simp [bondWeight]
  rw [hId]
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩

end FSSKernelWitness
