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
