namespace QuantumDilatonVol7.SymplecticSp4ZAndYangMills

structure Vec6 where
  v01 : Int
  v02 : Int
  v03 : Int
  v23 : Int
  v31 : Int
  v12 : Int
  deriving DecidableEq

def star4 (F : Vec6) : Vec6 := ⟨F.v23, F.v31, F.v12, F.v01, F.v02, F.v03⟩
def projPlus2 (F : Vec6) : Vec6 :=
  ⟨F.v01 + F.v23, F.v02 + F.v31, F.v03 + F.v12, F.v23 + F.v01, F.v31 + F.v02, F.v12 + F.v03⟩
def projMinus2 (F : Vec6) : Vec6 :=
  ⟨F.v01 - F.v23, F.v02 - F.v31, F.v03 - F.v12, F.v23 - F.v01, F.v31 - F.v02, F.v12 - F.v03⟩
def vadd6 (A B : Vec6) : Vec6 :=
  ⟨A.v01 + B.v01, A.v02 + B.v02, A.v03 + B.v03, A.v23 + B.v23, A.v31 + B.v31, A.v12 + B.v12⟩
def vscale6 (c : Int) (A : Vec6) : Vec6 :=
  ⟨c * A.v01, c * A.v02, c * A.v03, c * A.v23, c * A.v31, c * A.v12⟩
def dot6 (A B : Vec6) : Int :=
  A.v01 * B.v01 + A.v02 * B.v02 + A.v03 * B.v03 +
  A.v23 * B.v23 + A.v31 * B.v31 + A.v12 * B.v12

theorem yang_mills_star4_projectors_and_bogomolnyi_all (F : Vec6) :
    (star4 (star4 F) = F) ∧
    (projPlus2 (projPlus2 F) = vscale6 2 (projPlus2 F)) ∧
    (projMinus2 (projMinus2 F) = vscale6 2 (projMinus2 F)) ∧
    (projPlus2 (projMinus2 F) = ⟨0, 0, 0, 0, 0, 0⟩) ∧
    (vadd6 (projPlus2 F) (projMinus2 F) = vscale6 2 F) ∧
    (dot6 (projPlus2 F) (projMinus2 F) = 0) ∧
    (4 * dot6 F F = dot6 (projPlus2 F) (projPlus2 F) + dot6 (projMinus2 F) (projMinus2 F)) ∧
    (dot6 (projPlus2 F) (projPlus2 F) - dot6 (projMinus2 F) (projMinus2 F) = 4 * dot6 F (star4 F)) := by
  cases F
  dsimp [star4, projPlus2, projMinus2, vadd6, vscale6, dot6]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · congr 1 <;> omega
  · congr 1 <;> omega
  · congr 1 <;> omega
  · congr 1 <;> omega
  · grind
  · grind
  · grind

theorem yang_mills_bogomolnyi_topological_inequality (F : Vec6) :
    dot6 F F ≥ dot6 F (star4 F) ∧ dot6 F F ≥ -dot6 F (star4 F) := by
  have ⟨_, _, _, _, _, _, hSum, hDiff⟩ := yang_mills_star4_projectors_and_bogomolnyi_all F
  have hsq : ∀ A : Vec6, 0 ≤ dot6 A A := by
    intro A
    cases A with | mk v01 v02 v03 v23 v31 v12 =>
      dsimp [dot6]
      have sqnn : ∀ x : Int, 0 ≤ x * x := by
        intro x
        cases Int.lt_trichotomy x 0 with
        | inl hlt =>
          have hp := Int.mul_pos (by omega : 0 < -x) (by omega : 0 < -x)
          have he : (-x) * (-x) = x * x := by grind
          omega
        | inr hge =>
          rcases hge with rfl | hgt
          · decide
          · exact Int.le_of_lt (Int.mul_pos hgt hgt)
      have s1 := sqnn v01; have s2 := sqnn v02; have s3 := sqnn v03
      have s4 := sqnn v23; have s5 := sqnn v31; have s6 := sqnn v12
      omega
  have hp := hsq (projPlus2 F)
  have hm := hsq (projMinus2 F)
  omega

end QuantumDilatonVol7.SymplecticSp4ZAndYangMills
