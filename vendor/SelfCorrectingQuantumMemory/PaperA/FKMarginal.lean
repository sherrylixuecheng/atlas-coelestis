module
public import PaperA.FKCycleCount

/-! Integrating out the occupied graph gives the even-subgraph Gibbs weight. -/
@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
variable {V E : Type*} [Fintype V] [Fintype E] (G : Graph V E)

def jointPoint (p : E → ℝ) (η : Finset E) (s : Bits E) : ℝ :=
  if s ∈ cycles G η then graphLaw G p η / Nat.card (cycles G η) else 0

def marginal (p : E → ℝ) (s : Bits E) := ∑ η, jointPoint G p η s
def even (s : Bits E) := (incident G).mulVecLin s = 0
def gibbsWeight (w : E → ℝ) (s : Bits E) := ∏ e, if s e = 0 then 1 else Real.exp (-w e)
def closedFactor (p : E → ℝ) (s : Bits E) (e : E) := if s e = 0 then 1-p e else 0
def selected (η : Finset E) (a b : E → ℝ) := ∏ e, if e ∈ η then a e else b e

theorem sum_selected (a b : E → ℝ) : ∑ η : Finset E, selected η a b = ∏ e, (a e + b e) := by
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro η _
  simp [selected,Finset.prod_ite,Finset.filter_not,Finset.compl_eq_univ_sdiff]

theorem mass_per_cycle (p : E → ℝ) (η : Finset E) :
    weight G p η / Nat.card (cycles G η) =
    2 ^ Fintype.card V * selected η (fun e => p e / 2) (fun e => 1-p e) := by
  have count : (Nat.card (cycles G η) : ℝ) * 2 ^ Fintype.card V =
      2 ^ clusters G η * 2 ^ η.card := by exact_mod_cast cycle_count G η
  have prod : selected η (fun e => p e / 2) (fun e => 1-p e) =
      (∏ e, bondFactor p η e) / (2:ℝ) ^ η.card := by
    unfold selected
    have term (e : E) : (if e ∈ η then p e/2 else 1-p e) =
        bondFactor p η e / (if e ∈ η then 2 else 1) := by by_cases h : e ∈ η <;> simp [bondFactor,h]
    simp_rw [term]
    rw [Finset.prod_div_distrib]
    simp
  have pos : (0:ℝ) < Nat.card (cycles G η) := by exact_mod_cast (Nat.card_pos : 0 < Nat.card (cycles G η))
  rw [prod,weight]
  field_simp
  linear_combination -(∏ e, bondFactor p η e) * count

theorem joint_formula (p : E → ℝ) (η : Finset E) (s : Bits E) (hs : even G s) :
    jointPoint G p η s = (2 ^ Fintype.card V / partition G p) *
      selected η (fun e => p e/2) (closedFactor p s) := by
  by_cases inside : ∀ e ∉ η, s e = 0
  · have ok : s ∈ cycles G η := ⟨hs,inside⟩
    have same : selected η (fun e => p e/2) (closedFactor p s) =
        selected η (fun e => p e/2) (fun e => 1-p e) := by
      apply Finset.prod_congr rfl
      intro e _; by_cases he : e ∈ η <;> simp [closedFactor,he,inside]
    rw [jointPoint,ite_eq_left ok,graphLaw,div_right_comm,mass_per_cycle,same]; ring
  · have no : s ∉ cycles G η := fun h => inside h.2
    push Not at inside
    obtain ⟨e,he,hs'⟩ := inside
    have z : selected η (fun e => p e/2) (closedFactor p s) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he,closedFactor,hs'])
    simp [jointPoint,no,z]

theorem even_marginal (p : E → ℝ) (s : Bits E) (hs : even G s) :
    marginal G p s = (2 ^ Fintype.card V / partition G p) *
      ∏ e, if s e = 0 then 1-p e/2 else p e/2 := by
  simp only [marginal,joint_formula G p _ s hs,← Finset.mul_sum,sum_selected]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : s e = 0 <;> simp [closedFactor,he]
  ring

def prefactor (p : E → ℝ) := (2 ^ Fintype.card V / partition G p) * ∏ e, (1-p e/2)
theorem prefactor_pos {p : E → ℝ} (hp : admissible p) : 0 < prefactor G p := by
  exact mul_pos (div_pos (by positivity) (partition_pos G hp)) (Finset.prod_pos fun e _ => by linarith [(hp e).2])

theorem gibbs_marginal (w : E → ℝ) (s : Bits E) : marginal G (parameter w) s =
    if even G s then prefactor G (parameter w) * gibbsWeight w s else 0 := by
  by_cases hs : even G s
  · rw [ite_eq_left hs,even_marginal G _ _ hs,prefactor,gibbsWeight,mul_assoc,← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : s e = 0
    · simp [he]
    · simp only [he,ite_false,parameter]
      have h := Real.exp_pos (-w e)
      field_simp
      ring
  · have no (η) : s ∉ cycles G η := fun h => hs h.1
    simp [hs,marginal,jointPoint,no]

end
end PaperA.FK
