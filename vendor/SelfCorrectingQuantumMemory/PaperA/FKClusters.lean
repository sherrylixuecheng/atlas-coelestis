module
public import PaperA.FKLaw
public import Mathlib.Combinatorics.SetFamily.FourFunctions

@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
variable {V E : Type*} [Fintype V] [Fintype E] (G : Graph V E)

def spins (η : Finset E) : Submodule Bit (Bits V) where
  carrier := {f | ∀ e ∈ η, f (G.src e) = f (G.dst e)}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg e he; simp [hf e he,hg e he]
  smul_mem' := by intro a f hf e he; simp [hf e he]

instance componentFinite (η : Finset E) : Finite (Component G η) :=
  Finite.of_surjective (Quot.mk _ : V → Component G η) Quot.mk_surjective

def clusterSpins (η : Finset E) : spins G η ≃ₗ[Bit] (Component G η → Bit) where
  toFun f := Quot.lift (f : Bits V) (by rintro a b ⟨e,he,rfl,rfl⟩; exact f.2 e he)
  invFun f := ⟨fun a => f (Quot.mk _ a),
    fun e he => congrArg f (Quot.sound ⟨e,he,rfl,rfl⟩)⟩
  left_inv _ := rfl
  right_inv f := by funext x; induction x using Quot.inductionOn; rfl
  map_add' _ _ := by funext x; induction x using Quot.inductionOn; rfl
  map_smul' _ _ := by funext x; induction x using Quot.inductionOn; rfl

omit [Fintype E] in
theorem spin_dimension (η : Finset E) : Module.finrank Bit (spins G η) = clusters G η := by
  let := Fintype.ofFinite (Component G η)
  rw [(clusterSpins G η).finrank_eq,Module.finrank_pi,clusters,Nat.card_eq_fintype_card]

omit [Fintype E] in
theorem clusters_supermodular (a b : Finset E) :
    clusters G a + clusters G b ≤ clusters G (a ∩ b) + clusters G (a ∪ b) := by
  simp only [← spin_dimension]
  have unionEq : spins G (a ∪ b) = spins G a ⊓ spins G b := by
    ext f
    exact ⟨fun h => ⟨fun e he => h e (Finset.mem_union_left b he),
      fun e he => h e (Finset.mem_union_right a he)⟩,
      fun ⟨ha,hb⟩ e he => (Finset.mem_union.mp he).elim (ha e) (hb e)⟩
  have sub : spins G a ⊔ spins G b ≤ spins G (a ∩ b) :=
    sup_le (fun _ h e he => h e (Finset.mem_inter.mp he).1)
      (fun _ h e he => h e (Finset.mem_inter.mp he).2)
  rw [unionEq,← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add_right (Submodule.finrank_mono sub) _

theorem weight_cross {p q : E → ℝ} (hp : admissible p) (hq : admissible q)
    (le : ∀ e, p e ≤ q e) (a b : Finset E) :
    weight G p a * weight G q b ≤ weight G p (a ∩ b) * weight G q (a ∪ b) := by
  have posfactor {u : E → ℝ} (ok : admissible u) (t : Finset E) (e : E) : 0 ≤ bondFactor u t e := by
    unfold bondFactor; split <;> linarith [(ok e).1,(ok e).2]
  have cross (e : E) : bondFactor p a e * bondFactor q b e ≤
      bondFactor p (a ∩ b) e * bondFactor q (a ∪ b) e := by
    by_cases ha : e ∈ a <;> by_cases hb : e ∈ b <;> simp [bondFactor,ha,hb]
    nlinarith [le e]
  unfold weight
  rw [mul_mul_mul_comm ((2:ℝ)^clusters G a),mul_mul_mul_comm ((2:ℝ)^clusters G (a ∩ b)),← pow_add,← pow_add,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (clusters_supermodular G a b))
    (Finset.prod_le_prod₀ (fun e _ => mul_nonneg (posfactor hp a e) (posfactor hq b e)) (fun e _ => cross e))
    (Finset.prod_nonneg fun e _ => mul_nonneg (posfactor hp a e) (posfactor hq b e)) (by positivity)

/-- Stochastic ordering is for ordinary FK and includes deterministic bonds. -/
theorem fk_monotone {p q : E → ℝ} (hp : admissible p) (hq : admissible q)
    (le : ∀ e, p e ≤ q e) (B : Finset E → Prop) (up : ∀ a b, a ⊆ b → B a → B b) :
    graphEvent G p B ≤ graphEvent G q B := by
  let obs := fun a => if B a then (1:ℝ) else 0
  have mono : Monotone obs := by
    intro a b hab
    by_cases ha : B a
    · simp [obs,ha,up a b hab ha]
    · by_cases hb : B b <;> simp [obs,ha,hb]
  have obspos : 0 ≤ obs := fun a => by dsimp [obs]; split <;> norm_num
  have cross (a b : Finset E) : graphLaw G p a * graphLaw G q b ≤
      graphLaw G p (a ⊓ b) * graphLaw G q (a ⊔ b) := by
    simp only [graphLaw,div_mul_div_comm]
    exact div_le_div_of_nonneg_right (weight_cross G hp hq le a b)
      (mul_nonneg (partition_pos G hp).le (partition_pos G hq).le)
  have comp := holley (graphLaw G p) (graphLaw G q) obs obspos (graphLaw_nonneg G hp)
    (graphLaw_nonneg G hq) mono ((graphLaw_sum G hp).trans (graphLaw_sum G hq).symm) cross
  simpa [graphEvent,obs,ite_mul] using comp

end
end PaperA.FK
