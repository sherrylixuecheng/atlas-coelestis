import Coelestis.CriticalPhenomena.LeeYangCoefficientContraction

/-!
# CP-08 · Lee–Yang circle theorem on arbitrary finite ferromagnetic graphs

An edge e between i e and j e contributes 1 for parallel spins and a e
for unlike spins, with 0 ≤ a e ≤ 1 (physically exp(−2βJₑ)). A vertex
with spin true contributes its fugacity. Index edges separately to allow
parallel edges, loops, isolated vertices and nonuniform ferromagnetic bonds.
Attach one bond by contracting each of its two new variables into the
corresponding vertex. Induction gives open-polydisc stability. Reversing
all spins excludes the exterior of the circle at uniform fugacity.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- Normalized edge weights of a spin configuration. -/
noncomputable def leeYangGraphWeight (s : Finset E) (i j : E → V) (a : E → ℝ)
    (σ : V → Bool) : ℂ :=
  ∏ e ∈ s, if σ (i e) = σ (j e) then 1 else (a e : ℂ)

/-- Glue one auxiliary variable to an existing site by retaining equal occupations. -/
theorem leeYang_glue_site (k : V) (P Q : (V → Bool) → ℂ)
    (h : ∀ z : V → ℂ, (∀ v, ‖z v‖ < 1) → ∀ w : ℂ, ‖w‖ < 1 →
      leeYangCoeffEval Finset.univ (fun σ => P σ + Q σ * w) z ≠ 0)
    (z : V → ℂ) (hz : ∀ v, ‖z v‖ < 1) :
    leeYangCoeffEval Finset.univ (fun σ => if σ k then Q σ else P σ) z ≠ 0 := by
  let m := fun σ : V → Bool =>
    ∏ v ∈ Finset.univ.erase k, if σ v then z v else 1
  let part := fun (R : (V → Bool) → ℂ) (b : Bool) =>
    ∑ σ : V → Bool, if σ k = b then R σ * m σ else 0
  have hsplit (u w : ℂ) :
      leeYangCoeffEval Finset.univ (fun σ => P σ + Q σ * w) (Function.update z k u) =
        part P false + part P true * u + (part Q false + part Q true * u) * w := by
    simp only [leeYangCoeffEval, part, add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    have hm : (∏ v ∈ Finset.univ.erase k, if σ v then Function.update z k u v else 1) =
        m σ := by
      apply Finset.prod_congr rfl
      intro v hv
      rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k), hm, Function.update_self]
    cases hk : σ k <;> simp [hk] <;> ring
  have merged :
      leeYangCoeffEval Finset.univ (fun σ => if σ k then Q σ else P σ) z =
        part P false + part Q true * z k := by
    simp only [leeYangCoeffEval, part, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k)]
    cases hk : σ k <;> simp [hk, m] <;> ring
  rw [merged]
  refine leeYang_asano_contract (part P false) (part P true) (part Q false) (part Q true)
    ?_ (z k) (hz k)
  intro u w hu hw
  rw [← hsplit]
  refine h _ ?_ _ hw
  intro v
  by_cases hv : v = k
  · simpa [hv] using hu
  · simpa [Function.update_of_ne hv] using hz v

/-- Appending an arbitrary ferromagnetic edge preserves open-polydisc stability. -/
theorem leeYang_attach_bond (i j : V) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (C : (V → Bool) → ℂ)
    (h : ∀ z : V → ℂ, (∀ v, ‖z v‖ < 1) → leeYangCoeffEval Finset.univ C z ≠ 0)
    (z : V → ℂ) (hz : ∀ v, ‖z v‖ < 1) :
    leeYangCoeffEval Finset.univ
      (fun σ => (if σ i = σ j then 1 else (a : ℂ)) * C σ) z ≠ 0 := by
  let P := fun σ : V → Bool => if σ i then (a : ℂ) * C σ else C σ
  let Q := fun σ : V → Bool => if σ i then C σ else (a : ℂ) * C σ
  have he : (fun σ : V → Bool => (if σ i = σ j then 1 else (a : ℂ)) * C σ) =
      fun σ => if σ j then Q σ else P σ := by
    funext σ
    cases hi : σ i <;> cases hj : σ j <;> simp [P, Q, hi, hj]
  rw [he]
  refine leeYang_glue_site j P Q ?_ z hz
  intro y hy w hw
  let R := fun σ => C σ * (1 + (a : ℂ) * w)
  let S := fun σ => C σ * ((a : ℂ) + w)
  have hi : (fun σ => P σ + Q σ * w) = fun σ => if σ i then S σ else R σ := by
    funext σ
    cases hx : σ i <;> simp [P, Q, R, S, hx] <;> ring
  rw [hi]
  refine leeYang_glue_site i R S ?_ y hy
  intro x hx v hv
  have hf : leeYangCoeffEval Finset.univ (fun σ => R σ + S σ * v) x =
      leeYangCoeffEval Finset.univ C x * (1 + (a : ℂ) * w + ((a : ℂ) + w) * v) := by
    unfold leeYangCoeffEval
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    dsimp [R, S]
    ring
  rw [hf]
  exact mul_ne_zero (h x hx) (leeYang_ferromagnetic_edge_stable a ha.1 ha.2 w v hw hv)

/-- The multivariate Ising partition function never vanishes in the open unit polydisc. -/
theorem leeYang_finite_graph_stable (s : Finset E) (i j : E → V) (a : E → ℝ)
    (ha : ∀ e ∈ s, a e ∈ Set.Icc (0 : ℝ) 1)
    (z : V → ℂ) (hz : ∀ v, ‖z v‖ < 1) :
    leeYangCoeffEval Finset.univ (leeYangGraphWeight s i j a) z ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    simp only [leeYangCoeffEval, leeYangGraphWeight, Finset.prod_empty, one_mul]
    rw [← Fintype.prod_sum (fun v (b : Bool) => if b then z v else 1)]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro v _
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    intro h
    have hv := hz v
    have he : z v = -1 := by linear_combination h
    simp [he] at hv
  | @insert e s he ih =>
    have h := leeYang_attach_bond (i e) (j e) (a e) (ha e (Finset.mem_insert_self e s))
      (leeYangGraphWeight s i j a)
      (fun x hx => ih (fun f hf => ha f (Finset.mem_insert_of_mem hf)) x hx) z hz
    have hw : leeYangGraphWeight (insert e s) i j a =
        (fun σ => (if σ (i e) = σ (j e) then 1 else (a e : ℂ)) *
          leeYangGraphWeight s i j a σ) := by
      funext σ
      exact Finset.prod_insert he
    rw [hw]
    exact h

/-- Every zero in the common fugacity lies on the unit circle. -/
theorem leeYang_finite_graph_circle (s : Finset E) (i j : E → V) (a : E → ℝ)
    (ha : ∀ e ∈ s, a e ∈ Set.Icc (0 : ℝ) 1) (z : ℂ)
    (hzero : leeYangCoeffEval Finset.univ (leeYangGraphWeight s i j a) (fun _ => z) = 0) :
    ‖z‖ = 1 := by
  rcases lt_trichotomy ‖z‖ 1 with h | h | h
  · exact (leeYang_finite_graph_stable s i j a ha (fun _ => z) (fun _ => h) hzero).elim
  · exact h
  have hn : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one h)
  let flip : (V → Bool) ≃ (V → Bool) :=
    ⟨fun σ v => Bool.not (σ v), fun σ v => Bool.not (σ v), fun σ => by funext v; simp,
      fun σ => by funext v; simp⟩
  have hinv : leeYangCoeffEval Finset.univ (leeYangGraphWeight s i j a) (fun _ => z⁻¹) =
      leeYangCoeffEval Finset.univ (leeYangGraphWeight s i j a) (fun _ => z) *
        ∏ _v : V, z⁻¹ := by
    unfold leeYangCoeffEval
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv flip _ _ ?_
    intro σ
    have hw : leeYangGraphWeight s i j a (flip σ) = leeYangGraphWeight s i j a σ := by
      apply Finset.prod_congr rfl
      intro e _
      change (if Bool.not (σ (i e)) = Bool.not (σ (j e)) then (1 : ℂ) else ↑(a e)) = _
      cases hi : σ (i e) <;> cases hj : σ (j e) <;> simp [hi, hj]
    rw [hw, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    change (if σ v then z⁻¹ else 1) = (if Bool.not (σ v) then z else 1) * z⁻¹
    cases hv : σ v <;> simp [hn]
  have hsmall : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  rw [hzero, zero_mul] at hinv
  exact (leeYang_finite_graph_stable s i j a ha (fun _ => z⁻¹) (fun _ => hsmall) hinv).elim

theorem leeYang_empty_graph_stable (i j : E → V) (a : E → ℝ)
    (z : V → ℂ) (hz : ∀ v, ‖z v‖ < 1) :
    leeYangCoeffEval Finset.univ (leeYangGraphWeight (∅ : Finset E) i j a) z ≠ 0 := by
  simpa using leeYang_finite_graph_stable (s := (∅ : Finset E)) i j a
    (by simp) z hz

end Coelestis.CriticalPhenomena
