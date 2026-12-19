import Coelestis.CondensedMatter.OneHoleSaturatedSpinSector

/-!
# CD-11 · Connectivity for complete positive one-hole hopping

On a finite complete hopping graph with positive weights on distinct sites,
a three-hop loop swaps two occupied spins while restoring the hole.
Transpositions generate all occupied-site permutations, and equal
down-spin populations permit a color-preserving matching. Together with
one hop to move the hole, this proves the connectivity premise of the
projected saturated-spin theorem. The fermionic Hubbard projection is separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A triangular hole walk exchanges exactly the two occupied spins. -/
theorem oneHole_triangle_spin_swap (i : ι) (a b : {j : ι // j ≠ i}) (hab : a ≠ b)
    (σ : oneHoleSpinConfig i) :
    oneHoleSpinHop b.val i (oneHoleSpinHop a.val b.val (oneHoleSpinHop i a.val σ)) =
      σ ∘ Equiv.swap a b := by
  have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  funext k
  apply congrArg σ
  apply Subtype.ext
  change Equiv.swap i a.val (Equiv.swap a.val b.val (Equiv.swap b.val i k.val)) =
    (Equiv.swap a b k).val
  by_cases hka : k = a
  · subst k
    simp [Equiv.swap_apply_def, a.property, b.property, hab', hab'.symm]
  by_cases hkb : k = b
  · subst k
    simp [Equiv.swap_apply_def, a.property, b.property, a.property.symm,
      b.property.symm, hab', hab'.symm]
  have hka' : k.val ≠ a.val := fun h => hka (Subtype.ext h)
  have hkb' : k.val ≠ b.val := fun h => hkb (Subtype.ext h)
  simp [Equiv.swap_apply_def, hka, hkb, hka', hkb', k.property]

private theorem spin_population_matching {α : Type*} [Fintype α] (σ τ : α → Bool)
    (hpop : (∑ j, if σ j then (1 : ℕ) else 0) = ∑ j, if τ j then 1 else 0) :
    ∃ π : Equiv.Perm α, σ ∘ π = τ := by
  classical
  let p := fun j => τ j = true
  let q := fun j => σ j = true
  have hcard : Fintype.card {j // p j} = Fintype.card {j // q j} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [p, q, Finset.card_eq_sum_ones, Finset.sum_filter] using hpop.symm
  let e : {j // p j} ≃ {j // q j} := Fintype.equivOfCardEq hcard
  let f : {j // ¬p j} ≃ {j // ¬q j} :=
    Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl p q hcard)
  let π : Equiv.Perm α :=
    (Equiv.sumCompl p).symm.trans ((Equiv.sumCongr e f).trans (Equiv.sumCompl q))
  refine ⟨π, ?_⟩
  funext j
  by_cases hj : p j
  · have ht : τ j = true := hj
    change σ (π j) = τ j
    have hs : σ (e ⟨j, hj⟩).val = true := (e ⟨j, hj⟩).property
    simpa [π, Equiv.sumCompl_symm_apply_of_pos hj, ht] using hs
  · have ht : τ j = false := by cases ht : τ j <;> simp_all [p]
    change σ (π j) = τ j
    have hs' : σ (f ⟨j, hj⟩).val ≠ true := (f ⟨j, hj⟩).property
    have hs : σ (f ⟨j, hj⟩).val = false := by
      cases h : σ (f ⟨j, hj⟩).val <;> simp_all
    simpa [π, Equiv.sumCompl_symm_apply_of_neg hj, ht] using hs

/-- Each fixed down-spin sector is connected when all distinct sites have
positive hopping weights. No diagonal hopping is needed. -/
theorem oneHole_complete_graph_sector_connected (W : ι → ι → ℝ)
    (hpositive : ∀ i j, i ≠ j → 0 < W i j) (r : ℕ)
    (x y : OneHoleDownSector (ι := ι) r) :
    Relation.ReflTransGen
      (fun a b : OneHoleDownSector (ι := ι) r =>
        0 < W a.1 b.1 ∧ b.2.val = oneHoleSpinHop a.1 b.1 a.2.val) x y := by
  let Edge := fun a b : OneHoleDownSector (ι := ι) r =>
    0 < W a.1 b.1 ∧ b.2.val = oneHoleSpinHop a.1 b.1 a.2.val
  let hop := fun (z : OneHoleDownSector (ι := ι) r) (j : ι) =>
    (⟨j, ⟨oneHoleSpinHop z.1 j z.2.val,
      (oneHole_hop_down_count z.1 j z.2.val).trans z.2.property⟩⟩ :
        OneHoleDownSector (ι := ι) r)
  have allowed (z : OneHoleDownSector (ι := ι) r) (j : ι) (hj : z.1 ≠ j) :
      Edge z (hop z j) := ⟨hpositive _ _ hj, rfl⟩
  have permute (i : ι) (σ : oneHoleSpinConfig i) (hσ : oneHoleDownCount i σ = r)
      (π : Equiv.Perm {j : ι // j ≠ i}) :
      Relation.ReflTransGen Edge (⟨i, ⟨σ, hσ⟩⟩ : OneHoleDownSector (ι := ι) r)
        ⟨i, ⟨σ ∘ π, (Equiv.sum_comp π (fun j => if σ j then (1 : ℕ) else 0)).trans hσ⟩⟩ := by
    induction π using Equiv.Perm.swap_induction_on' with
    | one => exact Relation.ReflTransGen.refl
    | mul_swap π a b hab ih =>
      let z : OneHoleDownSector (ι := ι) r :=
        ⟨i, ⟨σ ∘ π, (Equiv.sum_comp π (fun j => if σ j then (1 : ℕ) else 0)).trans hσ⟩⟩
      have h₁ := allowed z a.val a.property.symm
      have h₂ := allowed (hop z a.val) b.val (fun h => hab (Subtype.ext h))
      have h₃ := allowed (hop (hop z a.val) b.val) i b.property
      have htarget : hop (hop (hop z a.val) b.val) i =
          ⟨i, ⟨σ ∘ (π * Equiv.swap a b),
            (Equiv.sum_comp (π * Equiv.swap a b)
              (fun j => if σ j then (1 : ℕ) else 0)).trans hσ⟩⟩ := by
        apply Sigma.ext
        · rfl
        · apply heq_of_eq
          apply Subtype.ext
          exact oneHole_triangle_spin_swap i a b hab (σ ∘ π)
      rw [← htarget]
      exact ((ih.tail h₁).tail h₂).tail h₃
  have within (i : ι) (σ τ : oneHoleSpinConfig i)
      (hσ : oneHoleDownCount i σ = r) (hτ : oneHoleDownCount i τ = r) :
      Relation.ReflTransGen Edge (⟨i, ⟨σ, hσ⟩⟩ : OneHoleDownSector (ι := ι) r)
        ⟨i, ⟨τ, hτ⟩⟩ := by
    obtain ⟨π, hπ⟩ := spin_population_matching σ τ (hσ.trans hτ.symm)
    subst τ
    exact permute i σ hσ π
  rcases x with ⟨i, σ, hσ⟩
  rcases y with ⟨j, τ, hτ⟩
  by_cases hij : i = j
  · subst j
    exact within i σ τ hσ hτ
  · exact (Relation.ReflTransGen.single (allowed ⟨i, ⟨σ, hσ⟩⟩ j hij)).trans
      (within j (oneHoleSpinHop i j σ) τ ((oneHole_hop_down_count i j σ).trans hσ) hτ)

end Coelestis.CondensedMatter
