import Coelestis.QuantumFieldTheory.WignerOrbitInduction

/-!
# QF-02 · Irreducibility of finite momentum-orbit induction

Consider a finite transitive momentum orbit. Translations act by scalar
characters on each fiber and separate distinct orbit points. A finite
sequence of linear combinations of the translation operators extracts
each individual momentum component from every invariant subspace.
An irreducible little-group action on the base fiber then generates the
whole induced space by transport along the orbit. This proves the finite
orbit induction step. Continuous orbits require spectral projections
and measurable direct integrals in place of these finite projections.
-/

set_option autoImplicit false
open scoped BigOperators
namespace Coelestis.QuantumFieldTheory

/-- Invariance under separating diagonal actions implies invariance under
each momentum-coordinate projection, even if no single action separates
all the momenta at once. -/
theorem wigner_single_mem_of_diagonal_invariant {X A V : Type*} [Fintype X]
    [DecidableEq X] [AddCommGroup V] [Module ℂ V]
    (χ : A → X → ℂ) (hSep : ∀ x y, x ≠ y → ∃ a, χ a x ≠ χ a y)
    (W : Submodule ℂ (X → V))
    (hDiag : ∀ a f, f ∈ W → (fun x => χ a x • f x) ∈ W)
    (f : X → V) (hf : f ∈ W) (p : X) : Pi.single p (f p) ∈ W := by
  classical
  have hDelete (S : Finset X) :
      ∃ g : X → V, g ∈ W ∧ g p = f p ∧ ∀ x ∈ S, x ≠ p → g x = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f, hf, rfl, by simp⟩
    | @insert q S _ ih =>
      obtain ⟨g, hg, hp, hS⟩ := ih
      by_cases hqp : q = p
      · refine ⟨g, hg, hp, ?_⟩
        intro x hx hxp
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (hxp hqp).elim
        · exact hS x hx hxp
      · obtain ⟨a, ha⟩ := hSep p q (Ne.symm hqp)
        let δ : ℂ := χ a p - χ a q
        let k : X → V := δ⁻¹ • ((fun x => χ a x • g x) - χ a q • g)
        have hδ : δ ≠ 0 := sub_ne_zero.mpr ha
        have hk (x : X) : k x = (δ⁻¹ * (χ a x - χ a q)) • g x := by
          simp only [k, Pi.smul_apply, Pi.sub_apply, sub_smul, mul_smul]
        refine ⟨k, W.smul_mem _ (W.sub_mem (hDiag a g hg) (W.smul_mem _ hg)), ?_, ?_⟩
        · rw [hk, show χ a p - χ a q = δ from rfl, inv_mul_cancel₀ hδ, one_smul, hp]
        · intro x hx hxp
          rcases Finset.mem_insert.mp hx with rfl | hx
          · simp [hk]
          · simp [hk, hS x hx hxp]
  obtain ⟨g, hg, hp, hS⟩ := hDelete Finset.univ
  convert hg using 1
  funext x
  by_cases hxp : x = p
  · subst x
    simpa using hp.symm
  · simp [Pi.single_eq_of_ne hxp, hS x (Finset.mem_univ _) hxp]

private theorem wigner_map_single {G X V : Type*} [Group G] [MulAction G X]
    [DecidableEq X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (o : X) (s : X → G) (hs : ∀ x, s x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (g : G) (x : X) (v : V) :
    wignerInducedMap o s hs ρ g (Pi.single x v) =
      Pi.single (g • x) (ρ (wignerOrbitCocycle o s hs g x) v) := by
  funext y
  by_cases hy : y = g • x
  · subst y
    simp [wignerInducedMap]
  · have hgy : g⁻¹ • y ≠ x := by
      intro h
      exact hy (inv_smul_eq_iff.mp h)
    change ρ _ ((Pi.single x v : X → V) (g⁻¹ • y)) =
      (Pi.single (g • x) (ρ (wignerOrbitCocycle o s hs g x) v) : X → V) y
    simp [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hgy]

/-- If the little-group representation has no proper nonzero invariant
subspace, its finite orbit induction is irreducible under the separating
translations and the transitive orbital action. -/
theorem wigner_finite_orbit_irreducible {G X V A : Type*} [Group G] [MulAction G X]
    [Fintype X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (o : X) (s : X → G) (hs : ∀ x, s x • o = x) (hs₀ : s o = 1)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (hIrr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) → S = ⊥ ∨ S = ⊤)
    (χ : A → X → ℂ) (hSep : ∀ x y, x ≠ y → ∃ a, χ a x ≠ χ a y)
    (W : Submodule ℂ (X → V))
    (hDiag : ∀ a f, f ∈ W → (fun x => χ a x • f x) ∈ W)
    (hAct : ∀ g f, f ∈ W → wignerInducedMap o s hs ρ g f ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  let single := LinearMap.single ℂ (fun _ : X => V) o
  let S := W.comap single
  have hS : ∀ (k : MulAction.stabilizer G o) (v : V), v ∈ S → ρ k v ∈ S := by
    intro k v hv
    change Pi.single o (ρ k v) ∈ W
    have hk : (k : G) • o = o := k.property
    have hc : wignerOrbitCocycle o s hs (k : G) o = k := by
      apply Subtype.ext
      simp [wignerOrbitCocycle, hk, hs₀]
    have h := hAct (k : G) (Pi.single o v) hv
    rw [wigner_map_single, hc, hk] at h
    exact h
  rcases hIrr S hS with hBot | hTop
  · left
    apply le_antisymm _ bot_le
    intro f hf
    rw [Submodule.mem_bot]
    funext x
    have hx := hAct (s x)⁻¹ _ (wigner_single_mem_of_diagonal_invariant χ hSep W hDiag f hf x)
    rw [wigner_map_single, show (s x)⁻¹ • x = o by rw [inv_smul_eq_iff, hs x]] at hx
    have hz : ρ (wignerOrbitCocycle o s hs (s x)⁻¹ x) (f x) = 0 := by
      change _ ∈ S at hx
      rwa [hBot, Submodule.mem_bot] at hx
    exact (ρ (wignerOrbitCocycle o s hs (s x)⁻¹ x)).injective (hz.trans (map_zero _).symm)
  · right
    apply le_antisymm le_top
    intro f _
    have hMem (x : X) : Pi.single x (f x) ∈ W := by
      let e := ρ (wignerOrbitCocycle o s hs (s x) o)
      have hv : e.symm (f x) ∈ S := by rw [hTop]; exact Submodule.mem_top
      have h := hAct (s x) (Pi.single o (e.symm (f x))) hv
      rw [wigner_map_single, hs x] at h
      change Pi.single x (e (e.symm (f x))) ∈ W at h
      simpa using h
    have hsum : (∑ x, Pi.single x (f x)) = f := LinearMap.sum_single_apply (fun _ : X => V) f
    rw [← hsum]
    exact W.sum_mem fun x _ => hMem x

end Coelestis.QuantumFieldTheory
