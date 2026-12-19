import Coelestis.CriticalPhenomena.FSSReflectionCauchySchwarz

/-!
# CP-18 · Gaussian domination by minimizing defects among maximizers

On a finite connected graph, assume a family of reflection cuts through
all bonds. A cut collapses crossing bonds, and copies every interior bond
and its reflected mate once in the two folds together. Maximize the
partition weight over relabellings of the original field, so even a
continuous field alphabet gives a finite search. A nonconstant maximizer
with fewest discordant bonds contradicts reflection positivity.
The concrete cut factorization of a lattice Gibbs integral is separate.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix
namespace Coelestis.CriticalPhenomena

variable {V E α : Type*} [Fintype V] [Fintype E]

/-- Conditions on whole bonds, independent of the spin variables and weights. -/
structure FSSCuts (x y : E → V) where
  left : E → V → V
  right : E → V → V
  mirror : E → Equiv.Perm E
  through : ∀ k, left k (x k) = left k (y k) ∧ right k (x k) = right k (y k)
  copies : ∀ k e,
    (left k (x e) = left k (y e) ∧ right k (x e) = right k (y e)) ∨
    (left k (x e) = x e ∧ left k (y e) = y e ∧
      right k (x e) = x (mirror k e) ∧ right k (y e) = y (mirror k e)) ∨
    (right k (x e) = x e ∧ right k (y e) = y e ∧
      left k (x e) = x (mirror k e) ∧ left k (y e) = y (mirror k e))

noncomputable def fssDefects (x y : E → V) (f : V → α) : ℕ := by
  classical
  exact ∑ e, if f (x e) = f (y e) then 0 else 1

theorem fss_cut_decreases {x y : E → V} (cut : FSSCuts x y)
    (f : V → α) (k : E) (hk : f (x k) ≠ f (y k)) :
    fssDefects x y (f ∘ cut.left k) + fssDefects x y (f ∘ cut.right k) <
      fssDefects x y f + fssDefects x y f := by
  classical
  let bad (a b : V) : ℕ := if f a = f b then 0 else 1
  let count (p : V → V) (e : E) := bad (p (x e)) (p (y e))
  change (∑ e, count (cut.left k) e) + (∑ e, count (cut.right k) e) <
    (∑ e, count id e) + (∑ e, count id e)
  calc
    _ = ∑ e, (count (cut.left k) e + count (cut.right k) e) := by
      rw [Finset.sum_add_distrib]
    _ < ∑ e, (count id e + count id (cut.mirror k e)) := by
      refine Finset.sum_lt_sum (fun e _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
      · rcases cut.copies k e with h | h | h
        · simp [count, bad, h.1, h.2]
        · simp [count, h.1, h.2.1, h.2.2.1, h.2.2.2]
        · simp [count, h.1, h.2.1, h.2.2.1, h.2.2.2, add_comm]
      · have h := cut.through k
        simp [count, bad, hk, h.1, h.2]
    _ = _ := by rw [Finset.sum_add_distrib, Equiv.sum_comp]

theorem fss_uniform_domination [Nonempty V] {x y : E → V} (cut : FSSCuts x y)
    (connected : ∀ f : V → α, (∀ e, f (x e) = f (y e)) → ∃ a, f = fun _ => a)
    (Z : (V → α) → ℝ) (hZ : ∀ f, 0 ≤ Z f)
    (hr : ∀ f k, Z f ^ 2 ≤ Z (f ∘ cut.left k) * Z (f ∘ cut.right k))
    (z : ℝ) (hc : ∀ a, Z (fun _ => a) = z) (u : V → α) :
    Z u ≤ z := by
  classical
  let weight (r : V → V) := Z (u ∘ r)
  obtain ⟨best, -, hbest⟩ := Finset.exists_max_image Finset.univ weight Finset.univ_nonempty
  let maximum := weight best
  have upper (r : V → V) : weight r ≤ maximum := hbest r (Finset.mem_univ r)
  have exists_max : ∃ n : ℕ, ∃ r : V → V,
      weight r = maximum ∧ fssDefects x y (u ∘ r) = n := ⟨_, best, rfl, rfl⟩
  obtain ⟨r, hweight, hcount⟩ := Nat.find_spec exists_max
  have both_max (a b : V → V) (h : maximum ^ 2 ≤ weight a * weight b) :
      weight a = maximum ∧ weight b = maximum := by
    have left (i j : V → V) (hij : maximum ^ 2 ≤ weight i * weight j) :
        weight i = maximum := by
      by_cases hm : maximum = 0
      · exact le_antisymm (upper i) (hm ▸ hZ _)
      · have hmpos : 0 < maximum := lt_of_le_of_ne (hZ _) (Ne.symm hm)
        refine le_antisymm (upper i) ((le_of_mul_le_mul_right ?_ hmpos))
        calc
          maximum * maximum = maximum ^ 2 := (sq _).symm
          _ ≤ weight i * weight j := hij
          _ ≤ weight i * maximum := mul_le_mul_of_nonneg_left (upper j) (hZ _)
    exact ⟨left a b h, left b a (mul_comm (weight a) (weight b) ▸ h)⟩
  have no_defects (k : E) : (u ∘ r) (x k) = (u ∘ r) (y k) := by
    by_contra hk
    let l := r ∘ cut.left k
    let s := r ∘ cut.right k
    have h : maximum ^ 2 ≤ weight l * weight s := by
      rw [← hweight]
      exact hr (u ∘ r) k
    obtain ⟨hl, hs⟩ := both_max l s h
    have lower (t : V → V) (ht : weight t = maximum) :
        Nat.find exists_max ≤ fssDefects x y (u ∘ t) := Nat.find_min' exists_max ⟨t, ht, rfl⟩
    have strict := fss_cut_decreases cut (u ∘ r) k hk
    change fssDefects x y (u ∘ l) + fssDefects x y (u ∘ s) < _ at strict
    rw [hcount] at strict
    have hlower := lower l hl
    have hslower := lower s hs
    omega
  obtain ⟨a, ha⟩ := connected (u ∘ r) no_defects
  calc
    Z u = weight id := rfl
    _ ≤ maximum := upper id
    _ = weight r := hweight.symm
    _ = z := by dsimp [weight]; rw [ha, hc]

/-- Concrete finite kernel input. The unequal and the two equal-half
partition weights use one common reflection kernel for each cut. -/
theorem fss_kernel_domination [Nonempty V] {x y : E → V} (cut : FSSCuts x y)
    (connected : ∀ f : V → α, (∀ e, f (x e) = f (y e)) → ∃ a, f = fun _ => a)
    (Z : (V → α) → ℝ) (hZ : ∀ f, 0 ≤ Z f)
    (z : ℝ) (hc : ∀ a, Z (fun _ => a) = z)
    {ι κ : Type*} [Fintype ι] (S : Finset κ) (J : κ → ℝ) (hJ : ∀ k ∈ S, 0 ≤ J k)
    (w : κ → ι → ℝ)
    (hcut : ∀ f k, ∃ a b : ι → ℝ,
      let K : Matrix ι ι ℝ := Matrix.of fun i j => Real.exp (∑ l ∈ S, J l * (w l i * w l j))
      Z f = a ⬝ᵥ (K *ᵥ b) ∧ Z (f ∘ cut.left k) = a ⬝ᵥ (K *ᵥ a) ∧
        Z (f ∘ cut.right k) = b ⬝ᵥ (K *ᵥ b)) (u : V → α) :
    Z u ≤ z := by
  have reflection (f : V → α) (k : E) :
      Z f ^ 2 ≤ Z (f ∘ cut.left k) * Z (f ∘ cut.right k) := by
    rcases hcut f k with ⟨a, b, hfr, hfl, hrr⟩
    simpa only [← hfr, ← hfl, ← hrr] using
      (fss_reflection_cauchy_schwarz S J hJ w a b)
  exact fss_uniform_domination cut connected Z hZ reflection z hc u

end Coelestis.CriticalPhenomena
