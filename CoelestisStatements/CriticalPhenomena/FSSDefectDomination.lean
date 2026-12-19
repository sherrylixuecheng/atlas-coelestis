import CoelestisStatements.CriticalPhenomena.FSSReflectionCauchySchwarz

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
  sorry

theorem fss_uniform_domination [Nonempty V] {x y : E → V} (cut : FSSCuts x y)
    (connected : ∀ f : V → α, (∀ e, f (x e) = f (y e)) → ∃ a, f = fun _ => a)
    (Z : (V → α) → ℝ) (hZ : ∀ f, 0 ≤ Z f)
    (hr : ∀ f k, Z f ^ 2 ≤ Z (f ∘ cut.left k) * Z (f ∘ cut.right k))
    (z : ℝ) (hc : ∀ a, Z (fun _ => a) = z) (u : V → α) :
    Z u ≤ z := by
  sorry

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
  sorry

end Coelestis.CriticalPhenomena
