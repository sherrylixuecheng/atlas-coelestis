import Mathlib

/-!
# NE-16 · Existence and uniqueness of the centered Poisson corrector

For a finite irreducible jump generator with a normalized stationary law,
the generator preserves the centered subspace. Its kernel on that subspace
is trivial by a finite maximum principle and irreducibility. An injective
endomorphism of a finite-dimensional space is surjective, giving the
corrector for any centered drift. This result concerns the equation in
configuration space. Relating corrected traffic to a stochastic long-time
variance remains a separate step.
-/

set_option autoImplicit false
namespace Coelestis.Nonequilibrium

variable {V : Type*} [Fintype V]

/-- Backward generator acting on real vertex potentials. -/
noncomputable def networkJumpGenerator (q : V → V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f i := ∑ j, q i j * (f j - f i)
  map_add' f g := by
    ext i
    change (∑ j, q i j * ((f + g) j - (f + g) i)) =
      (∑ j, q i j * (f j - f i)) + (∑ j, q i j * (g j - g i))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    ext i
    change (∑ j, q i j * ((c • f) j - (c • f) i)) = c * (∑ j, q i j * (f j - f i))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Constants are the only real harmonic functions on an irreducible finite network. -/
theorem network_harmonic_constant [Nonempty V] (q : V → V → ℝ)
    (hq : ∀ i j, 0 ≤ q i j)
    (hirr : ∀ i j, Relation.ReflTransGen (fun a b => 0 < q a b) i j)
    (f : V → ℝ) (hf : networkJumpGenerator q f = 0) :
    ∃ c : ℝ, ∀ i, f i = c := by
  sorry

/-- A centered source has a unique centered solution to the stationary
Poisson equation of a finite irreducible generator. -/
theorem network_poisson_corrector [Nonempty V] (q : V → V → ℝ) (π s : V → ℝ)
    (hq : ∀ i j, 0 ≤ q i j)
    (hirr : ∀ i j, Relation.ReflTransGen (fun a b => 0 < q a b) i j)
    (hπ : ∑ i, π i = 1)
    (hstat : ∀ f, ∑ i, π i * (networkJumpGenerator q f) i = 0)
    (hs : ∑ i, π i * s i = 0) :
    ∃! f : V → ℝ, (∑ i, π i * f i = 0) ∧ networkJumpGenerator q f = s := by
  sorry

end Coelestis.Nonequilibrium
