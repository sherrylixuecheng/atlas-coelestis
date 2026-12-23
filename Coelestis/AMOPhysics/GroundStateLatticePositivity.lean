import Mathlib

/-!
# AM-27 · Strict positivity of nonnegative finite-lattice stationary states

If a nonnegative stationary amplitude vanishes at a site, the local
Gross–Pitaevskii equation implies vanishing at each adjacent site
because all hopping contributions are nonnegative. Connectivity
propagates vanishing to the entire lattice, contradicting nonzero mass.
This treats the positive-amplitude hypothesis in the finite-lattice
energy excess identity. Stationarity of continuum minimizers and
continuum positivity require different arguments.
-/

set_option autoImplicit false
namespace Coelestis.AMOPhysics

/-- Connectivity promotes a nonnegative nonzero stationary lattice amplitude
to a strictly positive amplitude. -/
theorem discrete_gp_stationary_strict_pos {ι : Type*} [Fintype ι]
    (V : ι → ℝ) (w : ι → ι → ℝ) (g μ : ℝ) (u : ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hu : ∀ i, 0 ≤ u i)
    (hmass : ∃ i, 0 < u i)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j)
    (hStationary : ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) :
    ∀ i, 0 < u i := by
  classical
  have hstep (i j : ι) (hij : 0 < w i j) (hi : u i = 0) : u j = 0 := by
    have hsum := hStationary i
    simp [hi] at hsum
    have hbound : w i j * u j ≤ ∑ a, w i a * u a :=
      Finset.single_le_sum (f := fun a => w i a * u a)
        (fun a _ => mul_nonneg (hw i a) (hu a)) (Finset.mem_univ j)
    have hz : w i j * u j = 0 := by
      apply le_antisymm _ (mul_nonneg hij.le (hu j))
      linarith
    exact (mul_eq_zero.mp hz).resolve_left hij.ne'
  have hpath {i j : ι} (hij : Relation.ReflTransGen (fun a b => 0 < w a b) i j)
      (hi : u i = 0) : u j = 0 := by
    induction hij with
    | refl => exact hi
    | tail _ h ih => exact hstep _ _ h ih
  obtain ⟨j, hj⟩ := hmass
  intro i
  rcases (hu i).eq_or_lt with hi | hi
  · exact False.elim (hj.ne' (hpath (hconnected i j) hi.symm))
  · exact hi

end Coelestis.AMOPhysics
