import Coelestis.SoftMatter.PhantomNetworkModes

/-!
# Fixed-density thermodynamic limit of phantom-network mode elasticity (PS-12)

In the cycle-mode model each mode contributes θ to modulus times volume. For
a sequence of connected f-functional networks with diverging strand count
and fixed strand density ν, the finite-size correction goes to zero as the
reciprocal strand count. This yields the phantom modulus νθ(1−2/f).
The Gaussian-ensemble justification of the per-mode rule remains separate.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.SoftMatter

/-- The finite phantom correction disappears in the fixed-density limit. -/
theorem phantomShearModulus_atTop {J E : ℕ → Type*} [∀ n, Fintype (J n)]
    [∀ n, Fintype (E n)]
    (tail head : ∀ n, E n → J n) (root : ∀ n, J n)
    (connected : ∀ n j, Relation.EqvGen (TubeStrandAdjacent (tail n) (head n)) (root n) j)
    (f θ ν : ℝ) (hf : f ≠ 0) (hν : ν ≠ 0)
    (hNonempty : ∀ n, (Fintype.card (E n) : ℝ) ≠ 0)
    (degree : ∀ n, f * (Fintype.card (J n) : ℝ) = 2 * (Fintype.card (E n) : ℝ))
    (hLarge : Tendsto (fun n => (Fintype.card (E n) : ℝ)) atTop atTop) :
    Tendsto (fun n => θ * (Module.finrank ℝ ((E n → ℝ) ⧸
      (phantomJunctionDifference (tail n) (head n)).range) : ℝ) /
        ((Fintype.card (E n) : ℝ) / ν)) atTop (𝓝 (ν * θ * (1 - 2 / f))) := by
  have hFormula (n : ℕ) :
      θ * (Module.finrank ℝ ((E n → ℝ) ⧸
        (phantomJunctionDifference (tail n) (head n)).range) : ℝ) /
        ((Fintype.card (E n) : ℝ) / ν) =
        ν * θ * (1 - 2 / f + 1 / (Fintype.card (E n) : ℝ)) := by
    have hn := hNonempty n
    have h := phantomShearModulus_finite (tail n) (head n) (root n) (connected n)
      f θ ((Fintype.card (E n) : ℝ) / ν) hf (div_ne_zero hn hν) hn (degree n)
    have hdensity : (Fintype.card (E n) : ℝ) / ((Fintype.card (E n) : ℝ) / ν) = ν := by
      field_simp [hn, hν] <;> ring
    simpa only [hdensity] using h
  simp_rw [hFormula]
  have hInv : Tendsto (fun n => ((Fintype.card (E n) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hLarge
  simpa only [one_div, add_zero] using
    ((tendsto_const_nhds (x := 1 - 2 / f)).add hInv).const_mul (ν * θ)

end Coelestis.SoftMatter
