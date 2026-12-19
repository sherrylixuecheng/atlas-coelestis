import Coelestis.Nonequilibrium.ParallelWalkUncertainty
import Mathlib.Tactic

/-!
# NE-16 · Stationary network currents with a Poisson corrector

Choose one orientation per bidirectional edge. The two positive stationary
fluxes a,b are occupation probability times jump rate. An antisymmetric
increment has value w forward and -w backward. The stationary current is J.
For the centered Poisson solution φ, the corrected increment w+φ(dst)-φ(src)
has constant local drift J. We write that equation against vertex tests.

We prove that the usual second-cumulant expression from tilted-generator
perturbation equals the traffic of the corrected increments, then apply the
algebraic edge bound. No independence of the physical edge currents is used.
Identifying that expression with a long-time variance rate for a stochastic
process, and existence of the Poisson solution, are outside this module.
-/

set_option autoImplicit false
namespace Coelestis.Nonequilibrium

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Corrected traffic equals the second-order tilted-generator expression.
The flux balance is tested against all potentials, including the square of φ. -/
theorem network_corrector_identity (src dst : E → V) (a b w : E → ℝ) (π φ : V → ℝ)
    (hbal : ∀ f : V → ℝ, ∑ e, (a e - b e) * (f (dst e) - f (src e)) = 0)
    (hcenter : ∑ v, π v * φ v = 0)
    (hpois : ∀ f : V → ℝ, (∑ e, (w e + (φ (dst e) - φ (src e))) *
        (a e * f (src e) - b e * f (dst e))) =
      (∑ e, w e * (a e - b e)) * ∑ v, π v * f v) :
    (∑ e, (w e + (φ (dst e) - φ (src e))) ^ 2 * (a e + b e)) =
      ∑ e, (w e ^ 2 * (a e + b e) +
        2 * w e * (a e * φ (dst e) - b e * φ (src e))) := by
  have hp := hpois φ
  rw [hcenter, mul_zero] at hp
  have hs := hbal (fun v => φ v ^ 2)
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = (∑ e, ((a e - b e) * (φ (dst e) ^ 2 - φ (src e) ^ 2) -
        2 * ((w e + (φ (dst e) - φ (src e))) *
          (a e * φ (src e) - b e * φ (dst e))))) := by
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hs]; ring

/-- The variance-rate TUR for a supplied stationary Poisson representation.
The factor Vrate denotes variance per unit time, not half that quantity. -/
theorem network_current_bound (src dst : E → V) (a b w : E → ℝ) (π φ : V → ℝ)
    (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e)
    (hbal : ∀ f : V → ℝ, ∑ e, (a e - b e) * (f (dst e) - f (src e)) = 0)
    (hcenter : ∑ v, π v * φ v = 0)
    (hpois : ∀ f : V → ℝ, (∑ e, (w e + (φ (dst e) - φ (src e))) *
        (a e * f (src e) - b e * f (dst e))) =
      (∑ e, w e * (a e - b e)) * ∑ v, π v * f v)
    (Vrate : ℝ) (hV : Vrate = ∑ e, (w e ^ 2 * (a e + b e) +
      2 * w e * (a e * φ (dst e) - b e * φ (src e)))) :
    2 * (∑ e, w e * (a e - b e)) ^ 2 ≤
      Vrate * ∑ e, (a e - b e) * Real.log (a e / b e) := by
  let u := fun e => w e + (φ (dst e) - φ (src e))
  have hJ : (∑ e, u e * (a e - b e)) = ∑ e, w e * (a e - b e) := by
    simp only [u, add_mul, Finset.sum_add_distrib]
    have hs := hbal φ
    have he (e : E) : (φ (dst e) - φ (src e)) * (a e - b e) =
        (a e - b e) * (φ (dst e) - φ (src e)) := mul_comm _ _
    simp only [he, hs, add_zero]
  have h := parallelWalkUncertainty a b u ha hb (T := 1) one_pos
  rw [hV, ← network_corrector_identity src dst a b w π φ hbal hcenter hpois]
  simp only [one_mul, hJ] at h
  exact h

end Coelestis.Nonequilibrium
