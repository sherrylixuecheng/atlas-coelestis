import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# MK-22 · Mullins similarity reduction for linear surface diffusion

Use the small-slope equation `h_t = -B h_xxxx` on a flat half-line, `B > 0`.
An ansatz `h(x,t) = λ(t) F(x/λ(t))` with `λ(t)=(Bt)^(1/4)` preserves the
root slope. The chain rule reduces the PDE to `4 F'''' + F - η F' = 0`.
The profile and its regularity are inputs. The statement does not establish
existence or uniqueness of a decaying profile for the junction conditions.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Width and depth scale for a surface-diffusion groove. -/
noncomputable def grooveScale (B t : ℝ) : ℝ := (B * t) ^ (1 / 4 : ℝ)

/-- The ansatz solves the linear surface-diffusion PDE exactly when the profile
satisfies the reduced ODE at the corresponding similarity coordinate. -/
theorem surface_diffusion_groove_similarity (F : ℝ → ℝ) (B t x : ℝ)
    (hB : 0 < B) (ht : 0 < t) (hF : ContDiff ℝ 4 F) :
    let length := grooveScale B t
    let η := x / length
    (deriv (fun s => grooveScale B s * F (x / grooveScale B s)) t =
      -B * iteratedDeriv 4 (fun y => length * F (y / length)) x) ↔
      4 * iteratedDeriv 4 F η + F η - η * deriv F η = 0 := by
  sorry

open Filter Topology

/-- Small-slope half-line problem with a C⁴ spatial extension at positive
times, flat initial surface, prescribed root slope and zero root flux. -/
def GrooveSolution (B slope : ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  (∀ t > 0, ContDiff ℝ 4 (h t)) ∧
  (∀ x ≥ 0, Tendsto (fun t => h t x) (𝓝[>] 0) (𝓝 0)) ∧
  (∀ t > 0, Tendsto (h t) atTop (𝓝 0)) ∧
  (∀ t > 0, deriv (h t) 0 = slope ∧ iteratedDeriv 3 (h t) 0 = 0) ∧
  (∀ t > 0, ∀ x > 0, HasDerivAt (fun s => h s x) (-B * iteratedDeriv 4 (h t) x) t)

/-- Scaling is forced by the half-line PDE and uniqueness, without assuming
a similarity ansatz. -/
theorem groove_scaling (B slope : ℝ) (h : ℝ → ℝ → ℝ) (hh : GrooveSolution B slope h)
    (hu : ∀ g, GrooveSolution B slope g → ∀ t > 0, ∀ x ≥ 0, g t x = h t x)
    (c t x : ℝ) (hc : 0 < c) (ht : 0 < t) (hx : 0 ≤ x) :
    h (c^4 * t) (c * x) = c * h t x := by
  sorry

end Coelestis.Microstructure
