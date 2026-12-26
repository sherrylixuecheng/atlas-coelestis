import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import Stoodfast.Chemistry.ButlerVolmer

/-!
# EC-01 · Butler–Volmer kinetics against Marcus barriers

**Theory.** `u = F η/(R T)` is the anodic-positive reduced overpotential and `lam` the reduced
reorganisation energy. Marcus barriers `(lam ∓ u)²/(4 lam)` give the net current
`marcusNet lam u`, in units of the prefactor.

**Results.**
* `marcusNet_eq`: exactly, `marcusNet = e^{-lam/4} e^{-u²/(4 lam)} · (e^{u/2} - e^{-u/2})`, the
  symmetric Butler–Volmer current times a Gaussian factor.
* `marcusNet_tendsto_zero`, `marcusNet_ne_butlerVolmer`: the current tends to `0`, so it is no
  Butler–Volmer current with positive coefficients.
* `butlerVolmer_rate_unique`: if the two partial rates obey detailed balance, the net current is
  Butler–Volmer (with `αa + αc = 1`) only when the forward rate is `j₀ e^{α u}`, that is, when
  the barrier is affine.
* `butlerVolmer_net_nonlinear_barrier`: without detailed balance the net current does not
  determine the barriers.

**Proof sketch.** Complete the square; a Gaussian tail; cancel `1 - e^{-u} ≠ 0`.

**Not covered.** Integration over metal states (EC-09), which removes the decay.
Catalogue id: EC-01 (counterexample). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

open Real Filter Topology

/-- Net current of two Marcus branches, in units of the common prefactor. -/
noncomputable def marcusNet (lam u : ℝ) : ℝ :=
  exp (-((lam - u) ^ 2 / (4 * lam))) - exp (-((lam + u) ^ 2 / (4 * lam)))

/-- Marcus current as a symmetric Butler–Volmer current times a Gaussian factor. -/
theorem marcusNet_eq {lam : ℝ} (hLam : 0 < lam) (u : ℝ) :
    marcusNet lam u =
      exp (-(lam / 4)) * exp (-(u ^ 2 / (4 * lam))) * (exp (u / 2) - exp (-(u / 2))) := by
  sorry

/-- The Marcus net current vanishes at large overpotential. -/
theorem marcusNet_tendsto_zero {lam : ℝ} (hLam : 0 < lam) :
    Tendsto (marcusNet lam) atTop (𝓝 0) := by
  sorry

/-- No Butler–Volmer current with positive exchange current and transfer coefficients equals the
Marcus net current. -/
theorem marcusNet_ne_butlerVolmer {lam : ℝ} (hLam : 0 < lam) :
    ¬ ∃ j₀ αa αc : ℝ, 0 < j₀ ∧ 0 < αa ∧ 0 < αc ∧
      ∀ u, marcusNet lam u = j₀ * Stoodfast.Chemistry.ButlerVolmer.bv αa αc u := by
  sorry

/-- With detailed balance `kc = e^{-u} ka`, a Butler–Volmer net current with `αa = α`,
`αc = 1 - α` forces the exponential forward rate at every nonzero overpotential. -/
theorem butlerVolmer_rate_unique {ka kc : ℝ → ℝ} {j₀ α : ℝ}
    (hBalance : ∀ u, kc u = exp (-u) * ka u)
    (hNet : ∀ u, ka u - kc u = j₀ * (exp (α * u) - exp (-((1 - α) * u)))) {u : ℝ}
    (hu : u ≠ 0) : ka u = j₀ * exp (α * u) := by
  sorry

/-- Without detailed balance, positive rates whose barrier `-log ka` is not affine can still give
the exact symmetric Butler–Volmer net current. -/
theorem butlerVolmer_net_nonlinear_barrier :
    ∃ ka kc : ℝ → ℝ, (∀ u, 0 < ka u ∧ 0 < kc u) ∧
      (∀ u, ka u - kc u = exp (u / 2) - exp (-(u / 2))) ∧
      ¬ ∃ a b : ℝ, ∀ u, -log (ka u) = a * u + b := by
  sorry

end Coelestis.Electrochemistry
