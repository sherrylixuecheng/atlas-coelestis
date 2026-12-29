import CoelestisStatements.PhaseTransformations.BraggWilliams
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# PT-05 · Bragg–Williams: below `T_c` the ordered state is the global free-energy minimum

Theory: in the Bragg–Williams mean-field theory of order–disorder, below the critical temperature
the equilibrium state is ordered: the free energy per site `f(η)` attains its minimum over all
order parameters `η ∈ [−1, 1]` at a nonzero solution of the self-consistency equation
`η = tanh(T_c η/T)`, strictly below the disordered value `f(0)`.

Setting and assumptions: `f = braggWilliamsFreeEnergy k T_c T` of PT-05 (with `0 · log 0 = 0`,
Mathlib's convention, so `f` is defined and continuous on `[−1, 1]`); Boltzmann constant
`0 < k` (`hk`), temperature `0 < T` (`hT`) and `T < T_c` (`hlt`).
Version: global minimality over the closed interval of order parameters; existence of a
minimizing positive root, without uniqueness of the positive root.
Proof sketch: `f` is continuous (`x log x` is), so it has a minimum `m` on `[−1, 1]`.
(i) `m ≠ ±1`: with `ε = e^{−2T_c/T − 1}`, `f(1 − 2ε) − f(1) = −2kT_cε² + kT(1 − ε)log(1 − ε) − kTε < 0`,
and `f` is even. (ii) `m ≠ 0`: `f'(0) = 0`, `f''(0) = k(T − T_c) < 0`, so `0` is a local maximum;
were it also a minimum on `[−1, 1]`, `f` would be locally constant and `f''(0) = 0`.
(iii) An interior minimum is stationary (Fermat), hence self-consistent (PT-05.1); evenness turns
a negative minimizer into a positive one.
Not covered: uniqueness of the positive root (so of the minimizer up to sign), the specific-heat
jump, first-order (non-equiatomic) cases.
Catalogue id: PT-05 (proposed PT-05.9). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.PhaseTransformations

open Real Set Filter Topology

/-- **Ordered equilibrium below `T_c`.** For `0 < T < T_c` the Bragg–Williams free energy attains
its minimum over `[−1, 1]` at a positive solution `η` of `η = tanh(T_c η/T)`, and `f(η) < f(0)`. -/
theorem braggWilliams_ordered_global_min {k Tc T : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hlt : T < Tc) :
    ∃ η ∈ Ioo (0 : ℝ) 1, η = tanh (Tc * η / T) ∧
      (∀ ξ ∈ Icc (-1 : ℝ) 1, braggWilliamsFreeEnergy k Tc T η ≤ braggWilliamsFreeEnergy k Tc T ξ) ∧
      braggWilliamsFreeEnergy k Tc T η < braggWilliamsFreeEnergy k Tc T 0 := by
  sorry

end Coelestis.PhaseTransformations
