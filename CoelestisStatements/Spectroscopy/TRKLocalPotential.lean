import CoelestisStatements.Spectroscopy.TRKSumRule
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv

/-!
# SP-06 · Thomas–Reiche–Kuhn sum rule from a local potential and the canonical commutator (statement)

**Theory.** For `H = p²/2m + V(x)` with `[x, p] = iħ`, `[H, x] = −iħ p/m` and
`[x,[H,x]] = ħ²/m`; inserting eigenstates gives the TRK sum rule `Σ_n f_n = 1` (SP-06.6). The SP-06.6
statement `trk_sum_rule` assumes the reference-state value `⟨g|[x,[H,x]]|g⟩ = ħ²/m` (`hTRK`). Here
that value is derived from the Hamiltonian's structure.

**Setting.** As in `CoelestisStatements/Spectroscopy/TRKSumRule.lean`: finite orthonormal eigenbasis
`ι`, `H = diagonal e`, reference level `g`, ring bracket `⁅a, b⁆ = ab − ba`. In addition:
* `X`, `P : Matrix ι ι ℂ` are Hermitian (position and momentum);
* `V * X = X * V`: the potential is local, i.e. commutes with position (for a nonlocal potential,
  such as Hartree–Fock exchange, `[x,[V,x]] ≠ 0` and the TRK value fails);
* `H = P²/(2m) + V`, with `m ≠ 0`;
* the canonical commutator `[X, P] = iħ` holds on the two vectors `|g⟩` and `X|g⟩` only. It cannot
  hold on the whole space, since `[X, P]` is traceless (SP-06.2, SP-06.3).

**Assumptions not used.** Nothing about the sign of `m`, positivity of energies or a ground state.

**Continuum operator identity.** `doubleCommutator_schrodinger`: for
`H = −(ħ²/2m) d²/dr² + V(r)` on `ℝ` with an arbitrary local potential `V : ℝ → ℂ` and `x` the
multiplication by `r`, `[x,[H,x]]ψ = (ħ²/m)ψ` pointwise for every twice-differentiable
`ψ : ℝ → ℂ` (a common domain containing the Schwartz space and `C_c^∞(ℝ)`). Operators act on all
functions through Mathlib's `deriv`; the identity is claimed only on that domain.

**Not covered.** The L² bridge from the continuum identity to the finite-basis sum rule
(eigenfunctions, Hermiticity by integration by parts, completeness including the ionization
continuum); derivation of the two-vector commutator condition from a truncation scheme; three
dimensions and many-electron `Σ f = N`.

`trk_sum_rule_fails_without_hTRK` records that `hTRK` cannot simply be deleted from SP-06.6.

Catalogue id SP-06.
-/

namespace Coelestis.Spectroscopy

open Matrix Coelestis.Response

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **TRK double-commutator value from `H = P²/2m + V` with a local potential.** Let `X`, `P` be
Hermitian, `V` commute with `X` (a local potential `V(x)`), and `H = diagonal e = P²/(2m) + V`.
If the canonical commutator `[X, P] = iħ` holds on the two vectors `|g⟩` and `X|g⟩`, then
`⟨g|[X,[H,X]]|g⟩ = ħ²/m`, the hypothesis `hTRK` of `trk_sum_rule`. -/
theorem doubleCommutator_apply_self_of_local (m ħ : ℝ) (hm : m ≠ 0) (e : ι → ℝ)
    (X P V : Matrix ι ι ℂ) (hX : X.IsHermitian) (hP : P.IsHermitian) (hLocal : V * X = X * V)
    (hHam : diagonal (fun n => (e n : ℂ)) = ((1 / (2 * m) : ℝ) : ℂ) • (P * P) + V) (g : ι)
    (hCCR : ∀ i, ⁅X, P⁆ i g = (Complex.I * ħ) * (1 : Matrix ι ι ℂ) i g)
    (hCCRx : ∀ i, (⁅X, P⁆ * X) i g = (Complex.I * ħ) * X i g) :
    ⁅X, ⁅diagonal (fun n => (e n : ℂ)), X⁆⁆ g g = ((ħ ^ 2 / m : ℝ) : ℂ) := by
  sorry

/-- **Thomas–Reiche–Kuhn sum rule for `H = P²/2m + V(x)` (local potential, finite basis).** Under the
hypotheses of `doubleCommutator_apply_self_of_local` and `ħ ≠ 0`, the oscillator strengths of `X`
from the reference level `g` sum to one: `Σ_{n≠g} f_n = 1`. The hypothesis `hTRK` of
`trk_sum_rule` is no longer assumed. -/
theorem trk_sum_rule_of_local (m ħ : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (e : ι → ℝ)
    (X P V : Matrix ι ι ℂ) (hX : X.IsHermitian) (hP : P.IsHermitian) (hLocal : V * X = X * V)
    (hHam : diagonal (fun n => (e n : ℂ)) = ((1 / (2 * m) : ℝ) : ℂ) • (P * P) + V) (g : ι)
    (hCCR : ∀ i, ⁅X, P⁆ i g = (Complex.I * ħ) * (1 : Matrix ι ι ℂ) i g)
    (hCCRx : ∀ i, (⁅X, P⁆ * X) i g = (Complex.I * ħ) * X i g) :
    ∑ n ∈ Finset.univ.erase g, oscillatorStrength m ħ e X g n = 1 := by
  sorry

/-- **The TRK hypothesis cannot simply be dropped.** Two levels with energies `0, 1`, ground state
`0`, `m = ħ = 1`, and the Hermitian position matrix `diag(0, 1)`: every oscillator strength from `0`
vanishes, so `Σ_{n≠0} f_n = 0 ≠ 1`. Hermiticity and a simple ground state alone do not give the
sum rule. -/
theorem trk_sum_rule_fails_without_hTRK :
    ∃ (e : Fin 2 → ℝ) (x : Matrix (Fin 2) (Fin 2) ℂ), x.IsHermitian ∧ IsSimpleGround e 0 ∧
      (∀ n, oscillatorStrength 1 1 e x 0 n = 0) ∧
      ∑ n ∈ Finset.univ.erase 0, oscillatorStrength 1 1 e x 0 n ≠ 1 := by
  sorry

/-! ### Continuum model on twice-differentiable wave functions

`H ψ = −(ħ²/2m) ψ'' + V ψ` with a local potential `V : ℝ → ℂ` (multiplication operator, no
regularity assumed) and `(x ψ)(r) = r ψ(r)`, acting on `ψ : ℝ → ℂ`. On the common domain of
twice-differentiable functions (which contains the Schwartz space and `C_c^∞(ℝ)`) the operator
identity `[x,[H,x]] ψ = (ħ²/m) ψ` holds pointwise. -/

/-- One-dimensional Schrödinger operator with a local potential:
`(H ψ)(r) = −(ħ²/2m) ψ''(r) + V(r) ψ(r)`. -/
noncomputable def schrodingerOp (m ħ : ℝ) (V : ℝ → ℂ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun r => -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv (deriv ψ) r + V r * ψ r

/-- Position operator `(x ψ)(r) = r ψ(r)`. -/
def positionOp (ψ : ℝ → ℂ) : ℝ → ℂ := fun r => (r : ℂ) * ψ r

/-- **Canonical double commutator in the continuum (local potential).** For any `m, ħ`, any local
potential `V : ℝ → ℂ` and any twice-differentiable `ψ : ℝ → ℂ`,
`[x,[H,x]] ψ = x([H,x]ψ) − [H,x](xψ) = (ħ²/m) ψ`, where `[H,x]φ = H(xφ) − x(Hφ)` and
`H = −(ħ²/2m) d²/dr² + V`. The potential drops out because it commutes with `x`. -/
theorem doubleCommutator_schrodinger (m ħ : ℝ) (V : ℝ → ℂ) (ψ : ℝ → ℂ)
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) :
    positionOp (schrodingerOp m ħ V (positionOp ψ) - positionOp (schrodingerOp m ħ V ψ)) -
      (schrodingerOp m ħ V (positionOp (positionOp ψ)) -
        positionOp (schrodingerOp m ħ V (positionOp ψ))) =
      fun r => ((ħ ^ 2 / m : ℝ) : ℂ) * ψ r := by
  sorry

end Coelestis.Spectroscopy
