import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import CoelestisStatements.QuantumFoundations.Virial

/-!
# QM-05 · Quantum virial theorem for a Schrödinger eigenfunction on the line (statement)

**Theory.** In a bound stationary state of `H = −(ħ²/2m) d²/dx² + V`, twice the mean kinetic
energy equals the mean virial: `2⟨T⟩ = ⟨x V'⟩` (Fock 1930). For a potential homogeneous of degree
`k` (`x V' = k V`) this gives `2⟨T⟩ = k⟨V⟩` and `E = (1 + k/2)⟨V⟩`.

**Setting.** One dimension, the whole real line, a real eigenfunction. Write `c = ħ²/2m`. The data
are functions `ψ, ψ', ψ'', V, V' : ℝ → ℝ` with `ψ' = dψ/dx`, `ψ'' = dψ'/dx` and `V' = dV/dx`
everywhere, and the eigenvalue equation `−c ψ'' + V ψ = E ψ` at every point. The kinetic
expectation is `⟨T⟩ = c ∫ ψ'²` and the virial is `∫ x V' ψ²` (unnormalized expectations).

**Assumptions (explicit hypotheses).**
* Regularity: `ψ ∈ C²` in the sense of the three `HasDerivAt` hypotheses, `V` differentiable.
* Integrability of `ψ'²` and `x V' ψ²` (finite kinetic energy and virial).
* Decay (`hBdry`): integrability of the boundary function
  `B(x) = x (c ψ'² − (V − E) ψ²) + c ψ ψ'`. Its derivative is `2cψ'² − xV'ψ²`, so this is the
  hypothesis that removes the boundary term of the integration by parts. It holds for every
  bound state with the usual exponential decay; the infinite square well, where `V` is not a
  function on all of `ℝ`, is the known failure (see the QM-05 note).
* For the energy forms: integrability of `ψ²`, `V ψ²` and `ψ ψ'`, and `∫ ψ² = 1`.

**Version.** Labelled continuum version: one dimension, real `ψ`, whole line. A complex
eigenfunction of a real potential has real and imaginary parts that are both real eigenfunctions,
and the identities add; that step and higher dimensions are not formalized here.

**Proof sketch.** With `cψ'' = (V − E)ψ`, `B' = 2cψ'² − xV'ψ²` pointwise. Mathlib
`integral_eq_zero_of_hasDerivAt_of_integrable` gives `∫ B' = 0` when `B` and `B'` are integrable,
which is the virial theorem. The same argument for `cψψ'` (derivative `cψ'² + (V − E)ψ²`) gives
`E = c∫ψ'² + ∫Vψ²` for normalized `ψ`.

**Not covered.** Higher dimensions and many particles; complex eigenfunctions; domain theory of
the self-adjoint operator (the hypotheses are pointwise and integrability conditions instead);
derivation of the decay hypothesis from the spectral position of `E`; singular potentials such as
Coulomb in three dimensions.

Catalogue id: QM-05 (new propositions QM-05.8 to QM-05.11). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open MeasureTheory

/-- **QM-05.8 · Virial theorem on the line.** For a real `C²` eigenfunction of
`−c d²/dx² + V` on `ℝ` with finite kinetic energy and virial and an integrable boundary function,
`2 · c∫ψ'² = ∫ x V'(x) ψ(x)²`, that is `2⟨T⟩ = ⟨x V'⟩`. -/
theorem virial_line (c E : ℝ) (ψ ψ' ψ'' V V' : ℝ → ℝ)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hV : ∀ x, HasDerivAt V (V' x) x)
    (hEig : ∀ x, -c * ψ'' x + V x * ψ x = E * ψ x)
    (hKin : Integrable fun x => ψ' x ^ 2)
    (hVir : Integrable fun x => x * V' x * ψ x ^ 2)
    (hBdry : Integrable fun x => x * (c * ψ' x ^ 2 - (V x - E) * ψ x ^ 2) + c * (ψ x * ψ' x)) :
    2 * (c * ∫ x, ψ' x ^ 2) = ∫ x, x * V' x * ψ x ^ 2 := by
  sorry

/-- **QM-05.9 · Energy as kinetic plus potential expectation on the line.** For a normalized
real `C²` eigenfunction with integrable `ψ²`, `ψ'²`, `Vψ²` and `ψψ'`,
`E = c∫ψ'² + ∫Vψ²`. -/
theorem energy_line (c E : ℝ) (ψ ψ' ψ'' V : ℝ → ℝ)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hEig : ∀ x, -c * ψ'' x + V x * ψ x = E * ψ x)
    (hKin : Integrable fun x => ψ' x ^ 2)
    (hPot : Integrable fun x => V x * ψ x ^ 2)
    (hSq : Integrable fun x => ψ x ^ 2)
    (hCross : Integrable fun x => ψ x * ψ' x)
    (hNorm : ∫ x, ψ x ^ 2 = 1) :
    E = c * (∫ x, ψ' x ^ 2) + ∫ x, V x * ψ x ^ 2 := by
  sorry

/-- **QM-05.10 · Homogeneous potential on the line.** If moreover `x V'(x) = k V(x)` for all `x`
(Euler's relation for a potential homogeneous of degree `k`), then `2 · c∫ψ'² = k ∫ V ψ²`. -/
theorem virial_line_homogeneous (c E k : ℝ) (ψ ψ' ψ'' V V' : ℝ → ℝ)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hV : ∀ x, HasDerivAt V (V' x) x)
    (hEig : ∀ x, -c * ψ'' x + V x * ψ x = E * ψ x)
    (hHom : ∀ x, x * V' x = k * V x)
    (hKin : Integrable fun x => ψ' x ^ 2)
    (hVir : Integrable fun x => x * V' x * ψ x ^ 2)
    (hBdry : Integrable fun x => x * (c * ψ' x ^ 2 - (V x - E) * ψ x ^ 2) + c * (ψ x * ψ' x)) :
    2 * (c * ∫ x, ψ' x ^ 2) = k * ∫ x, V x * ψ x ^ 2 := by
  sorry

/-- **QM-05.11 · Energy of a homogeneous potential on the line.** For a normalized eigenfunction
under the hypotheses of QM-05.9 and QM-05.10, `E = (1 + k/2) ∫ V ψ²`. -/
theorem virial_line_energy_homogeneous (c E k : ℝ) (ψ ψ' ψ'' V V' : ℝ → ℝ)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hV : ∀ x, HasDerivAt V (V' x) x)
    (hEig : ∀ x, -c * ψ'' x + V x * ψ x = E * ψ x)
    (hHom : ∀ x, x * V' x = k * V x)
    (hKin : Integrable fun x => ψ' x ^ 2)
    (hVir : Integrable fun x => x * V' x * ψ x ^ 2)
    (hBdry : Integrable fun x => x * (c * ψ' x ^ 2 - (V x - E) * ψ x ^ 2) + c * (ψ x * ψ' x))
    (hPot : Integrable fun x => V x * ψ x ^ 2)
    (hSq : Integrable fun x => ψ x ^ 2)
    (hCross : Integrable fun x => ψ x * ψ' x)
    (hNorm : ∫ x, ψ x ^ 2 = 1) :
    E = (1 + k / 2) * ∫ x, V x * ψ x ^ 2 := by
  sorry

end Coelestis.QuantumFoundations
