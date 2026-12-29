import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.RealDeriv

/-!
# QM-05 · Quantum virial theorem for a complex eigenfunction on the line (statement)

**Theory.** In a bound stationary state of `H = −(ħ²/2m) d²/dx² + V` with a real potential,
`2⟨T⟩ = ⟨x V'⟩` (Fock 1930), now for a complex-valued eigenfunction `ψ : ℝ → ℂ`, so stationary
states carrying a phase or current are included. `⟨T⟩ = c ∫ |ψ'|²` with `c = ħ²/2m`.

**Setting and assumptions (explicit hypotheses).** `ψ, ψ', ψ'' : ℝ → ℂ` with `ψ' = dψ/dx` and
`ψ'' = dψ'/dx` everywhere; a real differentiable potential `V` with derivative `V'`; the eigenvalue
equation `−c ψ'' + V ψ = E ψ` pointwise with real `c` and `E`; integrability of `|ψ'|²` and
`x V' |ψ|²`; and integrability of the boundary function
`B(x) = x (c |ψ'|² − (V − E) |ψ|²) + c Re(ψ̄ ψ')`, whose derivative is `2c|ψ'|² − x V' |ψ|²`.
The energy form additionally assumes integrability of `|ψ|²`, `V|ψ|²` and `Re(ψ̄ψ')` and `∫|ψ|² = 1`.

**Relation to the other QM-05 versions.** This removes the commutator hypothesis `hComm` of the
bounded-operator version (`QuantumFoundations/Virial.lean`) in the same way as the real-valued line
version (`QuantumFoundations/VirialLine.lean`), and removes that version's restriction to real `ψ`.
The real version is the special case `ψ = ((u : ℝ) : ℂ)`.

**Proof sketch.** Real and imaginary parts of the eigenvalue equation are the real equation for
`Re ψ` and `Im ψ` (because `c`, `V`, `E` are real). The derivative of `B` is computed through the
components, `|z|² = (Re z)² + (Im z)²`, `Re(z̄ w) = Re z Re w + Im z Im w`, and Mathlib's
`integral_eq_zero_of_hasDerivAt_of_integrable` gives `∫ B' = 0`.

**Not covered.** Domain theory of the self-adjoint operator; derivation of the decay hypothesis from
the spectral position of `E`; singular potentials. Higher dimensions are in
`QuantumFoundations/VirialSpace.lean` (real eigenfunctions).

Catalogue id: QM-05 (proposed propositions, see `catalog-draft.toml`). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open MeasureTheory

/-- **Virial theorem on the line, complex eigenfunction.** For a `C²` eigenfunction
`ψ : ℝ → ℂ` of `−c d²/dx² + V` with real `V`, finite kinetic energy and virial and an integrable
boundary function, `2 · c∫|ψ'|² = ∫ x V'(x) |ψ(x)|²`. -/
theorem virial_line_complex (c E : ℝ) (ψ ψ' ψ'' : ℝ → ℂ) (V V' : ℝ → ℝ)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hV : ∀ x, HasDerivAt V (V' x) x)
    (hEig : ∀ x, -(c : ℂ) * ψ'' x + (V x : ℂ) * ψ x = (E : ℂ) * ψ x)
    (hKin : Integrable fun x => ‖ψ' x‖ ^ 2)
    (hVir : Integrable fun x => x * V' x * ‖ψ x‖ ^ 2)
    (hBdry : Integrable fun x => x * (c * ‖ψ' x‖ ^ 2 - (V x - E) * ‖ψ x‖ ^ 2) +
      c * (starRingEnd ℂ (ψ x) * ψ' x).re) :
    2 * (c * ∫ x, ‖ψ' x‖ ^ 2) = ∫ x, x * V' x * ‖ψ x‖ ^ 2 := by
  sorry

/-- **Energy as kinetic plus potential expectation, complex eigenfunction on the line.** For a
normalized `C²` eigenfunction `ψ : ℝ → ℂ` with the stated integrabilities,
`E = c∫|ψ'|² + ∫V|ψ|²`. -/
theorem energy_line_complex (c E : ℝ) (ψ ψ' ψ'' : ℝ → ℂ) (V : ℝ → ℝ)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hEig : ∀ x, -(c : ℂ) * ψ'' x + (V x : ℂ) * ψ x = (E : ℂ) * ψ x)
    (hKin : Integrable fun x => ‖ψ' x‖ ^ 2)
    (hPot : Integrable fun x => V x * ‖ψ x‖ ^ 2)
    (hSq : Integrable fun x => ‖ψ x‖ ^ 2)
    (hCross : Integrable fun x => (starRingEnd ℂ (ψ x) * ψ' x).re)
    (hNorm : ∫ x, ‖ψ x‖ ^ 2 = 1) :
    E = c * (∫ x, ‖ψ' x‖ ^ 2) + ∫ x, V x * ‖ψ x‖ ^ 2 := by
  sorry

/-- **Homogeneous potential, complex eigenfunction on the line.** If moreover `x V'(x) = k V(x)`,
then `2 · c∫|ψ'|² = k ∫ V |ψ|²`. -/
theorem virial_line_complex_homogeneous (c E k : ℝ) (ψ ψ' ψ'' : ℝ → ℂ) (V V' : ℝ → ℝ)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hV : ∀ x, HasDerivAt V (V' x) x)
    (hEig : ∀ x, -(c : ℂ) * ψ'' x + (V x : ℂ) * ψ x = (E : ℂ) * ψ x)
    (hHom : ∀ x, x * V' x = k * V x)
    (hKin : Integrable fun x => ‖ψ' x‖ ^ 2)
    (hVir : Integrable fun x => x * V' x * ‖ψ x‖ ^ 2)
    (hBdry : Integrable fun x => x * (c * ‖ψ' x‖ ^ 2 - (V x - E) * ‖ψ x‖ ^ 2) +
      c * (starRingEnd ℂ (ψ x) * ψ' x).re) :
    2 * (c * ∫ x, ‖ψ' x‖ ^ 2) = k * ∫ x, V x * ‖ψ x‖ ^ 2 := by
  sorry

end Coelestis.QuantumFoundations
