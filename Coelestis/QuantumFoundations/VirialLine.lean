import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Coelestis.QuantumFoundations.Virial

/-!
# QM-05 · Quantum virial theorem for a Schrödinger eigenfunction on the line (proof)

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
  have hderiv : ∀ x, HasDerivAt
      (fun x => x * (c * ψ' x ^ 2 - (V x - E) * ψ x ^ 2) + c * (ψ x * ψ' x))
      (2 * c * ψ' x ^ 2 - x * V' x * ψ x ^ 2) x := by
    intro x
    have h1 := ((hasDerivAt_id' x).mul ((((hψ' x).mul (hψ' x)).const_mul c).sub
      (((hV x).sub_const E).mul ((hψ x).mul (hψ x))))).add (((hψ x).mul (hψ' x)).const_mul c)
    convert h1 using 1
    all_goals first
      | (funext y; simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]; ring)
      | (simp only [Pi.mul_apply, Pi.sub_apply]
         linear_combination (ψ x + 2 * x * ψ' x) * hEig x)
  have hint : Integrable fun x => 2 * c * ψ' x ^ 2 - x * V' x * ψ x ^ 2 :=
    (hKin.const_mul (2 * c)).sub hVir
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hint hBdry
  rw [integral_sub (hKin.const_mul (2 * c)) hVir, integral_const_mul] at h0
  linear_combination h0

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
  have hderiv : ∀ x, HasDerivAt (fun x => c * (ψ x * ψ' x))
      (c * ψ' x ^ 2 + V x * ψ x ^ 2 - E * ψ x ^ 2) x := by
    intro x
    have h1 := ((hψ x).mul (hψ' x)).const_mul c
    convert h1 using 1
    linear_combination (ψ x) * hEig x
  have hint : Integrable fun x => c * ψ' x ^ 2 + V x * ψ x ^ 2 - E * ψ x ^ 2 :=
    ((hKin.const_mul c).add hPot).sub (hSq.const_mul E)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hint (hCross.const_mul c)
  have hA : Integrable fun x => c * ψ' x ^ 2 + V x * ψ x ^ 2 := (hKin.const_mul c).add hPot
  have hB : Integrable fun x => c * ψ' x ^ 2 := hKin.const_mul c
  have hC : Integrable fun x => E * ψ x ^ 2 := hSq.const_mul E
  rw [integral_sub hA hC, integral_add hB hPot, integral_const_mul, integral_const_mul, hNorm] at h0
  linear_combination -h0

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
  rw [virial_line c E ψ ψ' ψ'' V V' hψ hψ' hV hEig hKin hVir hBdry, ← integral_const_mul]
  congr 1
  funext x
  rw [hHom x]
  ring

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
  have hE := energy_line c E ψ ψ' ψ'' V hψ hψ' hEig hKin hPot hSq hCross hNorm
  have hW := virial_line_homogeneous c E k ψ ψ' ψ'' V V' hψ hψ' hV hEig hHom hKin hVir hBdry
  linear_combination hE + (1 / 2 : ℝ) * hW

end Coelestis.QuantumFoundations
