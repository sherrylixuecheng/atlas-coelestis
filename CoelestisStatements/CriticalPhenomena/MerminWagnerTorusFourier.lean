import CoelestisStatements.CriticalPhenomena.MerminWagnerSpinSum
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# CP-11 · Fourier normalization and exchange dispersion on the square torus

The unnormalized characters on two copies of ZMod L have diagonal
orthogonality weight L². Along each positive coordinate bond the squared
mode difference is exactly 2(1 − cos k). The resulting transverse intensity
identity uses the same modes as the finite Gibbs argument. Local spin-product
bounds and the thermodynamic-limit argument are separate.
-/

set_option autoImplicit false
open scoped ComplexConjugate Matrix
open Matrix

namespace Coelestis.CriticalPhenomena

noncomputable def mwTorusCharacter {L : ℕ} [NeZero L]
    (k x : ZMod L × ZMod L) : ℂ :=
  ZMod.stdAddChar (k.1 * x.1 + k.2 * x.2)

theorem mw_torus_character_norm {L : ℕ} [NeZero L] (k x : ZMod L × ZMod L) :
    ‖mwTorusCharacter k x‖ = 1 := by
  sorry

private theorem mw_zmod_conj {L : ℕ} [NeZero L] (a : ZMod L) :
    conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  sorry

theorem mw_torus_character_orthogonal {L : ℕ} [NeZero L] (x y : ZMod L × ZMod L) :
    ∑ k, conj (mwTorusCharacter k x) * mwTorusCharacter k y =
      if x = y then (((L : ℝ)^2 : ℝ) : ℂ) else 0 := by
  sorry

theorem mw_torus_shift_weight {L : ℕ} [NeZero L] (k x d : ZMod L × ZMod L)
    (n : ℤ) (hn : k.1 * d.1 + k.2 * d.2 = n) :
    ‖mwTorusCharacter k x - mwTorusCharacter k (x + d)‖ ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * n / L)) := by
  sorry

theorem mw_torus_nearest_weights {L : ℕ} [NeZero L] (n j : ℤ) (x : ZMod L × ZMod L) :
    let k : ZMod L × ZMod L := (n, j)
    ‖mwTorusCharacter k x - mwTorusCharacter k (x + (1, 0))‖ ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * n / L)) ∧
    ‖mwTorusCharacter k x - mwTorusCharacter k (x + (0, 1))‖ ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * j / L)) := by
  sorry

theorem mw_torus_intensity_budget {L : ℕ} [NeZero L] {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (Y : ZMod L × ZMod L → Matrix ι ι ℂ)
    (hY : ∀ i, (Y i)ᴴ = Y i) :
    ∑ k, (mwAverage p ((mwSpinMode (mwTorusCharacter k) Y)ᴴ * mwSpinMode (mwTorusCharacter k) Y +
      mwSpinMode (mwTorusCharacter k) Y * (mwSpinMode (mwTorusCharacter k) Y)ᴴ)).re =
      2 * (L : ℝ)^2 * ∑ i, (mwAverage p (Y i * Y i)).re := by
  sorry

end Coelestis.CriticalPhenomena
