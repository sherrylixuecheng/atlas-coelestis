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
  rw [mwTorusCharacter, ZMod.stdAddChar_apply, Circle.norm_coe]

private theorem mw_zmod_conj {L : ℕ} [NeZero L] (a : ZMod L) :
    conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

theorem mw_torus_character_orthogonal {L : ℕ} [NeZero L] (x y : ZMod L × ZMod L) :
    ∑ k, conj (mwTorusCharacter k x) * mwTorusCharacter k y =
      if x = y then (((L : ℝ)^2 : ℝ) : ℂ) else 0 := by
  have h (k : ZMod L × ZMod L) :
      conj (mwTorusCharacter k x) * mwTorusCharacter k y =
        ZMod.stdAddChar (k.1 * (y.1 - x.1)) * ZMod.stdAddChar (k.2 * (y.2 - x.2)) := by
    rw [mwTorusCharacter, mw_zmod_conj, mwTorusCharacter, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [h, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar L), ZMod.card, sub_eq_zero]
  by_cases h1 : y.1 = x.1 <;> by_cases h2 : y.2 = x.2
  · have hxy : x = y := Prod.ext h1.symm h2.symm
    simp [h1, h2, hxy, pow_two]
  · have hxy : x ≠ y := fun hxy => h2 (congrArg Prod.snd hxy.symm)
    simp [h1, h2, hxy]
  · have hxy : x ≠ y := fun hxy => h1 (congrArg Prod.fst hxy.symm)
    simp [h1, h2, hxy]
  · have hxy : x ≠ y := fun hxy => h1 (congrArg Prod.fst hxy.symm)
    simp [h1, h2, hxy]

theorem mw_torus_shift_weight {L : ℕ} [NeZero L] (k x d : ZMod L × ZMod L)
    (n : ℤ) (hn : k.1 * d.1 + k.2 * d.2 = n) :
    ‖mwTorusCharacter k x - mwTorusCharacter k (x + d)‖ ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * n / L)) := by
  have hShift : mwTorusCharacter k (x + d) = mwTorusCharacter k x * ZMod.stdAddChar (n : ZMod L) := by
    simp only [mwTorusCharacter, Prod.fst_add, Prod.snd_add]
    rw [show k.1 * (x.1 + d.1) + k.2 * (x.2 + d.2) =
      (k.1 * x.1 + k.2 * x.2) + (n : ZMod L) by rw [← hn]; ring,
      AddChar.map_add_eq_mul]
  let θ : ℝ := 2 * Real.pi * n / L
  have hphase : ZMod.stdAddChar (n : ZMod L) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [ZMod.stdAddChar_coe]
    congr 1
    dsimp [θ]
    push_cast
    ring
  rw [hShift, hphase, ← mul_one_sub, norm_mul, mw_torus_character_norm, one_mul, norm_sub_rev,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs]
  have hcos := Real.cos_two_mul_eq_one_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hcos
  nlinarith only [hcos]

theorem mw_torus_nearest_weights {L : ℕ} [NeZero L] (n j : ℤ) (x : ZMod L × ZMod L) :
    let k : ZMod L × ZMod L := (n, j)
    ‖mwTorusCharacter k x - mwTorusCharacter k (x + (1, 0))‖ ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * n / L)) ∧
    ‖mwTorusCharacter k x - mwTorusCharacter k (x + (0, 1))‖ ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * j / L)) := by
  exact ⟨mw_torus_shift_weight _ x (1, 0) n (by simp),
    mw_torus_shift_weight _ x (0, 1) j (by simp)⟩

theorem mw_torus_intensity_budget {L : ℕ} [NeZero L] {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (Y : ZMod L × ZMod L → Matrix ι ι ℂ)
    (hY : ∀ i, (Y i)ᴴ = Y i) :
    ∑ k, (mwAverage p ((mwSpinMode (mwTorusCharacter k) Y)ᴴ * mwSpinMode (mwTorusCharacter k) Y +
      mwSpinMode (mwTorusCharacter k) Y * (mwSpinMode (mwTorusCharacter k) Y)ᴴ)).re =
      2 * (L : ℝ)^2 * ∑ i, (mwAverage p (Y i * Y i)).re := by
  exact mw_intensity_budget p mwTorusCharacter ((L : ℝ)^2) mw_torus_character_orthogonal Y hY

end Coelestis.CriticalPhenomena
