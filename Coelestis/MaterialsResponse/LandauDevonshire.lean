import Coelestis.PhaseTransformations.LandauTheory
import Coelestis.PhaseTransformations.Tricritical
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# MR-32 · Landau–Devonshire ferroelectric susceptibility (proof)

Proofs of the statements in `CoelestisStatements/MaterialsResponse/LandauDevonshire.lean`, under
the same names. Catalogue id MR-32.

**Proof sketch.**

*Equation of state and susceptibility.* `F'(P) = E(P) − E` and `E'(P) = χ⁻¹(P)` by the derivative
rules for polynomials. A global minimizer is a local minimizer, so `F'(P) = 0`
(`IsLocalMin.hasDerivAt_eq_zero`). Along a branch of minimizers `E(P_eq(E)) = E`, so `P_eq` is a
local left inverse of `E(·)`; with continuity at `0` and `E'(P_eq(0)) ≠ 0`,
`HasDerivAt.of_local_left_inverse` gives `P_eq'(0) = χ⁻¹(P_eq(0))⁻¹`.

*Second order.* For `c = 0`, `E = 0`: `F = landauFreeEnergy 0 (a(T − T₀)/2) (b/4)` (PT-07). Its
minimizers are `0` for `a(T − T₀) ≥ 0` and `±√(−(a(T − T₀)/2)/(2·b/4)) = ±√(a(T₀ − T)/b)` otherwise.
Below `T₀`, `bP² = a(T₀ − T)`, so `χ⁻¹ = a(T − T₀) + 3a(T₀ − T) = 2a(T₀ − T)`; above, `χ⁻¹(0) =
a(T − T₀)`.

*First order.* For `E = 0`: `F = sexticLandauFreeEnergy 0 (a(T − T₀)/2) (b/4) (c/6)` (PT-16), whose
transition is at `a(T − T₀)/2 = (b/4)²/(4·c/6) = 3b²/(32c)`, i.e. `T = T_c = T₀ + 3b²/(16ac)`, with
coexisting minimizer `±√(−(b/4)/(2·c/6)) = ±√(−3b/(4c))`. The discontinuity follows as in PT-16:
a continuous selection would be `0` at `T_c` (limit from above) and have square `≥ −3b/(4c)`
(limit from below). At `T_c`, `a(T_c − T₀) = 3b²/(16c)`; with `x = −3b/(4c)`,
`3bx + 5cx² = 9b²/(16c)`, so the ferroelectric `χ⁻¹` is `12b²/(16c)`, four times the paraelectric
one.
-/

namespace Coelestis.MaterialsResponse

open Real Set Filter Topology
open Coelestis.PhaseTransformations

/-- Landau–Devonshire free-energy density `a(T − T₀)P²/2 + bP⁴/4 + cP⁶/6 − EP`. -/
noncomputable def landauDevonshireFreeEnergy (a T₀ b c E T P : ℝ) : ℝ :=
  a * (T - T₀) * P ^ 2 / 2 + b * P ^ 4 / 4 + c * P ^ 6 / 6 - E * P

/-- Equation of state: the field `E = a(T − T₀)P + bP³ + cP⁵` in which `P` is stationary. -/
noncomputable def landauDevonshireField (a T₀ b c T P : ℝ) : ℝ :=
  a * (T - T₀) * P + b * P ^ 3 + c * P ^ 5

/-- Inverse susceptibility `χ⁻¹ = dE/dP = a(T − T₀) + 3bP² + 5cP⁴`. -/
noncomputable def landauDevonshireInvSusceptibility (a T₀ b c T P : ℝ) : ℝ :=
  a * (T - T₀) + 3 * b * P ^ 2 + 5 * c * P ^ 4

/-- First-order transition temperature `T_c = T₀ + 3b²/(16ac)`. -/
noncomputable def landauDevonshireTc (a T₀ b c : ℝ) : ℝ :=
  T₀ + 3 * b ^ 2 / (16 * a * c)

/-! ### Equation of state and susceptibility -/

/-- `∂F/∂P = E(P) − E`. -/
theorem hasDerivAt_landauDevonshireFreeEnergy (a T₀ b c E T P : ℝ) :
    HasDerivAt (landauDevonshireFreeEnergy a T₀ b c E T)
      (landauDevonshireField a T₀ b c T P - E) P := by
  have h := (((((hasDerivAt_pow 2 P).const_mul (a * (T - T₀))).div_const 2).add
    (((hasDerivAt_pow 4 P).const_mul b).div_const 4)).add
    (((hasDerivAt_pow 6 P).const_mul c).div_const 6)).sub ((hasDerivAt_id' P).const_mul E)
  refine h.congr_deriv ?_
  simp only [landauDevonshireField, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

/-- `dE/dP = χ⁻¹`. -/
theorem hasDerivAt_landauDevonshireField (a T₀ b c T P : ℝ) :
    HasDerivAt (landauDevonshireField a T₀ b c T)
      (landauDevonshireInvSusceptibility a T₀ b c T P) P := by
  have h := (((hasDerivAt_id' P).const_mul (a * (T - T₀))).add
    ((hasDerivAt_pow 3 P).const_mul b)).add ((hasDerivAt_pow 5 P).const_mul c)
  refine h.congr_deriv ?_
  simp only [landauDevonshireInvSusceptibility, Nat.cast_ofNat, Nat.reduceSub, mul_one]
  ring

/-- **Equation of state.** Every global minimizer of `F` in the field `E` satisfies
`a(T − T₀)P + bP³ + cP⁵ = E`. -/
theorem landauDevonshireField_eq_of_isMinOn {a T₀ b c E T P : ℝ}
    (hmin : IsMinOn (landauDevonshireFreeEnergy a T₀ b c E T) univ P) :
    landauDevonshireField a T₀ b c T P = E := by
  have h := (hmin.isLocalMin univ_mem).hasDerivAt_eq_zero
    (hasDerivAt_landauDevonshireFreeEnergy a T₀ b c E T P)
  linarith

/-- **Susceptibility.** For a branch `P_eq(E)` of global minimizers, continuous at `E = 0`, with
`χ⁻¹(P_eq(0)) ≠ 0`, the zero-field susceptibility `dP_eq/dE` is `χ⁻¹(P_eq(0))⁻¹`. -/
theorem hasDerivAt_equilibriumPolarization {a T₀ b c T : ℝ} {Peq : ℝ → ℝ}
    (hmin : ∀ E, IsMinOn (landauDevonshireFreeEnergy a T₀ b c E T) univ (Peq E))
    (hcont : ContinuousAt Peq 0)
    (hstable : landauDevonshireInvSusceptibility a T₀ b c T (Peq 0) ≠ 0) :
    HasDerivAt Peq (landauDevonshireInvSusceptibility a T₀ b c T (Peq 0))⁻¹ 0 :=
  HasDerivAt.of_local_left_inverse hcont (hasDerivAt_landauDevonshireField a T₀ b c T (Peq 0))
    hstable (Eventually.of_forall fun E => landauDevonshireField_eq_of_isMinOn (hmin E))

/-! ### Second-order transition, `c = 0`, `b > 0` -/

/-- The zero-field quartic free energy is the PT-07 Landau expansion with rescaled coefficients. -/
private theorem freeEnergy_eq_quartic (a T₀ b T : ℝ) :
    landauDevonshireFreeEnergy a T₀ b 0 0 T =
      landauFreeEnergy 0 (a * (T - T₀) / 2) (b / 4) := by
  funext P
  simp only [landauDevonshireFreeEnergy, landauFreeEnergy]
  ring

/-- **Paraelectric phase.** For `a, b > 0`, `c = 0` and `T ≥ T₀`, the only zero-field equilibrium
is `P = 0`. -/
theorem landauDevonshire_isMinOn_iff_of_ge {a T₀ b T P : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hT : T₀ ≤ T) :
    IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 0 T) univ P ↔ P = 0 := by
  have hc' : (0 : ℝ) < b / 4 := by positivity
  have hb' : 0 ≤ a * (T - T₀) / 2 := div_nonneg (mul_nonneg ha.le (by linarith)) (by norm_num)
  rw [freeEnergy_eq_quartic]
  exact landauFreeEnergy_isMinOn_iff_of_nonneg hc' hb'

/-- **Spontaneous polarization.** For `a, b > 0`, `c = 0` and `T < T₀`, the zero-field equilibria
are exactly `P = ±√(a(T₀ − T)/b)`. -/
theorem landauDevonshire_isMinOn_iff_of_lt {a T₀ b T P : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hT : T < T₀) :
    IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 0 T) univ P ↔
      P = √(a * (T₀ - T) / b) ∨ P = -√(a * (T₀ - T) / b) := by
  have hc' : (0 : ℝ) < b / 4 := by positivity
  have hb' : a * (T - T₀) / 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (by linarith)) two_pos
  have harg : -(a * (T - T₀) / 2) / (2 * (b / 4)) = a * (T₀ - T) / b := by
    rw [div_eq_div_iff (by positivity) hb.ne']
    ring
  rw [freeEnergy_eq_quartic, landauFreeEnergy_isMinOn_iff_of_neg hc' hb', harg]

/-- Inverse susceptibility of the paraelectric state `P = 0`: `a(T − T₀)`. -/
theorem landauDevonshireInvSusceptibility_zero (a T₀ b c T : ℝ) :
    landauDevonshireInvSusceptibility a T₀ b c T 0 = a * (T - T₀) := by
  simp [landauDevonshireInvSusceptibility]

/-- **Inverse susceptibility below `T₀`.** At every zero-field equilibrium with `T < T₀`
(`c = 0`, `a, b > 0`), `χ⁻¹ = 2a(T₀ − T)`. -/
theorem landauDevonshire_invSusceptibility_of_isMinOn_lt {a T₀ b T P : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hT : T < T₀)
    (hmin : IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 0 T) univ P) :
    landauDevonshireInvSusceptibility a T₀ b 0 T P = 2 * a * (T₀ - T) := by
  have hnn : 0 ≤ a * (T₀ - T) / b := div_nonneg (mul_nonneg ha.le (by linarith)) hb.le
  have hP2 : P ^ 2 = a * (T₀ - T) / b := by
    rcases (landauDevonshire_isMinOn_iff_of_lt ha hb hT).mp hmin with h | h <;>
      rw [h] <;> simp only [neg_sq, sq_sqrt hnn]
  have hbP : b * P ^ 2 = a * (T₀ - T) := by
    rw [hP2]
    exact mul_div_cancel₀ _ hb.ne'
  simp only [landauDevonshireInvSusceptibility]
  linear_combination 3 * hbP

/-- **Factor-2 ratio.** For `ΔT > 0`, the inverse susceptibility of any zero-field equilibrium at
`T₀ − ΔT` is twice that of any zero-field equilibrium at `T₀ + ΔT` (`c = 0`, `a, b > 0`). -/
theorem landauDevonshire_invSusceptibility_ratio {a T₀ b ΔT P Q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hΔT : 0 < ΔT)
    (hP : IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 0 (T₀ - ΔT)) univ P)
    (hQ : IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 0 (T₀ + ΔT)) univ Q) :
    landauDevonshireInvSusceptibility a T₀ b 0 (T₀ - ΔT) P =
      2 * landauDevonshireInvSusceptibility a T₀ b 0 (T₀ + ΔT) Q := by
  have hQ0 : Q = 0 := (landauDevonshire_isMinOn_iff_of_ge ha hb (by linarith)).mp hQ
  rw [landauDevonshire_invSusceptibility_of_isMinOn_lt ha hb (by linarith) hP, hQ0,
    landauDevonshireInvSusceptibility_zero]
  ring

/-- **Curie–Weiss law.** For `T > T₀` (`c = 0`, `a, b > 0`), every equilibrium branch `P_eq(E)`
continuous at `E = 0` has zero-field susceptibility `χ = 1/(a(T − T₀))`. -/
theorem curieWeiss_landauDevonshire {a T₀ b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : T₀ < T)
    {Peq : ℝ → ℝ} (hmin : ∀ E, IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 E T) univ (Peq E))
    (hcont : ContinuousAt Peq 0) :
    HasDerivAt Peq (a * (T - T₀))⁻¹ 0 := by
  have h0 : Peq 0 = 0 := (landauDevonshire_isMinOn_iff_of_ge ha hb hT.le).mp (hmin 0)
  have hχ : landauDevonshireInvSusceptibility a T₀ b 0 T (Peq 0) = a * (T - T₀) := by
    rw [h0, landauDevonshireInvSusceptibility_zero]
  have hne : landauDevonshireInvSusceptibility a T₀ b 0 T (Peq 0) ≠ 0 := by
    rw [hχ]
    exact (mul_pos ha (sub_pos.mpr hT)).ne'
  have h := hasDerivAt_equilibriumPolarization hmin hcont hne
  rwa [hχ] at h

/-- **Susceptibility below `T₀`.** For `T < T₀` (`c = 0`, `a, b > 0`), every equilibrium branch
`P_eq(E)` continuous at `E = 0` has zero-field susceptibility `χ = 1/(2a(T₀ − T))`. -/
theorem susceptibility_landauDevonshire_below {a T₀ b T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hT : T < T₀) {Peq : ℝ → ℝ}
    (hmin : ∀ E, IsMinOn (landauDevonshireFreeEnergy a T₀ b 0 E T) univ (Peq E))
    (hcont : ContinuousAt Peq 0) :
    HasDerivAt Peq (2 * a * (T₀ - T))⁻¹ 0 := by
  have hχ : landauDevonshireInvSusceptibility a T₀ b 0 T (Peq 0) = 2 * a * (T₀ - T) :=
    landauDevonshire_invSusceptibility_of_isMinOn_lt ha hb hT (hmin 0)
  have hne : landauDevonshireInvSusceptibility a T₀ b 0 T (Peq 0) ≠ 0 := by
    rw [hχ]
    exact (mul_pos (mul_pos two_pos ha) (sub_pos.mpr hT)).ne'
  have h := hasDerivAt_equilibriumPolarization hmin hcont hne
  rwa [hχ] at h

/-! ### First-order transition, `b < 0`, `c > 0` -/

/-- The zero-field free energy is the PT-16 sextic Landau expansion with rescaled coefficients. -/
private theorem freeEnergy_eq_sextic (a T₀ b c T : ℝ) :
    landauDevonshireFreeEnergy a T₀ b c 0 T =
      sexticLandauFreeEnergy 0 (a * (T - T₀) / 2) (b / 4) (c / 6) := by
  funext P
  simp only [landauDevonshireFreeEnergy, sexticLandauFreeEnergy]
  ring

/-- `a(T_c − T₀) = 3b²/(16c)`. -/
private theorem tc_gap {a T₀ b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    a * (landauDevonshireTc a T₀ b c - T₀) = 3 * b ^ 2 / (16 * c) := by
  have h16 : (16 * a * c) * (3 * b ^ 2 / (16 * a * c)) = 3 * b ^ 2 :=
    mul_div_cancel₀ _ (by positivity)
  rw [eq_div_iff (by positivity)]
  unfold landauDevonshireTc
  linear_combination h16

/-- At `T_c` the rescaled quadratic coefficient equals the PT-16 threshold `(b/4)²/(4·c/6)`. -/
private theorem tc_threshold {a T₀ b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    a * (landauDevonshireTc a T₀ b c - T₀) / 2 = (b / 4) ^ 2 / (4 * (c / 6)) := by
  rw [tc_gap ha hc, div_div, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The PT-16 coexistence amplitude `−(b/4)/(2·c/6)` is `−3b/(4c)`. -/
private theorem jump_arg {b c : ℝ} (hc : 0 < c) :
    -(b / 4) / (2 * (c / 6)) = -3 * b / (4 * c) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **Above `T_c`.** For `a, c > 0` and `T > T₀ + 3b²/(16ac)`, the only zero-field equilibrium is
`P = 0`. -/
theorem landauDevonshire_firstOrder_isMinOn_iff_of_gt {a T₀ b c T P : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hT : landauDevonshireTc a T₀ b c < T) :
    IsMinOn (landauDevonshireFreeEnergy a T₀ b c 0 T) univ P ↔ P = 0 := by
  have he : (0 : ℝ) < c / 6 := by positivity
  have hTc := tc_threshold (T₀ := T₀) (b := b) ha hc
  have hb' : (b / 4) ^ 2 / (4 * (c / 6)) < a * (T - T₀) / 2 := by
    have : 0 < a * (T - landauDevonshireTc a T₀ b c) := mul_pos ha (by linarith)
    linarith
  rw [freeEnergy_eq_sextic]
  exact sexticLandauFreeEnergy_isMinOn_iff_of_gt he hb'

/-- **Coexistence at `T_c`.** For `a > 0`, `b < 0`, `c > 0`, the zero-field equilibria at
`T_c = T₀ + 3b²/(16ac)` are exactly `P = 0` and `P = ±√(−3b/(4c))`. -/
theorem landauDevonshire_firstOrder_isMinOn_iff_at_Tc {a T₀ b c P : ℝ} (ha : 0 < a)
    (hb : b < 0) (hc : 0 < c) :
    IsMinOn (landauDevonshireFreeEnergy a T₀ b c 0 (landauDevonshireTc a T₀ b c)) univ P ↔
      P = 0 ∨ P = √(-3 * b / (4 * c)) ∨ P = -√(-3 * b / (4 * c)) := by
  have he : (0 : ℝ) < c / 6 := by positivity
  have hc' : b / 4 < 0 := by linarith
  rw [freeEnergy_eq_sextic, tc_threshold ha hc, sexticLandauFreeEnergy_isMinOn_iff_of_eq he hc',
    jump_arg hc]

/-- **Jump at `T_c`.** The ferroelectric state `√(−3b/(4c))` at `T_c` is nonzero and has the same
free energy as the paraelectric state `P = 0`. -/
theorem landauDevonshire_firstOrder_jump {a T₀ b c : ℝ} (ha : 0 < a) (hb : b < 0) (hc : 0 < c) :
    0 < √(-3 * b / (4 * c)) ∧
      landauDevonshireFreeEnergy a T₀ b c 0 (landauDevonshireTc a T₀ b c) (√(-3 * b / (4 * c))) =
        landauDevonshireFreeEnergy a T₀ b c 0 (landauDevonshireTc a T₀ b c) 0 := by
  have hpos : 0 < -3 * b / (4 * c) := div_pos (by linarith) (by positivity)
  refine ⟨sqrt_pos.mpr hpos, ?_⟩
  have h1 : IsMinOn (landauDevonshireFreeEnergy a T₀ b c 0 (landauDevonshireTc a T₀ b c)) univ
      (√(-3 * b / (4 * c))) :=
    (landauDevonshire_firstOrder_isMinOn_iff_at_Tc ha hb hc).mpr (Or.inr (Or.inl rfl))
  have h0 : IsMinOn (landauDevonshireFreeEnergy a T₀ b c 0 (landauDevonshireTc a T₀ b c)) univ 0 :=
    (landauDevonshire_firstOrder_isMinOn_iff_at_Tc ha hb hc).mpr (Or.inl rfl)
  have h10 : landauDevonshireFreeEnergy a T₀ b c 0 (landauDevonshireTc a T₀ b c)
      (√(-3 * b / (4 * c))) ≤
        landauDevonshireFreeEnergy a T₀ b c 0 (landauDevonshireTc a T₀ b c) 0 :=
    h1 (mem_univ 0)
  have h01 : landauDevonshireFreeEnergy a T₀ b c 0 (landauDevonshireTc a T₀ b c) 0 ≤
      landauDevonshireFreeEnergy a T₀ b c 0 (landauDevonshireTc a T₀ b c)
        (√(-3 * b / (4 * c))) :=
    h0 (mem_univ _)
  exact le_antisymm h10 h01

/-- **Below `T_c`.** For `a > 0`, `b < 0`, `c > 0` and `T < T_c`, every zero-field equilibrium
satisfies `P² > −3b/(4c)`. -/
theorem landauDevonshire_firstOrder_sq_gt_of_lt {a T₀ b c T P : ℝ} (ha : 0 < a) (hb : b < 0)
    (hc : 0 < c) (hT : T < landauDevonshireTc a T₀ b c)
    (hmin : IsMinOn (landauDevonshireFreeEnergy a T₀ b c 0 T) univ P) :
    -3 * b / (4 * c) < P ^ 2 := by
  have he : (0 : ℝ) < c / 6 := by positivity
  have hc' : b / 4 < 0 := by linarith
  have hTc := tc_threshold (T₀ := T₀) (b := b) ha hc
  have hb' : a * (T - T₀) / 2 < (b / 4) ^ 2 / (4 * (c / 6)) := by
    have : 0 < a * (landauDevonshireTc a T₀ b c - T) := mul_pos ha (by linarith)
    linarith
  rw [freeEnergy_eq_sextic] at hmin
  have h := sexticLandauFreeEnergy_isMinOn_sq_gt he hc' hb' hmin
  rwa [jump_arg hc] at h

/-- **First-order transition.** For `a > 0`, `b < 0`, `c > 0`, no choice `P*(T)` of zero-field
equilibria is continuous at `T_c = T₀ + 3b²/(16ac)`. -/
theorem not_continuousAt_landauDevonshire_polarization {a T₀ b c : ℝ} (ha : 0 < a) (hb : b < 0)
    (hc : 0 < c) (Pstar : ℝ → ℝ)
    (hmin : ∀ T, IsMinOn (landauDevonshireFreeEnergy a T₀ b c 0 T) univ (Pstar T)) :
    ¬ ContinuousAt Pstar (landauDevonshireTc a T₀ b c) := by
  intro hcont
  set Tc := landauDevonshireTc a T₀ b c
  have hright : Pstar Tc = 0 := by
    have h : Tendsto Pstar (𝓝[>] Tc) (𝓝 (Pstar Tc)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto Pstar (𝓝[>] Tc) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with T hT
      exact ((landauDevonshire_firstOrder_isMinOn_iff_of_gt (T₀ := T₀) (b := b) ha hc hT).mp
        (hmin T)).symm
    exact tendsto_nhds_unique h h0
  have hleft : -3 * b / (4 * c) ≤ Pstar Tc ^ 2 := by
    have h : Tendsto (fun T => Pstar T ^ 2) (𝓝[<] Tc) (𝓝 (Pstar Tc ^ 2)) :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).pow 2
    refine ge_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact (landauDevonshire_firstOrder_sq_gt_of_lt (T₀ := T₀) ha hb hc hT (hmin T)).le
  have hpos : 0 < -3 * b / (4 * c) := div_pos (by linarith) (by positivity)
  have hsq : Pstar Tc ^ 2 = 0 := by simp [hright]
  linarith

/-- **Paraelectric susceptibility at `T_c`.** `χ⁻¹(P = 0)` at `T_c` is `3b²/(16c)`. -/
theorem landauDevonshire_invSusceptibility_zero_at_Tc {a T₀ b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    landauDevonshireInvSusceptibility a T₀ b c (landauDevonshireTc a T₀ b c) 0 =
      3 * b ^ 2 / (16 * c) := by
  rw [landauDevonshireInvSusceptibility_zero, tc_gap ha hc]

/-- **Ferroelectric susceptibility at `T_c`.** At `T_c` the inverse susceptibility of the
ferroelectric state `√(−3b/(4c))` is four times that of the paraelectric state. -/
theorem landauDevonshire_firstOrder_invSusceptibility_ratio_at_Tc {a T₀ b c : ℝ} (ha : 0 < a)
    (hb : b < 0) (hc : 0 < c) :
    landauDevonshireInvSusceptibility a T₀ b c (landauDevonshireTc a T₀ b c)
        (√(-3 * b / (4 * c))) =
      4 * landauDevonshireInvSusceptibility a T₀ b c (landauDevonshireTc a T₀ b c) 0 := by
  have hnn : 0 ≤ -3 * b / (4 * c) := div_nonneg (by linarith) (by positivity)
  have hs2 : √(-3 * b / (4 * c)) ^ 2 = -3 * b / (4 * c) := sq_sqrt hnn
  have hs4 : √(-3 * b / (4 * c)) ^ 4 = (-3 * b / (4 * c)) ^ 2 := by
    rw [show √(-3 * b / (4 * c)) ^ 4 = (√(-3 * b / (4 * c)) ^ 2) ^ 2 by ring, hs2]
  have hc0 : c ≠ 0 := hc.ne'
  simp only [landauDevonshireInvSusceptibility]
  rw [hs2, hs4, tc_gap ha hc]
  field_simp
  ring

end Coelestis.MaterialsResponse
