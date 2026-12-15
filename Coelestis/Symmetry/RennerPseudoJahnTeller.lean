import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# SY-17 · Renner–Teller splitting and pseudo-Jahn–Teller softening

For a spin-free Π doublet of a linear molecule, take a fixed bending plane and a signed
displacement q. A half-turn around the linear axis acts as minus the identity in the
doublet and reverses q. Reflection in the bending plane acts with opposite signs on
the two basis states. We assume the corresponding evenness and reflection commutation
of the electronic block truncated at order two. They remove the linear term and
diagonalize the quadratic term in the reflection basis.

For the pseudo-Jahn–Teller effect, two nondegenerate levels with positive gap Δ mix
through an off-diagonal coupling Fq. Both share the bare elastic energy kq²/2 and
have no diagonal linear term. The exact lower root gives a stiffness correction
−2F²/Δ, with a fourth-order remainder. A positive bare stiffness is overcome
near q = 0 precisely when 2F² > kΔ.

These are static two-state models for one bending or distortion coordinate. They
assume the electronic symmetry actions and neglect other levels, higher-order
couplings, spin and nuclear kinetic energy.

Catalogue: SY-17.1–SY-17.3.
-/

namespace Coelestis.Symmetry

open Matrix

set_option autoImplicit false

/-- Quadratic electronic block in the reflection basis of a Π doublet. -/
def rennerBendingBlock (E₀ : ℝ) (L Q : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  E₀ • 1 + q • L + q ^ 2 • Q

/-- **SY-17.1.** For fixed-plane bending of a Π doublet, evenness and reflection
commutation give two diagonal quadratic branches. Distinct quadratic coefficients
give a nonzero quadratic gap at every nonzero displacement in the model. -/
theorem renner_teller_quadratic_splitting
    (E₀ : ℝ) (L Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hEven : ∀ q, rennerBendingBlock E₀ L Q (-q) = rennerBendingBlock E₀ L Q q)
    (hReflect : ∀ q, (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) *
        rennerBendingBlock E₀ L Q q =
      rennerBendingBlock E₀ L Q q * !![1, 0; 0, -1])
    (hSplit : Q 0 0 ≠ Q 1 1) :
    L = 0 ∧ ∀ q : ℝ,
      rennerBendingBlock E₀ L Q q = !![E₀ + q ^ 2 * Q 0 0, 0; 0, E₀ + q ^ 2 * Q 1 1] ∧
      |(E₀ + q ^ 2 * Q 0 0) - (E₀ + q ^ 2 * Q 1 1)| =
        q ^ 2 * |Q 0 0 - Q 1 1| ∧
      (q ≠ 0 → 0 < q ^ 2 * |Q 0 0 - Q 1 1|) := by
  have hLinear : L = 0 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) (hEven 1)
    norm_num [rennerBendingBlock, Matrix.add_apply, Matrix.smul_apply] at h
    change L i j = 0
    linarith
  have h01 : Q 0 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) (hReflect 1)
    norm_num [rennerBendingBlock, hLinear, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] at h
    linarith
  have h10 : Q 1 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) (hReflect 1)
    norm_num [rennerBendingBlock, hLinear, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] at h
    linarith
  refine ⟨hLinear, fun q => ⟨?_, ?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rennerBendingBlock, hLinear, h01, h10, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Fin.reduceFinMk]
  · rw [show (E₀ + q ^ 2 * Q 0 0) - (E₀ + q ^ 2 * Q 1 1) =
        q ^ 2 * (Q 0 0 - Q 1 1) by ring,
        abs_mul, abs_of_nonneg (sq_nonneg q)]
  · intro hq
    exact mul_pos (sq_pos_of_ne_zero hq) (abs_pos.mpr (sub_ne_zero.mpr hSplit))

/-- Two-level model with a common harmonic stiffness, positive unperturbed gap
and an off-diagonal coupling linear in the displacement. -/
noncomputable def pseudoJahnTellerBlock (E₀ Δ k F q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![E₀ + k * q ^ 2 / 2, F * q; F * q, E₀ + Δ + k * q ^ 2 / 2]

/-- The lower adiabatic branch of the two-state model. -/
noncomputable def pseudoJahnTellerLower (E₀ Δ k F q : ℝ) : ℝ :=
  E₀ + k * q ^ 2 / 2 + (Δ - Real.sqrt (Δ ^ 2 + 4 * (F * q) ^ 2)) / 2

/-- **SY-17.2.** The lower root is the least real eigenvalue and has
quadratic coefficient k/2 − F²/Δ with an explicitly bounded fourth-order remainder. -/
theorem pseudo_jahn_teller_curvature
    (E₀ Δ k F : ℝ) (hGap : 0 < Δ) (q : ℝ) :
    let E := pseudoJahnTellerLower E₀ Δ k F q
    let H := pseudoJahnTellerBlock E₀ Δ k F q
    let quad := E₀ + (k / 2 - F ^ 2 / Δ) * q ^ 2
    (H - E • 1).det = 0 ∧
    (∀ energy : ℝ, (H - energy • 1).det = 0 → E ≤ energy) ∧
    0 ≤ E - quad ∧ E - quad ≤ F ^ 4 * q ^ 4 / Δ ^ 3 := by
  let s := Real.sqrt (Δ ^ 2 + 4 * (F * q) ^ 2)
  let a := E₀ + k * q ^ 2 / 2
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsSq : s ^ 2 = Δ ^ 2 + 4 * (F * q) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsGap : Δ ≤ s := by
    by_contra! h
    have hprod := mul_pos (sub_pos.mpr h) (show 0 < Δ + s by linarith)
    nlinarith [sq_nonneg (F * q)]
  have hsPlus : 0 < s + Δ := by linarith
  have hFactor (energy : ℝ) :
      (pseudoJahnTellerBlock E₀ Δ k F q - energy • 1).det =
        (a + (Δ - s) / 2 - energy) * (a + (Δ + s) / 2 - energy) := by
    norm_num [pseudoJahnTellerBlock, Matrix.det_fin_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, a]
    linarith only [hsSq]
  have hDiff : s - Δ = 4 * (F * q) ^ 2 / (s + Δ) := by
    apply (eq_div_iff hsPlus.ne').2
    nlinarith only [hsSq]
  have hRemainder :
      (a + (Δ - s) / 2) - (E₀ + (k / 2 - F ^ 2 / Δ) * q ^ 2) =
        (F * q) ^ 2 * (s - Δ) / (Δ * (s + Δ)) := by
    dsimp [a]
    field_simp
    linear_combination -Δ * hsSq
  change (pseudoJahnTellerBlock E₀ Δ k F q - (a + (Δ - s) / 2) • 1).det = 0 ∧
    (∀ energy : ℝ, (pseudoJahnTellerBlock E₀ Δ k F q - energy • 1).det = 0 →
      a + (Δ - s) / 2 ≤ energy) ∧
    0 ≤ _ ∧ _ ≤ F ^ 4 * q ^ 4 / Δ ^ 3
  refine ⟨by rw [hFactor, sub_self, zero_mul], ?_, ?_⟩
  · intro energy henergy
    rw [hFactor] at henergy
    rcases mul_eq_zero.mp henergy with h | h <;> linarith
  · dsimp only [pseudoJahnTellerLower]
    rw [hRemainder, hDiff]
    constructor
    · positivity
    · have hDen : 4 * Δ ^ 3 ≤ Δ * (s + Δ) ^ 2 := by
        have h := mul_nonneg (sub_nonneg.mpr hsGap) (show 0 ≤ s + 3 * Δ by linarith)
        calc
          4 * Δ ^ 3 = Δ * (4 * Δ ^ 2) := by ring
          _ ≤ Δ * (s + Δ) ^ 2 :=
            mul_le_mul_of_nonneg_left (show 4 * Δ ^ 2 ≤ (s + Δ) ^ 2 by nlinarith) hGap.le
      calc
        (F * q) ^ 2 * (4 * (F * q) ^ 2 / (s + Δ)) / (Δ * (s + Δ)) =
            (4 * (F ^ 4 * q ^ 4)) / (Δ * (s + Δ) ^ 2) := by
          field_simp
        _ ≤ (4 * (F ^ 4 * q ^ 4)) / (4 * Δ ^ 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
        _ = F ^ 4 * q ^ 4 / Δ ^ 3 := by ring

/-- **SY-17.3.** The lower branch of the two-state model is strictly below the
energy at the reference geometry at sufficiently small nonzero displacements
exactly when the pseudo-Jahn–Teller correction exceeds the positive bare stiffness. -/
theorem pseudo_jahn_teller_instability
    (E₀ Δ k F : ℝ) (hGap : 0 < Δ) (hBare : 0 < k) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ q : ℝ, 0 < |q| → |q| < δ →
      pseudoJahnTellerLower E₀ Δ k F q < E₀) ↔ k * Δ < 2 * F ^ 2 := by
  have hCriterion (q : ℝ) (hq : q ≠ 0) :
      pseudoJahnTellerLower E₀ Δ k F q < E₀ ↔
        k * Δ + k ^ 2 * q ^ 2 / 2 < 2 * F ^ 2 := by
    let s := Real.sqrt (Δ ^ 2 + 4 * (F * q) ^ 2)
    let d := Δ + k * q ^ 2
    have hsSq : s ^ 2 = Δ ^ 2 + 4 * (F * q) ^ 2 := Real.sq_sqrt (by positivity)
    have hd : 0 < d := by dsimp [d]; positivity
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hqSq : 0 < q ^ 2 := sq_pos_of_ne_zero hq
    calc
      pseudoJahnTellerLower E₀ Δ k F q < E₀ ↔ d < s := by
        change E₀ + k * q ^ 2 / 2 + (Δ - s) / 2 < E₀ ↔ _
        dsimp [d]
        constructor <;> intro h <;> linarith
      _ ↔ d ^ 2 < s ^ 2 := by
        constructor
        · intro h
          nlinarith [mul_pos (sub_pos.mpr h) (show 0 < s + d by linarith)]
        · intro h
          by_contra! h'
          nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ d + s by linarith)]
      _ ↔ k * Δ + k ^ 2 * q ^ 2 / 2 < 2 * F ^ 2 := by
        rw [hsSq]
        have hIdentity : Δ ^ 2 + 4 * (F * q) ^ 2 - d ^ 2 =
            2 * q ^ 2 * (2 * F ^ 2 - (k * Δ + k ^ 2 * q ^ 2 / 2)) := by
          dsimp [d]
          ring
        constructor
        · intro h
          have hpos : 0 < 2 * q ^ 2 * (2 * F ^ 2 - (k * Δ + k ^ 2 * q ^ 2 / 2)) := by
            rw [← hIdentity]
            linarith
          linarith [pos_of_mul_pos_right hpos (show 0 ≤ 2 * q ^ 2 by positivity)]
        · intro h
          rw [← sub_pos, hIdentity]
          exact mul_pos (by positivity) (sub_pos.mpr h)
  constructor
  · rintro ⟨δ, hδ, hLower⟩
    have hδhalf : 0 < δ / 2 := by positivity
    have h := (hCriterion (δ / 2) hδhalf.ne').1
      (hLower (δ / 2) (by simpa [abs_of_pos hδhalf] using hδhalf)
        (by rw [abs_of_pos hδhalf]; linarith))
    linarith [show 0 ≤ k ^ 2 * (δ / 2) ^ 2 / 2 by positivity]
  · intro h
    let gap := 2 * F ^ 2 - k * Δ
    have hGap' : 0 < gap := sub_pos.mpr h
    refine ⟨Real.sqrt gap / k, div_pos (Real.sqrt_pos.2 hGap') hBare, ?_⟩
    intro q hq hSmall
    have hAbs : |q| * k < Real.sqrt gap := (lt_div_iff₀ hBare).1 hSmall
    have hsq : (Real.sqrt gap) ^ 2 = gap := Real.sq_sqrt hGap'.le
    have hProd := mul_pos (sub_pos.mpr hAbs)
      (show 0 < Real.sqrt gap + |q| * k by positivity)
    have hAbsSq : (|q| * k) ^ 2 = q ^ 2 * k ^ 2 := by rw [mul_pow, sq_abs]
    have hBound : q ^ 2 * k ^ 2 < gap := by
      nlinarith only [hProd, hsq, hAbsSq]
    apply (hCriterion q (abs_pos.mp hq)).2
    dsimp [gap] at hBound
    nlinarith

end Coelestis.Symmetry
