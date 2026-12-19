import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Structure factor and systematic extinctions of cubic lattices (SS-13)

**Theory.** For identical point scatterers at fractional positions (x_j, y_j, z_j) of the
conventional cubic cell, the structure factor of the reflection (h k l) is
F(hkl) = Σ_j exp(2πi (h x_j + k y_j + l z_j)). Centring of the cell makes F vanish for whole
classes of reflections (systematic extinctions).

**Setting and assumptions.** Integer Miller indices h, k, l; a finite basis of fractional positions
in `ℝ × ℝ × ℝ`; all scatterers identical (unit atomic form factor). The body-centred cubic basis is
(0,0,0), (½,½,½); the face-centred cubic basis is (0,0,0), (½,½,0), (½,0,½), (0,½,½).

**Results.**
* `structureFactor_translate`: shifting every position by an integer lattice vector leaves F
  unchanged; `structureFactor_sc`: the one-atom (simple cubic) cell has F = 1.
* bcc: F = 1 + (−1)^(h+k+l), so F = 2 when h+k+l is even and F = 0 exactly when it is odd.
* fcc: F = 1 + (−1)^(h+k) + (−1)^(h+l) + (−1)^(k+l), so F = 4 when h, k, l are all even or
  all odd (`Unmixed`) and F = 0 exactly otherwise.

**Proof sketch.** A half-integer phase gives exp(πi n) = (−1)^n; split on the parities of h, k, l.

**Not covered.** Atomic form factors and multi-species bases (e.g. NaCl, diamond), Debye–Waller
factors, screw-axis and glide-plane extinctions, intensities |F|², and the Laue condition itself
(SS-01).

Catalogue id: SS-13.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open Complex Real

/-- Structure factor of identical point scatterers at fractional positions `pos j`:
`F(hkl) = Σ_j exp(2πi (h x_j + k y_j + l z_j))`. -/
noncomputable def structureFactor {ι : Type*} [Fintype ι] (pos : ι → ℝ × ℝ × ℝ) (h k l : ℤ) : ℂ :=
  ∑ j, Complex.exp (2 * π * I * ((h : ℂ) * (pos j).1 + (k : ℂ) * (pos j).2.1 + (l : ℂ) * (pos j).2.2))

/-- Two-atom basis of the conventional body-centred cubic cell. -/
noncomputable def bccBasis : Fin 2 → ℝ × ℝ × ℝ := ![(0, 0, 0), (1/2, 1/2, 1/2)]

/-- Four-atom basis of the conventional face-centred cubic cell. -/
noncomputable def fccBasis : Fin 4 → ℝ × ℝ × ℝ :=
  ![(0, 0, 0), (1/2, 1/2, 0), (1/2, 0, 1/2), (0, 1/2, 1/2)]

/-- Miller indices all even or all odd. -/
def Unmixed (h k l : ℤ) : Prop :=
  (Even h ∧ Even k ∧ Even l) ∨ (Odd h ∧ Odd k ∧ Odd l)

lemma exp_half (n : ℤ) : Complex.exp (2 * π * I * ((n : ℂ) * (1/2 : ℝ))) = (-1 : ℂ) ^ n := by
  have : 2 * π * I * ((n : ℂ) * ((1/2 : ℝ) : ℂ)) = n * (π * I) := by push_cast; ring
  rw [this, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

/-- Translating every scatterer by an integer lattice vector leaves the structure factor unchanged. -/
theorem structureFactor_translate {ι : Type*} [Fintype ι] (pos : ι → ℝ × ℝ × ℝ) (a b c : ℤ)
    (h k l : ℤ) :
    structureFactor (fun j => ((pos j).1 + a, (pos j).2.1 + b, (pos j).2.2 + c)) h k l =
      structureFactor pos h k l := by
  unfold structureFactor
  refine Finset.sum_congr rfl fun j _ => ?_
  have : 2 * π * I * ((h : ℂ) * (((pos j).1 + a : ℝ) : ℂ) + (k : ℂ) * (((pos j).2.1 + b : ℝ) : ℂ)
      + (l : ℂ) * (((pos j).2.2 + c : ℝ) : ℂ)) =
      2 * π * I * ((h : ℂ) * (pos j).1 + (k : ℂ) * (pos j).2.1 + (l : ℂ) * (pos j).2.2)
        + ((h * a + k * b + l * c : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Simple cubic cell (one scatterer at the origin): `F(hkl) = 1` for every reflection. -/
theorem structureFactor_sc (h k l : ℤ) :
    structureFactor (fun _ : Fin 1 => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) h k l = 1 := by
  simp [structureFactor]

/-- bcc structure factor: `F(hkl) = 1 + (−1)^(h+k+l)`. -/
theorem bcc_structureFactor (h k l : ℤ) :
    structureFactor bccBasis h k l = 1 + (-1 : ℂ) ^ (h + k + l) := by
  simp only [structureFactor, Fin.sum_univ_two, bccBasis, Matrix.cons_val_zero, Matrix.cons_val_one]
  have : 2 * π * I * ((h : ℂ) * ((1/2 : ℝ) : ℂ) + (k : ℂ) * ((1/2 : ℝ) : ℂ) + (l : ℂ) * ((1/2 : ℝ) : ℂ))
      = 2 * π * I * (((h + k + l : ℤ) : ℂ) * ((1/2 : ℝ) : ℂ)) := by push_cast; ring
  rw [this, exp_half]
  simp

private lemma neg_one_zpow_cases (n : ℤ) : (Even n ∧ (-1 : ℂ) ^ n = 1) ∨ (Odd n ∧ (-1 : ℂ) ^ n = -1) := by
  rcases Int.even_or_odd n with hn | hn
  · exact Or.inl ⟨hn, hn.neg_one_zpow⟩
  · exact Or.inr ⟨hn, hn.neg_one_zpow⟩

/-- bcc reflections with `h + k + l` even have `F = 2`. -/
theorem bcc_structureFactor_of_even (h k l : ℤ) (hEven : Even (h + k + l)) :
    structureFactor bccBasis h k l = 2 := by
  rw [bcc_structureFactor, hEven.neg_one_zpow]; norm_num

/-- bcc reflections with `h + k + l` odd are extinct. -/
theorem bcc_structureFactor_of_odd (h k l : ℤ) (hOdd : Odd (h + k + l)) :
    structureFactor bccBasis h k l = 0 := by
  rw [bcc_structureFactor, hOdd.neg_one_zpow]; norm_num

/-- bcc systematic extinction: `F(hkl) = 0` exactly when `h + k + l` is odd. -/
theorem bcc_extinction_iff (h k l : ℤ) :
    structureFactor bccBasis h k l = 0 ↔ Odd (h + k + l) := by
  rcases Int.even_or_odd (h + k + l) with hn | hn
  · rw [bcc_structureFactor_of_even h k l hn]
    simp only [two_ne_zero, false_iff, Int.not_odd_iff_even]; exact hn
  · simp only [bcc_structureFactor_of_odd h k l hn, hn]

/-- fcc structure factor: `F(hkl) = 1 + (−1)^(h+k) + (−1)^(h+l) + (−1)^(k+l)`. -/
theorem fcc_structureFactor (h k l : ℤ) :
    structureFactor fccBasis h k l =
      1 + (-1 : ℂ) ^ (h + k) + (-1 : ℂ) ^ (h + l) + (-1 : ℂ) ^ (k + l) := by
  simp only [structureFactor, Fin.sum_univ_four, fccBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  have e1 : 2 * π * I * ((h : ℂ) * ((1/2 : ℝ) : ℂ) + (k : ℂ) * ((1/2 : ℝ) : ℂ) + (l : ℂ) * ((0 : ℝ) : ℂ))
      = 2 * π * I * (((h + k : ℤ) : ℂ) * ((1/2 : ℝ) : ℂ)) := by push_cast; ring
  have e2 : 2 * π * I * ((h : ℂ) * ((1/2 : ℝ) : ℂ) + (k : ℂ) * ((0 : ℝ) : ℂ) + (l : ℂ) * ((1/2 : ℝ) : ℂ))
      = 2 * π * I * (((h + l : ℤ) : ℂ) * ((1/2 : ℝ) : ℂ)) := by push_cast; ring
  have e3 : 2 * π * I * ((h : ℂ) * ((0 : ℝ) : ℂ) + (k : ℂ) * ((1/2 : ℝ) : ℂ) + (l : ℂ) * ((1/2 : ℝ) : ℂ))
      = 2 * π * I * (((k + l : ℤ) : ℂ) * ((1/2 : ℝ) : ℂ)) := by push_cast; ring
  rw [e1, e2, e3, exp_half, exp_half, exp_half]
  simp

open Classical in
/-- fcc structure factor: `4` for unmixed indices, `0` for mixed ones. -/
theorem fcc_structureFactor_eq (h k l : ℤ) :
    structureFactor fccBasis h k l = if Unmixed h k l then 4 else 0 := by
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  rw [fcc_structureFactor, zpow_add₀ hne, zpow_add₀ hne, zpow_add₀ hne]
  rcases neg_one_zpow_cases h with ⟨hh, eh⟩ | ⟨hh, eh⟩ <;>
  rcases neg_one_zpow_cases k with ⟨hk, ek⟩ | ⟨hk, ek⟩ <;>
  rcases neg_one_zpow_cases l with ⟨hl, el⟩ | ⟨hl, el⟩ <;>
  rw [eh, ek, el] <;> simp only [Unmixed, ← Int.not_even_iff_odd] at hh hk hl ⊢ <;>
  simp only [hh, hk, hl] <;> norm_num

/-- fcc reflections with `h, k, l` all even or all odd have `F = 4`. -/
theorem fcc_structureFactor_of_unmixed (h k l : ℤ) (hUnmixed : Unmixed h k l) :
    structureFactor fccBasis h k l = 4 := by
  rw [fcc_structureFactor_eq]; simp [hUnmixed]

/-- fcc reflections with mixed parity are extinct. -/
theorem fcc_structureFactor_of_mixed (h k l : ℤ) (hMixed : ¬ Unmixed h k l) :
    structureFactor fccBasis h k l = 0 := by
  rw [fcc_structureFactor_eq]; simp [hMixed]

/-- fcc systematic extinction: `F(hkl) = 0` exactly when `h, k, l` have mixed parity. -/
theorem fcc_extinction_iff (h k l : ℤ) :
    structureFactor fccBasis h k l = 0 ↔ ¬ Unmixed h k l := by
  by_cases hU : Unmixed h k l
  · rw [fcc_structureFactor_of_unmixed h k l hU]; simp [hU]
  · simp [fcc_structureFactor_of_mixed h k l hU, hU]

end Coelestis.SolidState
