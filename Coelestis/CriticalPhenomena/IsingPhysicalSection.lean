import Coelestis.CriticalPhenomena.IsingOrderedCompression

/-!
# CP-06 · The actual finite Ising Toeplitz determinant

Work with the physical square root, on any finite set of frequencies.
Identify the matrix action with Fourier compression and use the strict
accretivity result to exclude singularity. Reflection makes the entries
real even though the matrix need not be symmetric.
-/

set_option autoImplicit false
open AddCircle MeasureTheory Matrix
open scoped ComplexConjugate Matrix
namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOnePhysicalSection : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "unitPeriodFourierCoeff" =>
  @AddCircle.fourierCoeff (1 : ℝ) (Fact.mk zero_lt_one) ℂ inferInstance inferInstance

noncomputable def isingPhysicalSymbol (k : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  Complex.exp (isingDiagonalLogSymbol k x)

noncomputable def isingPhysicalSection (k : ℝ) (S : Finset ℤ) : Matrix (↥S) (↥S) ℂ :=
  Matrix.of fun i j => unitPeriodFourierCoeff (isingPhysicalSymbol k) (i.val - j.val)

theorem ising_physical_shift (k : ℝ) (i j : ℤ) :
    unitPeriodFourierCoeff (fun x => isingPhysicalSymbol k x * AddCircle.fourier j x) i =
      unitPeriodFourierCoeff (isingPhysicalSymbol k) (i-j) := by
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_eq_mul]
  rw [neg_sub, sub_eq_add_neg, AddCircle.fourier_add]
  ac_rfl

theorem ising_physical_action {k : ℝ} (hk : |k| < 1) (S : Finset ℤ)
    (c : ℤ → ℂ) (i : ↥S) :
    (isingPhysicalSection k S *ᵥ (fun j => c j.val)) i =
      unitPeriodFourierCoeff (fun x => isingPhysicalSymbol k x *
        (∑ j ∈ S, c j • (AddCircle.fourier j : AddCircle (1 : ℝ) → ℂ)) x) i.val := by
  let mode (j : ℤ) : AddCircle (1 : ℝ) → ℂ :=
    fun x => isingPhysicalSymbol k x * AddCircle.fourier j x
  have integrable (j : ℤ) : Integrable (fun x => c j * mode j x) haarAddCircle :=
    (continuous_const.mul ((ising_symbol_accretive hk).1.mul
      (AddCircle.fourier j).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have distribute : (fun x => isingPhysicalSymbol k x *
      (∑ j ∈ S, c j • (AddCircle.fourier j : AddCircle (1 : ℝ) → ℂ)) x) =
      ∑ j ∈ S, (fun x => c j * mode j x) := by
    ext x
    simp only [Finset.sum_apply, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mode, mul_left_comm]
  rw [distribute, fourierCoeff_sum S _ (fun j _ => integrable j), Finset.sum_apply,
    ← Finset.sum_attach]
  simp only [Matrix.mulVec, dotProduct, isingPhysicalSection, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fourierCoeff_const_mul]
  unfold mode
  rw [ising_physical_shift, mul_comm]

theorem ising_physical_det_ne_zero {k : ℝ} (hk : |k| < 1) (S : Finset ℤ) :
    (isingPhysicalSection k S).det ≠ 0 := by
  intro singular
  obtain ⟨v, hv, kernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  let c (j : ℤ) : ℂ := if hj : j ∈ S then v ⟨j, hj⟩ else 0
  have restrict : (fun j : ↥S => c j.val) = v := funext fun j => dite_eq_left j.property
  have vanish := ising_ordered_section_injective hk S c
    (∑ j ∈ S, c j • (AddCircle.fourier j : AddCircle (1 : ℝ) → ℂ)) rfl fun j hj => by
      have row := ising_physical_action hk S c ⟨j, hj⟩
      rw [restrict, kernel] at row
      exact row.symm
  apply hv
  rw [← restrict]
  exact funext fun j => vanish j.val j.property

theorem ising_physical_coeff_real {k : ℝ} (hk : |k| < 1) (n : ℤ) :
    conj (unitPeriodFourierCoeff (isingPhysicalSymbol k) n) =
      unitPeriodFourierCoeff (isingPhysicalSymbol k) n := by
  have hf (j : ℤ) (x : AddCircle (1 : ℝ)) : AddCircle.fourier j (-x) = conj (AddCircle.fourier j x) := by
    rw [← AddCircle.fourier_neg, AddCircle.fourier_apply, AddCircle.fourier_apply, smul_neg, neg_smul]
  have hs (x : AddCircle (1 : ℝ)) : isingPhysicalSymbol k (-x) =
      conj (isingPhysicalSymbol k x) := by
    unfold isingPhysicalSymbol
    rw [(ising_ordered_symbol_root hk (-x)).1, (ising_ordered_symbol_root hk x).1, hf]
    have h : 1 - (k:ℂ) * conj (AddCircle.fourier 1 x) = conj (1 - (k:ℂ) * AddCircle.fourier 1 x) := by simp
    rw [h, Complex.norm_conj, map_div₀, Complex.conj_ofReal]
  let f (x : AddCircle (1 : ℝ)) := AddCircle.fourier (-n) x • isingPhysicalSymbol k x
  have reflected : (fun x => conj (f x)) = fun x => f (-x) := by
    funext x
    simp only [f, hf, hs, smul_eq_mul, map_mul]
  change conj (∫ x, f x ∂haarAddCircle) = ∫ x, f x ∂haarAddCircle
  rw [← integral_conj, reflected]
  exact integral_neg_eq_self f haarAddCircle

theorem ising_physical_det_real {k : ℝ} (hk : |k| < 1) (S : Finset ℤ) :
    (isingPhysicalSection k S).det.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [(starRingEnd ℂ).map_det]
  congr 1
  ext i j
  exact ising_physical_coeff_real hk (i.val - j.val)

theorem ising_physical_section_zero (S : Finset ℤ) :
    isingPhysicalSection 0 S = 1 := by
  have symbolAtZero : isingPhysicalSymbol 0 = (AddCircle.fourier 0 : AddCircle (1 : ℝ) → ℂ) :=
    funext fun x => by simp [isingPhysicalSymbol, isingDiagonalLogSymbol]
  ext i j
  simp only [isingPhysicalSection, Matrix.of_apply, symbolAtZero, AddCircle.fourierCoeff_fourier,
    Pi.single_apply, Matrix.one_apply]
  have keys : i.val - j.val = 0 ↔ i = j := sub_eq_zero.trans Subtype.ext_iff.symm
  simp [keys]

end Coelestis.CriticalPhenomena
