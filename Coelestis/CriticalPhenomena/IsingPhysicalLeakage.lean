import Coelestis.CriticalPhenomena.IsingPhysicalSection

/-!
# CP-06 · Determinant cost of Fourier mass outside a finite section

Parseval gives unit mass to every column before the frequency cutoff.
The trace of the compressed Gram matrix measures how much remains.
Applying x ≤ exp(x−1) to each Gram eigenvalue yields a determinant
bound from any single omitted Fourier mode, uniformly in the window.
-/

set_option autoImplicit false
open AddCircle MeasureTheory Matrix Filter
open scoped ComplexConjugate ComplexOrder Matrix
namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOnePhysicalLeakage : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "unitPeriodFourierCoeff" =>
  @AddCircle.fourierCoeff (1 : ℝ) (Fact.mk zero_lt_one) ℂ inferInstance inferInstance

theorem ising_physical_parseval {k : ℝ} (hk : |k| < 1) :
    HasSum (fun n : ℤ => ‖unitPeriodFourierCoeff (isingPhysicalSymbol k) n‖ ^ 2) (1 : ℝ) := by
  let f := isingPhysicalSymbol k
  have squareIntegrable : MemLp f 2 haarAddCircle :=
    (ising_symbol_accretive hk).1.memLp_of_hasCompactSupport (.of_compactSpace _)
  have coef (n : ℤ) :
      AddCircle.fourierCoeff (squareIntegrable.toLp f) n = AddCircle.fourierCoeff f n :=
    congrFun (AddCircle.fourierCoeff_congr_ae squareIntegrable.coeFn_toLp) n
  have normOne : (fun x => ‖squareIntegrable.toLp f x‖ ^ 2) =ᵐ[haarAddCircle]
      (fun _ => (1 : ℝ)) := by
    filter_upwards [squareIntegrable.coeFn_toLp] with x hx
    have hf : ‖f x‖ = 1 := (ising_ordered_symbol_root hk x).2.1
    rw [hx, hf, one_pow]
  have mass : (∫ x, ‖squareIntegrable.toLp f x‖ ^ 2 ∂haarAddCircle) = 1 :=
    (integral_congr_ae normOne).trans (by simp)
  simpa only [coef, mass] using AddCircle.hasSum_sq_fourierCoeff (squareIntegrable.toLp f)

theorem ising_gram_det_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖A.det‖ ^ 2 ≤ Real.exp (∑ j, ((∑ i, ‖A i j‖ ^ 2) - 1)) := by
  let gram := Aᴴ * A
  have pos := Matrix.posSemidef_conjTranspose_mul_self A
  let hermitian : gram.IsHermitian := pos.isHermitian
  let eigenvalue := hermitian.eigenvalues
  have fullProduct : ‖A.det‖ ^ 2 = ∏ i, eigenvalue i := by
    have spectral := congrArg Complex.re hermitian.det_eq_prod_eigenvalues
    rw [show gram.det = ((‖A.det‖ ^ 2 : ℝ) : ℂ) by
      dsimp only [gram]
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
        Complex.conj_mul', Complex.ofReal_pow]] at spectral
    simpa only [eigenvalue, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_prod,
      Complex.ofReal_re] using spectral
  have fullTrace : (∑ i, eigenvalue i) = ∑ j, ∑ i, ‖A i j‖ ^ 2 := by
    have spectral := congrArg Complex.re hermitian.trace_eq_sum_eigenvalues
    simpa only [eigenvalue, gram, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re,
      RCLike.ofReal_eq_complex_ofReal] using spectral.symm
  calc
    _ = ∏ i, eigenvalue i := fullProduct
    _ ≤ ∏ i, Real.exp (eigenvalue i - 1) := by
      apply Finset.prod_le_prod₀ (fun i _ => pos.eigenvalues_nonneg i)
      intro i _
      simpa using Real.add_one_le_exp (eigenvalue i - 1)
    _ = _ := by
      rw [← Real.exp_sum, Finset.sum_sub_distrib, fullTrace, Finset.sum_sub_distrib]

theorem ising_column_mass (k : ℝ) (S : Finset ℤ) (j : ↥S)
    (U : Finset ℤ) (hU : ∀ i : ↥S, i.val - j.val ∈ U) :
    (∑ i, ‖isingPhysicalSection k S i j‖ ^ 2) ≤
      ∑ n ∈ U, ‖unitPeriodFourierCoeff (isingPhysicalSymbol k) n‖ ^ 2 := by
  let shift : ↥S ↪ ℤ :=
    ⟨fun i => i.val - j.val, fun i l eq => Subtype.ext (sub_left_injective eq)⟩
  let mass n := ‖AddCircle.fourierCoeff (isingPhysicalSymbol k) n‖ ^ 2
  change (∑ i, mass (shift i)) ≤ ∑ n ∈ U, mass n
  rw [← Finset.sum_map]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hn
    exact hU i
  · intro n _ _
    exact sq_nonneg _

theorem ising_physical_leakage {k : ℝ} (hk : |k| < 1) (S : Finset ℤ)
    (j : ↥S) (n : ℤ) (hout : n + j.val ∉ S) :
    ‖(isingPhysicalSection k S).det‖ ^ 2 ≤
      Real.exp (-(‖unitPeriodFourierCoeff (isingPhysicalSymbol k) n‖ ^ 2)) := by
  let f l := ‖AddCircle.fourierCoeff (isingPhysicalSymbol k) l‖ ^ 2
  let c (b : ↥S) := ∑ a, ‖isingPhysicalSection k S a b‖ ^ 2
  have columnBound (b : ↥S) (T : Finset ℤ) (hT : ∀ a : ↥S, a.val - b.val ∈ T) :
      c b ≤ ∑ l ∈ T, f l := ising_column_mass k S b T hT
  have parseval (T : Finset ℤ) : (∑ l ∈ T, f l) ≤ 1 :=
    ((ising_physical_parseval hk).summable.sum_le_tsum T (fun _ _ => sq_nonneg _)).trans_eq
      (ising_physical_parseval hk).tsum_eq
  let frequencies (b : ↥S) := Finset.univ.image (fun a : ↥S => a.val - b.val)
  have inFrequencies (b a : ↥S) : a.val - b.val ∈ frequencies b :=
    Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have missing : n ∉ frequencies j := by
    rintro missing
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp missing
    exact hout (show n + j.val ∈ S by rw [← hi, sub_add_cancel]; exact i.property)
  have deficit : c j - 1 ≤ -f n := by
    have augmented := parseval (insert n (frequencies j))
    rw [Finset.sum_insert missing] at augmented
    linarith [columnBound j _ (inFrequencies j)]
  have bounded (i : ↥S) : c i - 1 ≤ 0 :=
    sub_nonpos.mpr ((columnBound i _ (inFrequencies i)).trans (parseval _))
  apply (ising_gram_det_bound _).trans
  apply Real.exp_le_exp.mpr
  change (∑ i, (c i - 1)) ≤ -f n
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have others := Finset.sum_nonpos (s := Finset.univ.erase j) fun i _ => bounded i
  linarith

end Coelestis.CriticalPhenomena
