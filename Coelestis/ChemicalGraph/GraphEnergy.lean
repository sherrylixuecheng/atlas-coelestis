import Coelestis.ChemicalGraph.SpectralMoments
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Graph energy (CG-13)

For a finite simple graph, graph energy is the sum of the absolute adjacency
eigenvalues. The real spectral form of Coulson's integral integrates the
sum of the kernels `λ² / (λ² + x²)` along the real axis. Scaling the
Cauchy integral gives `π |λ|` for each eigenvalue, including zero.
Factoring the characteristic polynomial identifies the kernel sum with
the real part of Coulson's logarithmic-derivative integrand away from zero.

McClelland's upper bound follows from Cauchy–Schwarz and the second spectral
moment. For the lower bound, the cross terms in the squared energy are
nonnegative, and AM–GM on the ordered pairs of distinct indices bounds their
sum from below in terms of the determinant. The determinant-dependent bound
is stated for a nonempty vertex set. These are spectral statements for
unweighted simple graphs.
-/

set_option autoImplicit false

open scoped BigOperators
open Finset MeasureTheory

namespace Coelestis.ChemicalGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sum of the absolute eigenvalues of the real adjacency matrix. -/
noncomputable def graphEnergy : ℝ :=
  ∑ i, |(G.isHermitian_adjMatrix ℝ).eigenvalues i|

private lemma cauchy_kernel (a : ℝ) :
    Integrable (fun x : ℝ => a ^ 2 / (a ^ 2 + x ^ 2)) ∧
      (∫ x : ℝ, a ^ 2 / (a ^ 2 + x ^ 2)) = |a| * Real.pi := by
  by_cases ha : a = 0
  · simp [ha]
  have hfun : (fun x : ℝ => a ^ 2 / (a ^ 2 + x ^ 2)) =
      fun x : ℝ => (1 + (x / a) ^ 2)⁻¹ := by
    funext x
    have hden : a ^ 2 + x ^ 2 ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg x))
    have hscaled : 1 + (x / a) ^ 2 ≠ 0 := by positivity
    field_simp
  rw [hfun]
  refine ⟨integrable_inv_one_add_sq.comp_div ha, ?_⟩
  rw [Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) a,
    integral_univ_inv_one_add_sq, smul_eq_mul]

/-- Coulson's integral in real spectral form. -/
theorem graphEnergy_coulson :
    graphEnergy G = Real.pi⁻¹ *
      (∫ x : ℝ, ∑ i,
        ((G.isHermitian_adjMatrix ℝ).eigenvalues i) ^ 2 /
          (((G.isHermitian_adjMatrix ℝ).eigenvalues i) ^ 2 + x ^ 2)) := by
  let eigen := (G.isHermitian_adjMatrix ℝ).eigenvalues
  change (∑ i, |eigen i|) = Real.pi⁻¹ * (∫ x : ℝ, ∑ i, eigen i ^ 2 / (eigen i ^ 2 + x ^ 2))
  rw [integral_finsetSum (f := fun i x => eigen i ^ 2 / (eigen i ^ 2 + x ^ 2))
    univ (fun i _ => (cauchy_kernel (eigen i)).1)]
  calc
    (∑ i, |eigen i|) = Real.pi⁻¹ * ((∑ i, |eigen i|) * Real.pi) := by
      field_simp
    _ = _ := by
      simp only [sum_mul, (cauchy_kernel _).2]

open Polynomial in
private lemma spectral_logDerivative (eigen : V → ℝ) (z : ℂ)
    (hz : ∀ i, z ≠ (eigen i : ℂ)) :
    let p := ∏ i, (X - C (eigen i : ℂ))
    p.derivative.eval z / p.eval z = ∑ i, (z - (eigen i : ℂ))⁻¹ := by
  let f : V → ℂ := fun i => z - (eigen i : ℂ)
  simp only [derivative_prod_finset, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one, eval_finsetSum, eval_prod, eval_sub, eval_X, eval_C]
  change (∑ i, ∏ j ∈ univ.erase i, f j) / (∏ i, f i) = ∑ i, (f i)⁻¹
  have hprod : (∏ i, f i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz i)
  rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  apply (div_eq_iff hprod).2
  rw [← mul_prod_erase univ f (mem_univ i), ← mul_assoc,
    inv_mul_cancel₀ (sub_ne_zero.mpr (hz i)), one_mul]

private lemma coulson_term (a x : ℝ) :
    (((-(a : ℂ)) / ((x : ℂ) * Complex.I - (a : ℂ))).re) =
      a ^ 2 / (a ^ 2 + x ^ 2) := by
  simp [Complex.div_re, Complex.normSq_apply, sq]

private lemma coulson_integrand (eigen : V → ℝ) (x : ℝ) (hx : x ≠ 0) :
    let p := ∏ i, (Polynomial.X - Polynomial.C (eigen i : ℂ))
    let z := (x : ℂ) * Complex.I
    (∑ i, eigen i ^ 2 / (eigen i ^ 2 + x ^ 2)) =
      ((Fintype.card V : ℂ) - z * p.derivative.eval z / p.eval z).re := by
  intro p z
  have hz : ∀ i, z ≠ (eigen i : ℂ) := by
    intro i h
    apply hx
    simpa [z, Complex.mul_I_im] using congrArg Complex.im h
  rw [mul_div_assoc, show p.derivative.eval z / p.eval z = _ from
    spectral_logDerivative eigen z hz, Finset.mul_sum]
  have hcard : (Fintype.card V : ℂ) = ∑ _i : V, (1 : ℂ) := by simp
  rw [hcard, ← Finset.sum_sub_distrib, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  change _ = (1 - z * (z - (eigen i : ℂ))⁻¹).re
  have hterm : 1 - z * (z - (eigen i : ℂ))⁻¹ = -(eigen i : ℂ) / (z - (eigen i : ℂ)) := by
    have h := sub_ne_zero.mpr (hz i)
    field_simp
    ring
  rw [hterm]
  exact (coulson_term (eigen i) x).symm

/-- Coulson's integral with the characteristic polynomial evaluated at `ix`.
Only its real part is integrated. The value at `x = 0` is immaterial. -/
theorem graphEnergy_coulson_charpoly :
    let p := (G.adjMatrix ℝ).charpoly.map Complex.ofRealHom
    graphEnergy G = Real.pi⁻¹ *
      (∫ x : ℝ, ((Fintype.card V : ℂ) -
        ((x : ℂ) * Complex.I) * p.derivative.eval ((x : ℂ) * Complex.I) /
          p.eval ((x : ℂ) * Complex.I)).re) := by
  let eigen := (G.isHermitian_adjMatrix ℝ).eigenvalues
  have hp : (G.adjMatrix ℝ).charpoly.map Complex.ofRealHom =
      ∏ i, (Polynomial.X - Polynomial.C (eigen i : ℂ)) := by
    rw [(G.isHermitian_adjMatrix ℝ).charpoly_eq]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Complex.ofRealHom_eq_coe, RCLike.ofReal_real_eq_id, id_eq]
    rfl
  change graphEnergy G = Real.pi⁻¹ * _
  rw [graphEnergy_coulson G, hp]
  apply congrArg (Real.pi⁻¹ * ·)
  apply integral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  exact coulson_integrand eigen x hx

private lemma eigenvalues_sq_sum :
    (∑ i, (G.isHermitian_adjMatrix ℝ).eigenvalues i ^ 2) = 2 * (G.edgeFinset.card : ℝ) := by
  rw [← trace_adjMatrix_pow_eq_sum_eigenvalues_pow G (G.isHermitian_adjMatrix ℝ)]
  exact trace_adjMatrix_sq G

/-- McClelland's upper bound in terms of the vertex and edge counts. -/
theorem graphEnergy_mcclelland_upper :
    graphEnergy G ≤ Real.sqrt (2 * (G.edgeFinset.card : ℝ) * Fintype.card V) := by
  have h := sq_sum_le_card_mul_sum_sq
    (s := (univ : Finset V)) (f := fun i => |(G.isHermitian_adjMatrix ℝ).eigenvalues i|)
  rw [Real.le_sqrt (show 0 ≤ graphEnergy G from sum_nonneg fun i _ => abs_nonneg _)
    (by positivity)]
  simpa only [sq_abs, card_univ, eigenvalues_sq_sum G, graphEnergy, mul_comm] using h

private lemma offDiag_product_lower [Nonempty V] (u : V → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (Fintype.card V : ℝ) * (Fintype.card V - 1) *
        (∏ i, u i) ^ (2 / (Fintype.card V : ℝ)) ≤
      ∑ p ∈ (univ : Finset V).offDiag, u p.1 * u p.2 := by
  let s : Finset V := univ
  let n := Fintype.card V
  let P := ∏ i, u i
  let f : V × V → ℝ := fun p => u p.1 * u p.2
  have hn : 0 < n := Fintype.card_pos
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcard : s.offDiag.card = n * (n - 1) := by
    rw [offDiag_card, Nat.mul_sub_one]
    simp [s, n]
  have hcardR : (s.offDiag.card : ℝ) = (n : ℝ) * (n - 1) := by
    rw [hcard, Nat.cast_mul, Nat.cast_sub (Nat.one_le_of_lt hn), Nat.cast_one]
  change (n : ℝ) * (n - 1) * P ^ (2 / (n : ℝ)) ≤ ∑ p ∈ s.offDiag, f p
  rw [← hcardR]
  by_cases hk : s.offDiag.card = 0
  · rw [card_eq_zero.mp hk]
    simp
  by_cases hP : P = 0
  · rw [hP, Real.zero_rpow (by positivity : (2 / (n : ℝ)) ≠ 0), mul_zero]
    exact sum_nonneg fun p _ => mul_nonneg (hu p.1) (hu p.2)
  have hprod : ∏ p ∈ s.offDiag, f p = P ^ (2 * (n - 1)) := by
    have hsplit := prod_union (s₁ := s.diag) (s₂ := s.offDiag) (f := f)
      (disjoint_diag_offDiag (s := s))
    rw [diag_union_offDiag, prod_product, prod_diag] at hsplit
    change (∏ i ∈ s, ∏ j ∈ s, u i * u j) =
      (∏ i ∈ s, u i * u i) * ∏ p ∈ s.offDiag, f p at hsplit
    simp only [prod_mul_distrib, prod_const, Finset.prod_pow] at hsplit
    have hsplit' : P ^ n * P ^ n = (P * P) * ∏ p ∈ s.offDiag, f p := by
      simpa only [s, P, n, card_univ] using hsplit
    have hsum : 2 + 2 * (n - 1) = n + n := by omega
    apply mul_left_cancel₀ (mul_ne_zero hP hP)
    rw [← hsplit', ← pow_add, ← pow_two, ← pow_add, hsum]
  have hkR : 0 < (s.offDiag.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hamgm := Real.geom_mean_le_arith_mean s.offDiag (fun _ => (1 : ℝ)) f
    (fun _ _ => zero_le_one)
    (by simpa only [sum_const, nsmul_eq_mul, mul_one] using hkR)
    (fun p _ => mul_nonneg (hu p.1) (hu p.2))
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at hamgm
  rw [mul_comm]
  apply (le_div_iff₀ hkR).1
  have hP0 : 0 ≤ P := prod_nonneg fun i _ => hu i
  rw [hprod, ← Real.rpow_natCast, ← Real.rpow_mul hP0, hcardR] at hamgm
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    intro he
    rw [hcardR, he, mul_zero] at hkR
    exact lt_irrefl _ hkR
  have hexp : ((2 * (n - 1) : ℕ) : ℝ) * ((n : ℝ) * (n - 1))⁻¹ = 2 / (n : ℝ) := by
    push_cast [Nat.cast_sub (Nat.one_le_of_lt hn)]
    field_simp
  rwa [hexp, ← hcardR] at hamgm

/-- McClelland's determinant-dependent lower bound for a nonempty graph. -/
theorem graphEnergy_mcclelland_lower [Nonempty V] :
    Real.sqrt (2 * (G.edgeFinset.card : ℝ) +
      (Fintype.card V : ℝ) * (Fintype.card V - 1) *
        |(G.adjMatrix ℝ).det| ^ (2 / (Fintype.card V : ℝ))) ≤ graphEnergy G := by
  let hHerm := G.isHermitian_adjMatrix ℝ
  let u : V → ℝ := fun i => |hHerm.eigenvalues i|
  have hu : ∀ i, 0 ≤ u i := fun _ => abs_nonneg _
  have hdet : |(G.adjMatrix ℝ).det| = ∏ i, u i := by
    rw [hHerm.det_eq_prod_eigenvalues]
    exact Finset.abs_prod _ _
  rw [Real.sqrt_le_iff, hdet]
  refine ⟨sum_nonneg (fun i _ => hu i), ?_⟩
  let s : Finset V := univ
  let f : V × V → ℝ := fun p => u p.1 * u p.2
  have hsplit := sum_union (s₁ := s.diag) (s₂ := s.offDiag) (f := f)
    (disjoint_diag_offDiag (s := s))
  rw [diag_union_offDiag, sum_product, sum_diag] at hsplit
  change (∑ i ∈ s, ∑ j ∈ s, u i * u j) =
    (∑ i ∈ s, u i * u i) + ∑ p ∈ s.offDiag, f p at hsplit
  have hdiag : (∑ i ∈ s, u i * u i) = 2 * (G.edgeFinset.card : ℝ) := by
    simp only [s, u, ← pow_two, sq_abs, eigenvalues_sq_sum G]
  have hsquare : graphEnergy G ^ 2 = (∑ i ∈ s, ∑ j ∈ s, u i * u j) := by
    change (∑ i ∈ s, u i) ^ 2 = _
    rw [pow_two, Finset.sum_mul]
    exact sum_congr rfl fun i _ => Finset.mul_sum s u (u i)
  rw [hsquare, hsplit, hdiag]
  exact add_le_add_right (offDiag_product_lower u hu) _

end Coelestis.ChemicalGraph
