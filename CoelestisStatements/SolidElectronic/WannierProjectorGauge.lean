import CoelestisStatements.SolidElectronic.WannierStripDecay
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# BS-10 · A periodic holomorphic gauge from a fixed projector column

For a finite number of orbitals, consider a periodic holomorphic matrix P on a
closed complex strip, idempotent there and Hermitian on the real axis. A fixed
diagonal entry has real part at least δ > 0 on the strip. Dividing that column
by the principal square root of its diagonal entry constructs a holomorphic
periodic vector in the range, normalized on the real axis. In rank one, the
vector spans the band there. A boundary bound on the raw column gives an
explicit exponential bound for its Wannier coefficients. Constructing P from
a gapped Hamiltonian and handling bands with no single globally overlapping
orbital are separate problems.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex
open scoped BigOperators ComplexConjugate Matrix

variable {m : Type*} [Fintype m]

/-- Gauge obtained by projecting a fixed orbital and using the principal square root to normalize. -/
noncomputable def wannierProjectorGauge (P : ℂ → Matrix m m ℂ) (j : m)
    (z : ℂ) (i : m) : ℂ :=
  P z i j / Complex.sqrt (P z j j)

private theorem norm_complexSqrt (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  rw [Complex.sqrt, Real.sqrt_eq_rpow]
  simpa [one_div] using Complex.norm_cpow_inv_nat z 2

/-- The gauge lies in the range of an idempotent projector. -/
theorem wannierProjectorGauge_mulVec (P : ℂ → Matrix m m ℂ) (j : m) (z : ℂ)
    (hIdem : P z * P z = P z) :
    (P z).mulVec (wannierProjectorGauge P j z) = wannierProjectorGauge P j z := by
  funext i
  simp only [Matrix.mulVec, dotProduct, wannierProjectorGauge, ← mul_div_assoc,
    ← Finset.sum_div]
  exact congrArg (fun A : Matrix m m ℂ => A i j / Complex.sqrt (P z j j)) hIdem

/-- For a Hermitian projector the real-axis gauge has squared norm one. -/
theorem wannierProjectorGauge_norm_sq (P : ℂ → Matrix m m ℂ) (j : m) (x : ℝ)
    (hIdem : P x * P x = P x)
    (hHerm : ∀ i k, conj (P x i k) = P x k i) (hPos : 0 < (P x j j).re) :
    ∑ i, ‖wannierProjectorGauge P j x i‖ ^ 2 = 1 := by
  have hdiag : (∑ i, (‖P x i j‖ : ℂ) ^ 2) = P x j j := by
    calc
      _ = ∑ i, P x j i * P x i j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hHerm i j, Complex.conj_mul']
      _ = (P x * P x) j j := Matrix.mul_apply.symm
      _ = P x j j := congrArg (fun A : Matrix m m ℂ => A j j) hIdem
  have hnorm : ‖P x j j‖ = ∑ i, ‖P x i j‖ ^ 2 := by
    have hdiag' : ((∑ i, ‖P x i j‖ ^ 2 : ℝ) : ℂ) = P x j j := by
      simpa only [Complex.ofReal_sum, Complex.ofReal_pow] using hdiag
    rw [← hdiag', Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hPn : 0 < ‖P x j j‖ := hPos.trans_le (Complex.re_le_norm _)
  simp_rw [wannierProjectorGauge, norm_div, div_pow]
  rw [← Finset.sum_div, norm_complexSqrt, Real.sq_sqrt hPn.le, ← hnorm, div_self hPn.ne']

/-- The fixed-column gauge is periodic and holomorphic when the diagonal stays
in the right half-plane of the strip, and its Fourier coefficients decay. -/
theorem wannierProjectorGauge_exponential (P : ℂ → Matrix m m ℂ) (j : m)
    {a δ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hPer : Function.Periodic P (2 * Real.pi : ℂ))
    (hHol : ∀ i k, DifferentiableOn ℂ (fun z => P z i k) {z | |z.im| ≤ a})
    (hRe : ∀ z : ℂ, |z.im| ≤ a → δ ≤ (P z j j).re)
    (hBound : ∀ (x y : ℝ) (i : m), |y| = a → ‖P (x + y * I) i j‖ ≤ M)
    (i : m) (n : ℤ) :
    ‖wannierStripCoeff (fun z => wannierProjectorGauge P j z i) n‖ ≤
      (M / Real.sqrt δ) * Real.exp (-a * |(n : ℝ)|) := by
  have hnorm (z : ℂ) (hz : |z.im| ≤ a) :
      Real.sqrt δ ≤ ‖Complex.sqrt (P z j j)‖ := by
    rw [norm_complexSqrt]
    exact Real.sqrt_le_sqrt ((hRe z hz).trans (Complex.re_le_norm _))
  apply norm_wannierStripCoeff_le _ ha
  · intro z
    simp only [wannierProjectorGauge, hPer z]
  · intro z hz
    have hp : 0 < (P z j j).re := hδ.trans_le (hRe z hz)
    have hs := DifferentiableAt.comp_differentiableWithinAt z
      (Complex.differentiableAt_sqrt (mem_slitPlane_iff.mpr (Or.inl hp))) (hHol j j z hz)
    have hn : Complex.sqrt (P z j j) ≠ 0 :=
      norm_pos_iff.mp ((Real.sqrt_pos.2 hδ).trans_le (hnorm z hz))
    exact (hHol i j z hz).div hs hn
  · intro x y hy
    have hyz : |(x + y * I : ℂ).im| ≤ a := by simp [mul_im, hy]
    rw [wannierProjectorGauge, norm_div]
    exact div_le_div₀ hM (hBound x y i hy) (Real.sqrt_pos.2 hδ) (hnorm _ hyz)

/-- The analytic gauge simultaneously satisfies the projector range equation and
the exponential strip bound. -/
theorem wannierProjectorGauge_range_and_exponential
    (P : ℂ → Matrix m m ℂ) (j : m) {a δ M : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hPer : Function.Periodic P (2 * Real.pi : ℂ))
    (hIdem : ∀ w, P w * P w = P w)
    (hHol : ∀ i k, DifferentiableOn ℂ (fun z => P z i k) {z | |z.im| ≤ a})
    (hRe : ∀ z : ℂ, |z.im| ≤ a → δ ≤ (P z j j).re)
    (hBound : ∀ (x y : ℝ) (i : m), |y| = a → ‖P (x + y * I) i j‖ ≤ M)
    (z : ℂ) (i : m) (n : ℤ) :
    (P z).mulVec (wannierProjectorGauge P j z) = wannierProjectorGauge P j z ∧
      ‖wannierStripCoeff (fun w => wannierProjectorGauge P j w i) n‖ ≤
        (M / Real.sqrt δ) * Real.exp (-a * |(n : ℝ)|) := by
  refine ⟨?_, wannierProjectorGauge_exponential P j ha hδ hM hPer hHol hRe hBound i n⟩
  exact wannierProjectorGauge_mulVec P j z (hIdem z)




/-- Statement mirror for the registered local proof. -/
theorem wannierProjectorGauge_range_and_exponential
    (P : ℂ → Matrix m m ℂ) (j : m) {a δ M : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hPer : Function.Periodic P (2 * Real.pi : ℂ))
    (hIdem : ∀ w, P w * P w = P w)
    (hHol : ∀ i k, DifferentiableOn ℂ (fun z => P z i k) {z | |z.im| ≤ a})
    (hRe : ∀ z : ℂ, |z.im| ≤ a → δ ≤ (P z j j).re)
    (hBound : ∀ (x y : ℝ) (i : m), |y| = a → ‖P (x + y * I) i j‖ ≤ M)
    (z : ℂ) (i : m) (n : ℤ) :
    (P z).mulVec (wannierProjectorGauge P j z) = wannierProjectorGauge P j z ∧
      ‖wannierStripCoeff (fun w => wannierProjectorGauge P j w i) n‖ ≤
        (M / Real.sqrt δ) * Real.exp (-a * |(n : ℝ)|) := by
  sorry

end Coelestis.SolidElectronic
