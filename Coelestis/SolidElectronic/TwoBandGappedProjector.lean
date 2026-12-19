import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib

/-!
# BS-10 · Local holomorphic projector for a gapped two-band Hamiltonian

Subtract the scalar trace part of a two-band Hamiltonian and write
its entries as (a,b;c,−a). The two eigenvalues are ±√(a²+bc).
Where the discriminant has positive real part, the principal square
root is nonzero and holomorphic, and the lower-band projector is
one half of the identity minus the Hamiltonian divided by that root.
We prove idempotence, trace one, and the lower eigenvalue equation.
A global overlap of Bloch gauges and multidimensional bands remain
separate.
-/

set_option autoImplicit false
namespace Coelestis.SolidElectronic

open Matrix
open scoped Matrix

/-- Trace-free two-band Hamiltonian. -/
def twoBandCentered (a b c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, b; c, -a]

/-- Lower-band projection from the discriminant. -/
noncomputable def twoBandLowerProjector (a b c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r := Complex.sqrt (a ^ 2 + b * c)
  !![(1 - a / r) / 2, -(b / r) / 2; -(c / r) / 2, (1 + a / r) / 2]

/-- The explicit projector selects the lower eigenvalue of the centered matrix. -/
theorem twoBand_lower_projector (a b c : ℂ) (hGap : 0 < (a ^ 2 + b * c).re) :
    let P := twoBandLowerProjector a b c
    let r := Complex.sqrt (a ^ 2 + b * c)
    P * P = P ∧ Matrix.trace P = 1 ∧ twoBandCentered a b c * P = (-r) • P := by
  let r := Complex.sqrt (a ^ 2 + b * c)
  have hSq : r ^ 2 = a ^ 2 + b * c := by
    simpa only [r, Complex.sqrt] using Complex.cpow_ofNat_inv_pow (a ^ 2 + b * c) 2
  have hr : r ≠ 0 := by
    intro h0
    have he : a ^ 2 + b * c = 0 := by simpa [h0] using hSq.symm
    simp [he] at hGap
  have hUnit : (a / r) ^ 2 + (b / r) * (c / r) = 1 := by
    field_simp [hr]
    linear_combination -hSq
  let A := twoBandCentered a b c
  let N := twoBandCentered (a / r) (b / r) (c / r)
  let P := twoBandLowerProjector a b c
  have hN : N * N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [N, twoBandCentered, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      first | (exact hUnit) | (linear_combination hUnit) | ring
  have hScale : A = r • N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, N, twoBandCentered, Matrix.smul_apply, smul_eq_mul] <;>
      field_simp [hr] <;> ring
  have hP : P = (1 / 2 : ℂ) • (1 - N) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, N, twoBandLowerProjector, twoBandCentered, Matrix.one_apply,
        Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, r] <;> ring
  have hNP : N * P = -P := by
    rw [hP, Matrix.mul_smul, mul_sub, hN, mul_one, ← smul_neg, neg_sub]
  refine ⟨?_, ?_, ?_⟩
  · calc
      P * P = ((1 / 2 : ℂ) • (1 - N)) * P := congrArg (fun M => M * P) hP
      _ = (1 / 2 : ℂ) • (P - N * P) := by rw [Matrix.smul_mul, sub_mul, one_mul]
      _ = P := by rw [hNP, sub_neg_eq_add, ← two_smul ℂ, smul_smul]; norm_num
  · simp [P, twoBandLowerProjector, Matrix.trace, Fin.sum_univ_two] <;> ring
  · change A * P = (-r) • P
    simp [hScale, Matrix.smul_mul, hNP]

/-- For holomorphic entries, the gap gives an entrywise holomorphic projection. -/
theorem twoBand_lower_projector_differentiableAt (a b c : ℂ → ℂ) (z : ℂ)
    (ha : DifferentiableAt ℂ a z) (hb : DifferentiableAt ℂ b z) (hc : DifferentiableAt ℂ c z)
    (hGap : 0 < (a z ^ 2 + b z * c z).re) (i j : Fin 2) :
    DifferentiableAt ℂ (fun w => twoBandLowerProjector (a w) (b w) (c w) i j) z := by
  let Δ := fun w => a w ^ 2 + b w * c w
  let r := fun w => Complex.sqrt (Δ w)
  have hΔ : DifferentiableAt ℂ Δ z := (ha.pow 2).add (hb.mul hc)
  have hr : DifferentiableAt ℂ r z := by
    change DifferentiableAt ℂ (Complex.sqrt ∘ Δ) z
    exact (Complex.differentiableAt_sqrt (Complex.mem_slitPlane_iff.mpr (Or.inl hGap))).comp z hΔ
  have hr0 : r z ≠ 0 := by
    intro h0
    have hSq : (r z) ^ 2 = Δ z := by
      simpa only [r, Complex.sqrt] using Complex.cpow_ofNat_inv_pow (Δ z) 2
    have he : Δ z = 0 := by simpa [h0] using hSq.symm
    change 0 < (Δ z).re at hGap
    simp [he] at hGap
  have ha' := ha.div hr hr0
  have hb' := hb.div hr hr0
  have hc' := hc.div hr hr0
  fin_cases i <;> fin_cases j
  · simpa [r, Δ, twoBandLowerProjector] using ((differentiableAt_const (1 : ℂ)).sub ha').div_const (2 : ℂ)
  · simpa [r, Δ, twoBandLowerProjector] using hb'.neg.div_const (2 : ℂ)
  · simpa [r, Δ, twoBandLowerProjector] using hc'.neg.div_const (2 : ℂ)
  · simpa [r, Δ, twoBandLowerProjector] using ((differentiableAt_const (1 : ℂ)).add ha').div_const (2 : ℂ)

end Coelestis.SolidElectronic
