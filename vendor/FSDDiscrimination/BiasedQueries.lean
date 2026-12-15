import OperatorFrontier

 
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open scoped ComplexOrder
namespace FiniteRecords
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem psd_scale {M : Mat n} (hM : M.PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    ((t : ℂ) • M).PosSemidef := by
  let U := hM.1.eigenvectorUnitary
  let x := hM.1.eigenvalues
  have h : rep U x = M := spectralRep hM.1
  rw [← h, ← rep_scale]
  exact (rep_pos_iff _ _).mpr (fun i => mul_nonneg ht ((rep_pos_iff _ _).mp (h ▸ hM) i))

private theorem psd_sq {M : Mat n} (hM : M.IsHermitian) : (M*M).PosSemidef := by
  simpa only [hM.eq] using Matrix.posSemidef_conjTranspose_mul_self M

private theorem herm_scale {M : Mat n} (h : M.IsHermitian) (w : ℝ) :
    ((w:ℂ) • M).IsHermitian := by
  change _ᴴ = _
  rw [conjTranspose_smul, h.eq]
  simp

def plusQuery (A B : Mat n) (w v : ℝ) := (w:ℂ) • A + (v:ℂ) • B
def minusQuery (A B : Mat n) (w v : ℝ) := (w:ℂ) • A - (v:ℂ) • B

 
theorem biasedQueryPOVM (A B : Mat n) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAA : A*A=1) (hBB : B*B=1) (w v r a b : ℝ)
    (hw : 0≤w) (hv : 0≤v) (hwv : w+v=1) (hr : 0≤r) (hr2 : r^2=w^2+v^2) (hb : 0≤b)
    (h1 : a+b≤1) (h2 : 2*a+2*r*b≤1) (h3 : 3*a+b≤1) (h4 : 4*a≤1) :
    Nonempty (Witness (plusQuery A B w v) (minusQuery A B w v) a b) := by
  have hc : (w:ℂ)=1-(v:ℂ) := by
    have h : w=1-v := by linarith
    rw [h,Complex.ofReal_sub,Complex.ofReal_one]
  apply matrixFrontier _ _ ((herm_scale hA w).add (herm_scale hB v))
    ((herm_scale hA w).sub (herm_scale hB v)) r a b hr hb _ _ _ h1 h2 h3 h4
  · simp only [plusQuery, minusQuery, mul_add, mul_sub, add_mul, sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, hAA, hBB, smul_smul, hr2, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_pow]
    module
  · have eq : (1:Mat n)-plusQuery A B w v * plusQuery A B w v =
        ((w*v:ℝ):ℂ) • ((A-B)*(A-B)) := by
      simp only [plusQuery, mul_add, add_mul, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul,
        hAA, hBB, smul_smul, Complex.ofReal_mul, hc, smul_add, smul_sub]
      module
    simp only [plusQuery] at eq
    rw [eq]
    exact psd_scale (psd_sq (hA.sub hB)) _ (mul_nonneg hw hv)
  · have eq : (1:Mat n)-minusQuery A B w v * minusQuery A B w v =
        ((w*v:ℝ):ℂ) • ((A+B)*(A+B)) := by
      simp only [minusQuery, mul_sub, sub_mul, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hAA, hBB, smul_smul, Complex.ofReal_mul, hc, smul_add, smul_sub]
      module
    simp only [minusQuery] at eq
    rw [eq]
    exact psd_scale (psd_sq (hA.add hB)) _ (mul_nonneg hw hv)

#print axioms biasedQueryPOVM
end FiniteRecords
