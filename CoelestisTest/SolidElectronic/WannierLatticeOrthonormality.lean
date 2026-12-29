import Coelestis.SolidElectronic.WannierLatticeOrthonormality

/-! A nonconstant one-orbital Bloch state occupies a single shifted cell. Its neighboring
translates have zero overlap, and the strip convention selects the negative frequency index. -/

set_option autoImplicit false

open AddCircle
open scoped ComplexConjugate

namespace Coelestis.SolidElectronic

private instance : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

private noncomputable abbrev winding (_a _i : Unit) : C(AddCircle (2 * Real.pi), ℂ) := AddCircle.fourier 1

example : HasSum (fun n : ℤ => ∑ i : Unit,
    conj (AddCircle.fourierCoeff (winding () i) (-(n - 0))) *
      AddCircle.fourierCoeff (winding () i) (-(n - 1))) (0 : ℂ) := by
  have hFrame (k : AddCircle (2 * Real.pi)) (a b : Unit) :
      (∑ i, conj (winding a i k) * winding b i k) = (if a = b then 1 else 0 : ℂ) := by
    cases a
    cases b
    rw [Fintype.sum_unique, ite_eq_left rfl]
    change conj (AddCircle.fourier 1 k) * AddCircle.fourier 1 k = _
    rw [← AddCircle.fourier_neg, ← AddCircle.fourier_add]
    norm_num [AddCircle.fourier_zero, -AddCircle.fourier_apply]
  simpa using wannier_lattice_hasSum_inner winding hFrame () () 0 1

example : wannierStripCoeff (fun z => Complex.exp (Complex.I * z)) (-1) = 1 := by
  have hReal (x : ℝ) :
      Complex.exp (Complex.I * x) = (AddCircle.fourier (T := 2 * Real.pi) 1)
        (x : AddCircle (2 * Real.pi)) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [wannier_stripCoeff_eq_circle (AddCircle.fourier 1) _ hReal]
  simpa using congrFun (AddCircle.fourierCoeff_fourier (T := 2 * Real.pi) 1) 1

end Coelestis.SolidElectronic
