import Coelestis.ClassicalMechanics.MagneticDarbouxShift

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace Coelestis.ClassicalMechanics

example : ∃ e : (ℝ × ℝ) ≃ (ℝ × ℝ), (∀ z, e z = (z.1, z.2 + z.1)) ∧
    ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm :=
  magnetic_darboux_chart (fun x => x) contDiff_id

example : ((3 : ℝ) + 2) - 2 = 3 := by norm_num

/-! CM-56: a uniform magnetic field. On `E = ℂ ≅ ℝ²` with the real inner product, the symmetric
gauge `A q = (i/2) q`, i.e. `A(q₁, q₂) = (-q₂/2, q₁/2)`, has antisymmetric derivative. For the
position vectors `u₁ = 1`, `v₁ = i` with zero momenta, the canonical pairing vanishes, but the
pulled-back pairing equals the magnetic term `⟪1, A i⟫ - ⟪i, A 1⟫ = -1/2 - 1/2 = -1`. -/

private lemma symGauge_fderiv :
    fderiv ℝ (fun q : ℂ => (Complex.I / 2) • q) 0 =
      (Complex.I / 2) • ContinuousLinearMap.id ℝ ℂ :=
  ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_smul (Complex.I / 2)).fderiv

example :
    ⟪(fderiv ℝ (fun x : ℂ × ℂ => (x.1, x.2 + (Complex.I / 2) • x.1)) ((0 : ℂ), (0 : ℂ))
        ((1 : ℂ), (0 : ℂ))).1,
      (fderiv ℝ (fun x : ℂ × ℂ => (x.1, x.2 + (Complex.I / 2) • x.1)) ((0 : ℂ), (0 : ℂ))
        (Complex.I, (0 : ℂ))).2⟫ -
    ⟪(fderiv ℝ (fun x : ℂ × ℂ => (x.1, x.2 + (Complex.I / 2) • x.1)) ((0 : ℂ), (0 : ℂ))
        (Complex.I, (0 : ℂ))).1,
      (fderiv ℝ (fun x : ℂ × ℂ => (x.1, x.2 + (Complex.I / 2) • x.1)) ((0 : ℂ), (0 : ℂ))
        ((1 : ℂ), (0 : ℂ))).2⟫ = -1 := by
  have h := magnetic_darboux_pullback (fun q : ℂ => (Complex.I / 2) • q) ((0 : ℂ), (0 : ℂ))
    ((1 : ℂ), (0 : ℂ)) (Complex.I, (0 : ℂ))
    ((differentiableAt_id (𝕜 := ℝ)).const_smul (Complex.I / 2))
  simp only at h
  rw [h, symGauge_fderiv]
  simp [Complex.inner, Complex.ext_iff]
  norm_num

end Coelestis.ClassicalMechanics
