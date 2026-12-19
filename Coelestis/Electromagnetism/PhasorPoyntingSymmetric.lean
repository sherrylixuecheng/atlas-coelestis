import Coelestis.Electromagnetism.PhasorPoyntingBalance

/-!
# EL-46 · Real power balance in a symmetric tensor medium

The imaginary parts of the two constitutive quadratic forms vanish for
real symmetric permittivity and permeability tensors, including spatially
varying anisotropic tensors. Maxwell's equations therefore give real
Poynting power equal to minus electric source work. The Cartesian flux
identity applies on any enclosing box.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Matrix Set
open scoped BigOperators

local notation "R3" => EuclideanSpace ℝ (Fin 3)

private theorem symmetric_power_conj_curl (H : R3 → Fin 3 → ℂ) {x : R3}
    (hH : DifferentiableAt ℝ H x) (j : Fin 3) :
    phasorCurl (fun y k => star (H y k)) x j = star (phasorCurl H x j) := by
  have hp (i k : Fin 3) :
      phasorPartial (fun y l => starRingEnd ℂ (H y l)) i k x =
        starRingEnd ℂ (phasorPartial H i k x) := by
    have h := (Complex.conjCLE.hasFDerivAt.comp x
      (differentiableAt_component hH k).hasFDerivAt).fderiv
    exact congrArg (fun L : R3 →L[ℝ] ℂ => L (EuclideanSpace.single i 1)) h
  fin_cases j <;> simp [phasorCurl, hp, star_sub]

private theorem symmetric_constitutive_power
    (ω : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : Mᵀ = M)
    (U : Fin 3 → ℂ) :
    ((fun j => star (U j)) ⬝ᵥ ((Complex.I * ω) • (M.map Complex.ofReal *ᵥ U))).re = 0 ∧
    (U ⬝ᵥ (fun j => star ((-(Complex.I * ω) • (M.map Complex.ofReal *ᵥ U)) j))).re = 0 := by
  have hs (i j : Fin 3) : M j i = M i j :=
    congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) hM
  constructor <;>
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Fin.sum_univ_three, Pi.smul_apply,
      smul_eq_mul, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      hs 0 1, hs 0 2, hs 1 2] <;> ring

/-- Real phasor Poynting identity in symmetric lossless tensor media. -/
theorem phasor_poynting_symmetric_source_balance
    (ω : ℝ) (ε μ : Matrix (Fin 3) (Fin 3) ℝ) (E H J : R3 → Fin 3 → ℂ) (x : R3)
    (hε : εᵀ = ε) (hμ : μᵀ = μ)
    (hE : DifferentiableAt ℝ E x) (hH : DifferentiableAt ℝ H x)
    (hF : phasorCurl E x = (Complex.I * ω) • (μ.map Complex.ofReal *ᵥ H x))
    (hA : phasorCurl H x = -(Complex.I * ω) • (ε.map Complex.ofReal *ᵥ E x) + J x) :
    (phasorDiv (phasorPoynting E H) x).re = -(E x ⬝ᵥ (fun j => star (J x j))).re := by
  have hs : DifferentiableAt ℝ (fun y j => star (H y j)) x :=
    differentiableAt_pi.mpr fun j =>
      Complex.conjCLE.differentiableAt.comp x (differentiableAt_component hH j)
  unfold phasorPoynting
  rw [phasorDiv_cross E (fun y j => star (H y j)) hE hs]
  have hc : phasorCurl (fun y j => star (H y j)) x =
      fun j => star (phasorCurl H x j) := funext (symmetric_power_conj_curl H hH)
  rw [hc, hF, hA]
  have hconj :
      (fun j => star ((-(Complex.I * ω) • (ε.map Complex.ofReal *ᵥ E x) + J x) j)) =
        (fun j => star ((-(Complex.I * ω) • (ε.map Complex.ofReal *ᵥ E x)) j)) +
        (fun j => star (J x j)) := by
    ext j
    simp [star_add]
  rw [hconj, dotProduct_add, Complex.sub_re, Complex.add_re,
    (symmetric_constitutive_power ω μ hμ (H x)).1,
    (symmetric_constitutive_power ω ε hε (E x)).2, zero_add, zero_sub]

/-- Real Poynting flux through the faces of a box equals the integrated
source work with outward orientation. -/
theorem phasor_poynting_symmetric_box_balance
    (ω : ℝ) (ε μ : R3 → Matrix (Fin 3) (Fin 3) ℝ) (E H J : R3 → Fin 3 → ℂ) (a b : R3) (hab : a ≤ b)
    (hε : ∀ x, (ε x)ᵀ = ε x) (hμ : ∀ x, (μ x)ᵀ = μ x)
    (hE : Differentiable ℝ E) (hH : Differentiable ℝ H)
    (hF : ∀ x, phasorCurl E x = (Complex.I * ω) • ((μ x).map Complex.ofReal *ᵥ H x))
    (hA : ∀ x, phasorCurl H x = -(Complex.I * ω) • ((ε x).map Complex.ofReal *ᵥ E x) + J x)
    (hJ : IntegrableOn (fun x => -(E x ⬝ᵥ (fun j => star (J x j))).re) (Icc a b)) :
    (∫ x in Icc a b, -(E x ⬝ᵥ (fun j => star (J x j))).re) =
      ∑ i : Fin 3,
        ((∫ y in Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)),
          (phasorPoynting E H (WithLp.toLp 2 (i.insertNth (b i) y)) i).re) -
        (∫ y in Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)),
          (phasorPoynting E H (WithLp.toLp 2 (i.insertNth (a i) y)) i).re)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let S := phasorPoynting E H
  have hS (i : Fin 3) : Differentiable ℝ (fun x => S x i) := fun x =>
    differentiableAt_component (differentiableAt_cross (hE x)
      (differentiableAt_pi.mpr fun j =>
        Complex.conjCLE.differentiableAt.comp x (differentiableAt_component (hH x) j))) i
  refine integral_divergence_of_hasFDerivAt_off_countable_of_equiv e
    (fun _ _ => Iff.rfl) (PiLp.volume_preserving_ofLp (Fin 3))
    (fun i x => (S x i).re) (fun i x => Complex.reCLM.comp (fderiv ℝ (fun y => S y i) x))
    ∅ countable_empty a b hab (fun i => (Complex.reCLM.continuous.comp (hS i).continuous).continuousOn)
    (fun x _ i => Complex.reCLM.hasFDerivAt.comp x (hS i x).hasFDerivAt) _ ?_ hJ
  intro x
  rw [← phasor_poynting_symmetric_source_balance ω (ε x) (μ x) E H J x (hε x) (hμ x) (hE x) (hH x) (hF x) (hA x)]
  simp [phasorDiv, phasorPartial, Fin.sum_univ_three, e, S, PiLp.toLp_single]

end Coelestis.Electromagnetism
