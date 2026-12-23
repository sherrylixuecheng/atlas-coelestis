import Coelestis.Electromagnetism.Reciprocity
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.RealDeriv

/-!
# EL-69 (scoped result for EL-45) · Real phasor power and source work

For real scalar permittivity and permeability, the real divergence of
the complex Poynting vector equals minus the real electric source work.
The Cartesian divergence theorem identifies that work with the signed
outward power on every box. Compact source support then gives an exact
common power on all enclosing boxes. This derives the power balance
from Maxwell's equations for lossless scalar media.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Matrix Set
open scoped BigOperators

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Complex Poynting vector, with the conventional factor of one half omitted. -/
def phasorPoynting (E H : R3 → Fin 3 → ℂ) (x : R3) : Fin 3 → ℂ :=
  E x ⨯₃ (fun j => star (H x j))

/-- Complex conjugation commutes with the phasor curl. -/
lemma phasor_conj_curl (H : R3 → Fin 3 → ℂ) {x : R3}
    (hH : DifferentiableAt ℝ H x) (j : Fin 3) :
    phasorCurl (fun y k => star (H y k)) x j = star (phasorCurl H x j) := by
  have hp (i k : Fin 3) :
      phasorPartial (fun y l => (starRingEnd ℂ) (H y l)) i k x =
        (starRingEnd ℂ) (phasorPartial H i k x) := by
    have h := (Complex.conjCLE.hasFDerivAt.comp x
      (differentiableAt_component hH k).hasFDerivAt).fderiv
    exact congrArg (fun L : R3 →L[ℝ] ℂ => L (EuclideanSpace.single i 1)) h
  fin_cases j <;> simp [phasorCurl, hp, star_sub]

/-- Real phasor Poynting identity at a point of a lossless scalar medium. -/
theorem phasor_poynting_source_balance
    (ω ε μ : ℝ) (E H J : R3 → Fin 3 → ℂ) (x : R3)
    (hE : DifferentiableAt ℝ E x) (hH : DifferentiableAt ℝ H x)
    (hF : phasorCurl E x = (Complex.I * (ω * μ : ℝ)) • H x)
    (hA : phasorCurl H x = -(Complex.I * (ω * ε : ℝ)) • E x + J x) :
    (phasorDiv (phasorPoynting E H) x).re = -(E x ⬝ᵥ (fun j => star (J x j))).re := by
  have hs : DifferentiableAt ℝ (fun y j => star (H y j)) x :=
    differentiableAt_pi.mpr fun j =>
      Complex.conjCLE.differentiableAt.comp x (differentiableAt_component hH j)
  unfold phasorPoynting
  rw [phasorDiv_cross E (fun y j => star (H y j)) hE hs]
  have hc : phasorCurl (fun y j => star (H y j)) x =
      fun j => star (phasorCurl H x j) := funext (phasor_conj_curl H hH)
  rw [hc, hF, hA]
  simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Real Poynting flux through the faces of a box equals the integrated
source work with outward orientation. -/
theorem phasor_poynting_box_balance
    (ω : ℝ) (ε μ : R3 → ℝ) (E H J : R3 → Fin 3 → ℂ) (a b : R3) (hab : a ≤ b)
    (hE : Differentiable ℝ E) (hH : Differentiable ℝ H)
    (hF : ∀ x, phasorCurl E x = (Complex.I * (ω * μ x : ℝ)) • H x)
    (hA : ∀ x, phasorCurl H x = -(Complex.I * (ω * ε x : ℝ)) • E x + J x)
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
  rw [← phasor_poynting_source_balance ω (ε x) (μ x) E H J x (hE x) (hH x) (hF x) (hA x)]
  simp [phasorDiv, phasorPartial, Fin.sum_univ_three, e, S, PiLp.toLp_single]

/-- On a box containing the source support the volume work equals its
whole-space value, independent of the enclosing box. -/
theorem phasor_poynting_source_integral_eq
    (E J : R3 → Fin 3 → ℂ) (a b : R3) (hJ : ∀ x ∉ Icc a b, J x = 0) :
    (∫ x in Icc a b, -(E x ⬝ᵥ (fun j => star (J x j))).re) =
      ∫ x, -(E x ⬝ᵥ (fun j => star (J x j))).re := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp [hJ x hx]

end Coelestis.Electromagnetism
