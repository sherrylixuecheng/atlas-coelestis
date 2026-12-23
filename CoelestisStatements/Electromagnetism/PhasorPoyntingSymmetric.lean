import CoelestisStatements.Electromagnetism.PhasorPoyntingBalance

/-!
# EL-68 (scoped result for EL-45) · Real power balance in a symmetric tensor medium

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
  sorry

private theorem symmetric_constitutive_power
    (ω : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : Mᵀ = M)
    (U : Fin 3 → ℂ) :
    ((fun j => star (U j)) ⬝ᵥ ((Complex.I * ω) • (M.map Complex.ofReal *ᵥ U))).re = 0 ∧
    (U ⬝ᵥ (fun j => star ((-(Complex.I * ω) • (M.map Complex.ofReal *ᵥ U)) j))).re = 0 := by
  sorry

/-- Real phasor Poynting identity in symmetric lossless tensor media. -/
theorem phasor_poynting_symmetric_source_balance
    (ω : ℝ) (ε μ : Matrix (Fin 3) (Fin 3) ℝ) (E H J : R3 → Fin 3 → ℂ) (x : R3)
    (hε : εᵀ = ε) (hμ : μᵀ = μ)
    (hE : DifferentiableAt ℝ E x) (hH : DifferentiableAt ℝ H x)
    (hF : phasorCurl E x = (Complex.I * ω) • (μ.map Complex.ofReal *ᵥ H x))
    (hA : phasorCurl H x = -(Complex.I * ω) • (ε.map Complex.ofReal *ᵥ E x) + J x) :
    (phasorDiv (phasorPoynting E H) x).re = -(E x ⬝ᵥ (fun j => star (J x j))).re := by
  sorry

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
  sorry

end Coelestis.Electromagnetism
