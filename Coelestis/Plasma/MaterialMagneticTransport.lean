import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul

/-!
# PL-06 · Material conservation of the magnetic Cauchy quantity

Along an ideal-MHD material trajectory, let A be the velocity gradient, θ the
expansion rate, K the inverse deformation gradient, and J the volume Jacobian.
The stretching and compression law B′ = AB − θB, the inverse evolution
K′ = −KA, and J′ = θJ imply (JKB)′ = 0. The material equations are hypotheses.
Their derivation from the spatial MHD equations and flux integration over
moving surfaces are outside this statement.
-/

namespace Coelestis.Plasma

open scoped BigOperators Matrix

/-- The compressible material induction and deformation equations conserve
the pullback of the magnetic field weighted by the volume Jacobian. -/
theorem magnetic_material_cauchy_invariant
    (K A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (B : ℝ → Fin 3 → ℝ) (J θ : ℝ → ℝ)
    (hK : ∀ t i j, HasDerivAt (fun s => K s i j) (-(K t * A t) i j) t)
    (hB : ∀ t j, HasDerivAt (fun s => B s j) ((A t).mulVec (B t) j - θ t * B t j) t)
    (hJ : ∀ t, HasDerivAt J (θ t * J t) t) (s t : ℝ) :
    J t • (K t).mulVec (B t) = J s • (K s).mulVec (B s) := by
  have hPull (t : ℝ) (i : Fin 3) :
      HasDerivAt (fun s => (K s).mulVec (B s) i)
        (-(θ t * (K t).mulVec (B t) i)) t := by
    have hprod := HasDerivAt.sum (u := Finset.univ) fun j _ =>
      (hK t i j).mul (hB t j)
    convert hprod using 1
    · funext u
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
    · change _ = ∑ j, ((-(K t * A t) i j) * B t j +
        K t i j * ((A t).mulVec (B t) j - θ t * B t j))
      simp_rw [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, neg_mul,
        Finset.sum_neg_distrib]
      have hcomm : (∑ j, K t i j * (θ t * B t j)) =
          θ t * (K t).mulVec (B t) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      rw [hcomm]
      change _ = -((K t * A t).mulVec (B t) i) +
        ((K t).mulVec ((A t).mulVec (B t)) i - θ t * (K t).mulVec (B t) i)
      rw [Matrix.mulVec_mulVec]
      ring
  have hWeighted (t : ℝ) (i : Fin 3) :
      HasDerivAt (fun s => J s * (K s).mulVec (B s) i) 0 t := by
    convert (hJ t).mul (hPull t i) using 1
    ring
  ext i
  exact is_const_of_deriv_eq_zero (fun t => (hWeighted t i).differentiableAt)
    (fun t => (hWeighted t i).deriv) t s

end Coelestis.Plasma
