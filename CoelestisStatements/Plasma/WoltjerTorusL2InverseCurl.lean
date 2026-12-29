import CoelestisStatements.Plasma.WoltjerTorusL2Reconstruction

/-!
# Bounded inverse curl and magnetic-mode reconstruction on the unit torus (PL-12)

The squared amplitude of the modal Coulomb potential is the squared
magnetic amplitude divided by the squared wavevector length. This follows
from the cross-product norm identity and transversality. Nonzero integer
frequencies on the unit torus have wavevector length at least `2π`, so
square-summable magnetic coefficients imply square-summable potential
coefficients. The strong L² reconstruction theorem then gives a weak curl
potential and the sharp magnetic-energy bound for the reconstructed field.

The real transverse magnetic modes are supplied, with pairwise distinct
frequencies and at most one representative of each opposite pair.
Completeness for an arbitrary zero-mean solenoidal field and other domain
boundary conditions require separate results.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Coelestis.Plasma

local notation "Point" => (Fin 3 → ℝ)
local notation "cellMeasure" => (volume.restrict (Icc (0 : Point) 1))
local notation "asVector" => (WithLp.toLp 2 : Point → EuclideanSpace ℝ (Fin 3))

/-- Inverse curl divides the squared amplitude of a transverse cosine-sine
mode by the squared length of its nonzero wavevector. -/
theorem woltjer_mode_potential_sq_eq
    (k : Point) (p : Point × Point)
    (hk : k ⬝ᵥ k ≠ 0) (ha : k ⬝ᵥ p.1 = 0) (hb : k ⬝ᵥ p.2 = 0) :
    let a := woltjerModePotential k p
    woltjerModeInner a a = woltjerModeInner p p / (k ⬝ᵥ k) := by
  sorry

/-- Square-summable transverse magnetic modes reconstruct a magnetic field,
its weak curl potential and the sharp unit-cell helicity bound. -/
theorem woltjer_torus_l2_reconstruct_of_summable_magnetic_modes
    (m : ℕ → Fin 3 → ℤ) (hInj : Function.Injective m)
    (hOpp : ∀ j l, m j ≠ -m l)
    (coeff : ℕ → Point × Point)
    (hCos : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (coeff j).1 = 0)
    (hSin : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (coeff j).2 = 0)
    (hFieldSq : Summable (fun j => woltjerModeInner (coeff j) (coeff j))) :
    let k := fun j => woltjerWaveVector (m j)
    let a := fun j => woltjerModePotential (k j) (coeff j)
    let Aₙ := fun n => woltjerSynthesis (fun j : Fin n => k j) (fun j => a j)
    let Bₙ := fun n => woltjerSynthesis (fun j : Fin n => k j) (fun j => coeff j)
    ∃ A B : Point → Point,
      ∃ (hA : MemLp (fun x => asVector (A x)) 2 cellMeasure)
        (hB : MemLp (fun x => asVector (B x)) 2 cellMeasure)
        (hAₙ : ∀ n, MemLp (fun x => asVector (Aₙ n x)) 2 cellMeasure)
        (hBₙ : ∀ n, MemLp (fun x => asVector (Bₙ n x)) 2 cellMeasure),
        Tendsto (fun n => (hAₙ n).toLp _) atTop (𝓝 (hA.toLp _)) ∧
        Tendsto (fun n => (hBₙ n).toLp _) atTop (𝓝 (hB.toLp _)) ∧
        (∀ C : Point → Point, ContDiff ℝ 1 C → TorusPeriodic C →
          torusIntegral (fun x => B x ⬝ᵥ C x) =
            torusIntegral (fun x => A x ⬝ᵥ torusCurl C x)) ∧
        (2 * Real.pi) * |torusIntegral (fun x => A x ⬝ᵥ B x)| ≤
          torusIntegral (fun x => B x ⬝ᵥ B x) := by
  sorry

end Coelestis.Plasma
