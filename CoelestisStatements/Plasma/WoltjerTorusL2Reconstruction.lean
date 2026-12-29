import CoelestisStatements.Plasma.WoltjerTorusL2Limit

/-!
# Reconstruction of periodic magnetic fields and Coulomb potentials in L² (PL-12)

Real transverse magnetic modes are indexed by distinct nonzero integer frequencies
with at most one frequency from each opposite pair. The magnetic coefficients and
the corresponding modal Coulomb-potential coefficients have summable squared
amplitudes. Finite Parseval and Hilbert-space completeness give strong L²
limits of the magnetic and potential cutoffs. The weak curl equation passes
to the limits by periodic integration by parts. The fixed-helicity energy
bound then follows from the strong-limit inequality.

The data specify a sequence of modes. Arbitrary solenoidal input fields,
boundary conditions on other domains, and dynamical relaxation are separate.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Coelestis.Plasma

local notation "Point" => (Fin 3 → ℝ)
local notation "cellMeasure" => (volume.restrict (Icc (0 : Point) 1))
local notation "asVector" => (WithLp.toLp 2 : Point → EuclideanSpace ℝ (Fin 3))

/-- Square-summable transverse modes and modal potentials reconstruct a magnetic
field, its weak curl potential and the sharp unit-cell helicity bound. -/
theorem woltjer_torus_l2_reconstruct
    (m : ℕ → Fin 3 → ℤ) (hInj : Function.Injective m)
    (hOpp : ∀ j l, m j ≠ -m l)
    (coeff : ℕ → Point × Point)
    (hCos : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (coeff j).1 = 0)
    (hSin : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (coeff j).2 = 0)
    (hFieldSq : Summable (fun j => woltjerModeInner (coeff j) (coeff j)))
    (hPotentialSq : Summable (fun j =>
      let a := woltjerModePotential (woltjerWaveVector (m j)) (coeff j)
      woltjerModeInner a a)) :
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
