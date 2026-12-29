import CoelestisStatements.Plasma.WoltjerTorusCoulombLimit

/-!
# Equality in the periodic Woltjer energy bound (PL-12)

The magnetic field is real, mean-zero, Fourier-solenoidal and Haar L² on
the unit three-torus. The supplied L² potential has the field as its weak
curl. The energy is one half the integrated squared field in units of
permeability one. Equality in the sharp energy bound is equivalent to a
smooth periodic first-shell Fourier representative with curl eigenvalue
(2π) for nonnegative helicity and (-2π) for negative helicity. The proof
takes the signed modal deficits through the nested Galerkin cutoffs. The
zero field is included by allowing an empty first-shell expansion.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Set LerayHopf
open scoped Topology

namespace Coelestis.Plasma

local notation "Point" => (Fin 3 → ℝ)
local notation "Frequency" => (Fin 3 → ℤ)
local notation "cellMeasure" => (volume.restrict (Icc (0 : Point) 1))
local notation "asVector" => (WithLp.toLp 2 : Point → EuclideanSpace ℝ (Fin 3))
local notation "quotientMap" => (fun (x : Point) (i : Fin 3) => (x i : UnitAddCircle))
local notation "CellL2" => (Lp (EuclideanSpace ℝ (Fin 3)) 2 cellMeasure)

/-- Equality holds precisely when the physical field has a smooth first-shell
Fourier representative with the curl sign selected by its helicity. -/
theorem woltjer_torus_l2_equality_iff_first_shell (u : L2VF)
    (hDiv : DivFreeL2 u)
    (hMean : ∀ i, mFourierCoeff3 (L2VF_projComponentC i u) 0 = 0)
    (D : Point → Point) (hD : MemLp (fun x => asVector (D x)) 2 cellMeasure)
    (hWeakCurl : ∀ C : Point → Point, ContDiff ℝ 1 C → TorusPeriodic C →
      torusIntegral (fun x => (fun i => u (quotientMap x) i) ⬝ᵥ C x) =
        torusIntegral (fun x => D x ⬝ᵥ torusCurl C x)) :
    let B : Point → Point := fun x i => u (quotientMap x) i
    let H := torusIntegral (fun x => D x ⬝ᵥ B x)
    let E := torusIntegral (fun x => B x ⬝ᵥ B x)
    let σ := if H < 0 then -(2 * Real.pi) else 2 * Real.pi
    (2 * Real.pi) * |H| ≤ E ∧
      (E = (2 * Real.pi) * |H| ↔
        ∃ (s : Finset Frequency) (p : Frequency → Point × Point),
          (∀ m l, m ∈ s → l ∈ s → m ≠ -l) ∧
          (∀ m ∈ s, woltjerWaveVector m ⬝ᵥ woltjerWaveVector m = (2 * Real.pi) ^ 2) ∧
          let P := woltjerSynthesis (fun m : {m // m ∈ s} => woltjerWaveVector m.1)
            (fun m => p m.1)
          ContDiff ℝ 1 P ∧ TorusPeriodic P ∧ B =ᵐ[cellMeasure] P ∧
            ∀ x, torusCurl P x = σ • P x) := by
  sorry

end Coelestis.Plasma
