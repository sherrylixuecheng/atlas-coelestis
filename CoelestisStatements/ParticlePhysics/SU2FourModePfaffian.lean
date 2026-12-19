import Mathlib

/-!
# PP-14 · Sign change at a simple paired crossing

In the local paired normal form of a real skew fermion operator, the
Pfaffian is the product of one signed coefficient for each skew block.
One coefficient passes through zero with nonzero derivative and the
product of the remaining coefficients is continuous and nonzero.
The Pfaffian changes sign. This is the finite local mechanism in the
spectral-flow argument. Constructing such a normal form for the
continuum Dirac path and identifying crossing parity with a
five-dimensional mod-two index remain outside this result.
-/

section

open Filter Set
open scoped Topology
set_option autoImplicit false
namespace Coelestis.ParticlePhysics

/-- With a fixed block orientation the signed Pfaffian factor reverses
sign at a simple crossing. Multiplication by the derivative times the
noncrossing factor's value records the two relative signs. -/
theorem su2_paired_simple_crossing (cross rest : ℝ → ℝ) (d : ℝ)
    (hzero : cross 0 = 0) (hd : HasDerivAt cross d 0) (hd₀ : d ≠ 0)
    (hrest : ContinuousAt rest 0) (hrest₀ : rest 0 ≠ 0) :
    (∀ᶠ t in 𝓝[<] (0 : ℝ), (cross t * rest t) * (d * rest 0) < 0) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (cross t * rest t) * (d * rest 0)) := by
  sorry

end Coelestis.ParticlePhysics

end

/-!
# PP-14 · Coupled four-mode Pfaffian and signed Schur complement

A real skew matrix of order four has one regular pair coupled to one
potentially crossing pair. Its actual degree-two Pfaffian is the regular
coefficient times the signed Schur complement when the regular block is
invertible. Consequently a transverse zero of that complement changes
the Pfaffian sign even in the presence of coupling. The construction of a
continuum Dirac reduction and the mod-two index theorem remain separate.
-/

set_option autoImplicit false

open Filter Matrix Set
open scoped Topology Matrix

namespace Coelestis.ParticlePhysics

/-- Standard orientation on the four-dimensional skew mode space. -/
noncomputable def su2FourModeMatrix (r a b c d s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, r, a, b; -r, 0, c, d; -a, -c, 0, s; -b, -d, -s, 0]

/-- The Pfaffian polynomial in the standard oriented basis. -/
noncomputable def su2PfaffianFour (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

/-- The four-mode Pfaffian equals the regular coefficient times the signed Schur complement. -/
theorem su2_four_mode_pfaffian_schur (r a b c d s : ℝ) (hr : r ≠ 0) :
    su2PfaffianFour (su2FourModeMatrix r a b c d s) = r * (s - (a * d - b * c) / r) := by
  sorry

/-- A simple crossing of the signed Schur coefficient changes the four-mode Pfaffian sign. -/
theorem su2_coupled_four_mode_crossing (r a b c d s : ℝ → ℝ) (slope : ℝ)
    (hR : ContinuousAt r 0) (hR0 : r 0 ≠ 0) (hSlope : slope ≠ 0)
    (hAt : s 0 - (a 0 * d 0 - b 0 * c 0) / r 0 = 0)
    (hDerivative : HasDerivAt (fun t => s t - (a t * d t - b t * c t) / r t) slope 0) :
    (∀ᶠ t in 𝓝[<] (0 : ℝ), su2PfaffianFour (su2FourModeMatrix (r t)
      (a t) (b t) (c t) (d t) (s t)) * (slope * r 0) < 0) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < su2PfaffianFour (su2FourModeMatrix (r t)
      (a t) (b t) (c t) (d t) (s t)) * (slope * r 0)) := by
  sorry

end Coelestis.ParticlePhysics
