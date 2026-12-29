import Physlib.QuantumMechanics.Hydrogen.LaplaceRungeLenzVector
import PhyslibAlpha.QuantumMechanics.Hydrogen.Eigenfunctions
import Mathlib.Tactic

/-!
# Runge–Lenz action on the actual hydrogen second shell (AM-03)

The position-dependent calculation uses the three-dimensional Coulomb
differential expression on the punctured space. The native regularized
operator is identified in its pointwise limit on Schwartz inputs. The
physical second-shell orbitals are treated as off-origin germs, and the
finite-dimensional conclusion concerns their explicit complex span.
-/

set_option autoImplicit false

open Filter QuantumMechanics Constants
open scoped Space Topology

namespace Coelestis.AMOPhysics

/-- Inverse Bohr radius for an attractive Coulomb atom. -/
noncomputable def hydrogenShellAlpha (H : HydrogenAtom 3) : ℝ :=
  H.m * H.k / (ℏ : ℝ) ^ 2

/-- Cartesian second-shell 2s and 2p orbitals in a common relative normalization. -/
noncomputable def hydrogenSecondS (H : HydrogenAtom 3) (x : Space 3) : ℝ :=
  (2 - hydrogenShellAlpha H * ‖x‖) * Real.exp (-hydrogenShellAlpha H * ‖x‖ / 2)

noncomputable def hydrogenSecondP (H : HydrogenAtom 3) (j : Fin 3) (x : Space 3) : ℝ :=
  hydrogenShellAlpha H * x j * Real.exp (-hydrogenShellAlpha H * ‖x‖ / 2)

/-- The pointwise differential expression obtained from the symmetrized native
Runge–Lenz component by setting the regulator to zero off the origin. -/
noncomputable def hydrogenRungeLenzDifferential (H : HydrogenAtom 3) (i : Fin 3)
    (ψ : Space 3 → ℂ) (x : Space 3) : ℂ :=
  (ℏ : ℝ) ^ 2 • ((-x i) • (∑ j : Fin 3, ∂[j] (∂[j] ψ) x) +
    (∑ j : Fin 3, x j • ∂[j] (∂[i] ψ) x) + ∂[i] ψ x) -
    (H.m * H.k * (x i / ‖x‖)) • ψ x

/-- A complex linear combination of the four physical orbitals. -/
noncomputable def hydrogenSecondShellFunction (H : HydrogenAtom 3)
    (c : ℂ × (Fin 3 → ℂ)) (x : Space 3) : ℂ :=
  (hydrogenSecondS H x) • c.1 + ∑ j : Fin 3, (hydrogenSecondP H j x) • c.2 j

/-- On the coefficient space, the normalized component exchanges the s orbital
with the selected Cartesian p orbital. -/
def hydrogenSecondShellSwap (i : Fin 3) (c : ℂ × (Fin 3 → ℂ)) :
    ℂ × (Fin 3 → ℂ) :=
  (c.2 i, fun j => if j = i then c.1 else 0)

/-- A combination restricted to the punctured space. -/
noncomputable def hydrogenSecondShellMap (H : HydrogenAtom 3)
    (c : ℂ × (Fin 3 → ℂ)) (x : {x : Space 3 // x ≠ 0}) : ℂ :=
  hydrogenSecondShellFunction H c x.val

/-- The four spanning orbitals, with 2s first and the Cartesian 2p components after it. -/
noncomputable def hydrogenSecondShellOrbitals (H : HydrogenAtom 3) :
    Fin 4 → ({x : Space 3 // x ≠ 0} → ℂ) :=
  Fin.cases (fun x => hydrogenSecondS H x.val) (fun i x => hydrogenSecondP H i x.val)

/-- The actual span of off-origin wavefunctions. -/
noncomputable def hydrogenSecondShell (H : HydrogenAtom 3) :
    Submodule ℂ ({x : Space 3 // x ≠ 0} → ℂ) :=
  Submodule.span ℂ (Set.range (hydrogenSecondShellOrbitals H))

/-- On a Schwartz input the native regularized Runge–Lenz component converges
to the differential expression at every off-origin point. -/
theorem hydrogen_runge_lenz_schwartz_limit (H : HydrogenAtom 3) (i : Fin 3)
    (ψ : SchwartzMap (Space 3) ℂ) {x : Space 3} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝˣ => H.lrlOperator ε i ψ x)
      nhdsZeroUnits (𝓝 (hydrogenRungeLenzDifferential H i ψ x)) := by
  sorry

/-- These are the native n = 2 bound-state profiles, with the p functions
rescaled by the inverse Bohr radius. -/
theorem hydrogen_second_shell_native_orbitals (H : HydrogenAtom 3) (hk : 0 < H.k) :
    hydrogenSecondS H = PhyslibAlpha.Hydrogen.boundState H 1 0 (fun _ => 1) ∧
      ∀ j : Fin 3, hydrogenSecondP H j = fun x =>
        hydrogenShellAlpha H * PhyslibAlpha.Hydrogen.boundState H 0 1 (fun y => y j) x := by
  sorry

/-- On the actual orbitals the physical differential expression induces the
normalized exchange 2 Aᵢ/(mk) between 2s and the selected 2p orbital. -/
theorem hydrogen_runge_lenz_second_shell_action (H : HydrogenAtom 3) (i : Fin 3)
    (c : ℂ × (Fin 3 → ℂ)) {x : Space 3} (hx : x ≠ 0) :
    hydrogenRungeLenzDifferential H i (hydrogenSecondShellFunction H c) x =
      (H.m * H.k / 2) • hydrogenSecondShellFunction H (hydrogenSecondShellSwap i c) x := by
  sorry

/-- The physical combinations are linearly independent and their complex span
has dimension four. -/
theorem hydrogen_second_shell_dimension (H : HydrogenAtom 3) (hk : 0 < H.k) :
    Function.Injective (hydrogenSecondShellMap H) ∧
      Module.finrank ℂ (hydrogenSecondShell H) = 4 := by
  sorry

/-- A nonzero subspace of the actual shell stable under all induced
Runge–Lenz components is the whole shell. Stability is expressed using the
off-origin differential action proved above. -/
theorem hydrogen_second_shell_irreducible (H : HydrogenAtom 3) (hk : 0 < H.k)
    (W : Submodule ℂ ({x : Space 3 // x ≠ 0} → ℂ)) (hW : W ≤ hydrogenSecondShell H)
    (h₀ : W ≠ ⊥)
    (hInvariant : ∀ (i : Fin 3) (c : ℂ × (Fin 3 → ℂ)), hydrogenSecondShellMap H c ∈ W →
      (fun x : {x : Space 3 // x ≠ 0} =>
        hydrogenRungeLenzDifferential H i (hydrogenSecondShellFunction H c) x.val) ∈ W) :
    W = hydrogenSecondShell H := by
  sorry

end Coelestis.AMOPhysics
