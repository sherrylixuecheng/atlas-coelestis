import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Flux multiplicity in the torus Landau Fourier model (QA-19 supplement)

On a rectangular torus with (N) flux quanta, translation by the horizontal
period shifts the Landau-gauge oscillator center by (N) Fourier labels.
In a fixed oscillator level the untwisted coefficient matching condition
is therefore (a_{j+N}=a_j). The vector space of these coefficients is
linearly equivalent to complex functions on the (N) residues and has
dimension (N). Convergence of the periodized modes and their realization
as all eigenfunctions of the self-adjoint magnetic Hamiltonian remain open.
-/

namespace Coelestis.AdvancedQuantum

set_option autoImplicit false


/-- Period-matching coefficient space in a fixed Landau oscillator level. -/
def landauTorusCoefficients (N : ℕ) : Submodule ℂ (ℤ → ℂ) where
  carrier := {a | Function.Periodic a (N : ℤ)}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro a b ha hb j
    change a (j + (N : ℤ)) + b (j + (N : ℤ)) = a j + b j
    rw [ha j, hb j]
  smul_mem' := by
    intro c a ha j
    change c • a (j + (N : ℤ)) = c • a j
    rw [ha j]

/-- The oscillator centers move by exactly one horizontal circumference
when the mode label is shifted by the number of flux quanta. -/
theorem landau_torus_center_shift (N : ℕ) (j : ℤ) (κ Lx Ly : ℝ)
    (hNonzero : κ * Ly ≠ 0) (hFlux : (κ * Ly) * Lx = 2 * Real.pi * N) :
    2 * Real.pi * ((j : ℝ) + N) / (κ * Ly) =
      2 * Real.pi * (j : ℝ) / (κ * Ly) + Lx := by
  have hShift : 2 * Real.pi * (N : ℝ) / (κ * Ly) = Lx := by
    apply (div_eq_iff hNonzero).mpr
    simpa only [mul_comm Lx] using hFlux.symm
  rw [mul_add, add_div, hShift]

/-- Mode matching identifies the coefficient space with functions on flux residues. -/
noncomputable def landauTorusResidueEquiv (N : ℕ) :
    landauTorusCoefficients N ≃ₗ[ℂ] (ZMod N → ℂ) :=
  let pull : (ZMod N → ℂ) →ₗ[ℂ] landauTorusCoefficients N :=
    { toFun := fun a => ⟨fun j => a j, fun j => by
        change a ((j + (N : ℤ) : ℤ) : ZMod N) = a j
        simp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hInjective : Function.Injective pull := by
    intro a b h
    funext z
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective z
    exact congrArg (fun u : landauTorusCoefficients N => u.val j) h
  have hSurjective : Function.Surjective pull := by
    intro a
    let coeff : ZMod N → ℂ := fun z => a.val (ZMod.intCast_surjective z).choose
    refine ⟨coeff, Subtype.ext (funext fun j => ?_)⟩
    let k : ℤ := (ZMod.intCast_surjective (j : ZMod N)).choose
    have hk : (j : ZMod N) = (k : ZMod N) :=
      (ZMod.intCast_surjective (j : ZMod N)).choose_spec.symm
    obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub j k N).mp hk
    have hkEq : k = j + s * (N : ℤ) := by linarith
    change a.val k = a.val j
    have hPeriodic : Function.Periodic a.val (N : ℤ) := a.property
    rw [hkEq]
    exact (hPeriodic.int_mul s) j
  (LinearEquiv.ofBijective pull ⟨hInjective, hSurjective⟩).symm

/-- A Landau level in the torus Fourier matching model has one coefficient
per flux quantum. -/
theorem landau_torus_flux_multiplicity (N : ℕ) [NeZero N] :
    Module.finrank ℂ (landauTorusCoefficients N) = N := by
  rw [(landauTorusResidueEquiv N).finrank_eq, Module.finrank_pi, ZMod.card]
end Coelestis.AdvancedQuantum
