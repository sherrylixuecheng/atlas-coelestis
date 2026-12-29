import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# FL-20 · Reflection, reality, and the doubly periodic vertical coordinate

Changing the sign of selected coordinates on the unit product torus changes
the same signs in the Fourier indices. Complex conjugation conjugates the
coefficient at the opposite index. For physical height `z`, the circle
coordinate is `z / 2`. An odd vertical field vanishes at both plates, and
an even field has zero vertical derivative there when differentiable.
-/

set_option autoImplicit false
open Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate ENNReal

namespace Coelestis.ContinuumMechanics

local notation "Tμ" d => Measure.pi (fun _ : d => AddCircle.haarAddCircle (T := (1 : ℝ)))
local notation "TL²" d => Lp ℂ 2 (Tμ d)

/-- Reflect precisely the coordinates selected by the mask. The same map acts
on torus points and on their Fourier indices. -/
def rayleighTorusReflect {d G : Type*} [Neg G] (mask : d → Bool) (x : d → G) : d → G :=
  fun i => if mask i then -x i else x i

/-- Restriction to a physical vertical line, with the doubled vertical period normalized to one. -/
noncomputable def rayleighTorusVerticalLine (x : UnitAddTorus (Fin 3)) (z : ℝ) :
    UnitAddTorus (Fin 3) :=
  Function.update x 2 ((z / 2 : ℝ) : UnitAddCircle)

/-- A Fourier monomial reflected in space is the monomial with reflected index. -/
theorem rayleigh_mFourier_reflect {d : Type*} [Fintype d]
    (mask : d → Bool) (j : d → ℤ) (x : UnitAddTorus d) :
    mFourier j (rayleighTorusReflect mask x) = mFourier (rayleighTorusReflect mask j) x := by
  sorry

/-- Reflecting an L² function reflects its Fourier coefficients. -/
theorem rayleigh_mFourierBasis_reflect {d : Type*} [Fintype d]
    (mask : d → Bool) (f g : TL² d)
    (h : (g : UnitAddTorus d → ℂ) =ᵐ[Tμ d] fun x => f (rayleighTorusReflect mask x))
    (j : d → ℤ) :
    mFourierBasis.repr g j = mFourierBasis.repr f (rayleighTorusReflect mask j) := by
  sorry

/-- Conjugating an L² field conjugates the coefficient at the opposite index. -/
theorem rayleigh_mFourierBasis_conj {d : Type*} [Fintype d] (f g : TL² d)
    (h : (g : UnitAddTorus d → ℂ) =ᵐ[Tμ d] fun x => conj (f x))
    (j : d → ℤ) :
    mFourierBasis.repr g j = conj (mFourierBasis.repr f (-j)) := by
  sorry

/-- Coefficient parity is equivalent to spatial parity in L². In particular
the choices `c = 1` and `c = -1` give even and odd fields. -/
theorem rayleigh_mFourierBasis_parity_iff {d : Type*} [Fintype d]
    (mask : d → Bool) (f : TL² d) (c : ℂ) :
    (∀ j : d → ℤ, mFourierBasis.repr f (rayleighTorusReflect mask j) =
      c * mFourierBasis.repr f j) ↔
    (∀ᵐ x ∂Tμ d, f (rayleighTorusReflect mask x) = c * f x) := by
  sorry

/-- Hermitian coefficients characterize a real L² field. -/
theorem rayleigh_mFourierBasis_reality_iff {d : Type*} [Fintype d] (f : TL² d) :
    (∀ j : d → ℤ, mFourierBasis.repr f (-j) = conj (mFourierBasis.repr f j)) ↔
    (∀ᵐ x ∂Tμ d, (f x).im = 0) := by
  sorry

/-- Odd vertical parity gives zero physical values on both plates. -/
theorem rayleigh_torus_odd_plate_trace (f : UnitAddTorus (Fin 3) → ℂ)
    (h : ∀ x, f (rayleighTorusReflect (fun i => decide (i = 2)) x) = -f x)
    (x : UnitAddTorus (Fin 3)) :
    f (rayleighTorusVerticalLine x 0) = 0 ∧ f (rayleighTorusVerticalLine x 1) = 0 := by
  sorry

/-- Even vertical parity gives free slip at both plates for a differentiable
physical vertical profile. -/
theorem rayleigh_torus_even_plate_derivative (f : UnitAddTorus (Fin 3) → ℂ)
    (h : ∀ x, f (rayleighTorusReflect (fun i => decide (i = 2)) x) = f x)
    (x : UnitAddTorus (Fin 3))
    (h0 : DifferentiableAt ℝ (fun z => f (rayleighTorusVerticalLine x z)) 0)
    (h1 : DifferentiableAt ℝ (fun z => f (rayleighTorusVerticalLine x z)) 1) :
    deriv (fun z => f (rayleighTorusVerticalLine x z)) 0 = 0 ∧
    deriv (fun z => f (rayleighTorusVerticalLine x z)) 1 = 0 := by
  sorry

/-- Coefficient parity of a continuous field holds pointwise on the torus. -/
theorem rayleigh_mFourier_continuous_parity {d : Type*} [Fintype d]
    (mask : d → Bool) (f : C(UnitAddTorus d, ℂ)) (c : ℂ)
    (h : ∀ j : d → ℤ, mFourierCoeff f (rayleighTorusReflect mask j) = c * mFourierCoeff f j) :
    ∀ x, f (rayleighTorusReflect mask x) = c * f x := by
  sorry

/-- Hermitian Fourier coefficients of a continuous field give real values
everywhere, including on both plates. -/
theorem rayleigh_mFourier_continuous_reality {d : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ))
    (h : ∀ j : d → ℤ, mFourierCoeff f (-j) = conj (mFourierCoeff f j)) :
    ∀ x, (f x).im = 0 := by
  sorry

/-- Reflection, conjugation and sign changes propagate under the active
two-amplitude evolution when the real multipliers and active indices have
the corresponding symmetry. The linear map acts on both amplitudes, so
odd reflection takes the map `-id` and reality takes complex conjugation. -/
theorem rayleigh_benard_modal_symmetry_transport {ι : Type*}
    (R : ι → ι) (S : ℂ →L[ℝ] ℂ) (active : ι → Prop)
    (a b c d : ι → ℝ) (A B : ι → ℝ → ℂ)
    (hActive : ∀ j, active j ↔ active (R j))
    (hRate : ∀ j, a (R j) = a j ∧ b (R j) = b j ∧ c (R j) = c j ∧ d (R j) = d j)
    (hInit : ∀ j, A (R j) 0 = S (A j 0) ∧ B (R j) 0 = S (B j 0))
    (hODE : ∀ j, active j → ∀ t,
      HasDerivAt (A j) (a j • A j t + b j • B j t) t ∧
      HasDerivAt (B j) (c j • A j t + d j • B j t) t)
    (hZero : ∀ j, ¬active j → ∀ t ≥ 0, A j t = 0 ∧ B j t = 0) :
    ∀ j t, 0 ≤ t → A (R j) t = S (A j t) ∧ B (R j) t = S (B j t) := by
  sorry

end Coelestis.ContinuumMechanics
