import Mathlib

/-!
# PL-12 · Helicity invariance on the periodic unit cube

**Theory.** Woltjer's theorem: in ideal magnetohydrodynamics the magnetic helicity
`H = ∫ A · B`, with `B = curl A`, is invariant in time.

**Setting.** Fields are maps `(Fin 3 → ℝ) → Fin 3 → ℝ` that are `1`-periodic in each Cartesian
coordinate (`TorusPeriodic`), so they are fields on the flat three-torus. Integrals are taken with
Lebesgue measure over the unit cube `[0,1]³` (`torusIntegral`). Coordinate derivatives are
Fréchet derivatives along the basis vectors (`torusPartial`), from which gradient, divergence and
curl are built.

**Results.**
* Integration by parts with no boundary terms: the cube integral of the divergence of a periodic
  `C¹` field vanishes (from Mathlib's divergence theorem on boxes, the opposite faces cancelling
  by periodicity); hence `∫ ∂ᵢ f = 0`, `∫ curl A · C = ∫ A · curl C` and
  `∫ ∇φ · B = −∫ φ div B`.
* `div curl A = 0` for `C²` fields, so a periodic gradient is orthogonal to every periodic curl.
* Gauge invariance: replacing `A` by `A + ∇χ` with `χ` periodic and `C²` leaves `H` unchanged.
* Helicity conservation: suppose `A(t, x)` is jointly `C²` in `(t, x)` and periodic in `x`, and
  `∂ₜA = v × curl A − ∇φ` (the ideal induction equation in uncurled form) with `φ(t, ·)` periodic
  and `C¹`. Then `dH/dt = 0` and `H(t) = H(0)`. No regularity of `v` is needed beyond what the
  equation itself implies.

**Proof sketch.** Differentiate under the integral sign with a uniform bound on a compact
time–space set. Mixed time–space derivatives commute (Schwarz), so `∂ₜ curl A = curl ∂ₜA`, and
curl symmetry gives `dH/dt = 2 ∫ ∂ₜA · B`. Pointwise `(v × B) · B = 0`, and `∫ ∇φ · B = 0` because
`div B = 0`.

**Not covered.** Bounded domains with boundary conditions (`B · n = 0`, gauge terms on the
boundary), multiply connected domains, weak or non-smooth solutions, existence of solutions of
the ideal MHD system, and Taylor relaxation (the minimum-energy linear force-free states).
The velocity and momentum equations play no role here: only the induction equation is assumed.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Set Matrix

/-- Unit periodicity in each Cartesian coordinate: a field on the flat three-torus. -/
def TorusPeriodic {E : Type*} (f : (Fin 3 → ℝ) → E) : Prop :=
  ∀ (i : Fin 3) (x : Fin 3 → ℝ), f (x + Pi.single i 1) = f x

/-- Integral over the unit cube `[0,1]³`, one period cell. -/
noncomputable def torusIntegral (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ x in Icc (0 : Fin 3 → ℝ) 1, f x

/-- Coordinate partial derivative `∂ᵢ f`, the Fréchet derivative along the `i`-th basis vector. -/
noncomputable def torusPartial (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Divergence `∑ᵢ ∂ᵢ Fᵢ`. -/
noncomputable def torusDiv (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, torusPartial i (fun y => F y i) x

/-- **Periodic divergence theorem.** The cube integral of the divergence of a periodic `C¹`
field vanishes. -/
theorem torusIntegral_div_eq_zero (F : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hSmooth : ContDiff ℝ 1 F) (hPer : TorusPeriodic F) :
    torusIntegral (torusDiv F) = 0 := by
  sorry

/-- Gradient `(∂₀φ, ∂₁φ, ∂₂φ)`. -/
noncomputable def torusGrad (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => torusPartial i φ x

/-- Cartesian curl. -/
noncomputable def torusCurl (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![torusPartial 1 (fun y => A y 2) x - torusPartial 2 (fun y => A y 1) x,
    torusPartial 2 (fun y => A y 0) x - torusPartial 0 (fun y => A y 2) x,
    torusPartial 0 (fun y => A y 1) x - torusPartial 1 (fun y => A y 0) x]

/-- Magnetic helicity `∫ A · curl A` over one period cell. -/
noncomputable def torusHelicity (A : (Fin 3 → ℝ) → Fin 3 → ℝ) : ℝ :=
  torusIntegral (fun x => A x ⬝ᵥ torusCurl A x)

/-- Curl is symmetric for the integrated pairing of periodic `C¹` fields. -/
theorem torusIntegral_curl_dot_eq (A C : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hA : ContDiff ℝ 1 A) (hC : ContDiff ℝ 1 C)
    (hAPer : TorusPeriodic A) (hCPer : TorusPeriodic C) :
    torusIntegral (fun x => torusCurl A x ⬝ᵥ C x) =
      torusIntegral (fun x => A x ⬝ᵥ torusCurl C x) := by
  sorry

/-- Integration by parts for the gradient on the periodic cube. -/
theorem torusIntegral_grad_dot_eq (φ : (Fin 3 → ℝ) → ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hB : ContDiff ℝ 1 B)
    (hφPer : TorusPeriodic φ) (hBPer : TorusPeriodic B) :
    torusIntegral (fun x => torusGrad φ x ⬝ᵥ B x) =
      -torusIntegral (fun x => φ x * torusDiv B x) := by
  sorry

/-- The integral of a coordinate derivative of a periodic `C¹` function vanishes. -/
theorem torusIntegral_partial_eq_zero (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f) (hPer : TorusPeriodic f) :
    torusIntegral (torusPartial i f) = 0 := by
  sorry

/-- The divergence of the curl of a `C²` field vanishes. -/
theorem torusDiv_torusCurl (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (hA : ContDiff ℝ 2 A)
    (x : Fin 3 → ℝ) : torusDiv (torusCurl A) x = 0 := by
  sorry

/-- A periodic gradient is orthogonal to the curl of a periodic `C²` potential. -/
theorem torusIntegral_grad_dot_curl_eq_zero (φ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hA : ContDiff ℝ 2 A)
    (hφPer : TorusPeriodic φ) (hAPer : TorusPeriodic A) :
    torusIntegral (fun x => torusGrad φ x ⬝ᵥ torusCurl A x) = 0 := by
  sorry

/-- **Gauge invariance.** Adding a periodic gradient to a periodic `C¹` potential leaves the
helicity unchanged. -/
theorem torusHelicity_gauge (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (χ : (Fin 3 → ℝ) → ℝ)
    (hA : ContDiff ℝ 1 A) (hχ : ContDiff ℝ 2 χ)
    (hAPer : TorusPeriodic A) (hχPer : TorusPeriodic χ) :
    torusHelicity (fun x => A x + torusGrad χ x) = torusHelicity A := by
  sorry

/-- **Woltjer helicity balance.** Under the ideal induction equation in uncurled form
`∂ₜA = v × curl A − ∇φ`, the helicity of a jointly `C²`, spatially periodic potential has zero
time derivative. -/
theorem torusHelicity_hasDerivAt_zero (A v : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (φ : ℝ → (Fin 3 → ℝ) → ℝ)
    (hSmooth : ContDiff ℝ 2 (fun p : ℝ × (Fin 3 → ℝ) => A p.1 p.2))
    (hAPer : ∀ t, TorusPeriodic (A t))
    (hφ : ∀ t, ContDiff ℝ 1 (φ t)) (hφPer : ∀ t, TorusPeriodic (φ t))
    (hInduction : ∀ t x, HasDerivAt (fun s => A s x)
      (v t x ⨯₃ torusCurl (A t) x - torusGrad (φ t) x) t)
    (t : ℝ) :
    HasDerivAt (fun s => torusHelicity (A s)) 0 t := by
  sorry

/-- **Woltjer's theorem (helicity invariance), periodic-cube version.** -/
theorem torusHelicity_conserved (A v : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (φ : ℝ → (Fin 3 → ℝ) → ℝ)
    (hSmooth : ContDiff ℝ 2 (fun p : ℝ × (Fin 3 → ℝ) => A p.1 p.2))
    (hAPer : ∀ t, TorusPeriodic (A t))
    (hφ : ∀ t, ContDiff ℝ 1 (φ t)) (hφPer : ∀ t, TorusPeriodic (φ t))
    (hInduction : ∀ t x, HasDerivAt (fun s => A s x)
      (v t x ⨯₃ torusCurl (A t) x - torusGrad (φ t) x) t)
    (t : ℝ) :
    torusHelicity (A t) = torusHelicity (A 0) := by
  sorry

end Coelestis.Plasma
