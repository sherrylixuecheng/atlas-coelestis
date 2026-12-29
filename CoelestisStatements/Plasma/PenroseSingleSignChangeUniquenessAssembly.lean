import CoelestisStatements.Plasma.PenroseSeparatedPDE

/-!
# PL-13 · Unique growing phase speed for an even single-sign-change quotient

For an even equilibrium derivative of the form `v g(v)`, consider the symmetric
Penrose response of an integrable quotient `g` whose sign obeys
`g(v)(v²-c²) ≤ 0` almost everywhere. A weighted imaginary part of the
response excludes off-axis growing roots. On the imaginary axis the response
times `c²+s²` is nonincreasing in `s > 0`, while the weighted right-hand
side of the dielectric equation is strictly increasing. This gives
uniqueness, and the existing threshold supplies existence. The result also
identifies a unique growing phase speed for the normalized separated PDE
with an integrable velocity profile.

Catalogue id: PL-13. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.Plasma

/-- The pointwise separated Vlasov–Poisson equations with unit potential and
integrable velocity profile. -/
def PenroseIntegrableSeparatedMode (g : ℝ → ℝ) (k : ℝ) (z : ℂ) (f : ℝ → ℂ) : Prop :=
  Integrable f ∧
  (∀ t x v : ℝ,
    deriv (fun s => penrosePlaneWave k z s x * f v) t +
      (v : ℂ) * deriv (fun y => penrosePlaneWave k z t y * f v) x =
      deriv (penrosePlaneWave k z t) x * ((g v : ℂ) * (v : ℂ))) ∧
  (∀ t x : ℝ,
    -deriv (deriv (penrosePlaneWave k z t)) x =
      ∫ v, penrosePlaneWave k z t x * f v)

/-- Every upper-half-plane root of the single-sign-change symmetric
Penrose response is purely imaginary. -/
theorem penrose_single_sign_change_root_on_axis (g : ℝ → ℝ) (hg : Integrable g)
    (c : ℝ) (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0)
    (k : ℝ) (hk : 0 < k) (z : ℂ) (hz : 0 < z.im)
    (hRoot : penroseSymmetricResponse g z = (k : ℂ) ^ 2) : z.re = 0 := by
  sorry

/-- The strict zero-speed threshold characterizes existence of a unique growing root. -/
theorem penrose_single_sign_change_unique_root (g : ℝ → ℝ) (hg : Integrable g)
    (c : ℝ) (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0)
    (k : ℝ) (hk : 0 < k) :
    (∃! z : ℂ, 0 < z.im ∧ penroseSymmetricResponse g z = (k : ℂ) ^ 2) ↔
      k ^ 2 < ∫ v, g v := by
  sorry

/-- The strict threshold characterizes existence of a unique growing phase speed
for the normalized separated PDE. -/
theorem penrose_single_sign_change_unique_separated_speed (g : ℝ → ℝ) (hg : Integrable g)
    (heven : Function.Even g) (c : ℝ)
    (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0) (k : ℝ) (hk : 0 < k) :
    (∃! z : ℂ, 0 < z.im ∧ ∃ f : ℝ → ℂ, PenroseIntegrableSeparatedMode g k z f) ↔
      k ^ 2 < ∫ v, g v := by
  sorry

end Coelestis.Plasma
