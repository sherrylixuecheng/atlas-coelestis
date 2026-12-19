import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# EA-14 · Spherical Eshelby inclusion with dilatational eigenstrain

In the radial reduction of the three-dimensional, homogeneous isotropic
elastic transmission problem, write the interior displacement as `A r` and
the decaying exterior displacement as `A R³/r²` for sphere radius `R > 0`.
The radial and tangential strains are `u'` and `u/r`. The isotropic bulk and
shear moduli are `K, G > 0`, and the inclusion has dilatational eigenstrain
`e⋆ I`. The constructed solution satisfies radial equilibrium on both sides
and matches displacement and normal traction at the interface. Its interior
strain is uniform with coefficient `A = 3K e⋆/(3K + 4G)`.
The general ellipsoid, shear eigenstrains, the full weak transmission problem
and uniqueness beyond the displayed radial solution are outside scope.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

/-- Common radial and tangential strain in the spherical inclusion. -/
noncomputable def eshelbyDilatationFactor (K G e : ℝ) : ℝ := 3 * K * e / (3 * K + 4 * G)

/-- Radial stress from the radial displacement and an isotropic eigenstrain. -/
noncomputable def eshelbyRadialStress (K G e : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  K * (deriv u r + 2 * (u r / r) - 3 * e) + 4 * G / 3 * (deriv u r - u r / r)

/-- Tangential stress from the radial displacement and an isotropic eigenstrain. -/
noncomputable def eshelbyTangentialStress (K G e : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  K * (deriv u r + 2 * (u r / r) - 3 * e) - 2 * G / 3 * (deriv u r - u r / r)

/-- The explicit spherical dilatation solves the radial transmission equations. -/
theorem eshelby_spherical_dilatation (K G e R : ℝ) (hK : 0 < K) (hG : 0 < G)
    (hR : 0 < R) :
    let A := eshelbyDilatationFactor K G e
    let uIn := fun r : ℝ => A * r
    let uOut := fun r : ℝ => A * R ^ 3 / r ^ 2
    let rrIn := eshelbyRadialStress K G e uIn
    let ttIn := eshelbyTangentialStress K G e uIn
    let rrOut := eshelbyRadialStress K G 0 uOut
    let ttOut := eshelbyTangentialStress K G 0 uOut
    uIn R = uOut R ∧ rrIn R = rrOut R ∧
      (∀ r, 0 < r → r < R → deriv uIn r = A ∧ uIn r / r = A ∧
        deriv rrIn r + 2 / r * (rrIn r - ttIn r) = 0) ∧
      (∀ r, R < r → deriv rrOut r + 2 / r * (rrOut r - ttOut r) = 0) := by
  dsimp only
  let A := eshelbyDilatationFactor K G e
  let B := A * R ^ 3
  have hin (r : ℝ) (hr : r ≠ 0) :
      eshelbyRadialStress K G e (fun s => A * s) r = 3 * K * (A - e) ∧
      eshelbyTangentialStress K G e (fun s => A * s) r = 3 * K * (A - e) := by
    have hd : deriv (fun s => A * s) r = A := deriv_const_mul_id A
    have hu : A * r / r = A := mul_div_cancel_right₀ _ hr
    constructor <;> simp only [eshelbyRadialStress, eshelbyTangentialStress, hd, hu] <;> ring
  have hout (r : ℝ) (hr : r ≠ 0) :
      eshelbyRadialStress K G 0 (fun s => B / s ^ 2) r = -4 * G * B / r ^ 3 ∧
      eshelbyTangentialStress K G 0 (fun s => B / s ^ 2) r = 2 * G * B / r ^ 3 := by
    have hd : deriv (fun s => B / s ^ 2) r = -(2 * B) / r ^ 3 := by
      have h := ((hasDerivAt_const r B).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr)).deriv
      change deriv (fun s : ℝ => B / s ^ 2) r = _ at h
      simp only [Pi.pow_apply, id_eq] at h
      rw [h]
      field_simp
      ring
    constructor <;> simp only [eshelbyRadialStress, eshelbyTangentialStress, hd] <;>
      field_simp <;> ring
  change A * R = B / R ^ 2 ∧
    eshelbyRadialStress K G e (fun s => A * s) R =
      eshelbyRadialStress K G 0 (fun s => B / s ^ 2) R ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [B]
    field_simp
  · rw [(hin R hR.ne').1, (hout R hR.ne').1]
    have hsum : 0 < 3 * K + 4 * G := by positivity
    dsimp [B, A, eshelbyDilatationFactor]
    field_simp
    ring
  · intro r hr _
    change deriv (fun s => A * s) r = A ∧ A * r / r = A ∧
      deriv (eshelbyRadialStress K G e (fun s => A * s)) r + 2 / r *
        (eshelbyRadialStress K G e (fun s => A * s) r -
          eshelbyTangentialStress K G e (fun s => A * s) r) = 0
    have hnear : eshelbyRadialStress K G e (fun s => A * s) =ᶠ[nhds r]
        fun _ => 3 * K * (A - e) :=
      (eventually_ne_nhds hr.ne').mono fun s hs => (hin s hs).1
    rw [hnear.deriv_eq, (hin r hr.ne').1, (hin r hr.ne').2]
    simp [deriv_const_mul_id, mul_div_cancel_right₀ _ hr.ne']
  · intro r hr
    have hr₀ : 0 < r := hR.trans hr
    change deriv (eshelbyRadialStress K G 0 (fun s => B / s ^ 2)) r + 2 / r *
        (eshelbyRadialStress K G 0 (fun s => B / s ^ 2) r -
          eshelbyTangentialStress K G 0 (fun s => B / s ^ 2) r) = 0
    have hnear : eshelbyRadialStress K G 0 (fun s => B / s ^ 2) =ᶠ[nhds r]
        fun s => -4 * G * B / s ^ 3 :=
      (eventually_ne_nhds hr₀.ne').mono fun s hs => (hout s hs).1
    have hd := ((hasDerivAt_const r (-4 * G * B)).div ((hasDerivAt_id r).pow 3)
      (pow_ne_zero _ hr₀.ne')).deriv
    change deriv (fun s : ℝ => -4 * G * B / s ^ 3) r = _ at hd
    simp only [Pi.pow_apply, id_eq] at hd
    rw [hnear.deriv_eq, (hout r hr₀.ne').1, (hout r hr₀.ne').2, hd]
    field_simp
    ring

end Coelestis.Elasticity
