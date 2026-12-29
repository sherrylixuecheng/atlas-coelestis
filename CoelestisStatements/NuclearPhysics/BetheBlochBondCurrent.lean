import CoelestisStatements.NuclearPhysics.BetheBlochOrientationAverage
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# NP-20 · Microscopic finite-coordinate current and transverse dipole response

In a finite configuration basis the Hamiltonian matrix element `H a b` couples two
configurations. Each electron contributes its displacement along a straight bond from
configuration `a` to `b`, with the Fourier phase integrated along that bond. `X` denotes
position projected onto the momentum direction, `Y` onto the current probe direction.
The Fourier convention is `exp(+i s X)` with `s = |q|/ħ`. Thus `i s J_parallel`
is the positive-frequency Heisenberg derivative of the number density. Charge factors
are external to this number current. A Hermitian `H` and its eigenvector equation link
the configuration matrices to the same energy-state basis as the longitudinal response.

At zero wave number the component current is `i[H,D]/ħ`. Its transition matrix element
uses the same Cartesian dipole `D` and the excitation gap. In an isotropic ensemble
a single polarization, selected by the transverse projectile velocity, gives the
orientation-averaged strength; the squared norm of the full two-component transverse
current would have a different factor. In the leading small-recoil Coulomb-gauge Born
model the squared propagator and `|v_perp|²/c⁴` combine with this strength to give the
existing transverse kernel after `t = Qmin/Q`. The supplied Born prefactor and neglect
of recoil corrections are the conventions of Ahlen, Sec. III.C, Eqs. III.12–14
(<https://escholarship.org/uc/item/88j8m6qz>). The choice of straight bonds is explicit.
No claim is made here about a continuum current, magnetic spin terms, finite-momentum
accuracy of the transverse dipole approximation, or hard-transfer matching.

Catalogue id: NP-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Matrix MeasureTheory Filter
open scoped BigOperators Interval Topology RealInnerProductSpace

/-- Fourier phase averaged along the straight bond between the projected coordinates. -/
noncomputable def betheBondPhase (s a b : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, Complex.exp (Complex.I * ((s * (a + t * (b - a)) : ℝ) : ℂ))

/-- Number-current matrix. The wave vector probes `X`; the component measured is along `Y`. -/
noncomputable def betheBondCurrent {κ σ : Type*} [Fintype κ]
    (H : Matrix σ σ ℂ) (X Y : κ → σ → ℝ) (ħ s : ℝ) : Matrix σ σ ℂ :=
  fun a b => Complex.I / (ħ : ℂ) * H a b *
    ∑ k, ((Y k b - Y k a : ℝ) : ℂ) * betheBondPhase s (X k a) (X k b)

/-- A configuration-basis observable between supplied energy eigenvectors. -/
noncomputable def betheCoordinateTransition {ι σ : Type*} [Fintype σ]
    (basis : Matrix σ ι ℂ) (O : Matrix σ σ ℂ) : Matrix ι ι ℂ :=
  basisᴴ * O * basis

/-- The longitudinal straight-bond current obeys exact transition continuity with the
plane-wave density, for every wave number including zero. -/
theorem bethe_bond_current_continuity {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (X : κ → σ → ℝ) (e : ι → ℝ)
    (n g : ι) (ħ s : ℝ) (hH : H.IsHermitian)
    (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ))) :
    Complex.I * (s : ℂ) * betheCoordinateTransition basis (betheBondCurrent H X X ħ s) n g =
      (Complex.I / (ħ : ℂ)) * ((e n : ℂ) - (e g : ℂ)) * betheCoordinateDensity basis X n g s := by
  sorry

/-- At zero wave number the bond current is the Heisenberg position derivative. -/
theorem bethe_bond_current_zero_eq_commutator {κ σ : Type*}
    [Fintype κ] [Fintype σ] [DecidableEq σ]
    (H : Matrix σ σ ℂ) (X Y : κ → σ → ℝ) (ħ : ℝ) :
    let D := diagonal (fun a => ∑ k, (Y k a : ℂ))
    betheBondCurrent H X Y ħ 0 = (Complex.I / (ħ : ℂ)) • (H * D - D * H) := by
  sorry

/-- The zero-wave-number transition current is the excitation frequency times the
same projected dipole element, with the factor i from the Fourier convention. -/
theorem bethe_bond_current_zero_transition {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (X Y : κ → σ → ℝ) (e : ι → ℝ)
    (n g : ι) (ħ : ℝ) (hH : H.IsHermitian)
    (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ))) :
    betheCoordinateTransition basis (betheBondCurrent H X Y ħ 0) n g =
      (Complex.I / (ħ : ℂ)) * ((e n : ℂ) - (e g : ℂ)) *
        (∑ k, betheCoordinatePosition basis (Y k)) n g := by
  sorry

/-- The isotropic square of one current component per electron is ΔE/(2m) times
the same per-electron oscillator strength used in the orientation-averaged dipole model. -/
theorem bethe_isotropic_dipole_current_strength {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (X : κ → σ → ℝ)
    (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (e : ι → ℝ) (n g : ι) (mass ħ : ℝ)
    (hMass : mass ≠ 0) (hH : H.IsHermitian)
    (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ))) :
    let Y := fun (u : BetheDirection) k a => betheProjectedPosition u (x k a)
    betheSphereMean (fun u =>
      Complex.normSq (betheCoordinateTransition basis (betheBondCurrent H X (Y u) ħ 0) n g) /
        (Fintype.card κ : ℝ)) =
      (e n - e g) / (2 * mass) *
        ((∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength mass ħ e
          (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) /
          3 / (Fintype.card κ : ℝ)) := by
  sorry

/-- The isotropic finite-wave-number current response tends to the same one-polarization
dipole strength. The sphere integral passes to the limit on a compact wave-number interval. -/
theorem bethe_isotropic_current_tendsto_dipole {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (X : κ → σ → ℝ)
    (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (e : ι → ℝ) (n g : ι) (mass ħ : ℝ)
    (hMass : mass ≠ 0) (hH : H.IsHermitian)
    (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ))) :
    let Y := fun (u : BetheDirection) k a => betheProjectedPosition u (x k a)
    Tendsto (fun s => betheSphereMean (fun u =>
      Complex.normSq (betheCoordinateTransition basis (betheBondCurrent H X (Y u) ħ s) n g) /
        (Fintype.card κ : ℝ))) (𝓝 (0 : ℝ))
      (𝓝 ((e n - e g) / (2 * mass) *
        ((∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength mass ħ e
          (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) /
          3 / (Fintype.card κ : ℝ)))) := by
  sorry

/-- The supplied small-recoil Coulomb-gauge Born factor, with the dipole current square,
equals the scalar transverse kernel times the absolute Jacobian of t = Qmin/Q. -/
theorem bethe_transverse_current_recoil_eq (prefactor mass speed c E Q weight currentSq : ℝ)
    (hMass : 0 < mass) (hSpeed : 0 < speed) (hLight : speed < c) (hE : 0 < E)
    (hRecoil : E ^ 2 / (2 * mass * speed ^ 2) ≤ Q)
    (hCurrent : currentSq = E / (2 * mass) * weight) :
    let qMin := E ^ 2 / (2 * mass * speed ^ 2)
    let b := (speed / c) ^ 2
    let vPerpSq := speed ^ 2 - E ^ 2 / (2 * mass * Q)
    let photonDenom := Q - E ^ 2 / (2 * mass * c ^ 2)
    prefactor / 2 * E * (vPerpSq / c ^ 4) * currentSq / photonDenom ^ 2 =
      prefactor / 2 * weight * betheTransverseDipoleKernel b (qMin / Q) * (qMin / Q ^ 2) := by
  sorry

/-- Changing variables in the finite recoil interval gives the same weighted integral
as the transverse endpoint estimate, without extending the upper recoil cutoff. -/
theorem bethe_transverse_current_integral_eq (prefactor mass speed c E cutoff weight currentSq : ℝ)
    (hMass : 0 < mass) (hSpeed : 0 < speed) (hLight : speed < c) (hE : 0 < E)
    (hRange : E ^ 2 / (2 * mass * speed ^ 2) ≤ cutoff)
    (hCurrent : currentSq = E / (2 * mass) * weight) :
    let qMin := E ^ 2 / (2 * mass * speed ^ 2)
    let b := (speed / c) ^ 2
    (∫ Q in qMin..cutoff,
      prefactor / 2 * E * ((speed ^ 2 - E ^ 2 / (2 * mass * Q)) / c ^ 4) * currentSq /
        (Q - E ^ 2 / (2 * mass * c ^ 2)) ^ 2) =
      prefactor / 2 * weight * (∫ t in qMin / cutoff..1, betheTransverseDipoleKernel b t) := by
  sorry

end Coelestis.NuclearPhysics
