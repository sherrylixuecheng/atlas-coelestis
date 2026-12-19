import ContinuumMechanics.Fluids.Ideal
import Mathlib.Tactic

/-!
# Local conservation laws for incompressible Euler (FL-03)

For differentiable unforced solutions of the constant-density incompressible
Euler equations, the local mass, conservative momentum and kinetic energy
balances follow by the derivative product rule. Kinetic energy is per unit
volume and the energy flux includes pressure work. Global integral balances
require boundary conditions, and compressible flow requires an internal-energy law.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open _root_.ContinuumMechanics.Fluids _root_.ContinuumMechanics.Korn
open scoped BigOperators

/-- Local mass and momentum balances, with the pressure force in gradient form. -/
theorem euler_local_mass_momentum {n : ℕ} {ρ : ℝ}
    {v : ℝ → (Fin n → ℝ) → Fin n → ℝ} {p : ℝ → (Fin n → ℝ) → ℝ}
    (hE : IsIncompressibleEuler ρ v p (fun _ _ => 0)) (t : ℝ) (x : Fin n → ℝ)
    (hv : DifferentiableAt ℝ (v t) x)
    (ht : ∀ i, DifferentiableAt ℝ (fun s => v s x i) t) :
    dt (fun _ _ => ρ) t x + divergence (fun y => ρ • v t y) x = 0 ∧
    ∀ i, dt (fun s y => ρ * v s y i) t x +
        divergence (fun y j => ρ * v t y i * v t y j) x + pd (p t) i x = 0 := by
  have hv' := differentiableAt_pi.1 hv
  have hpdconst (f : (Fin n → ℝ) → ℝ) (hf : DifferentiableAt ℝ f x) (j : Fin n) :
      pd (fun y => ρ * f y) j x = ρ * pd f j x := by
    simp [_root_.ContinuumMechanics.Korn.pd, fderiv_const_mul hf]
  have hdiv := hE.incompressible t x
  constructor
  · simp only [dt, deriv_const, zero_add, divergence, Pi.smul_apply, smul_eq_mul]
    simp only [hpdconst _ (hv' _) _, ← Finset.mul_sum]
    rw [← divergence, hdiv, mul_zero]
  · intro i
    have hflux (j : Fin n) :
        pd (fun y => ρ * v t y i * v t y j) j x =
          ρ * (v t x j * pd (fun y => v t y i) j x +
            v t x i * pd (fun y => v t y j) j x) := by
      have hf : DifferentiableAt ℝ (fun y => v t y i * v t y j) x :=
        (hv' i).mul (hv' j)
      simp only [mul_assoc]
      rw [hpdconst _ hf]
      simp [_root_.ContinuumMechanics.Korn.pd, fderiv_fun_mul (hv' i) (hv' j), add_comm]
    have hmomentum := congrFun (hE.momentum t x) i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
      accel, matDeriv, grad, Pi.zero_apply, mul_zero, add_zero] at hmomentum
    simp only [dt, deriv_const_mul _ (ht i), divergence, hflux,
      ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [← divergence, hdiv, mul_zero, add_zero]
    dsimp [dt] at hmomentum
    linarith

/-- The pointwise kinetic-energy equation with advective and pressure-work flux. -/
theorem euler_local_kinetic_energy {n : ℕ} {ρ : ℝ}
    {v : ℝ → (Fin n → ℝ) → Fin n → ℝ} {p : ℝ → (Fin n → ℝ) → ℝ}
    (hE : IsIncompressibleEuler ρ v p (fun _ _ => 0)) (t : ℝ) (x : Fin n → ℝ)
    (hv : DifferentiableAt ℝ (v t) x) (hp : DifferentiableAt ℝ (p t) x)
    (ht : ∀ i, DifferentiableAt ℝ (fun s => v s x i) t) :
    dt (fun s y => ρ * kinetic (v s) y) t x +
      divergence (fun y j => (ρ * kinetic (v t) y + p t y) * v t y j) x = 0 := by
  have hv' := differentiableAt_pi.1 hv
  have hk : DifferentiableAt ℝ (kinetic (v t)) x :=
    (hasFDerivAt_kinetic hv).differentiableAt
  have hdt :
      dt (fun s y => ρ * kinetic (v s) y) t x =
        ρ * ∑ i, v t x i * dt (fun s y => v s y i) t x := by
    have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      ((ht i).hasDerivAt).mul (ht i).hasDerivAt)
    have he := ((hd.div_const 2).const_mul ρ).deriv
    simp only [Pi.mul_apply] at he
    simp only [dt, kinetic, dotProduct]
    rw [he, Finset.sum_add_distrib]
    congr 1
    have hsum : (∑ i, deriv (fun s => v s x i) t * v t x i) =
        ∑ i, v t x i * deriv (fun s => v s x i) t :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hsum]
    ring
  have hflux (j : Fin n) :
      pd (fun y => (ρ * kinetic (v t) y + p t y) * v t y j) j x =
        (ρ * kinetic (v t) x + p t x) * pd (fun y => v t y j) j x +
        v t x j * (ρ * (∑ i, v t x i * pd (fun y => v t y i) j x) + pd (p t) j x) := by
    have hdiff : DifferentiableAt ℝ (fun y => ρ * kinetic (v t) y + p t y) x :=
      (hk.const_mul ρ).add hp
    rw [← pd_kinetic hv j]
    simp [_root_.ContinuumMechanics.Korn.pd, fderiv_fun_mul hdiff (hv' j), fderiv_fun_add (hk.const_mul ρ) hp,
      fderiv_const_mul hk]
    ring
  have hmomentum (i : Fin n) :
      ρ * (dt (fun s y => v s y i) t x + ∑ j, v t x j * pd (fun y => v t y i) j x) +
        pd (p t) i x = 0 := by
    have h := congrFun (hE.momentum t x) i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
      accel, matDeriv, grad, Pi.zero_apply, mul_zero, add_zero] at h
    linarith
  rw [hdt]
  simp only [divergence, hflux, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← divergence, hE.incompressible, mul_zero, zero_add]
  have hsum : (∑ j, v t x j * (ρ * (∑ i, v t x i * pd (fun y => v t y i) j x) +
        pd (p t) j x)) =
      ∑ i, v t x i * (ρ * (∑ j, v t x j * pd (fun y => v t y i) j x) +
        pd (p t) i x) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  calc
    _ = v t x i * (ρ * (dt (fun s y => v s y i) t x +
          ∑ j, v t x j * pd (fun y => v t y i) j x) + pd (p t) i x) := by ring
    _ = 0 := by rw [hmomentum i, mul_zero]

end Coelestis.ContinuumMechanics
