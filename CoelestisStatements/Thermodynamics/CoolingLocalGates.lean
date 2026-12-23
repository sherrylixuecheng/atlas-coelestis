import CoelestisStatements.Thermodynamics.CoolingJointResources

/-!
# TH-37 · Cooling with gates of bounded energy support

Each gate may change at most K terms of a diagonal bath Hamiltonian.
A nonzero matrix element of the circuit has at least one contributing
path, even in the presence of interference. Summing the local losses
along that path bounds the inverse temperature. Gate count here measures
sequential operations, without assuming a relation to physical time.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N K : ℕ} {J : ℝ}

def CoolingGateSupport (e : Fin N → ι → ℝ) (K : ℕ)
    (U : Matrix (Bool × ι) (Bool × ι) ℂ) : Prop :=
  ∃ S : Finset (Fin N), S.card ≤ K ∧
    ∀ y x, U y x ≠ 0 → ∀ j, j ∉ S → e j x.2 = e j y.2

theorem cooling_gate_loss (e : Fin N → ι → ℝ) (lo : Fin N → ℝ)
    (gates : List (Matrix (Bool × ι) (Bool × ι) ℂ))
    (hJ : 0 ≤ J) (he : ∀ j i, lo j ≤ e j i ∧ e j i ≤ lo j + J)
    (hl : ∀ U ∈ gates, CoolingGateSupport e K U)
    (y x : Bool × ι) (h : gates.prod y x ≠ 0) :
    (∑ j, e j x.2) - (∑ j, e j y.2) ≤ (gates.length : ℝ) * K * J := by
  sorry

theorem cooling_local_gate_temperature [Nonempty ι] (β Δ T : ℝ)
    (e : Fin N → ι → ℝ) (lo : Fin N → ℝ)
    (gates : List (Matrix (Bool × ι) (Bool × ι) ℂ))
    (hu : ∀ U ∈ gates, U ∈ Matrix.unitaryGroup (Bool × ι) ℂ)
    (hl : ∀ U ∈ gates, CoolingGateSupport e K U)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T) (hJ : 0 ≤ J)
    (he : ∀ j i, lo j ≤ e j i ∧ e j i ≤ lo j + J)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, e j i)
      (Matrix.of fun y x => Complex.normSq (gates.prod y x)) =
      Real.exp (-Δ/T) / (1 + Real.exp (-Δ/T))) :
    Δ / T ≤ min (β * (Δ + N*J))
      (β * (Δ + gates.length * (K : ℝ) * J) + Real.log (1 + Real.exp (β*Δ))) := by
  sorry

end Coelestis.Thermodynamics
