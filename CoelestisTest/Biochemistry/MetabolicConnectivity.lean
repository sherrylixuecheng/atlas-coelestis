import Coelestis.Biochemistry.MetabolicConnectivity
import Mathlib.Tactic

/-!
# Metabolic connectivity: tests

A two-step pathway with one metabolite `S`: a zero-order supply `v₀ = e₀` and a first-order
consumption `v₁ = e₁ S`, stoichiometry `N = (1, −1)`. The steady state is `S = e₀ / e₁`.

Non-vacuity: at `e = (1, 1)` every hypothesis of `metabolic_flux_connectivity` and
`metabolic_concentration_connectivity` holds together.
Known answer: the scaled elasticity of the first-order step with respect to `S` is `1`.
-/

set_option autoImplicit false

namespace CoelestisTest.Biochemistry

open Coelestis.Biochemistry Filter
open scoped Topology

/-- Linear part of the turnover: only the consumption step depends on `S`. -/
private noncomputable def pathwaySlope : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i => if i = 1 then ContinuousLinearMap.proj 0 else 0

/-- Turnover `(1, S)`: zero-order supply, first-order consumption. -/
private noncomputable def pathwayTurnover (x : Fin 1 → ℝ) : Fin 2 → ℝ :=
  Pi.single 0 1 + pathwaySlope x

/-- Stoichiometry `(1, −1)`: supply produces `S`, consumption removes it. -/
private def pathwayN : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j => if j = 0 then 1 else -1

/-- Steady concentration `S = e₀ / e₁`. -/
private noncomputable def pathwaySteady (a : Fin 2 → ℝ) : Fin 1 → ℝ := fun _ => a 0 / a 1

private lemma pathwaySlope_apply (w : Fin 1 → ℝ) (i : Fin 2) :
    pathwaySlope w i = if i = 1 then w 0 else 0 := by
  by_cases h : i = 1 <;> simp [pathwaySlope, h]

private lemma pathwayTurnover_hasFDerivAt (x : Fin 1 → ℝ) :
    HasFDerivAt pathwayTurnover pathwaySlope x :=
  pathwaySlope.hasFDerivAt.const_add _

private lemma pathwayTurnover_apply (x : Fin 1 → ℝ) :
    pathwayTurnover x = ![1, x 0] := by
  ext i
  fin_cases i <;> simp [pathwayTurnover, pathwaySlope_apply]

/-- Known answer: a first-order step has unit elasticity. -/
private theorem pathway_consumption_elasticity (e : Fin 2 → ℝ) (x : Fin 1 → ℝ)
    (he : e 1 ≠ 0) (hx : x 0 ≠ 0) :
    metabolicElasticity pathwayTurnover e x 1 0 = 1 := by
  have hD : HasFDerivAt (fun y => metabolicRates pathwayTurnover e y 1)
      (e 1 • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
        pathwaySlope) x := by
    have h := ((hasFDerivAt_apply 1 (pathwayTurnover x)).comp x
      (pathwayTurnover_hasFDerivAt x)).const_mul (e 1)
    simpa [metabolicRates] using h
  unfold metabolicElasticity
  rw [hD.fderiv]
  simp [metabolicRates, pathwayTurnover_apply, pathwaySlope_apply]
  field_simp

/-- Non-vacuity: the pathway at unit capacities satisfies all connectivity hypotheses. -/
private theorem pathway_connectivity_hypotheses :
    let e : Fin 2 → ℝ := fun _ => 1
    (∀ᶠ a in 𝓝 e, pathwayN.mulVec (metabolicRates pathwayTurnover a (pathwaySteady a)) = 0) ∧
    DifferentiableAt ℝ pathwaySteady e ∧
    DifferentiableAt ℝ pathwayTurnover (pathwaySteady e) ∧
    (∀ i, metabolicRates pathwayTurnover e (pathwaySteady e) i ≠ 0) ∧
    (∀ w : Fin 1 → ℝ,
      pathwayN.mulVec (fun i => e i * fderiv ℝ pathwayTurnover (pathwaySteady e) w i) = 0 →
        w = 0) ∧
    pathwaySteady e 0 ≠ 0 := by
  intro e
  refine ⟨?_, ?_, (pathwayTurnover_hasFDerivAt _).differentiableAt, ?_, ?_, ?_⟩
  · have hNe : ∀ᶠ a in 𝓝 e, a 1 ≠ 0 :=
      (continuous_apply 1).continuousAt.eventually_ne (by simp [e])
    filter_upwards [hNe] with a ha
    ext r
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pathwayN, metabolicRates,
      pathwayTurnover_apply, pathwaySteady]
    field_simp
    ring
  · rw [differentiableAt_pi]
    intro _
    have h0 : DifferentiableAt ℝ (fun a : Fin 2 → ℝ => a 0) e := differentiableAt_apply 0 e
    have h1 : DifferentiableAt ℝ (fun a : Fin 2 → ℝ => a 1) e := differentiableAt_apply 1 e
    have h : DifferentiableAt ℝ (fun a : Fin 2 → ℝ => a 0 * (a 1)⁻¹) e :=
      h0.mul (h1.inv (by simp [e]))
    simpa [pathwaySteady, div_eq_mul_inv] using h
  · intro i
    fin_cases i <;> simp [metabolicRates, pathwayTurnover_apply, pathwaySteady, e]
  · intro w hw
    rw [(pathwayTurnover_hasFDerivAt _).fderiv] at hw
    have h0 := congrFun hw 0
    simp [Matrix.mulVec, dotProduct, pathwayN, pathwaySlope_apply, e] at h0
    ext r
    fin_cases r
    simpa using h0
  · simp [pathwaySteady, e]

/-- Flux connectivity applied to the pathway: `∑ᵢ C^{J₀}_i ε^i_S = 0`. -/
example : ∑ i, metabolicControlCoefficient
      (fun a => metabolicRates pathwayTurnover a (pathwaySteady a) 0) (fun _ => 1) i *
    metabolicElasticity pathwayTurnover (fun _ => 1) (pathwaySteady (fun _ => 1)) i 0 = 0 := by
  obtain ⟨hB, hS, hT, hR, hJ, -⟩ := pathway_connectivity_hypotheses
  exact metabolic_flux_connectivity pathwayN pathwayTurnover pathwaySteady _ 0 0 hB hS hT hR hJ

/-- Concentration connectivity applied to the pathway: `∑ᵢ C^S_i ε^i_S = −1`. -/
example : ∑ i, metabolicControlCoefficient (fun a => pathwaySteady a 0) (fun _ => 1) i *
    metabolicElasticity pathwayTurnover (fun _ => 1) (pathwaySteady (fun _ => 1)) i 0 = -1 := by
  obtain ⟨hB, hS, hT, hR, hJ, hC⟩ := pathway_connectivity_hypotheses
  exact (metabolic_concentration_connectivity pathwayN pathwayTurnover pathwaySteady _ 0 0
    hB hS hT hR hJ hC).trans (by simp)

end CoelestisTest.Biochemistry
