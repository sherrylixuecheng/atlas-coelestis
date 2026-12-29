import CoelestisStatements.ParticlePhysics.PartonImpulseDensityParent

/-!
# PP-22 · Finite momentum-bin marginal from a tagged spectator state

For a finite product of momentum bins, the initial amplitude may be an
entangled superposition. An outgoing tag retains the struck bin and all
spectator bins. A one-body insertion cannot populate a different
coordinate, and only one initial configuration reaches each resolved
outgoing label. Thus bin weights arise by summing squared amplitudes.
Supplied conditional densities smear the bins, retaining this marginal
in the regulated tagged response. No continuum hadron wavefunction or
parton density is derived here. PP-22.11–13.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology Lorentz.Vector
open Coelestis.QuantumFieldTheory

namespace Coelestis.ParticlePhysics

/-- The full outgoing label keeps the struck bin as well as all spectator bins.
The final spin is an argument of the supplied active vertex. -/
noncomputable def partonBinTaggedCurrent {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq σ] [Fintype σ] (e : ι → ℝ) (ψ : (ι → σ) → ℂ) (v : σ → ℂ)
    (i : ι) (g : ι → σ) : ℂ :=
  let lift : (ι → σ) → (ι → σ ⊕ σ) := fun b j => Sum.inl (b j)
  let J : ι → (σ ⊕ σ) → (σ ⊕ σ) → ℂ := fun _ out inp =>
    match out, inp with
    | .inr r, .inl s => if s = r then v r else 0
    | _, _ => 0
  let label : ι → σ ⊕ σ := fun j => if j = i then Sum.inr (g j) else Sum.inl (g j)
  partonImpulseCurrent (Finset.univ.image lift) (Function.extend lift ψ 0) e J label

/-- The ordinary finite-bin marginal of the squared initial amplitude. -/
noncomputable def partonBinWeight {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (ψ : (ι → σ) → ℂ) (i : ι) (r : σ) : ℝ :=
  ∑ g, if g i = r then Complex.normSq (ψ g) else 0

/-- Orthogonality of the full outgoing labels isolates the active bin and
the unique incoming configuration, even for superposed initial states. -/
theorem parton_bin_tagged_current_eq {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq σ] [Fintype σ] (e : ι → ℝ) (ψ : (ι → σ) → ℂ) (v : σ → ℂ)
    (i : ι) (g : ι → σ) :
    partonBinTaggedCurrent e ψ v i g = (e i : ℂ) * (ψ g * v (g i)) := by
  sorry

/-- The inclusive product against any observable of the struck bin is
weighted by its square-amplitude marginal. The bin identity keeps the
relative phases inside the original amplitudes and uses no independence. -/
theorem parton_bin_tagged_observable {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq σ] [Fintype σ] (e : ι → ℝ) (ψ : (ι → σ) → ℂ) (v w O : σ → ℂ)
    (i : ι) :
    (∑ g, O (g i) * (star (partonBinTaggedCurrent e ψ v i g) * partonBinTaggedCurrent e ψ w i g)) =
      (e i : ℂ) ^ 2 * ∑ r, (partonBinWeight ψ i r : ℂ) * (O r * (star (v r) * w r)) := by
  sorry

/-- Smear each resolved bin with its supplied conditional fraction density. -/
noncomputable def partonBinDensity {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (ψ : (ι → σ) → ℂ) (κ : ι → σ → ℝ → ℝ)
    (i : ι) (ξ : ℝ) : ℝ :=
  ∑ r, partonBinWeight ψ i r * κ i r ξ

/-- The actual resolved-spin and resolved-bin hadronic response. -/
noncomputable def partonBinHadronicResponse {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (e : ι → ℝ) (ψ : (ι → σ) → ℂ)
    (κ : ι → σ → ℝ → ℝ) (v w : ℝ → Fin 2 → Fin 2 → ℂ)
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (ε : ℝ) : ℂ :=
  (Complex.I / (4 * Real.pi)) * ∫ ξ : ℝ,
    scalarPropagatorJump (disDot (fun k => ξ * P k + q k) (fun k => ξ * P k + q k)) ε *
      ((∑ i, ((∑ s, ∑ t, ∑ g, ((κ i (g i) ξ / ξ : ℝ) : ℂ) *
        (star (partonBinTaggedCurrent e ψ (fun _ => v ξ s t) i g) *
          partonBinTaggedCurrent e ψ (fun _ => w ξ s t) i g)) / 2).re : ℝ) : ℂ)

/-- Normalized finite-bin conditional densities generate the density of the
actual label-resolved hadronic response and its Bjorken and Callan–Gross
limit. The finite state may be a superposition with correlated bins. -/
theorem parton_bin_density_hadronic_scaling {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (e : ι → ℝ) (ψ : (ι → σ) → ℂ)
    (hψ : ∑ g, Complex.normSq (ψ g) = 1) (κ : ι → σ → ℝ → ℝ)
    (hInt : ∀ i r, Integrable (κ i r)) (hPos : ∀ i r ξ, 0 ≤ κ i r ξ)
    (hMass : ∀ i r, ∫ ξ, κ i r ξ = 1) (hSupport : ∀ i r ξ, ξ ≤ 0 → κ i r ξ = 0)
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (hP : disDot P P = 0)
    (hPq : 0 < disDot P q) (hq : disDot q q < 0) (hEnergy : 0 < P (Sum.inl 0))
    (hExit : 0 < (-disDot q q / (2 * disDot P q)) * P (Sum.inl 0) + q (Sum.inl 0))
    (d : ℝ) (hd : 0 < d)
    (hLocal : let x := -disDot q q / (2 * disDot P q)
      ∀ i r, ContinuousOn (κ i r) (Icc (x - 2 * d) (x + 2 * d))) :
    let x := -disDot q q / (2 * disDot P q)
    let p : Lorentz.Vector := (Lorentz.Vector.valLinearEquiv 3).symm (fun k => x * P k)
    let p' : Lorentz.Vector := (Lorentz.Vector.valLinearEquiv 3).symm (fun k => x * P k + q k)
    let ρ := fun ξ : ℝ => ∑ i, e i ^ 2 * partonBinDensity ψ κ i ξ
    (∀ i, Integrable (partonBinDensity ψ κ i) ∧ (∀ ξ, 0 ≤ partonBinDensity ψ κ i ξ) ∧
      (∫ ξ, partonBinDensity ψ κ i ξ) = 1) ∧
    ∃ U V : Matrix (Fin 4) (Fin 2) ℂ,
      PartonMasslessSpinPair p U ∧ PartonMasslessSpinPair p' V ∧
      (∀ μ ν, Tendsto (partonBinHadronicResponse e ψ κ
        (partonRayCurrent x U V μ) (partonRayCurrent x U V ν) P q)
        (𝓝[>] 0) (𝓝 ((transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν : ℝ) : ℂ))) ∧
      x * ρ x = 2 * x * (ρ x / 2) := by
  sorry

end Coelestis.ParticlePhysics
