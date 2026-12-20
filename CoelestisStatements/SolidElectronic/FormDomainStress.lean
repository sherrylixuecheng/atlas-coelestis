import Mathlib
import CoelestisStatements.SolidElectronic.QuantumStress

/-!
# BS-20 · Tensor stress on a fixed variational form domain

After pulling a strained periodic cell back to a reference cell, let Q be
the energy as a function of strain and a trial state on a common real
normed form domain (possibly infinite dimensional). The normalized trial
set is fixed. Along any differentiable minimizing branch, the state-only
derivative vanishes by constrained minimality, leaving the partial strain
derivative evaluated at the old state. This does not construct the
pullback or prove differentiability for a particular Coulomb Hamiltonian.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Coelestis.SolidElectronic
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The derivative of the optimized energy is the explicit strain derivative. -/
theorem nm_form_branch (Q : NMStrain × D → ℝ) (S : Set D) (Δ : NMStrain)
    (ψ : ℝ → D) (v : D) (hψ : HasDerivAt ψ v 0)
    (hfeas : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t ∈ S)
    (hmin : ∀ u ∈ S, Q (0, ψ 0) ≤ Q (0, u))
    (hQ : DifferentiableAt ℝ Q (0, ψ 0)) :
    HasDerivAt (fun t : ℝ => Q (t • Δ, ψ t))
      (fderiv ℝ Q (0, ψ 0) (Δ, 0)) 0 := by
  have hlocal : IsLocalMin (fun t => Q (0, ψ t)) 0 :=
    hfeas.mono (fun t ht => hmin _ ht)
  have hconst := (hasDerivAt_const (0 : ℝ) (0 : NMStrain)).prodMk hψ
  have hstat : fderiv ℝ Q (0, ψ 0) (0, v) = 0 :=
    hlocal.hasDerivAt_eq_zero (hQ.hasFDerivAt.comp_hasDerivAt
      (f := fun t => ((0 : NMStrain), ψ t)) 0 hconst)
  have hline : HasDerivAt (fun t : ℝ => t • Δ) Δ 0 := by
    simpa using (hasDerivAt_id' (x := (0 : ℝ))).smul_const Δ
  have h := hQ.hasFDerivAt.comp_hasDerivAt_of_eq
    (f := fun t : ℝ => (t • Δ, ψ t)) 0 (hline.prodMk hψ) (by simp)
  apply h.congr_deriv
  rw [show (Δ, v) = (Δ, (0 : D)) + ((0 : NMStrain), v) by simp, map_add, hstat, add_zero]

theorem nm_form_branch_stationary_state
    (Q : NMStrain × D → ℝ) (S : Set D) (Δ : NMStrain)
    (ψ : ℝ → D) (v : D) (hψ : HasDerivAt ψ v 0)
    (hfeas : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t ∈ S)
    (hmin : ∀ u ∈ S, Q (0, ψ 0) ≤ Q (0, u))
    (hQ : DifferentiableAt ℝ Q (0, ψ 0))
    (hStationary : fderiv ℝ Q (0, ψ 0) (0, v) = 0) :
    HasDerivAt (fun t : ℝ => Q (t • Δ, ψ t))
      (fderiv ℝ Q (0, ψ 0) (Δ, 0)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => t • Δ) Δ 0 := by
    simpa using (hasDerivAt_id' (x := (0 : ℝ))).smul_const Δ
  have h := hQ.hasFDerivAt.comp_hasDerivAt_of_eq
    (f := fun t : ℝ => (t • Δ, ψ t)) 0 (hline.prodMk hψ) (by simp)
  apply h.congr_deriv
  rw [show (Δ, v) = (Δ, (0 : D)) + ((0 : NMStrain), v) by simp, map_add,
    hStationary, add_zero]

/-- Symmetric tensor components, with the same strain convention as BS-26. -/
theorem nm_form_stress_tensor (Q : NMStrain × D → ℝ) (S : Set D)
    (ψ : NMStrain → D) (Ω : ℝ) (hΩ : 0 < Ω)
    (hψ : DifferentiableAt ℝ ψ 0) (hfeas : ∀ ε, ψ ε ∈ S)
    (hmin : ∀ ε, ∀ u ∈ S, Q (ε, ψ ε) ≤ Q (ε, u))
    (hQ : DifferentiableAt ℝ Q (0, ψ 0)) (i j : Fin 3) :
    Ω * nmStressTensor Ω (fun ε => Q (ε, ψ ε)) i j =
      fderiv ℝ Q (0, ψ 0) (nmUnitStrain i j, 0) := by
  let Δ := nmUnitStrain i j
  have hline : HasDerivAt (fun t : ℝ => t • Δ) Δ 0 := by
    simpa using (hasDerivAt_id' (x := (0 : ℝ))).smul_const Δ
  have hpath : HasDerivAt (fun t : ℝ => ψ (t • Δ)) (fderiv ℝ ψ 0 Δ) 0 :=
    hψ.hasFDerivAt.comp_hasDerivAt_of_eq (f := fun t : ℝ => t • Δ) 0 hline (by simp)
  have h := nm_form_branch Q S Δ (fun t : ℝ => ψ (t • Δ)) _ hpath
    (Eventually.of_forall fun t => hfeas _) (by simpa using hmin 0) (by simpa using hQ)
  simp only [zero_smul] at h
  change Ω * (deriv (fun t : ℝ => Q (t • Δ, ψ (t • Δ))) 0 / Ω) = _
  rw [h.deriv, mul_comm Ω, div_mul_cancel₀ _ hΩ.ne']

end Coelestis.SolidElectronic
