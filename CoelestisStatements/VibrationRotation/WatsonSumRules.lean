import CoelestisStatements.VibrationRotation.WatsonClassicalHamiltonian
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Watson's sum rules and the Darling–Dennison weight (VR-13)

**Theory.** Watson (1968) evaluates the pseudopotential of the vibration-rotation Hamiltonian with
sum rules that follow from the completeness of the Eckart normal modes (Meal & Polo 1956), and
with the logarithmic derivatives of `det μ`, where `μ = I'⁻¹ = I''⁻¹ I_e I''⁻¹`. This file derives
those ingredients from the geometry.

**Setting.** As in `VibrationRotation.WatsonClassicalHamiltonian`: point masses `m_α` at the
reference positions `a_α` (centre of mass at the origin), mode vectors `c_α k`, with explicit
hypotheses `hCOM`, `hTrans`, `hOrtho`, `hEckart`, completeness `hSpan` (translations, rotations
and modes span every displacement field), `hIe : det I_e ≠ 0`, and `hM : Σ m ≠ 0` where the
total mass enters. No sum rule is assumed; all are proved from `hSpan` and the Eckart data.

**Derived.**
* `modeSum_parseval`: `Σ_k ⟨c_k, x⟩⟨c_k, y⟩ = ⟨x, y⟩ − M⁻¹ (Σ m x)·(Σ m y) − ρ(x)·I_e⁻¹ρ(y)`.
* `inertiaFirstOrder_mode_eq`: `uᵀ a^{(k)} v = 2 ⟨c_k, W_uv⟩`, `W_uv(α) = (u × a_α) × v`.
* `rotMoment_cross_eq`, `coriolisZeta_dot_eq`: the rotational moment of `u × x` and
  `u·ζ_kl = ⟨c_l, u × c_k⟩`.
* `inertiaFirstOrder_sum_rule`, `coriolisZeta_sum_rule`,
  `coriolisZeta_inertiaFirstOrder_sum_rule`: Watson's quadratic sum rules
  `Σ_k a^{(k)} ⊗ a^{(k)}`, `Σ_l ζ_kl ⊗ ζ_k'l`, `Σ_l ζ_kl ⊗ a^{(l)}` in closed form through `I_e⁻¹`.
* `hasDerivAt_det_line` (Jacobi's formula for `3 × 3` matrices on a line),
  `watsonHalfInertia_line`, `hasDerivAt_log_det_watsonHalfInertia`
  (`∂_k ln det I'' = ½ tr(I''⁻¹ a^{(k)})`), `log_det_reciprocalInertia`
  (`ln det μ = ln det I_e − 2 ln det I''`) and `hasDerivAt_log_darlingDennisonWeight`
  (`∂_k ln (det μ)^{1/4} = −¼ tr(I''⁻¹ a^{(k)})`).

**Not covered here.** The final substitution `U = −(ħ²/8) Σ_a μ_aa` is proved in
`VibrationRotation.WatsonPseudopotential` (with the geometric lemmas in
`VibrationRotation.WatsonPseudopotentialAlgebra`).

Catalogue id: VR-13. Written by Claude Opus 5.5 medium. Statements; proofs in
`Coelestis/VibrationRotation/WatsonSumRules.lean`.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Mass-weighted inner product of two displacement fields. -/
noncomputable def massDot (m : ι → ℝ) (x y : ι → Fin 3 → ℝ) : ℝ := ∑ α, m α * (x α ⬝ᵥ y α)

/-- Rotational moment `ρ(x) = Σ_α m_α a_α × x_α` of a displacement field. -/
noncomputable def rotMoment (m : ι → ℝ) (a x : ι → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∑ α, m α • (a α ⨯₃ x α)

/-- **Completeness relation (Parseval form).** For a complete set of Eckart normal modes,
`Σ_k ⟨c_k, x⟩ ⟨c_k, y⟩ = ⟨x, y⟩ − M⁻¹ (Σ m x)·(Σ m y) − ρ(x)·I_e⁻¹ ρ(y)` for all displacement
fields `x`, `y`, where `⟨·,·⟩` is the mass-weighted inner product, `M = Σ m` and
`ρ(x) = Σ m a × x`. -/
theorem modeSum_parseval [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (x y : ι → Fin 3 → ℝ) :
    ∑ k, massDot m (fun α => c α k) x * massDot m (fun α => c α k) y =
      massDot m x y - (∑ α, m α)⁻¹ * ((∑ α, m α • x α) ⬝ᵥ (∑ α, m α • y α)) -
        rotMoment m a x ⬝ᵥ ((inertiaTensor m a)⁻¹ *ᵥ rotMoment m a y) := by
  sorry

/-- The field `W_uv(α) = (u × a_α) × v`; `uᵀ a^{(k)} v = 2 ⟨c_k, W_uv⟩`. -/
def rotRotField (a : ι → Fin 3 → ℝ) (u v : Fin 3 → ℝ) : ι → Fin 3 → ℝ :=
  fun α => (u ⨯₃ a α) ⨯₃ v

omit [Fintype κ] in
/-- **Inertia derivatives as mode projections.** Under the Eckart condition,
`uᵀ a^{(k)} v = 2 ⟨c_k, W_uv⟩`. -/
theorem inertiaFirstOrder_mode_eq (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0) (k : κ) (u v : Fin 3 → ℝ) :
    u ⬝ᵥ (inertiaFirstOrder m a (fun α => c α k) *ᵥ v) =
      2 * massDot m (fun α => c α k) (rotRotField a u v) := by
  sorry

/-- `ρ(u × x) = ½ A(x) u` for a field with `Σ m a × x = 0`. -/
theorem rotMoment_cross_eq (m : ι → ℝ) (a x : ι → Fin 3 → ℝ) (u : Fin 3 → ℝ)
    (hEck : ∑ α, m α • (a α ⨯₃ x α) = 0) :
    rotMoment m a (fun α => u ⨯₃ x α) = (1 / 2 : ℝ) • (inertiaFirstOrder m a x *ᵥ u) := by
  sorry

omit [Fintype κ] in
/-- `u · ζ_kl = ⟨c_l, u × c_k⟩`. -/
theorem coriolisZeta_dot_eq (m : ι → ℝ) (c : ι → κ → Fin 3 → ℝ) (k l : κ) (u : Fin 3 → ℝ) :
    u ⬝ᵥ coriolisZeta m c k l = massDot m (fun α => c α l) (fun α => u ⨯₃ c α k) := by
  sorry

/-- **Watson's inertia-derivative sum rule.** For a complete set of Eckart normal modes,
`Σ_k (uᵀ a^{(k)} v)(u'ᵀ a^{(k)} v') = 4 [⟨W_uv, W_u'v'⟩ − ρ(W_uv)·I_e⁻¹ ρ(W_u'v')]`. -/
theorem inertiaFirstOrder_sum_rule [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (u v u' v' : Fin 3 → ℝ) :
    ∑ k, (u ⬝ᵥ (inertiaFirstOrder m a (fun α => c α k) *ᵥ v)) *
        (u' ⬝ᵥ (inertiaFirstOrder m a (fun α => c α k) *ᵥ v')) =
      4 * (massDot m (rotRotField a u v) (rotRotField a u' v') -
        rotMoment m a (rotRotField a u v) ⬝ᵥ
          ((inertiaTensor m a)⁻¹ *ᵥ rotMoment m a (rotRotField a u' v'))) := by
  sorry

/-- **Meal–Polo Coriolis sum rule.** For a complete set of Eckart normal modes,
`Σ_l (u·ζ_kl)(u'·ζ_k'l) = ⟨u × c_k, u' × c_k'⟩ − ¼ (a^{(k)} u)·I_e⁻¹ (a^{(k')} u')`. -/
theorem coriolisZeta_sum_rule [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (k k' : κ) (u u' : Fin 3 → ℝ) :
    ∑ l, (u ⬝ᵥ coriolisZeta m c k l) * (u' ⬝ᵥ coriolisZeta m c k' l) =
      massDot m (fun α => u ⨯₃ c α k) (fun α => u' ⨯₃ c α k') -
        (1 / 4 : ℝ) * ((inertiaFirstOrder m a (fun α => c α k) *ᵥ u) ⬝ᵥ
          ((inertiaTensor m a)⁻¹ *ᵥ (inertiaFirstOrder m a (fun α => c α k') *ᵥ u'))) := by
  sorry

/-- **Mixed Coriolis–inertia sum rule.** For a complete set of Eckart normal modes,
`Σ_l (u·ζ_kl)(u'ᵀ a^{(l)} v') = 2 [⟨u × c_k, W_u'v'⟩ − ½ (a^{(k)} u)·I_e⁻¹ ρ(W_u'v')]`. -/
theorem coriolisZeta_inertiaFirstOrder_sum_rule [DecidableEq κ] (m : ι → ℝ)
    (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (k : κ) (u u' v' : Fin 3 → ℝ) :
    ∑ l, (u ⬝ᵥ coriolisZeta m c k l) *
        (u' ⬝ᵥ (inertiaFirstOrder m a (fun α => c α l) *ᵥ v')) =
      2 * (massDot m (fun α => u ⨯₃ c α k) (rotRotField a u' v') -
        (1 / 2 : ℝ) * ((inertiaFirstOrder m a (fun α => c α k) *ᵥ u) ⬝ᵥ
          ((inertiaTensor m a)⁻¹ *ᵥ rotMoment m a (rotRotField a u' v')))) := by
  sorry

/-! ### Logarithmic derivative of `det I''` -/

/-- Jacobi's formula for `3 × 3` matrices along a line. -/
theorem hasDerivAt_det_line (N B : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => (N + t • B).det) (adjugate N * B).trace 0 := by
  sorry

/-- `I''(Q + t e_k) = I''(Q) + t · ½ a^{(k)}`. -/
theorem watsonHalfInertia_line [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ) (k : κ) (t : ℝ) :
    watsonHalfInertia m a c (Q + t • Pi.single k 1) =
      watsonHalfInertia m a c Q + t • ((1 / 2 : ℝ) • inertiaFirstOrder m a (fun α => c α k)) := by
  sorry

/-- **Logarithmic derivative of `det I''`.** `∂_k ln det I'' = ½ tr(I''⁻¹ a^{(k)})` wherever
`det I'' ≠ 0`. -/
theorem hasDerivAt_log_det_watsonHalfInertia [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ) (k : κ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log (watsonHalfInertia m a c (Q + t • Pi.single k 1)).det)
      ((1 / 2 : ℝ) * ((watsonHalfInertia m a c Q)⁻¹ *
        inertiaFirstOrder m a (fun α => c α k)).trace) 0 := by
  sorry

/-- `ln det μ = ln det I_e − 2 ln det I''` for `μ = I'⁻¹` (from Watson's factorisation). -/
theorem log_det_reciprocalInertia [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (Q : κ → ℝ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    Real.log ((effectiveInertia m a c Q)⁻¹).det =
      Real.log (inertiaTensor m a).det - 2 * Real.log (watsonHalfInertia m a c Q).det := by
  sorry

/-- **Darling–Dennison weight.** For `s = (det μ)^{1/4}`, `∂_k ln s = −¼ tr(I''⁻¹ a^{(k)})`. -/
theorem hasDerivAt_log_darlingDennisonWeight [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (Q : κ → ℝ) (k : κ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ((effectiveInertia m a c (Q + t • Pi.single k 1))⁻¹).det / 4)
      (-(1 / 4 : ℝ) * ((watsonHalfInertia m a c Q)⁻¹ *
        inertiaFirstOrder m a (fun α => c α k)).trace) 0 := by
  sorry

end Coelestis.VibrationRotation
