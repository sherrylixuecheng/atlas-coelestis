import Coelestis.Electromagnetism.SilverMuellerCutoffReciprocity

/-!
# Tests for EL-64 (Silver–Müller reciprocity by a smooth radial cutoff)

Known answers for the definitions (radial unit vector, shell membership, divergence of a constant
field, the Silver–Müller residual of a field with no magnetic part) and witnesses that the
hypotheses of the cutoff lemma and of the reciprocity theorems can hold together.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Matrix

namespace Coelestis.Electromagnetism.Test

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Known answer: the radial unit vector vanishes at the origin by convention. -/
example : radialUnitC (0 : R3) = 0 := by
  funext i; simp [radialUnitC]

/-- Known answer: the radial unit vector of `2 e₀` is `e₀`. -/
example : radialUnitC (EuclideanSpace.single 0 (2 : ℝ)) = ![1, 0, 0] := by
  funext i
  fin_cases i <;> simp [radialUnitC]

/-- Known answer: `(3/2) e₀` lies in the unit shell `1 ≤ ‖x‖ ≤ 2`, and the origin does not. -/
example : EuclideanSpace.single 0 (3 / 2 : ℝ) ∈ radialShell 1 ∧ (0 : R3) ∉ radialShell 1 := by
  refine ⟨?_, ?_⟩ <;> simp [radialShell]; norm_num

/-- Known answer: a constant field has zero divergence. -/
example (c : Fin 3 → ℂ) (x : R3) : cutoffDiv (fun _ => c) x = 0 := by
  simp [cutoffDiv, cutoffPartial]

/-- Known answer: with no magnetic field the residual is `a E`. -/
example (a b : ℂ) (E : R3 → Fin 3 → ℂ) (x : R3) :
    silverMuellerResidual a b E (fun _ => 0) x = a • E x := by
  simp [silverMuellerResidual]

/-- Known answer: the exact cancellation with `n = e₀`, `e₁ = e₂ = e₀`, `h₁ = h₂ = e₁` gives `0 = 0`
on both sides (equal field pairs have zero reciprocity flux). -/
example (a b : ℂ) :
    b * (![1, 0, 0] ⬝ᵥ (![1, 0, 0] ⨯₃ ![0, 1, 0] - ![1, 0, 0] ⨯₃ ![0, 1, 0])) =
      ![1, 0, 0] ⬝ᵥ (a • ![1, 0, 0] - b • (![0, 1, 0] ⨯₃ ![1, 0, 0])) -
        ![1, 0, 0] ⬝ᵥ (a • ![1, 0, 0] - b • (![0, 1, 0] ⨯₃ ![1, 0, 0])) :=
  silverMueller_flux_identity a b _ _ _ _ _

/-- Witness: the zero field satisfies every hypothesis of the cutoff lemma. -/
example : ∫ x : R3, cutoffDiv (fun _ => (0 : Fin 3 → ℂ)) x = 0 := by
  refine integral_div_eq_zero_of_shell_flux _ contDiff_const ?_ ?_
  · have : cutoffDiv (fun _ : R3 => (0 : Fin 3 → ℂ)) = 0 := by
      funext x; simp [cutoffDiv, cutoffPartial]
    rw [this]; exact HasCompactSupport.zero
  · simp

/-- Non-vacuous witness for the cutoff lemma: the field `F(x) = χ(‖x‖²) v`, a smooth bump times a
fixed vector, is `C¹`, has compactly supported divergence and vanishes on every shell of radius
`R ≥ 2`, so the lemma applies to it. -/
example (v : Fin 3 → ℂ) :
    ∫ x : R3, cutoffDiv (fun x j => ((radialCutoff 1 x : ℝ) : ℂ) * v j) x = 0 := by
  have hφ := contDiff_radialCutoff 1
  have hs := hasCompactSupport_radialCutoff one_pos
  have hφC : ContDiff ℝ 1 (fun x : R3 => ((radialCutoff 1 x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hφ
  have hsC : HasCompactSupport (fun x : R3 => ((radialCutoff 1 x : ℝ) : ℂ)) :=
    hs.comp_left Complex.ofReal_zero
  apply integral_div_eq_zero_of_shell_flux
  · exact contDiff_pi.2 fun j => hφC.mul contDiff_const
  · have hj : ∀ i : Fin 3, HasCompactSupport (cutoffPartial
        (fun x j => ((radialCutoff 1 x : ℝ) : ℂ) * v j) i i) := fun i =>
      (hsC.mul_right (f' := fun _ => v i)).fderiv_apply (𝕜 := ℝ) _
    have : cutoffDiv (fun x j => ((radialCutoff 1 x : ℝ) : ℂ) * v j) =
        fun x => cutoffPartial (fun x j => ((radialCutoff 1 x : ℝ) : ℂ) * v j) 0 0 x +
          cutoffPartial (fun x j => ((radialCutoff 1 x : ℝ) : ℂ) * v j) 1 1 x +
          cutoffPartial (fun x j => ((radialCutoff 1 x : ℝ) : ℂ) * v j) 2 2 x := by
      funext x; simp [cutoffDiv, Fin.sum_univ_three]
    rw [this]
    exact ((hj 0).add (hj 1)).add (hj 2)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
    intro x hx
    have hx2 : 2 * 1 ≤ ‖x‖ := by linarith [hx.1]
    simp [radialCutoff_eq_zero one_pos hx2]

/-- Witness: zero fields and sources satisfy all hypotheses of the reciprocity theorem together
(vacuum constants `a = b = 1`). -/
example : ∫ _x : R3, ((0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ) - (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ)) = 0 := by
  refine lorentz_reciprocity_silver_mueller (1 : ℂ) 1 one_ne_zero (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
    contDiff_const contDiff_const HasCompactSupport.zero HasCompactSupport.zero ?_ ?_ ?_ 0 ?_ ?_
  · intro _x; simp [cutoffDiv, cutoffPartial, reciprocityFluxSM]
  · simp [silverMuellerResidual]
  · simp [silverMuellerResidual]
  · simp
  · simp

/-- Witness: the pointwise Silver–Müller hypothesis with `δ = 0` holds for zero fields. -/
example : ∫ _x : R3, ((0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ) - (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ)) = 0 := by
  refine lorentz_reciprocity_silver_mueller_pointwise (1 : ℂ) 1 one_ne_zero (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
    contDiff_const contDiff_const HasCompactSupport.zero HasCompactSupport.zero ?_ (fun _ => 0)
    tendsto_const_nhds ?_ ?_ 0 ?_ ?_
  · intro _x; simp [cutoffDiv, cutoffPartial, reciprocityFluxSM]
  · simp [silverMuellerResidual]
  · simp [silverMuellerResidual]
  · simp
  · simp

/-- The complexified bump `χ(x) = radialCutoff 1 x`, equal to `1` on the unit ball and `0` for
`‖x‖ ≥ 2`. -/
private noncomputable def bumpC (x : R3) : ℂ := ((radialCutoff 1 x : ℝ) : ℂ)

private lemma contDiff_bumpC : ContDiff ℝ 1 bumpC :=
  Complex.ofRealCLM.contDiff.comp (contDiff_radialCutoff 1)

private lemma hasCompactSupport_bumpC : HasCompactSupport bumpC :=
  (hasCompactSupport_radialCutoff one_pos).comp_left Complex.ofReal_zero

private lemma bumpC_eq_zero {x : R3} (hx : 2 ≤ ‖x‖) : bumpC x = 0 := by
  have hx2 : 2 * 1 ≤ ‖x‖ := by linarith
  simp [bumpC, radialCutoff_eq_zero one_pos hx2]

private lemma bumpC_zero_on_shell {R : ℝ} (hR : 2 ≤ R) {x : R3} (hx : x ∈ radialShell R) :
    bumpC x = 0 :=
  bumpC_eq_zero (by linarith [hx.1])

private lemma bumpC_origin : bumpC 0 = 1 := by
  simp [bumpC, radialCutoff_eq_one one_pos (by simp : ‖(0 : R3)‖ ≤ 1)]

/-- Non-degenerate witness for the reciprocity theorem: two distinct, non-zero, compactly supported
field pairs `E₁ = χ e₀`, `H₁ = −χ e₀`, `E₂ = χ e₁`, `H₂ = χ e₁` with non-zero sources
`J₁ = χ e₁`, `J₂ = χ e₀` (so `E₂ · J₁ = E₁ · J₂ = χ² ≠ 0` near the origin) and generic constants
`a = 2`, `b = 3`. Here `E₁ × H₂ = E₂ × H₁ = χ² e₂`, so the local balance holds; the Silver–Müller
residuals are non-zero inside the unit ball and vanish on every shell of radius `R ≥ 2`. -/
example :
    ∫ x : R3, ((bumpC x • ![1, 0, 0] : Fin 3 → ℂ) ⬝ᵥ (bumpC x • ![1, 0, 0]) -
      (bumpC x • ![0, 1, 0] : Fin 3 → ℂ) ⬝ᵥ (bumpC x • ![0, 1, 0])) = 0 := by
  have hv (v : Fin 3 → ℂ) : ContDiff ℝ 1 (fun x : R3 => bumpC x • v) :=
    contDiff_bumpC.smul contDiff_const
  have hc (v : Fin 3 → ℂ) : HasCompactSupport (fun x : R3 => bumpC x • v) :=
    hasCompactSupport_bumpC.smul_right
  refine lorentz_reciprocity_silver_mueller (2 : ℂ) 3 (by norm_num)
    (fun x => bumpC x • ![1, 0, 0]) (fun x => bumpC x • ![-1, 0, 0]) (fun x => bumpC x • ![0, 1, 0])
    (fun x => bumpC x • ![0, 1, 0]) (fun x => bumpC x • ![0, 1, 0]) (fun x => bumpC x • ![1, 0, 0])
    (hv _) (hv _) (hv _) (hv _) (hc _) (hc _) ?_ ?_ ?_ 0 ?_ ?_
  · have hflux : reciprocityFluxSM (fun x => bumpC x • ![1, 0, 0]) (fun x => bumpC x • ![-1, 0, 0])
        (fun x => bumpC x • ![0, 1, 0]) (fun x => bumpC x • ![0, 1, 0]) = fun _ => 0 := by
      funext x j
      fin_cases j <;> simp [reciprocityFluxSM, cross_apply]
    intro x
    rw [hflux]
    simp only [cutoffDiv, cutoffPartial, Pi.zero_apply, fderiv_const_apply]
    simp [dotProduct, Fin.sum_univ_three]
  all_goals first
    | (refine tendsto_const_nhds.congr' ?_
       filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
       rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
       intro x hx
       simp [silverMuellerResidual, bumpC_zero_on_shell hR hx])
    | (filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
       rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
       intro x hx
       simp [bumpC_zero_on_shell hR hx])

/-- Known answer for the witness above: at the origin the residual of `(E₁, H₁) = (e₀, −e₀)` with
`a = 2`, `b = 3` is `2 e₀` (the radial unit vector is `0` there by convention), so it is non-zero. -/
example : silverMuellerResidual 2 3 (fun x => bumpC x • ![1, 0, 0])
    (fun x => bumpC x • ![-1, 0, 0]) 0 = ![2, 0, 0] := by
  have hr : radialUnitC (0 : R3) = 0 := by funext i; simp [radialUnitC]
  funext j
  fin_cases j <;> simp [silverMuellerResidual, bumpC_origin, hr]

/-- Known answer for the witness above: the source pairing `E₂ · J₁` equals `1` at the origin. -/
example : (bumpC 0 • (![0, 1, 0] : Fin 3 → ℂ)) ⬝ᵥ (bumpC 0 • ![0, 1, 0]) = 1 := by
  simp [bumpC_origin, dotProduct, Fin.sum_univ_three]

/-- A second, smaller bump `ψ(x) = radialCutoff (1/2) x`, equal to `1` near the origin and `0` for
`‖x‖ ≥ 1`. -/
private noncomputable def bumpS (x : R3) : ℂ := ((radialCutoff (1 / 2) x : ℝ) : ℂ)

private lemma contDiff_bumpS : ContDiff ℝ 1 bumpS :=
  Complex.ofRealCLM.contDiff.comp (contDiff_radialCutoff _)

private lemma hasCompactSupport_bumpS : HasCompactSupport bumpS :=
  (hasCompactSupport_radialCutoff (by norm_num : (0 : ℝ) < 1 / 2)).comp_left Complex.ofReal_zero

private lemma bumpS_eq_zero {x : R3} (hx : 1 ≤ ‖x‖) : bumpS x = 0 := by
  have hx2 : 2 * (1 / 2 : ℝ) ≤ ‖x‖ := by linarith
  simp only [bumpS]
  rw [radialCutoff_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hx2]
  simp

/-- `∂₂ψ`, the derivative of the small bump along `e₂`. -/
private noncomputable def dBumpS (x : R3) : ℂ := fderiv ℝ bumpS x (EuclideanSpace.single 2 1)

/-- Outside the unit ball `ψ` vanishes on a neighbourhood, so `∂₂ψ = 0` there. -/
private lemma dBumpS_eq_zero {x : R3} (hx : 1 < ‖x‖) : dBumpS x = 0 := by
  have hev : bumpS =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show x ∈ {b : R3 | 1 < ‖b‖} from hx)] with y hy
    exact bumpS_eq_zero (le_of_lt hy)
  simp [dBumpS, hev.fderiv_eq]

/-- `χ ∂₂ψ = ∂₂ψ`: the large bump is `1` wherever the derivative of the small one can be non-zero. -/
private lemma bumpC_mul_dBumpS (x : R3) : bumpC x * dBumpS x = dBumpS x := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · simp [bumpC, radialCutoff_eq_one one_pos hx]
  · simp [dBumpS_eq_zero hx]

private lemma hasCompactSupport_dBumpS : HasCompactSupport dBumpS :=
  hasCompactSupport_bumpS.fderiv_apply (𝕜 := ℝ) _

/-- `∂₂ψ` is not identically zero: along the `e₂` axis `ψ` falls from `1` at the origin to `0` at
`e₂`, so its derivative cannot vanish everywhere. -/
private lemma exists_dBumpS_ne_zero : ∃ x, dBumpS x ≠ 0 := by
  by_contra hall
  push Not at hall
  let γ : ℝ → R3 := fun t => t • EuclideanSpace.single 2 1
  have hγ : ∀ t, HasDerivAt γ (EuclideanSpace.single 2 1) t := fun t => by
    simpa [γ] using (hasDerivAt_id t).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hd : ∀ t, HasDerivAt (fun t => bumpS (γ t)) 0 t := fun t => by
    have h1 := ((contDiff_bumpS.differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have h2 : fderiv ℝ bumpS (γ t) (EuclideanSpace.single 2 1) = 0 := hall (γ t)
    rw [h2] at h1
    exact h1
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 0 1
  have h0 : bumpS (γ 0) = 1 := by
    simp only [γ, bumpS, zero_smul]
    rw [radialCutoff_eq_one (by norm_num) (by simp)]
    simp
  have h1 : bumpS (γ 1) = 0 := bumpS_eq_zero (by simp [γ])
  rw [h0, h1] at hconst
  exact one_ne_zero hconst

/-- Witness with a non-cancelling integrand. Take `E₁ = χ e₀`, `H₂ = ψ e₁`, `H₁ = E₂ = J₁ = 0` and
`J₂ = −(∂₂ψ) e₀`, where `ψ` is supported in the unit ball on which `χ = 1`. The reciprocity flux is
`E₁ × H₂ = ψ e₂` with divergence `∂₂ψ`, and `E₂ · J₁ − E₁ · J₂ = χ ∂₂ψ = ∂₂ψ`, so the local balance
holds. The integrand `E₁ · J₂ − E₂ · J₁ = −∂₂ψ` is non-zero at some point (lemma above), so the
theorem is used here where its conclusion `∫ ∂₂ψ = 0` is a genuine cancellation over space, not a
pointwise identity. The fields are not Maxwell solutions; the theorem takes the local identity as
a hypothesis. -/
example :
    ∫ x : R3, ((bumpC x • ![1, 0, 0] : Fin 3 → ℂ) ⬝ᵥ (-dBumpS x • ![1, 0, 0]) -
      (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ)) = 0 ∧
    ∃ x : R3, (bumpC x • ![1, 0, 0] : Fin 3 → ℂ) ⬝ᵥ (-dBumpS x • ![1, 0, 0]) -
      (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have hflux : reciprocityFluxSM (fun x => bumpC x • ![1, 0, 0]) (fun _ => 0) (fun _ => 0)
        (fun x => bumpS x • ![0, 1, 0]) = fun x => ![0, 0, bumpS x] := by
      funext x j
      have hmul : bumpC x * bumpS x = bumpS x := by
        rcases le_or_gt ‖x‖ 1 with hx | hx
        · simp [bumpC, radialCutoff_eq_one one_pos hx]
        · simp [bumpS_eq_zero hx.le]
      fin_cases j <;> simp [reciprocityFluxSM, cross_apply, hmul]
    refine lorentz_reciprocity_silver_mueller (2 : ℂ) 3 (by norm_num)
      (fun x => bumpC x • ![1, 0, 0]) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun x => bumpS x • ![0, 1, 0]) (fun x => -dBumpS x • ![1, 0, 0])
      (contDiff_bumpC.smul contDiff_const) contDiff_const contDiff_const
      (contDiff_bumpS.smul contDiff_const) HasCompactSupport.zero
      (hasCompactSupport_dBumpS.neg.smul_right) ?_ ?_ ?_ 0 ?_ ?_
    · intro x
      rw [hflux]
      have e0 : fderiv ℝ (fun y : R3 => (![0, 0, bumpS y] : Fin 3 → ℂ) 0) x = 0 := by simp
      have e1 : fderiv ℝ (fun y : R3 => (![0, 0, bumpS y] : Fin 3 → ℂ) 1) x = 0 := by simp
      have e2 : (fun y : R3 => (![0, 0, bumpS y] : Fin 3 → ℂ) 2) = bumpS := by funext y; simp
      simp only [cutoffDiv, cutoffPartial, Fin.sum_univ_three, e0, e1, e2]
      have := bumpC_mul_dBumpS x
      simp [dotProduct, Fin.sum_univ_three, dBumpS] at this ⊢
      linear_combination -this
    all_goals first
      | (refine tendsto_const_nhds.congr' ?_
         filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
         rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
         intro x hx
         have hx1 : 1 ≤ ‖x‖ := by linarith [hx.1]
         simp [silverMuellerResidual, bumpC_zero_on_shell hR hx, bumpS_eq_zero hx1])
      | (filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
         rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
         intro x hx
         simp [bumpC_zero_on_shell hR hx])
  · obtain ⟨x, hx⟩ := exists_dBumpS_ne_zero
    refine ⟨x, ?_⟩
    have := bumpC_mul_dBumpS x
    simp [dotProduct, Fin.sum_univ_three]
    refine ⟨fun h0 => hx ?_, hx⟩
    rw [← this, h0, zero_mul]

end Coelestis.Electromagnetism.Test
