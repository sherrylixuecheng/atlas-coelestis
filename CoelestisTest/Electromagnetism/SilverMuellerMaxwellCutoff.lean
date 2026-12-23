import Coelestis.Electromagnetism.SilverMuellerMaxwellCutoff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# EL-72 (scoped result for EL-45) · Maxwell cutoff reciprocity tests

The zero fields and sources satisfy every premise at unit frequency and
unit vacuum coefficients. A constant electric field with no magnetic
component gives an independent value of the radiation residual.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Matrix
open scoped Topology

local notation "R3" => EuclideanSpace ℝ (Fin 3)

example :
    ∫ _x : R3, (((0 : Fin 3 → ℂ) ⬝ᵥ 0) - ((0 : Fin 3 → ℂ) ⬝ᵥ 0)) = 0 := by
  refine lorentz_reciprocity_maxwell_of_silver_mueller_decay 1 1 1 one_pos one_pos
    (fun _ => 1) (fun _ => 1)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    ?_ ?_ contDiff_const contDiff_const contDiff_const contDiff_const
    ?_ ?_ ?_ ?_ ?_ ?_ 0 (fun _ => 0) tendsto_const_nhds ?_ ?_
  · simp
  · simp
  · exact HasCompactSupport.zero
  · exact HasCompactSupport.zero
  · intro x
    simp [phasorCurl, phasorPartial]
  · intro x
    simp [phasorCurl, phasorPartial]
  · intro x
    simp [phasorCurl, phasorPartial]
  · intro x
    simp [phasorCurl, phasorPartial]
  · exact Eventually.of_forall fun R x hx => by simp
  · exact Eventually.of_forall fun R x hx => by
      simp [silverMuellerResidual]

example (x : R3) :
    silverMuellerResidual 2 3 (fun _ => ![1, 0, 0]) (fun _ => 0) x = ![2, 0, 0] := by
  ext i
  fin_cases i <;> norm_num [silverMuellerResidual]


/-! ### A non-zero time-harmonic Maxwell witness at `ω = 1`

In vacuum (`ε = μ = 1`, `a = b = 1`) take a smooth compactly supported electric field `E`, set
`H = −i ∇ × E` and `J = ∇ × H + i E`. Then Faraday's law `∇ × E = i H` and Ampère's law
`∇ × H = −i E + J` hold everywhere by construction, `J` is compactly supported, and outside the
support every field vanishes, so the far-field estimates hold with `A = 0`, `δ = 0`. With
`E₁ = φ e₀`, `E₂ = ψ e₁` for two smooth bumps (`φ = 1` on the unit ball, `ψ = 1` on the ball of
radius `1/2`), the theorem gives `∫ (E₁ · J₂ − E₂ · J₁) = 0` for non-zero fields oscillating at
`ω = 1`. This is a non-radiating (compactly supported) configuration: a genuinely outgoing field
with `|E| ~ 1/R` would need the outgoing spherical-wave solution, which is not available here. -/

private lemma curl_eq_zero_of_eventually {F : R3 → Fin 3 → ℂ} {x : R3}
    (hF : F =ᶠ[𝓝 x] fun _ => 0) : phasorCurl F x = 0 := by
  have hj : ∀ j, fderiv ℝ (fun y => F y j) x = 0 := fun j => by
    have : (fun y => F y j) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := hF.mono fun y hy => by simp [hy]
    rw [this.fderiv_eq]; simp
  ext i
  fin_cases i <;> simp [phasorCurl, phasorPartial, hj]

private lemma contDiff_phasorPartial {F : R3 → Fin 3 → ℂ} (hF : ContDiff ℝ 2 F) (i j : Fin 3) :
    ContDiff ℝ 1 (phasorPartial F i j) := by
  have hj : ContDiff ℝ 2 (fun y => F y j) := contDiff_pi.1 hF j
  exact (hj.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma contDiff_curl {F : R3 → Fin 3 → ℂ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (fun x => -Complex.I • phasorCurl F x) := by
  have hc : ContDiff ℝ 1 (fun x => phasorCurl F x) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · change ContDiff ℝ 1 (fun x => phasorPartial F 1 2 x - phasorPartial F 2 1 x)
      exact (contDiff_phasorPartial hF 1 2).sub (contDiff_phasorPartial hF 2 1)
    · change ContDiff ℝ 1 (fun x => phasorPartial F 2 0 x - phasorPartial F 0 2 x)
      exact (contDiff_phasorPartial hF 2 0).sub (contDiff_phasorPartial hF 0 2)
    · change ContDiff ℝ 1 (fun x => phasorPartial F 0 1 x - phasorPartial F 1 0 x)
      exact (contDiff_phasorPartial hF 0 1).sub (contDiff_phasorPartial hF 1 0)
  exact (contDiff_const (c := -Complex.I)).smul hc

/-- The fields built from a bump `f` and a direction `v`, vanishing for `‖x‖ > r`. -/
private noncomputable def bumpE (f : ContDiffBump (0 : R3)) (v : Fin 3 → ℂ) (x : R3) :
    Fin 3 → ℂ := ((f x : ℝ) : ℂ) • v

private noncomputable def bumpHf (f : ContDiffBump (0 : R3)) (v : Fin 3 → ℂ) (x : R3) :
    Fin 3 → ℂ := -Complex.I • phasorCurl (bumpE f v) x

private noncomputable def bumpJ (f : ContDiffBump (0 : R3)) (v : Fin 3 → ℂ) (x : R3) :
    Fin 3 → ℂ := phasorCurl (bumpHf f v) x + Complex.I • bumpE f v x

private lemma contDiff_bumpE (f : ContDiffBump (0 : R3)) (v : Fin 3 → ℂ) :
    ContDiff ℝ 2 (bumpE f v) :=
  (Complex.ofRealCLM.contDiff.comp f.contDiff).smul contDiff_const

private lemma bumpE_eventually (f : ContDiffBump (0 : R3)) (v : Fin 3 → ℂ) {x : R3}
    (hx : f.rOut < ‖x‖) : bumpE f v =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (show x ∈ {y : R3 | f.rOut < ‖y‖} from hx)] with y hy
  have : f y = 0 := f.zero_of_le_dist (by simpa using le_of_lt hy)
  simp [bumpE, this]

private lemma bumpHf_eventually (f : ContDiffBump (0 : R3)) (v : Fin 3 → ℂ) {x : R3}
    (hx : f.rOut < ‖x‖) : bumpHf f v =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (show x ∈ {y : R3 | f.rOut < ‖y‖} from hx)] with y hy
  simp [bumpHf, curl_eq_zero_of_eventually (bumpE_eventually f v hy)]

private lemma bumpJ_eq_zero (f : ContDiffBump (0 : R3)) (v : Fin 3 → ℂ) {x : R3}
    (hx : f.rOut < ‖x‖) : bumpJ f v x = 0 := by
  simp [bumpJ, curl_eq_zero_of_eventually (bumpHf_eventually f v hx),
    (bumpE_eventually f v hx).self_of_nhds]

private lemma hasCompactSupport_bumpJ (f : ContDiffBump (0 : R3)) (v : Fin 3 → ℂ) :
    HasCompactSupport (bumpJ f v) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : R3) f.rOut) fun x hx =>
    bumpJ_eq_zero f v (by simpa using hx)

private lemma faraday_bump (f : ContDiffBump (0 : R3)) (v : Fin 3 → ℂ) (x : R3) :
    phasorCurl (bumpE f v) x =
      (Complex.I * ((1 : ℝ) : ℂ)) • ((1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ bumpHf f v x) := by
  simp [bumpHf, smul_smul]

private lemma ampere_bump (f : ContDiffBump (0 : R3)) (v : Fin 3 → ℂ) (x : R3) :
    phasorCurl (bumpHf f v) x =
      -(Complex.I * ((1 : ℝ) : ℂ)) • ((1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ bumpE f v x) +
        bumpJ f v x := by
  simp [bumpJ]

/-- Outside the support every field of the construction vanishes on large shells. -/
private lemma shell_out (f : ContDiffBump (0 : R3)) {R : ℝ} (hR : f.rOut < R) {x : R3}
    (hx : x ∈ radialShell R) : f.rOut < ‖x‖ := lt_of_lt_of_le hR hx.1

private noncomputable def bigBump : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩
private noncomputable def smallBump : ContDiffBump (0 : R3) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Witness: non-zero vacuum Maxwell fields at `ω = 1` satisfy every hypothesis, and the theorem
gives the vanishing reaction integral. -/
example :
    ∫ x : R3, (bumpE bigBump ![1, 0, 0] x ⬝ᵥ bumpJ smallBump ![0, 1, 0] x -
      bumpE smallBump ![0, 1, 0] x ⬝ᵥ bumpJ bigBump ![1, 0, 0] x) = 0 := by
  refine lorentz_reciprocity_maxwell_of_silver_mueller_decay 1 1 1 one_pos one_pos
    (fun _ => 1) (fun _ => 1)
    (bumpE bigBump ![1, 0, 0]) (bumpHf bigBump ![1, 0, 0]) (bumpJ bigBump ![1, 0, 0])
    (bumpE smallBump ![0, 1, 0]) (bumpHf smallBump ![0, 1, 0]) (bumpJ smallBump ![0, 1, 0])
    (fun _ => by simp) (fun _ => by simp)
    ((contDiff_bumpE _ _).of_le (by norm_num)) (contDiff_curl (contDiff_bumpE _ _))
    ((contDiff_bumpE _ _).of_le (by norm_num)) (contDiff_curl (contDiff_bumpE _ _))
    (hasCompactSupport_bumpJ _ _) (hasCompactSupport_bumpJ _ _)
    (faraday_bump _ _) (ampere_bump _ _) (faraday_bump _ _) (ampere_bump _ _)
    0 (fun _ => 0) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with R hR x hx
    have h1 := shell_out bigBump (R := R) (by simpa [bigBump] using hR) hx
    have h2 := shell_out smallBump (R := R) (by simp [smallBump]; linarith) hx
    simp [(bumpE_eventually _ _ h1).self_of_nhds, (bumpE_eventually _ _ h2).self_of_nhds]
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with R hR x hx
    have h1 := shell_out bigBump (R := R) (by simpa [bigBump] using hR) hx
    have h2 := shell_out smallBump (R := R) (by simp [smallBump]; linarith) hx
    simp [silverMuellerResidual, (bumpE_eventually _ _ h1).self_of_nhds,
      (bumpE_eventually _ _ h2).self_of_nhds, (bumpHf_eventually _ _ h1).self_of_nhds,
      (bumpHf_eventually _ _ h2).self_of_nhds]

/-- Known answer: the first field is non-zero, `E₁(0) = e₀`. -/
example : bumpE bigBump ![1, 0, 0] 0 = ![1, 0, 0] := by
  have : bigBump (0 : R3) = 1 := bigBump.one_of_mem_closedBall (by simp [bigBump])
  simp [bumpE, this]

end Coelestis.Electromagnetism
