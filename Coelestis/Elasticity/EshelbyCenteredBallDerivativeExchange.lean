import Coelestis.Elasticity.EshelbyCenteredBallCancellation
import Coelestis.Elasticity.EshelbyOffPoleVolumeDerivative
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# EA-14 · Centered-ball exchange of odd coordinate derivatives and volume integrals

At an interior evaluation point, a compact uniform source can be split
into a centered open ball and a compact outer region. The outer
derivatives pass through the integral by separation from the pole.
For an even scalar kernel, the ball potential has zero first and third
coordinate derivatives at its center. An integrable odd differentiated
kernel also has zero centered-ball integral. The smooth continuation
of the ball potential is supplied explicitly. This is the local
differentiation argument for Eshelby's ellipsoidal inclusion (1957),
DOI 10.1098/rspa.1957.0133. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Metric Set WithLp
open scoped Topology

namespace Coelestis.Elasticity

/-- A scalar volume potential evaluated in Cartesian coordinates. -/
noncomputable def eshelbyScalarVolumeIntegral (K : Set Position)
    (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∫ y in K, f (x - ofLp y)

private abbrev Cartesian := Fin 3 → ℝ
private noncomputable abbrev V := eshelbyScalarVolumeIntegral

private theorem eshelby_cartesian_line_derivative (x : Cartesian) (i : Fin 3) :
    HasDerivAt (kelvinTranslate x i) (Pi.single i (1 : ℝ)) 0 := by
  have hEq : kelvinTranslate x i = fun t : ℝ => x + t • Pi.single i (1 : ℝ) := by
    funext t j
    simp [kelvinTranslate, Pi.single_apply, smul_eq_mul]
  rw [hEq]
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : Cartesian)).const_add x

private theorem eshelby_cartesian_line_zero (x : Cartesian) (i : Fin 3) :
    kelvinTranslate x i 0 = x := by
  funext j
  simp [kelvinTranslate]

private theorem eshelby_cartesian_line_differentiable {f : Cartesian → ℝ} {x : Cartesian}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    DifferentiableAt ℝ (fun t : ℝ => f (kelvinTranslate x i t)) 0 :=
  (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (eshelby_cartesian_line_derivative x i)
    (eshelby_cartesian_line_zero x i).symm).differentiableAt

private theorem eshelby_partial_contDiff {f : Cartesian → ℝ} (n : ℕ) (i : Fin 3)
    (hf : ContDiff ℝ (n + 1 : ℕ) f) : ContDiff ℝ n (kelvinPartial f i) := by
  have hD : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hEq : kelvinPartial f i = fun x => fderiv ℝ f x (Pi.single i 1) := by
    funext x
    have h := (hf.differentiable (by simp) x).hasFDerivAt
    exact (h.comp_hasDerivAt_of_eq (0 : ℝ) (eshelby_cartesian_line_derivative x i)
      (eshelby_cartesian_line_zero x i).symm).deriv
  rw [hEq]
  exact hD.clm_apply contDiff_const

private theorem eshelby_line_eventuallyEq {U : Set Cartesian} (hU : IsOpen U) {f g : Cartesian → ℝ}
    (h : EqOn f g U) (i : Fin 3) (x : Cartesian) (hx : x ∈ U) :
    (fun t => f (kelvinTranslate x i t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => g (kelvinTranslate x i t)) := by
  have ht := (eshelby_cartesian_line_derivative x i).continuousAt
  have h0 : kelvinTranslate x i 0 = x := by funext j; simp [kelvinTranslate]
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, kelvinTranslate x i t ∈ U :=
    ht.preimage_mem_nhds (hU.mem_nhds (h0.symm ▸ hx))
  exact hNear.mono fun _ ht' => h ht'

/-- Coordinate derivatives agree on an open set where their scalar fields agree. -/
theorem eshelby_partial_eqOn {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    {f g : (Fin 3 → ℝ) → ℝ} (h : EqOn f g U) (i : Fin 3) :
    EqOn (kelvinPartial f i) (kelvinPartial g i) U :=
  fun x hx => (eshelby_line_eventuallyEq hU h i x hx).deriv_eq

private theorem eshelby_partial_add_eq (f g : Cartesian → ℝ) (x : Cartesian) (i : Fin 3)
    (hf : DifferentiableAt ℝ (fun t : ℝ => f (kelvinTranslate x i t)) 0)
    (hg : DifferentiableAt ℝ (fun t : ℝ => g (kelvinTranslate x i t)) 0) :
    kelvinPartial (fun y => f y + g y) i x = kelvinPartial f i x + kelvinPartial g i x := by
  exact (hf.hasDerivAt.add hg.hasDerivAt).deriv

private theorem eshelby_off_pole_cartesian_volume_derivative (K : Set Position) (hK : IsCompact K)
    (f g : Cartesian → ℝ) (hf : ContinuousOn f ({0}ᶜ : Set Cartesian))
    (hg : ContinuousOn g ({0}ᶜ : Set Cartesian)) (x : Cartesian) (i : Fin 3)
    (hx : (toLp 2 x : Position) ∉ K)
    (hD : ∀ z : Cartesian, z ≠ 0 → HasDerivAt (fun t : ℝ => f (kelvinTranslate z i t)) (g z) 0) :
    HasDerivAt (fun t : ℝ => V K f (kelvinTranslate x i t)) (V K g x) 0 := by
  let e : Position ≃L[ℝ] Cartesian :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let b : Position := toLp 2 (Pi.single i (1 : ℝ))
  have hOff (z : Position) (hz : z ≠ 0) : e z ≠ 0 := by
    intro h
    exact hz (e.injective (h.trans e.map_zero.symm))
  have hPath (z : Position) (t : ℝ) : e (z + t • b) = kelvinTranslate (e z) i t := by
    funext j
    change ofLp (z + t • b) j = _
    simp [b, e, kelvinTranslate, smul_eq_mul]
  have h' : ∀ z : Position, z ≠ 0 →
      HasDerivAt (fun t : ℝ => f (e (z + t • b))) (g (e z)) 0 := by
    intro z hz
    simpa only [hPath] using hD (e z) (hOff z hz)
  have h := eshelby_off_pole_volume_hasDerivAt K hK (f ∘ e) (g ∘ e)
    (hf.comp e.continuous.continuousOn fun z hz => hOff z hz)
    (hg.comp e.continuous.continuousOn fun z hz => hOff z hz) (toLp 2 x) b hx h'
  have hF : (fun t : ℝ => ∫ y in K, (f ∘ e) (toLp 2 x + t • b - y)) =
      fun t => V K f (kelvinTranslate x i t) := by
    funext t
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change f (e (toLp 2 x + t • b - y)) = f (kelvinTranslate x i t - ofLp y)
      rw [e.map_sub, hPath]
      rfl
  have hG : (∫ y in K, (g ∘ e) (toLp 2 x - y)) = V K g x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change g (e (toLp 2 x - y)) = g (x - ofLp y)
      rw [e.map_sub]
      rfl
  rw [hF, hG] at h
  exact h

/-- Translating the source ball and observation point by the same vector preserves the volume potential. -/
theorem eshelby_volume_ball_translation (x z : Fin 3 → ℝ) (r : ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    eshelbyScalarVolumeIntegral (ball (toLp 2 x : Position) r) f (x + z) =
      eshelbyScalarVolumeIntegral (ball (0 : Position) r) f z := by
  let p : Position := toLp 2 x
  have hM := measurePreserving_add_left (volume : Measure Position) p
  have hPre : (fun y : Position => p + y) ⁻¹' ball p r = ball 0 r := by
    ext y
    rw [mem_preimage, mem_ball, mem_ball, dist_eq_norm, dist_zero_right]
    rw [show p + y - p = y by abel]
  have h := hM.setIntegral_preimage_emb (Homeomorph.addLeft p).measurableEmbedding
    (fun y : Position => f (x + z - ofLp y)) (ball p r)
  rw [hPre] at h
  refine h.symm.trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change f (x + z - ofLp (p + y)) = f (z - ofLp y)
    rw [ofLp_add]
    congr 1
    change x + z - (x + ofLp y) = _
    abel

private theorem eshelby_partial_translate (f : Cartesian → ℝ) (x z : Cartesian) (i : Fin 3) :
    kelvinPartial (fun y => f (x + y)) i z = kelvinPartial f i (x + z) := by
  unfold kelvinPartial
  have hEq : (fun t => f (x + kelvinTranslate z i t)) =
      (fun t => f (kelvinTranslate (x + z) i t)) := by
    funext t
    apply congrArg f
    funext j
    simp only [kelvinTranslate, Pi.add_apply]
    ring
  rw [hEq]

private theorem eshelby_split_ball_volume (K : Set Position) (x : Cartesian) (r : ℝ)
    (hB : ball (toLp 2 x : Position) r ⊆ K) (f : Cartesian → ℝ) (z : Cartesian)
    (hInt : IntegrableOn (fun y : Position => f (z - ofLp y)) K) :
    V K f z = V (ball (toLp 2 x : Position) r) f z +
      V (K \ ball (toLp 2 x : Position) r) f z := by
  unfold V eshelbyScalarVolumeIntegral
  rw [setIntegral_sdiff₀ measurableSet_ball.nullMeasurableSet hInt hB]
  ring

/-- An even ball potential and an odd differentiated kernel give no first-derivative contribution at the center. -/
theorem eshelby_centered_ball_first_volume_derivative (K : Set Position) (hK : IsCompact K)
    (x : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) (hB : ball (toLp 2 x : Position) r ⊆ K)
    (f₀ f₁ : (Fin 3 → ℝ) → ℝ) (i : Fin 3)
    (hEven : Function.Even f₀) (hOdd : Function.Odd f₁)
    (hF₀ : ContinuousOn f₀ ({0}ᶜ : Set (Fin 3 → ℝ)))
    (hF₁ : ContinuousOn f₁ ({0}ᶜ : Set (Fin 3 → ℝ)))
    (hD₁ : ∀ z, z ≠ 0 → HasDerivAt (fun t : ℝ => f₀ (kelvinTranslate z i t)) (f₁ z) 0)
    (hInt₀ : ∀ z, IntegrableOn (fun y : Position => f₀ (z - ofLp y)) K)
    (hInt₁ : IntegrableOn (fun y : Position => f₁ (x - ofLp y)) K)
    (p : (Fin 3 → ℝ) → ℝ) (hp : ContDiff ℝ 1 p)
    (hP : EqOn (eshelbyScalarVolumeIntegral (ball (toLp 2 x : Position) r) f₀) p
      {z | (toLp 2 z : Position) ∈ ball (toLp 2 x : Position) r}) :
    HasDerivAt (fun t => eshelbyScalarVolumeIntegral K f₀ (kelvinTranslate x i t))
      (eshelbyScalarVolumeIntegral K f₁ x) 0 := by
  let B := ball (toLp 2 x : Position) r
  let A := K \ B
  let U := {z : Cartesian | (toLp 2 z : Position) ∈ B}
  have hA : IsCompact A := hK.diff isOpen_ball
  have hU : IsOpen U := isOpen_ball.preimage (PiLp.continuous_toLp 2 _)
  have hxU : x ∈ U := by
    change (toLp 2 x : Position) ∈ ball (toLp 2 x) r
    exact mem_ball_self hr
  have hOff : (toLp 2 x : Position) ∉ A := fun h => h.2 hxU
  have hStep := eshelby_off_pole_cartesian_volume_derivative A hA f₀ f₁ hF₀ hF₁ x i hOff hD₁
  have hSplit : EqOn (V K f₀) (fun z => p z + V A f₀ z) U := by
    intro z hz
    exact (eshelby_split_ball_volume K x r hB f₀ z (hInt₀ z)).trans
      (congrArg (· + V A f₀ z) (hP hz))
  let J := fun z : Cartesian => V B f₀ (x + z)
  have hJE : Function.Even J := by
    intro z
    change eshelbyScalarVolumeIntegral B f₀ (x + -z) = eshelbyScalarVolumeIntegral B f₀ (x + z)
    rw [eshelby_volume_ball_translation x (-z) r f₀, eshelby_volume_ball_translation x z r f₀]
    have hEven' : Function.Even (fun y : Position => f₀ (ofLp y)) := by
      intro y
      change f₀ (ofLp (-y)) = f₀ (ofLp y)
      rw [ofLp_neg, hEven]
    exact eshelby_centered_ball_potential_even r (fun y : Position => f₀ (ofLp y)) hEven' (toLp 2 z)
  have hJ := (eshelby_even_potential_odd_partials_center J hJE i i i).1
  change kelvinPartial (fun z => V B f₀ (x + z)) i 0 = 0 at hJ
  rw [eshelby_partial_translate, add_zero] at hJ
  have hPzero : kelvinPartial p i x = 0 := (eshelby_partial_eqOn hU hP i hxU).symm.trans hJ
  have hBall₁ : V B f₁ x = 0 := by
    have hOdd' : Function.Odd (fun y : Position => f₁ (-ofLp y)) := by
      intro y
      change f₁ (-ofLp (-y)) = -f₁ (-ofLp y)
      rw [ofLp_neg, neg_neg, hOdd (ofLp y), neg_neg]
    calc
      V B f₁ x = V (ball (0 : Position) r) f₁ 0 := by
        simpa only [add_zero] using eshelby_volume_ball_translation x 0 r f₁
      _ = 0 := by
        simpa only [eshelbyScalarVolumeIntegral, zero_sub] using
          eshelby_centered_ball_integral_odd r (fun y : Position => f₁ (-ofLp y)) hOdd'
  have hPSmooth : DifferentiableAt ℝ (fun t : ℝ => p (kelvinTranslate x i t)) 0 :=
    eshelby_cartesian_line_differentiable (hp.differentiable (by norm_num) x) i
  have hSplitDeriv : HasDerivAt (fun t : ℝ => p (kelvinTranslate x i t) + V A f₀ (kelvinTranslate x i t))
      (kelvinPartial p i x + V A f₁ x) 0 := hPSmooth.hasDerivAt.add hStep
  have hValue : V K f₁ x = V A f₁ x :=
    (eshelby_split_ball_volume K x r hB f₁ x hInt₁).trans (by rw [hBall₁, zero_add])
  rw [hPzero, zero_add, ← hValue] at hSplitDeriv
  exact hSplitDeriv.congr_of_eventuallyEq (eshelby_line_eventuallyEq hU hSplit i x hxU)

set_option maxHeartbeats 720000 in
/-- A first or third directional derivative has no contribution from a centered even ball potential. -/
theorem eshelby_centered_ball_third_volume_derivative (K : Set Position) (hK : IsCompact K)
    (x : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) (hB : ball (toLp 2 x : Position) r ⊆ K)
    (f₀ f₁ f₂ f₃ : (Fin 3 → ℝ) → ℝ) (i j k : Fin 3)
    (hEven : Function.Even f₀) (hOdd : Function.Odd f₃)
    (hF₀ : ContinuousOn f₀ ({0}ᶜ : Set (Fin 3 → ℝ)))
    (hF₁ : ContinuousOn f₁ ({0}ᶜ : Set (Fin 3 → ℝ)))
    (hF₂ : ContinuousOn f₂ ({0}ᶜ : Set (Fin 3 → ℝ)))
    (hF₃ : ContinuousOn f₃ ({0}ᶜ : Set (Fin 3 → ℝ)))
    (hD₁ : ∀ z, z ≠ 0 → HasDerivAt (fun t : ℝ => f₀ (kelvinTranslate z i t)) (f₁ z) 0)
    (hD₂ : ∀ z, z ≠ 0 → HasDerivAt (fun t : ℝ => f₁ (kelvinTranslate z j t)) (f₂ z) 0)
    (hD₃ : ∀ z, z ≠ 0 → HasDerivAt (fun t : ℝ => f₂ (kelvinTranslate z k t)) (f₃ z) 0)
    (hInt₀ : ∀ z, IntegrableOn (fun y : Position => f₀ (z - ofLp y)) K)
    (hInt₃ : IntegrableOn (fun y : Position => f₃ (x - ofLp y)) K)
    (p : (Fin 3 → ℝ) → ℝ) (hp : ContDiff ℝ 3 p)
    (hP : EqOn (eshelbyScalarVolumeIntegral (ball (toLp 2 x : Position) r) f₀) p
      {z | (toLp 2 z : Position) ∈ ball (toLp 2 x : Position) r}) :
    HasDerivAt (fun t => kelvinPartial (kelvinPartial (eshelbyScalarVolumeIntegral K f₀) i) j
      (kelvinTranslate x k t)) (eshelbyScalarVolumeIntegral K f₃ x) 0 := by
  let B := ball (toLp 2 x : Position) r
  let A := K \ B
  let U := {z : Cartesian | (toLp 2 z : Position) ∈ B}
  have hA : IsCompact A := hK.diff isOpen_ball
  have hU : IsOpen U := isOpen_ball.preimage (PiLp.continuous_toLp 2 _)
  have hxU : x ∈ U := by
    change (toLp 2 x : Position) ∈ ball (toLp 2 x) r
    exact mem_ball_self hr
  have hOff (z : Cartesian) (hz : z ∈ U) : (toLp 2 z : Position) ∉ A :=
    fun h => h.2 hz
  have hStep₁ (z : Cartesian) (hz : z ∈ U) :=
    eshelby_off_pole_cartesian_volume_derivative A hA f₀ f₁ hF₀ hF₁ z i (hOff z hz) hD₁
  have hStep₂ (z : Cartesian) (hz : z ∈ U) :=
    eshelby_off_pole_cartesian_volume_derivative A hA f₁ f₂ hF₁ hF₂ z j (hOff z hz) hD₂
  have hStep₃ (z : Cartesian) (hz : z ∈ U) :=
    eshelby_off_pole_cartesian_volume_derivative A hA f₂ f₃ hF₂ hF₃ z k (hOff z hz) hD₃
  have hp₁ : ContDiff ℝ 2 (kelvinPartial p i) := eshelby_partial_contDiff 2 i hp
  have hp₂ : ContDiff ℝ 1 (kelvinPartial (kelvinPartial p i) j) := eshelby_partial_contDiff 1 j hp₁
  have hSplit : EqOn (V K f₀) (fun z => p z + V A f₀ z) U := by
    intro z hz
    exact (eshelby_split_ball_volume K x r hB f₀ z (hInt₀ z)).trans
      (congrArg (· + V A f₀ z) (hP hz))
  have hFull₁ : EqOn (kelvinPartial (V K f₀) i) (fun z => kelvinPartial p i z + V A f₁ z) U := by
    intro z hz
    rw [eshelby_partial_eqOn hU hSplit i hz]
    rw [eshelby_partial_add_eq p (V A f₀) z i
      (eshelby_cartesian_line_differentiable (hp.differentiable (by norm_num) z) i)
      (hStep₁ z hz).differentiableAt]
    exact congrArg (kelvinPartial p i z + ·) (hStep₁ z hz).deriv
  have hFull₂ : EqOn (kelvinPartial (kelvinPartial (V K f₀) i) j)
      (fun z => kelvinPartial (kelvinPartial p i) j z + V A f₂ z) U := by
    intro z hz
    rw [eshelby_partial_eqOn hU hFull₁ j hz]
    rw [eshelby_partial_add_eq (kelvinPartial p i) (V A f₁) z j
      (eshelby_cartesian_line_differentiable (hp₁.differentiable (by norm_num) z) j)
      (hStep₂ z hz).differentiableAt]
    exact congrArg (kelvinPartial (kelvinPartial p i) j z + ·) (hStep₂ z hz).deriv
  have hp₂At : DifferentiableAt ℝ
      (fun t : ℝ => kelvinPartial (kelvinPartial p i) j (kelvinTranslate x k t)) 0 :=
    eshelby_cartesian_line_differentiable (hp₂.differentiable (by norm_num) x) k
  have hMain : HasDerivAt (fun t : ℝ =>
      kelvinPartial (kelvinPartial p i) j (kelvinTranslate x k t) + V A f₂ (kelvinTranslate x k t))
      (kelvinPartial (kelvinPartial (kelvinPartial p i) j) k x + V A f₃ x) 0 :=
    hp₂At.hasDerivAt.add (hStep₃ x hxU)
  let J := fun z : Cartesian => V B f₀ (x + z)
  have hJE : Function.Even J := by
    intro z
    change eshelbyScalarVolumeIntegral B f₀ (x + -z) = eshelbyScalarVolumeIntegral B f₀ (x + z)
    rw [eshelby_volume_ball_translation x (-z) r f₀, eshelby_volume_ball_translation x z r f₀]
    have hEven' : Function.Even (fun y : Position => f₀ (ofLp y)) := by
      intro y
      change f₀ (ofLp (-y)) = f₀ (ofLp y)
      rw [ofLp_neg, hEven]
    have h := eshelby_centered_ball_potential_even r (fun y : Position => f₀ (ofLp y)) hEven'
    exact h (toLp 2 z)
  have hJ := (eshelby_even_potential_odd_partials_center J hJE i j k).2
  have hShift₁ : kelvinPartial J i = fun z => kelvinPartial (V B f₀) i (x + z) :=
    funext fun z => eshelby_partial_translate (V B f₀) x z i
  have hShift₂ : kelvinPartial (kelvinPartial J i) j = fun z => kelvinPartial (kelvinPartial (V B f₀) i) j (x + z) := by
    rw [hShift₁]
    exact funext fun z => eshelby_partial_translate (kelvinPartial (V B f₀) i) x z j
  rw [hShift₂, eshelby_partial_translate, add_zero] at hJ
  have hPeq₁ := eshelby_partial_eqOn hU hP i
  have hPeq₂ := eshelby_partial_eqOn hU hPeq₁ j
  have hPeq₃ := eshelby_partial_eqOn hU hPeq₂ k hxU
  have hPzero : kelvinPartial (kelvinPartial (kelvinPartial p i) j) k x = 0 := hPeq₃.symm.trans hJ
  have hBall₃ : V B f₃ x = 0 := by
    have hOdd' : Function.Odd (fun y : Position => f₃ (-ofLp y)) := by
      intro y
      change f₃ (-ofLp (-y)) = -f₃ (-ofLp y)
      rw [ofLp_neg, neg_neg, hOdd (ofLp y), neg_neg]
    calc
      V B f₃ x = V (ball (0 : Position) r) f₃ 0 := by
        simpa only [add_zero] using eshelby_volume_ball_translation x 0 r f₃
      _ = 0 := by
        simpa only [eshelbyScalarVolumeIntegral, zero_sub] using
          eshelby_centered_ball_integral_odd r (fun y : Position => f₃ (-ofLp y)) hOdd'
  have hValue : V K f₃ x = V A f₃ x :=
    (eshelby_split_ball_volume K x r hB f₃ x hInt₃).trans (by rw [hBall₃, zero_add])
  rw [hPzero, zero_add, ← hValue] at hMain
  exact hMain.congr_of_eventuallyEq (eshelby_line_eventuallyEq hU hFull₂ k x hxU)

end Coelestis.Elasticity
