import Mathlib
import Coelestis.Electromagnetism.KirchhoffHalfSpaceSommerfeld

/-!
# EL-10 · Kirchhoff's half-space integral: vanishing fields and the integral over the whole screen

Scalar, monochromatic diffraction in `ℝ³`, real wavenumber `k`, screen `x₂ = c`, observation
point `p = (x, c + z)` with `z > 0`. `Electromagnetism.KirchhoffHalfSpaceSommerfeld` shows that
the Kirchhoff screen integrals over the rectangles `[-L, L]²` converge to `u(p)` when `u` is `C²`,
solves `Δu + k²u = 0` in the half-space `x₂ ≥ c`, decays like `M/|x|` (`hDecay`) and satisfies the
gradient Sommerfeld condition `|∂ᵢu - ik x̂ᵢ u| = o(1/|x|)` (`hSommerfeld`). This module removes
two restrictions of that result, one at a time.

1. **`hDecay` is weakened to `u → 0`.** The five far faces only need `u(x) → 0` uniformly as
   `|x| → ∞` in the half-space (`hVanish`), not the rate `M/|x|`:
   `kirchhoffScreenRemainder_tendsto_zero_of_vanishing` and
   `kirchhoff_halfspace_screen_tendsto_of_vanishing`. The old hypothesis implies the new one
   (`halfSpace_vanishing_of_decay`).
2. **The rectangle limit becomes an integral over the whole screen plane.** If the Kirchhoff
   integrand of the traces is Lebesgue integrable on the plane, `u(p)` equals the Kirchhoff
   integral over the whole plane (`kirchhoff_halfspace_plane_integral`). Integrability itself is
   derived (`integrable_kirchhoffIntegrand_of_rate`) from the `M/|x|` decay of the trace of `u`
   and the quantitative Sommerfeld rate `|∂₂u - ik x̂₂ u| ≤ C/|x|²` on the screen plane, the
   rate that the far-field expansion `u = e^{ikr}/r (F(x̂) + O(1/r))` of a radiating solution
   gives; `kirchhoff_halfspace_plane_integral_of_rate` combines both.

Proof sketch. (1) With `y = x - p`, `ρ = |y|`, the pointwise bound of the far-face integrand
`|G∂ᵢu - u∂ᵢG| ≤ (ε + δ(2|k||p| + 2))/(2π|x|²)` holds when `|u(x)| ≤ δ`
(`norm_kirchhoffGreenFlux3_le_of_vanishing`, from the `M/|x|` bound with `M = δ|x|`); each far
face of area at most `4L²` then contributes at most `2(ε + δK)/π`. (2) The rectangles increase
to the plane, so the monotone convergence of set integrals identifies the limit, and the limit is
unique. On the plane the integrand is `-4π` times the Green current `G∂₂u - u∂₂G` at the screen
point (`kirchhoffIntegrand_eq_flux`), hence `O(|x|⁻³)` under the rate hypotheses, and
`(1 + |r|)⁻³` is integrable on `ℝ²`.

Not covered: the derivation of the gradient Sommerfeld condition, of `u → 0` and of the
quantitative rates from the radial Sommerfeld condition alone (Wilcox–Atkinson expansion);
oblique incidence; Rayleigh–Sommerfeld forms.

Catalogue: EL-10 (draft toward the half-space Kirchhoff integral). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Real Set
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The decay bound `|u| ≤ M/|x|` in the half-space implies uniform vanishing at infinity. -/
theorem halfSpace_vanishing_of_decay (c : ℝ) (u : E3 → ℂ)
    (hDecay : ∃ M R₀ : ℝ, ∀ y : E3, c ≤ y 2 → R₀ ≤ ‖y‖ → ‖u y‖ ≤ M / ‖y‖) :
    ∀ δ > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ‖u y‖ ≤ δ := by
  obtain ⟨M, R₀, hM⟩ := hDecay
  intro δ hδ
  refine ⟨max (max R₀ 1) (|M| / δ), fun y hy hR => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨⟨hR₀, h1⟩, hMδ⟩ := hR
  have hy0 : 0 < ‖y‖ := by linarith
  refine (hM y hy hR₀).trans ?_
  rw [div_le_iff₀ hy0]
  have := (div_le_iff₀ hδ).1 hMδ
  nlinarith [le_abs_self M]

/-- **Pointwise bound on the Kirchhoff integrand for a vanishing field.** If `|x| ≥ 2|p|`,
`|u(x)| ≤ δ` and `|∂ᵢu(x) - ik (xᵢ/|x|) u(x)| ≤ ε/|x|`, then
`|G(x-p)∂ᵢu(x) - u(x)∂ᵢG(x-p)| ≤ (ε + δ(2|k||p| + 2))/(2π|x|²)`. -/
theorem norm_kirchhoffGreenFlux3_le_of_vanishing (k : ℝ) (u : E3 → ℂ) (p x : E3) (i : Fin 3)
    {δ ε : ℝ} (hx : 0 < ‖x‖) (hp : 2 * ‖p‖ ≤ ‖x‖) (hu : ‖u x‖ ≤ δ)
    (hgrad : ‖kirchhoffPartial3 u i x - (k : ℂ) * Complex.I * ((x i / ‖x‖ : ℝ) : ℂ) * u x‖ ≤
      ε / ‖x‖) :
    ‖kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - p)) u i x‖ ≤
      (ε + δ * (2 * |k| * ‖p‖ + 2)) / (2 * π * ‖x‖ ^ 2) := by
  have hu' : ‖u x‖ ≤ (δ * ‖x‖) / ‖x‖ := by rwa [mul_div_cancel_right₀ _ hx.ne']
  have h := norm_kirchhoffGreenFlux3_le_of_sommerfeld k u p x i hx hp hu' hgrad
  have heq : δ * ‖x‖ * (2 * |k| * ‖p‖ + 2) / ‖x‖ = δ * (2 * |k| * ‖p‖ + 2) := by
    rw [mul_right_comm, mul_div_cancel_right₀ _ hx.ne']
  rwa [heq] at h

/-- **The five far faces vanish for a field tending to zero.** If `u → 0` uniformly at infinity
in the half-space `x₂ ≥ c` and satisfies the gradient Sommerfeld condition there, the contribution
of the five faces other than the screen face of the box `[-L, L]² × [c, L]` tends to `0` as
`L → ∞`, for every observation point `p`. -/
theorem kirchhoffScreenRemainder_tendsto_zero_of_vanishing (k c : ℝ) (u : E3 → ℂ) (p : E3)
    (hVanish : ∀ δ > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ‖u y‖ ≤ δ)
    (hSommerfeld : ∀ ε > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ∀ i : Fin 3,
      ‖kirchhoffPartial3 u i y - (k : ℂ) * Complex.I * ((y i / ‖y‖ : ℝ) : ℂ) * u y‖ ≤
        ε / ‖y‖) :
    Tendsto (fun L : ℝ =>
      kirchhoffScreenRemainder k u p (halfSpaceBoxLower c L) (halfSpaceBoxUpper L))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  set K : ℝ := 2 * |k| * ‖p‖ + 2 with hK
  have hK0 : 0 < K := by positivity
  set ε : ℝ := η / 20 with hεdef
  have hε : 0 < ε := by positivity
  set δ : ℝ := η / (20 * K) with hδdef
  have hδ : 0 < δ := by positivity
  have hδK : δ * K = η / 20 := by rw [hδdef]; field_simp
  obtain ⟨R, hR⟩ := hSommerfeld ε hε
  obtain ⟨R₁, hR₁⟩ := hVanish δ hδ
  refine ⟨max (max R₁ R) (max (2 * ‖p‖) (max |c| 1)), fun L hL => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨hLR₁, hLR⟩, hLp, hLc, hL1⟩ := hL
  have hL0 : 0 < L := by linarith
  have hab : halfSpaceBoxLower c L ≤ halfSpaceBoxUpper L := fun j =>
    by linarith [(halfSpaceBox_side c L hLc j).1]
  -- pointwise bound on every far face
  set C : ℝ := (ε + δ * K) / (2 * π * L ^ 2) with hC
  have hpt : ∀ (i : Fin 3) (y : Fin 3 → ℝ), y ∈ Icc (halfSpaceBoxLower c L) (halfSpaceBoxUpper L) →
      |y i| = L →
      ‖kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - p)) u i (WithLp.toLp 2 y)‖ ≤ C := by
    intro i y hy hyi
    set Y : E3 := WithLp.toLp 2 y
    have hYi : |Y i| = L := hyi
    have hnorm : L ≤ ‖Y‖ := by
      have := PiLp.norm_apply_le Y i
      rw [Real.norm_eq_abs, hYi] at this; exact this
    have hY0 : 0 < ‖Y‖ := by linarith
    have hc2 : c ≤ Y 2 := by
      have := hy.1 2
      simpa [halfSpaceBoxLower] using this
    have hb := norm_kirchhoffGreenFlux3_le_of_vanishing k u p Y i hY0 (by linarith)
      (hR₁ Y hc2 (by linarith)) (hR Y hc2 (by linarith) i)
    refine hb.trans ?_
    rw [hC, ← hK]
    have hden : 2 * π * L ^ 2 ≤ 2 * π * ‖Y‖ ^ 2 := by gcongr
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  -- each face is at most `C · 4L²`
  have hface : ∀ (i : Fin 3) (v : ℝ), v ∈ Icc (halfSpaceBoxLower c L i) (halfSpaceBoxUpper L i) →
      |v| = L →
      ‖kirchhoffBoxFace k u p (halfSpaceBoxLower c L) (halfSpaceBoxUpper L) i v‖ ≤
        C * (2 * L) ^ 2 := by
    intro i v hv hvL
    have h := norm_kirchhoffBoxFace_le k u p _ _ hab i v hv C
      (fun y hy hyi => hpt i y hy (by rw [hyi, hvL]))
    have hprod : ∏ j : Fin 2, (halfSpaceBoxUpper L (i.succAbove j) -
        halfSpaceBoxLower c L (i.succAbove j)) ≤ (2 * L) ^ 2 := by
      calc _ ≤ ∏ _j : Fin 2, (2 * L) :=
            Finset.prod_le_prod₀ (fun j _ => (halfSpaceBox_side c L hLc _).1)
              (fun j _ => (halfSpaceBox_side c L hLc _).2)
        _ = (2 * L) ^ 2 := by simp
    have hC0 : 0 ≤ C := by positivity
    exact h.trans (mul_le_mul_of_nonneg_left hprod hC0)
  have hc1 := neg_abs_le c
  have hc2 := le_abs_self c
  have f1 := hface 0 L (by simp [halfSpaceBoxLower, halfSpaceBoxUpper]; linarith)
    (abs_of_pos hL0)
  have f2 := hface 0 (-L) (by simp [halfSpaceBoxLower, halfSpaceBoxUpper]; linarith)
    (by rw [abs_neg, abs_of_pos hL0])
  have f3 := hface 1 L (by simp [halfSpaceBoxLower, halfSpaceBoxUpper]; linarith)
    (abs_of_pos hL0)
  have f4 := hface 1 (-L) (by simp [halfSpaceBoxLower, halfSpaceBoxUpper]; linarith)
    (by rw [abs_neg, abs_of_pos hL0])
  have f5 := hface 2 L (by simp [halfSpaceBoxLower, halfSpaceBoxUpper]; linarith)
    (abs_of_pos hL0)
  have hval : C * (2 * L) ^ 2 = 2 * (ε + δ * K) / π := by
    rw [hC]; field_simp
  have hπ : 3 < π := Real.pi_gt_three
  have hbound : 2 * (ε + δ * K) / π < η / 5 := by
    rw [div_lt_iff₀ Real.pi_pos, hδK, hεdef]
    nlinarith
  rw [dist_zero_right, kirchhoffScreenRemainder]
  simp only [halfSpaceBoxUpper, halfSpaceBoxLower] at f1 f2 f3 f4 f5 ⊢
  have e1 : (![L, L, L] : Fin 3 → ℝ) 0 = L := rfl
  have e2 : (![-L, -L, c] : Fin 3 → ℝ) 0 = -L := rfl
  have e3 : (![L, L, L] : Fin 3 → ℝ) 1 = L := rfl
  have e4 : (![-L, -L, c] : Fin 3 → ℝ) 1 = -L := rfl
  have e5 : (![L, L, L] : Fin 3 → ℝ) 2 = L := rfl
  rw [e1, e2, e3, e4, e5]
  rw [hval] at f1 f2 f3 f4 f5
  calc _ ≤ ‖kirchhoffBoxFace k u p ![-L, -L, c] ![L, L, L] 0 L‖ +
          ‖kirchhoffBoxFace k u p ![-L, -L, c] ![L, L, L] 0 (-L)‖ +
          (‖kirchhoffBoxFace k u p ![-L, -L, c] ![L, L, L] 1 L‖ +
          ‖kirchhoffBoxFace k u p ![-L, -L, c] ![L, L, L] 1 (-L)‖) +
          ‖kirchhoffBoxFace k u p ![-L, -L, c] ![L, L, L] 2 L‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        · refine (norm_add_le _ _).trans ?_
          gcongr <;> exact norm_sub_le _ _
    _ < η := by linarith

/-- **Kirchhoff's integral for the half-space, for a field tending to zero.** Let `u` be `C²` on
`ℝ³`, solve `Δu + k²u = 0` in the half-space `x₂ ≥ c`, tend to `0` uniformly at infinity there
and satisfy the gradient Sommerfeld radiation condition there. Then for every observation point
`(x, c + z)`, `z > 0`, the Kirchhoff screen integrals of the exact traces of `u` and `∂₂u` over
the rectangles `[-L, L]²` converge to `u(x, c + z)` as `L → ∞`. -/
theorem kirchhoff_halfspace_screen_tendsto_of_vanishing (k z c : ℝ) (hz : 0 < z) (u : E3 → ℂ)
    (x : ScreenPlane) (hu : ContDiff ℝ 2 u)
    (hHelmholtz : ∀ y : E3, c ≤ y 2 → kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0)
    (hVanish : ∀ δ > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ‖u y‖ ≤ δ)
    (hSommerfeld : ∀ ε > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ∀ i : Fin 3,
      ‖kirchhoffPartial3 u i y - (k : ℂ) * Complex.I * ((y i / ‖y‖ : ℝ) : ℂ) * u y‖ ≤
        ε / ‖y‖) :
    Tendsto (fun L : ℝ =>
      kirchhoffField k z (screenRect (halfSpaceBoxLower c L) (halfSpaceBoxUpper L))
        (fun r => u (screenPoint3 c r)) (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x)
      atTop (𝓝 (u (screenPoint3 (c + z) x))) := by
  have hrem := kirchhoffScreenRemainder_tendsto_zero_of_vanishing k c u (screenPoint3 (c + z) x)
    hVanish hSommerfeld
  have hlim : Tendsto (fun L : ℝ => u (screenPoint3 (c + z) x) -
      kirchhoffScreenRemainder k u (screenPoint3 (c + z) x) (halfSpaceBoxLower c L)
        (halfSpaceBoxUpper L)) atTop (𝓝 (u (screenPoint3 (c + z) x))) := by
    simpa using (tendsto_const_nhds (x := u (screenPoint3 (c + z) x))).sub hrem
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max (max |x 0| |x 1|) (c + z))] with L hL
  simp only [max_lt_iff] at hL
  obtain ⟨⟨h0, h1⟩, h2⟩ := hL
  have hlow2 : halfSpaceBoxLower c L 2 = c := rfl
  have hrep := kirchhoff_box_screen_representation k z hz u x (halfSpaceBoxLower c L)
    (halfSpaceBoxUpper L) hu
    (by
      have := abs_lt.1 h0
      exact ⟨by simpa [halfSpaceBoxLower] using this.1, by simpa [halfSpaceBoxUpper] using this.2⟩)
    (by
      have := abs_lt.1 h1
      exact ⟨by simpa [halfSpaceBoxLower] using this.1, by simpa [halfSpaceBoxUpper] using this.2⟩)
    (by rw [hlow2]; simpa [halfSpaceBoxUpper] using h2)
    (fun y hy => hHelmholtz y (by simpa [halfSpaceBoxLower] using (hy 2).1))
  rw [hlow2] at hrep
  rw [hrep]
  ring

/-- A screen point `r` lies in the rectangle `[-L, L]²` exactly when both coordinates do. -/
theorem mem_screenRect_halfSpaceBox (c L : ℝ) (r : ScreenPlane) :
    r ∈ screenRect (halfSpaceBoxLower c L) (halfSpaceBoxUpper L) ↔ |r 0| ≤ L ∧ |r 1| ≤ L := by
  have e0 : (2 : Fin 3).succAbove 0 = 0 := rfl
  have e1 : (2 : Fin 3).succAbove 1 = 1 := rfl
  simp only [screenRect, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
    Function.comp_apply, e0, e1, abs_le]
  simp [halfSpaceBoxLower, halfSpaceBoxUpper]
  tauto

/-- **The rectangle integrals converge to the integral over the whole screen** when the
Kirchhoff integrand is Lebesgue integrable on the plane. -/
theorem tendsto_kirchhoffField_halfSpaceRect (k z c : ℝ) (U dU : ScreenPlane → ℂ)
    (x : ScreenPlane) (hInt : Integrable (kirchhoffIntegrand k z U dU x)) :
    Tendsto (fun L : ℝ =>
      kirchhoffField k z (screenRect (halfSpaceBoxLower c L) (halfSpaceBoxUpper L)) U dU x)
      atTop (𝓝 (kirchhoffField k z univ U dU x)) := by
  have hmono : Monotone (fun L : ℝ => screenRect (halfSpaceBoxLower c L) (halfSpaceBoxUpper L)) := by
    intro L L' hLL' r hr
    rw [mem_screenRect_halfSpaceBox] at hr ⊢
    exact ⟨hr.1.trans hLL', hr.2.trans hLL'⟩
  have hU : (⋃ L : ℝ, screenRect (halfSpaceBoxLower c L) (halfSpaceBoxUpper L)) = univ := by
    refine eq_univ_of_forall fun r => mem_iUnion.2 ⟨max |r 0| |r 1|, ?_⟩
    rw [mem_screenRect_halfSpaceBox]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  have h := tendsto_setIntegral_of_monotone (μ := volume)
    (fun L => measurableSet_screenRect (halfSpaceBoxLower c L) (halfSpaceBoxUpper L)) hmono
    (by rw [hU]; exact hInt.integrableOn)
  rw [hU] at h
  simpa only [kirchhoffField] using h.const_mul (1 / (4 * Real.pi) : ℂ)

/-- **Kirchhoff's integral over the whole screen plane.** Under the hypotheses of
`kirchhoff_halfspace_screen_tendsto_of_vanishing`, if the Kirchhoff integrand of the traces is
integrable on the screen plane, then `u(x, c + z)` is the Kirchhoff integral of the traces of
`u` and `∂₂u` over the whole plane `x₂ = c`. -/
theorem kirchhoff_halfspace_plane_integral (k z c : ℝ) (hz : 0 < z) (u : E3 → ℂ)
    (x : ScreenPlane) (hu : ContDiff ℝ 2 u)
    (hHelmholtz : ∀ y : E3, c ≤ y 2 → kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0)
    (hVanish : ∀ δ > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ‖u y‖ ≤ δ)
    (hSommerfeld : ∀ ε > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ∀ i : Fin 3,
      ‖kirchhoffPartial3 u i y - (k : ℂ) * Complex.I * ((y i / ‖y‖ : ℝ) : ℂ) * u y‖ ≤
        ε / ‖y‖)
    (hInt : Integrable (kirchhoffIntegrand k z (fun r => u (screenPoint3 c r))
      (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x)) :
    u (screenPoint3 (c + z) x) =
      kirchhoffField k z univ (fun r => u (screenPoint3 c r))
        (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x :=
  tendsto_nhds_unique
    (kirchhoff_halfspace_screen_tendsto_of_vanishing k z c hz u x hu hHelmholtz hVanish hSommerfeld)
    (tendsto_kirchhoffField_halfSpaceRect k z c _ _ x hInt)

/-- On the screen plane the Kirchhoff integrand is `-4π` times the Green current
`G∂₂u - u∂₂G` at the screen point, with `G` centred at the observation point. -/
theorem kirchhoffIntegrand_eq_flux (k z c : ℝ) (hz : 0 < z) (u : E3 → ℂ) (x r : ScreenPlane) :
    kirchhoffIntegrand k z (fun r => u (screenPoint3 c r))
        (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x r =
      -(4 * π : ℂ) * kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - screenPoint3 (c + z) x))
        u 2 (screenPoint3 c r) := by
  simp only [kirchhoffGreenFlux3]
  rw [kirchhoffGreen3_screenPoint3, kirchhoffPartial3_green_screenPoint3 k z c x r hz,
    kirchhoffIntegrand]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- The screen point `(r, c)` is continuous in `r`. -/
theorem continuous_screenPoint3 (c : ℝ) : Continuous (screenPoint3 c) := by
  unfold screenPoint3
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_const.finInsertNth 2 (PiLp.continuous_ofLp 2 _))

/-- A screen point is at least as far from the origin as its planar coordinate. -/
theorem norm_le_norm_screenPoint3 (c : ℝ) (r : ScreenPlane) : ‖r‖ ≤ ‖screenPoint3 c r‖ := by
  have h0 : screenPoint3 0 (0 : ScreenPlane) = 0 := by
    ext i; fin_cases i <;> simp [screenPoint3]
  have h := norm_screenPoint3_sub c 0 r 0
  rw [h0, sub_zero, zero_sub, norm_neg, sub_zero] at h
  rw [h]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg c])

/-- **Integrability of the Kirchhoff integrand on the whole screen.** If `u` is `C¹`, its trace
on the screen plane decays like `M/|x|` and its normal derivative satisfies the quantitative
Sommerfeld rate `|∂₂u - ik x̂₂ u| ≤ C/|x|²` there, the Kirchhoff integrand of the traces is
`O(|r|⁻³)` and hence Lebesgue integrable on the plane. -/
theorem integrable_kirchhoffIntegrand_of_rate (k z c : ℝ) (hz : 0 < z) (u : E3 → ℂ)
    (x : ScreenPlane) (hu : ContDiff ℝ 1 u)
    (hDecay : ∃ M R₀ : ℝ, ∀ r : ScreenPlane, R₀ ≤ ‖r‖ →
      ‖u (screenPoint3 c r)‖ ≤ M / ‖screenPoint3 c r‖)
    (hRate : ∃ C R₀ : ℝ, ∀ r : ScreenPlane, R₀ ≤ ‖r‖ →
      ‖kirchhoffPartial3 u 2 (screenPoint3 c r) - (k : ℂ) * Complex.I *
          ((screenPoint3 c r 2 / ‖screenPoint3 c r‖ : ℝ) : ℂ) * u (screenPoint3 c r)‖ ≤
        C / ‖screenPoint3 c r‖ ^ 2) :
    Integrable (kirchhoffIntegrand k z (fun r => u (screenPoint3 c r))
      (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x) := by
  obtain ⟨M, R₀, hM⟩ := hDecay
  obtain ⟨C, R₁, hC⟩ := hRate
  set p : E3 := screenPoint3 (c + z) x with hp
  set F := kirchhoffIntegrand k z (fun r => u (screenPoint3 c r))
    (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x with hF
  set K : ℝ := 2 * |k| * ‖p‖ + 2 with hK
  set A : ℝ := 16 * (|C| + |M| * K) with hA
  set R : ℝ := max (max R₀ R₁) (max (2 * ‖p‖) 1) with hR
  have hsp := continuous_screenPoint3 c
  have hcont : Continuous F := by
    have hU : Continuous fun r => u (screenPoint3 c r) := hu.continuous.comp hsp
    have hdU : Continuous fun r => kirchhoffPartial3 u 2 (screenPoint3 c r) := by
      show Continuous fun r => fderiv ℝ u (screenPoint3 c r) (EuclideanSpace.single 2 (1 : ℝ))
      exact ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp hsp
    rw [hF]
    unfold kirchhoffIntegrand
    exact (hU.mul (continuous_kirchhoffGreenNormalDeriv k hz x)).sub
      ((continuous_kirchhoffGreen k hz x).mul hdU)
  have hbound : ∀ r : ScreenPlane, R < ‖r‖ → ‖F r‖ ≤ A * (1 + ‖r‖) ^ (-(3 : ℝ)) := by
    intro r hr
    simp only [hR, max_lt_iff] at hr
    obtain ⟨⟨hr0, hr1⟩, hrp, hr1'⟩ := hr
    set Y := screenPoint3 c r with hY
    have hrY : ‖r‖ ≤ ‖Y‖ := norm_le_norm_screenPoint3 c r
    have hr0' : 0 < ‖r‖ := by linarith
    have hY0 : 0 < ‖Y‖ := by linarith
    have hu' : ‖u Y‖ ≤ |M| / ‖Y‖ :=
      (hM r hr0.le).trans (div_le_div_of_nonneg_right (le_abs_self M) hY0.le)
    have hg' : ‖kirchhoffPartial3 u 2 Y - (k : ℂ) * Complex.I * ((Y 2 / ‖Y‖ : ℝ) : ℂ) * u Y‖ ≤
        (|C| / ‖Y‖) / ‖Y‖ := by
      rw [div_div, ← pow_two]
      exact (hC r hr1.le).trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
    have hflux := norm_kirchhoffGreenFlux3_le_of_sommerfeld k u p Y 2 hY0 (by linarith) hu' hg'
    have hFeq : F r = -(4 * π : ℂ) * kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - p))
        u 2 Y := kirchhoffIntegrand_eq_flux k z c hz u x r
    have hnF : ‖F r‖ ≤ 4 * π * ((|C| / ‖Y‖ + |M| * K / ‖Y‖) / (2 * π * ‖Y‖ ^ 2)) := by
      rw [hFeq, norm_mul, norm_neg]
      have h4 : ‖(4 * π : ℂ)‖ = 4 * π := by
        rw [show (4 * π : ℂ) = ((4 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [h4]
      exact mul_le_mul_of_nonneg_left hflux (by positivity)
    have hsimp : 4 * π * ((|C| / ‖Y‖ + |M| * K / ‖Y‖) / (2 * π * ‖Y‖ ^ 2)) =
        2 * (|C| + |M| * K) / ‖Y‖ ^ 3 := by
      field_simp; ring
    have hN : 0 ≤ |C| + |M| * K := by positivity
    have h3 : 2 * (|C| + |M| * K) / ‖Y‖ ^ 3 ≤ 2 * (|C| + |M| * K) / ‖r‖ ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    have hrpow : (1 + ‖r‖) ^ (-(3 : ℝ)) = 1 / (1 + ‖r‖) ^ 3 := by
      rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
    have h8 : (1 + ‖r‖) ^ 3 ≤ 8 * ‖r‖ ^ 3 := by
      have : 1 + ‖r‖ ≤ 2 * ‖r‖ := by linarith
      calc (1 + ‖r‖) ^ 3 ≤ (2 * ‖r‖) ^ 3 := by gcongr
        _ = 8 * ‖r‖ ^ 3 := by ring
    have h4 : 2 * (|C| + |M| * K) / ‖r‖ ^ 3 ≤ A * (1 / (1 + ‖r‖) ^ 3) := by
      rw [hA, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h8 hN]
    rw [hrpow]
    linarith [hnF, hsimp ▸ hnF]
  have hball : IntegrableOn F (Metric.closedBall 0 R) :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hdom : Integrable (fun r : ScreenPlane => A * (1 + ‖r‖) ^ (-(3 : ℝ))) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul A
  have hout : IntegrableOn F (Metric.closedBall 0 R)ᶜ := by
    refine Integrable.mono' hdom.integrableOn hcont.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_closedBall.compl).2 (Eventually.of_forall fun r hr => ?_)
    have : R < ‖r‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hr
    exact hbound r this
  have := hball.union hout
  rwa [union_compl_self, integrableOn_univ] at this

/-- **Kirchhoff's integral over the whole screen plane, with integrability derived.** Let `u` be
`C²` on `ℝ³`, solve `Δu + k²u = 0` in the half-space `x₂ ≥ c`, decay like `M/|x|` and satisfy the
gradient Sommerfeld condition there, and let its normal derivative satisfy the quantitative rate
`|∂₂u - ik x̂₂ u| ≤ C/|x|²` on the screen plane. Then `u(x, c + z)` is the Kirchhoff integral of
the traces of `u` and `∂₂u` over the whole plane `x₂ = c`. -/
theorem kirchhoff_halfspace_plane_integral_of_rate (k z c : ℝ) (hz : 0 < z) (u : E3 → ℂ)
    (x : ScreenPlane) (hu : ContDiff ℝ 2 u)
    (hHelmholtz : ∀ y : E3, c ≤ y 2 → kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0)
    (hDecay : ∃ M R₀ : ℝ, ∀ y : E3, c ≤ y 2 → R₀ ≤ ‖y‖ → ‖u y‖ ≤ M / ‖y‖)
    (hSommerfeld : ∀ ε > 0, ∃ R : ℝ, ∀ y : E3, c ≤ y 2 → R ≤ ‖y‖ → ∀ i : Fin 3,
      ‖kirchhoffPartial3 u i y - (k : ℂ) * Complex.I * ((y i / ‖y‖ : ℝ) : ℂ) * u y‖ ≤
        ε / ‖y‖)
    (hRate : ∃ C R₀ : ℝ, ∀ r : ScreenPlane, R₀ ≤ ‖r‖ →
      ‖kirchhoffPartial3 u 2 (screenPoint3 c r) - (k : ℂ) * Complex.I *
          ((screenPoint3 c r 2 / ‖screenPoint3 c r‖ : ℝ) : ℂ) * u (screenPoint3 c r)‖ ≤
        C / ‖screenPoint3 c r‖ ^ 2) :
    u (screenPoint3 (c + z) x) =
      kirchhoffField k z univ (fun r => u (screenPoint3 c r))
        (fun r => kirchhoffPartial3 u 2 (screenPoint3 c r)) x := by
  have hc2 : ∀ r : ScreenPlane, c ≤ screenPoint3 c r 2 := fun r => by
    simp [screenPoint3]
  have hDecayPlane : ∃ M R₀ : ℝ, ∀ r : ScreenPlane, R₀ ≤ ‖r‖ →
      ‖u (screenPoint3 c r)‖ ≤ M / ‖screenPoint3 c r‖ := by
    obtain ⟨M, R₀, hM⟩ := hDecay
    exact ⟨M, R₀, fun r hr => hM _ (hc2 r) (hr.trans (norm_le_norm_screenPoint3 c r))⟩
  exact kirchhoff_halfspace_plane_integral k z c hz u x hu hHelmholtz
    (halfSpace_vanishing_of_decay c u hDecay) hSommerfeld
    (integrable_kirchhoffIntegrand_of_rate k z c hz u x (hu.of_le (by norm_num)) hDecayPlane hRate)

end Coelestis.Electromagnetism
