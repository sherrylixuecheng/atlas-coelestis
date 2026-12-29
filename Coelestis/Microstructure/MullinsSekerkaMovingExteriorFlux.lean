import Coelestis.Microstructure.MullinsSekerkaLinearizedMode
import Coelestis.Microstructure.MullinsSekerkaMovingChartFlux

/-!
# MK-12 · Normal flux from the actual moving exterior

The quasistatic disturbance is separated in one angular eigenmode. At each
nearby shape the radial factor is harmonic, decays at infinity, and is
continuous from the exterior at the displaced radius. At the selected chart
point the concentration has the radial base plus this disturbance and obeys
Gibbs–Thomson on the displaced surface.

Uniqueness of the exterior Euler equation selects the decaying power. Its
smooth local extension permits the moving-chart flux calculation, whose radial
derivative agrees with that of the physical field taken from the exterior.
The angular regularity, frozen-radius geometry and single-mode scope are
those of the moving-chart result.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Set
open scoped Matrix Topology

namespace Coelestis.Microstructure

/-- The normal velocity evaluated with the radial derivative from the exterior. -/
noncomputable def mullinsSekerkaMovingExteriorVelocity (R M : ℝ) (h : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ → ℝ) (e : ℝ) : ℝ :=
  let s := R + e * h 0 0
  let p := e * deriv (fun x => h x 0) 0
  let q := e * deriv (fun y => h 0 y) 0
  M * (mullinsSekerkaChartNormal s p q ⬝ᵥ
    ![mullinsSekerkaChartGradient u e s 0, mullinsSekerkaChartGradient u e s 1,
      derivWithin (fun r => u e r 0 0) (Ici s) s])

/-- The harmonic, decaying separated disturbance gives the mode growth
rate with a one-sided radial derivative on the moving surface. -/
theorem mullinsSekerka_moving_exterior_velocity_mode_deriv
    (m : ℕ) (Δ Γ R M : ℝ) (h : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ → ℝ)
    (F : ℝ → ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (a b : ℝ)
    (hR : 0 < R) (hSmooth : ContDiffAt ℝ 2 (Function.uncurry h) (0, 0))
    (hMode : iteratedDeriv 2 (fun v => h v 0) 0 + iteratedDeriv 2 (fun v => h 0 v) 0 =
      -(((m : ℝ) + 1) * ((m : ℝ) + 2)) * h 0 0)
    (hY : mullinsSekerkaAngularLaplace Y a b =
      -((m : ℝ) + 1) * ((m : ℝ) + 2) * Y a b)
    (hY0 : Y a b ≠ 0)
    (hExterior : ∀ᶠ e in 𝓝 (0 : ℝ),
      let s := R + e * h 0 0
      (∀ r ≥ s, u e r 0 0 = mullinsSekerkaRadialField Δ Γ R r + F e r * Y a b) ∧
      (∀ r > s, DifferentiableAt ℝ (F e) r) ∧
      (∀ r > s, DifferentiableAt ℝ (deriv (F e)) r) ∧
      (∀ r > s,
        r ^ 2 * deriv (deriv fun t => F e t * Y a b) r +
          2 * r * deriv (fun t => F e t * Y a b) r +
          mullinsSekerkaAngularLaplace (fun x y => F e r * Y x y) a b = 0) ∧
      Tendsto (F e) atTop (𝓝 0) ∧ ContinuousWithinAt (F e) (Ici s) s)
    (hTrace : ∀ᶠ e in 𝓝 (0 : ℝ), u e (R + e * h 0 0) 0 0 =
      Γ * mullinsSekerkaRadialChartCurvature (fun x y => R + e * h x y))
    (hRadialBase : ∀ x y, u 0 R x y = 2 * Γ / R)
    (hT₁ : DifferentiableAt ℝ (fun e => mullinsSekerkaChartGradient u e (R + e * h 0 0) 0) 0)
    (hT₂ : DifferentiableAt ℝ (fun e => mullinsSekerkaChartGradient u e (R + e * h 0 0) 1) 0) :
    HasDerivAt (mullinsSekerkaMovingExteriorVelocity R M h u)
      (h 0 0 * mullinsSekerkaModeGrowth m Δ Γ R M) 0 := by
  let s (e : ℝ) : ℝ := R + e * h 0 0
  let A (e : ℝ) : ℝ := F e (s e) * Y a b
  let P (e r : ℝ) : ℝ :=
    mullinsSekerkaRadialField Δ Γ R r + A e * (s e / r) ^ (m + 2)
  let v (e r x y : ℝ) : ℝ := if s e ≤ r then u e r x y else P e r
  have hs : ContinuousAt s 0 := by
    unfold s
    fun_prop
  have hsPos : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < s e :=
    continuousAt_const.eventually_lt hs (by simpa [s] using hR)
  have hPower : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ r ≥ s e, u e r 0 0 = P e r := by
    filter_upwards [hsPos, hExterior] with e hse he
    change (∀ r ≥ s e, u e r 0 0 = mullinsSekerkaRadialField Δ Γ R r + F e r * Y a b) ∧
      (∀ r > s e, DifferentiableAt ℝ (F e) r) ∧
      (∀ r > s e, DifferentiableAt ℝ (deriv (F e)) r) ∧
      (∀ r > s e, r ^ 2 * deriv (deriv fun t => F e t * Y a b) r +
        2 * r * deriv (fun t => F e t * Y a b) r +
        mullinsSekerkaAngularLaplace (fun x y => F e r * Y x y) a b = 0) ∧
      Tendsto (F e) atTop (𝓝 0) ∧ ContinuousWithinAt (F e) (Ici (s e)) (s e) at he
    obtain ⟨hField, hF, hF', hLap, hDecay, hCont⟩ := he
    have hODE (r : ℝ) (hr : s e < r) :
        r ^ 2 * deriv (deriv (F e)) r + 2 * r * deriv (F e) r =
          ((m : ℝ) + 1) * ((m : ℝ) + 2) * F e r := by
      have hEq := hLap r hr
      rw [mullinsSekerka_separated_laplace_reduce, hY] at hEq
      apply mul_right_cancel₀ hY0
      linear_combination hEq
    have hRad := mullinsSekerka_exterior_radial_unique m (s e) hse (F e) hF hF' hODE hDecay hCont
    intro r hr
    rw [hField r hr, hRad r hr]
    dsimp only [P, A]
    ring
  have hSlice : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ r, v e r 0 0 = P e r := by
    filter_upwards [hPower] with e he
    intro r
    by_cases hr : s e ≤ r
    · simpa [v, hr] using he r hr
    · simp [v, hr]
  have hRadial : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝 (R + e * h 0 0),
      v e r 0 0 = mullinsSekerkaRadialField Δ Γ R r + A e * ((R + e * h 0 0) / r) ^ (m + 2) :=
    hSlice.mono fun _ he => Eventually.of_forall he
  have hBoundary (e x y : ℝ) : v e (s e) x y = u e (s e) x y := by simp [v]
  have hTrace' : ∀ᶠ e in 𝓝 (0 : ℝ), v e (R + e * h 0 0) 0 0 =
      Γ * mullinsSekerkaRadialChartCurvature (fun x y => R + e * h x y) := by
    change ∀ᶠ e in 𝓝 (0 : ℝ), v e (s e) 0 0 = _
    simpa only [hBoundary] using hTrace
  have hBase' (x y : ℝ) : v 0 R x y = 2 * Γ / R := by
    simpa [v, s] using hRadialBase x y
  have hGradient0 (e : ℝ) :
      mullinsSekerkaChartGradient v e (s e) 0 = mullinsSekerkaChartGradient u e (s e) 0 := by
    change deriv (fun x => v e (s e) x 0) 0 / s e = deriv (fun x => u e (s e) x 0) 0 / s e
    simp only [hBoundary]
  have hGradient1 (e : ℝ) :
      mullinsSekerkaChartGradient v e (s e) 1 = mullinsSekerkaChartGradient u e (s e) 1 := by
    change deriv (fun y => v e (s e) 0 y) 0 / s e = deriv (fun y => u e (s e) 0 y) 0 / s e
    simp only [hBoundary]
  have hT₁' : DifferentiableAt ℝ (fun e => mullinsSekerkaChartGradient v e (s e) 0) 0 := by
    simpa only [hGradient0] using hT₁
  have hT₂' : DifferentiableAt ℝ (fun e => mullinsSekerkaChartGradient v e (s e) 1) 0 := by
    simpa only [hGradient1] using hT₂
  have hVel := mullinsSekerka_moving_chart_velocity_mode_deriv m Δ Γ R M h v A
    hR hSmooth hMode hRadial hTrace' hBase' hT₁' hT₂'
  apply hVel.congr_of_eventuallyEq
  filter_upwards [hsPos, hSlice] with e hse he
  have hVdiff : DifferentiableAt ℝ (fun r => v e r 0 0) (s e) := by
    rw [funext he]
    have hBase := mullinsSekerka_radialField_hasDerivAt Δ Γ R (s e) hse.ne'
    have hPow := (mullinsSekerka_exterior_mode_deriv m (s e) hse).const_mul (A e)
    exact (hBase.fun_add hPow).differentiableAt
  have hRight : derivWithin (fun r => u e r 0 0) (Ici (s e)) (s e) =
      deriv (fun r => v e r 0 0) (s e) := by
    have heq : EqOn (fun r => u e r 0 0) (fun r => v e r 0 0) (Ici (s e)) := by
      intro r hr
      simp [v, mem_Ici.mp hr]
    rw [derivWithin_congr heq (heq self_mem_Ici),
      hVdiff.derivWithin (uniqueDiffWithinAt_Ici (s e))]
  have hVec : (![mullinsSekerkaChartGradient u e (s e) 0,
      mullinsSekerkaChartGradient u e (s e) 1,
      derivWithin (fun r => u e r 0 0) (Ici (s e)) (s e)] : Fin 3 → ℝ) =
        mullinsSekerkaChartGradient v e (s e) := by
    rw [← hGradient0, ← hGradient1, hRight]
    rfl
  change M * (_ ⬝ᵥ _) = M * (_ ⬝ᵥ mullinsSekerkaChartGradient v e (s e))
  rw [hVec]

end Coelestis.Microstructure
