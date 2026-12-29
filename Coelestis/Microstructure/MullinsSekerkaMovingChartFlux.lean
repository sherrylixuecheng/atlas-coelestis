import Coelestis.Microstructure.MullinsSekerkaMovingMode
import Coelestis.Microstructure.MullinsSekerkaRadialGraphCurvature

/-!
# MK-12 · Nonaxisymmetric moving-interface Gibbs–Thomson and flux variation

At the centre of an orthonormal sphere chart the displaced interface is the
radial graph R + e h, with R > 0 and C² profile h. The concentration is a
local family in the perturbation parameter e, the radial coordinate, and
the two sphere chart coordinates. At the moving chart centre its radial
slice has the decaying mode profile and its trace obeys Gibbs–Thomson.
At e = 0 the interface trace is constant in both angular directions.
The transverse components of its gradient along the moving interface
are differentiable in e. The spherical Laplacian at the chart centre
obeys the eigenprofile condition for degree m+1.

The chart curvature variation determines the change of the boundary
trace. The unit normal's radial component is stationary at the sphere,
and its two transverse components multiply gradients that vanish there.
Consequently the normal-velocity variation is the displaced radial
gradient variation multiplied by the one-sided conversion factor M.
Using the exterior power derivative yields the mode growth rate of MK-23.

This is a local frozen-radius result for the prescribed radial mode slice.
Global harmonic continuation and a general moving-boundary evolution
remain separate.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix
open scoped Matrix Topology

namespace Coelestis.Microstructure

/-- Outward unit normal of the radial surface jet with radius s and
transverse derivatives p and q. -/
noncomputable def mullinsSekerkaChartNormal (s p q : ℝ) : Fin 3 → ℝ :=
  let W := Real.sqrt (s ^ 2 + p ^ 2 + q ^ 2)
  ![-p / W, -q / W, s / W]

/-- Physical gradient components in the sphere chart at its centre:
the two angular derivatives have the metric factor 1/r. -/
noncomputable def mullinsSekerkaChartGradient (u : ℝ → ℝ → ℝ → ℝ → ℝ)
    (e r : ℝ) : Fin 3 → ℝ :=
  ![deriv (fun x => u e r x 0) 0 / r, deriv (fun y => u e r 0 y) 0 / r,
    deriv (fun s => u e s 0 0) r]

/-- One-sided normal velocity at the centre of the displaced interface. -/
noncomputable def mullinsSekerkaMovingChartVelocity (R M : ℝ) (h : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ → ℝ) (e : ℝ) : ℝ :=
  let s := R + e * h 0 0
  let p := e * deriv (fun x => h x 0) 0
  let q := e * deriv (fun y => h 0 y) 0
  M * (mullinsSekerkaChartNormal s p q ⬝ᵥ mullinsSekerkaChartGradient u e s)

/-- The chosen normal is the normalized, outward oriented cross product
of the radial chart tangents at a positive radius. -/
theorem mullinsSekerka_chart_normal_cross (s p q : ℝ) (hs : 0 < s) :
    let n := (![s, 0, p] : Fin 3 → ℝ) ⨯₃ ![0, s, q]
    mullinsSekerkaChartNormal s p q = fun i => n i / Real.sqrt (n ⬝ᵥ n) := by
  let W := Real.sqrt (s ^ 2 + p ^ 2 + q ^ 2)
  have hCross : (![s, 0, p] : Fin 3 → ℝ) ⨯₃ ![0, s, q] =
      ![-(p * s), -(s * q), s * s] := by
    rw [cross_apply]
    apply vec3_eq <;> simp
  have hNorm : Real.sqrt ((![-(p * s), -(s * q), s * s] : Fin 3 → ℝ) ⬝ᵥ
      ![-(p * s), -(s * q), s * s]) = s * W := by
    rw [vec3_dotProduct]
    change Real.sqrt (-(p * s) * -(p * s) + -(s * q) * -(s * q) + s * s * (s * s)) = s * W
    rw [show -(p * s) * -(p * s) + -(s * q) * -(s * q) + s * s * (s * s) =
      s ^ 2 * (s ^ 2 + p ^ 2 + q ^ 2) by ring, Real.sqrt_mul (sq_nonneg s),
      Real.sqrt_sq hs.le]
  have hW : W ≠ 0 := by
    dsimp [W]
    positivity
  dsimp only
  rw [hCross, hNorm]
  change ![-p / W, -q / W, s / W] = fun i => (![-(p * s), -(s * q), s * s] : Fin 3 → ℝ) i / (s * W)
  funext i
  fin_cases i <;> simp <;> field_simp [hs.ne', hW]

/-- For a radial base field, the normal tilt contributes no first-order
flux term, even with two independent transverse gradient components. -/
theorem mullinsSekerka_chart_normal_flux_deriv (R a p q g' : ℝ) (hR : 0 < R)
    (T₁ T₂ g : ℝ → ℝ) (hT₁ : DifferentiableAt ℝ T₁ 0) (hT₂ : DifferentiableAt ℝ T₂ 0)
    (hT₁Zero : T₁ 0 = 0) (hT₂Zero : T₂ 0 = 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun e => mullinsSekerkaChartNormal (R + e * a) (e * p) (e * q)
      ⬝ᵥ ![T₁ e, T₂ e, g e]) g' 0 := by
  let s (e : ℝ) := R + e * a
  let W (e : ℝ) := Real.sqrt (s e ^ 2 + (e * p) ^ 2 + (e * q) ^ 2)
  have hs0 : s 0 = R := by simp [s]
  have hW0 : W 0 = R := by simp [W, hs0, Real.sqrt_sq hR.le]
  have hs : HasDerivAt s a 0 := by
    simpa [s] using ((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add R
  have hLinear (b : ℝ) : HasDerivAt (fun e : ℝ => e * b) b 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const b
  have hW : HasDerivAt W a 0 := by
    have hArg : HasDerivAt (fun e => s e ^ 2 + (e * p) ^ 2 + (e * q) ^ 2) (2 * R * a) 0 := by
      apply (((hs.pow 2).add ((hLinear p).pow 2)).add ((hLinear q).pow 2)).congr_deriv
      simp [hs0, mul_left_comm, mul_comm]
    apply (hArg.sqrt (by simp [hs0, hR.ne'])).congr_deriv
    change 2 * R * a / (2 * W 0) = a
    rw [hW0]
    field_simp [hR.ne']
  have hWNonzero : W 0 ≠ 0 := by simpa [hW0] using hR.ne'
  have hN₁ := (hLinear p).fun_neg.fun_div hW hWNonzero
  have hN₂ := (hLinear q).fun_neg.fun_div hW hWNonzero
  have hN₃ := hs.fun_div hW hWNonzero
  have hFlux := ((hN₁.fun_mul hT₁.hasDerivAt).fun_add (hN₂.fun_mul hT₂.hasDerivAt)).fun_add
    (hN₃.fun_mul hg)
  simp only [vec3_dotProduct, mullinsSekerkaChartNormal, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  change HasDerivAt (fun e =>
    (-(e * p) / W e) * T₁ e + (-(e * q) / W e) * T₂ e + (s e / W e) * g e) g' 0
  apply hFlux.congr_deriv
  simp [hs0, hW0, hT₁Zero, hT₂Zero, hR.ne', mul_comm a R]

private theorem movingChartRadialBase_hasDerivAt (Δ Γ R r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (mullinsSekerkaRadialField Δ Γ R) ((Δ - 2 * Γ / R) * R / r ^ 2) r := by
  have h := (((hasDerivAt_id' r).inv hr).const_mul ((Δ - 2 * Γ / R) * R)).const_sub Δ
  apply (show HasDerivAt (mullinsSekerkaRadialField Δ Γ R)
      (-((Δ - 2 * Γ / R) * R * (-1 / r ^ 2))) r by
    simpa only [mullinsSekerkaRadialField, div_eq_mul_inv, Pi.inv_apply] using! h).congr_deriv
  ring

set_option maxHeartbeats 600000 in
/-- For a local decaying mode slice and its actual Gibbs–Thomson trace,
the exterior normal-velocity variation gives the MK-23 mode exponent. -/
theorem mullinsSekerka_moving_chart_velocity_mode_deriv
    (m : ℕ) (Δ Γ R M : ℝ) (h : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ → ℝ)
    (A : ℝ → ℝ) (hR : 0 < R) (hSmooth : ContDiffAt ℝ 2 (Function.uncurry h) (0, 0))
    (hMode : iteratedDeriv 2 (fun v => h v 0) 0 + iteratedDeriv 2 (fun v => h 0 v) 0 =
      -(((m : ℝ) + 1) * ((m : ℝ) + 2)) * h 0 0)
    (hRadial : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝 (R + e * h 0 0),
      u e r 0 0 = mullinsSekerkaRadialField Δ Γ R r + A e * ((R + e * h 0 0) / r) ^ (m + 2))
    (hTrace : ∀ᶠ e in 𝓝 (0 : ℝ), u e (R + e * h 0 0) 0 0 =
      Γ * mullinsSekerkaRadialChartCurvature (fun x y => R + e * h x y))
    (hRadialBase : ∀ x y, u 0 R x y = 2 * Γ / R)
    (hT₁ : DifferentiableAt ℝ (fun e => mullinsSekerkaChartGradient u e (R + e * h 0 0) 0) 0)
    (hT₂ : DifferentiableAt ℝ (fun e => mullinsSekerkaChartGradient u e (R + e * h 0 0) 1) 0) :
    HasDerivAt (mullinsSekerkaMovingChartVelocity R M h u)
      (h 0 0 * mullinsSekerkaModeGrowth m Δ Γ R M) 0 := by
  let s (e : ℝ) := R + e * h 0 0
  let K := (Δ - 2 * Γ / R) * R
  let G := mullinsSekerkaBaseGradient Δ Γ R
  let C := (m : ℝ) * ((m : ℝ) + 3) * Γ / R ^ 2 - G
  let κ (e : ℝ) := mullinsSekerkaRadialChartCurvature (fun x y => R + e * h x y)
  let g (e : ℝ) := deriv (fun r => u e r 0 0) (s e)
  have hs0 : s 0 = R := by simp [s]
  have hs : HasDerivAt s (h 0 0) 0 := by
    simpa [s] using ((hasDerivAt_id' (0 : ℝ)).mul_const (h 0 0)).const_add R
  have hsPos : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < s e :=
    continuousAt_const.eventually_lt hs.continuousAt (by simpa only [hs0] using hR)
  have hU0 : mullinsSekerkaRadialField Δ Γ R R = 2 * Γ / R := by
    unfold mullinsSekerkaRadialField
    field_simp [hR.ne']
    ring
  have hA0 : A 0 = 0 := by
    have hR0 : ∀ᶠ r in 𝓝 R, u 0 r 0 0 =
        mullinsSekerkaRadialField Δ Γ R r + A 0 * (R / r) ^ (m + 2) := by
      simpa using hRadial.self_of_nhds
    have hEq := hR0.self_of_nhds
    rw [hRadialBase, hU0, div_self hR.ne', one_pow, mul_one] at hEq
    linarith
  have hNearA : A =ᶠ[𝓝 (0 : ℝ)] fun e => Γ * κ e - mullinsSekerkaRadialField Δ Γ R (s e) := by
    filter_upwards [hsPos, hRadial, hTrace] with e hse he ht
    have heq := he.self_of_nhds
    change u e (s e) 0 0 = mullinsSekerkaRadialField Δ Γ R (s e) +
      A e * (s e / s e) ^ (m + 2) at heq
    rw [div_self hse.ne', one_pow, mul_one] at heq
    change u e (s e) 0 0 = Γ * κ e at ht
    linarith
  have hCurv : HasDerivAt κ ((m : ℝ) * ((m : ℝ) + 3) * h 0 0 / R ^ 2) 0 := by
    apply (mullinsSekerka_radial_chart_curvature_deriv R h hR hSmooth).congr_deriv
    have hNumerator : -(2 * h 0 0 + iteratedDeriv 2 (fun v => h v 0) 0 +
        iteratedDeriv 2 (fun v => h 0 v) 0) = (m : ℝ) * ((m : ℝ) + 3) * h 0 0 := by
      linear_combination -hMode
    rw [hNumerator]
  have hBase : HasDerivAt (fun e => mullinsSekerkaRadialField Δ Γ R (s e)) (G * h 0 0) 0 := by
    have ha := movingChartRadialBase_hasDerivAt Δ Γ R R hR.ne'
    have hc := ha.comp_of_eq 0 hs hs0.symm
    apply (show HasDerivAt (fun e => mullinsSekerkaRadialField Δ Γ R (s e))
        (((Δ - 2 * Γ / R) * R / R ^ 2) * h 0 0) 0 from hc).congr_deriv
    unfold G mullinsSekerkaBaseGradient
    field_simp [hR.ne']
  have hA : HasDerivAt A (C * h 0 0) 0 := by
    have hc := ((hCurv.const_mul Γ).fun_sub hBase).congr_of_eventuallyEq hNearA
    refine hc.congr_deriv ?_
    dsimp only [C]
    ring
  have hNearG : g =ᶠ[𝓝 (0 : ℝ)] fun e => K / s e ^ 2 - ((m : ℝ) + 2) / s e * A e := by
    filter_upwards [hsPos, hRadial] with e hse he
    have heq : (fun r => u e r 0 0) =ᶠ[𝓝 (s e)]
        fun r => mullinsSekerkaRadialField Δ Γ R r + A e * (s e / r) ^ (m + 2) := he
    have hPow := (mullinsSekerka_exterior_mode_deriv m (s e) hse).const_mul (A e)
    have hBaseAt := movingChartRadialBase_hasDerivAt Δ Γ R (s e) hse.ne'
    change deriv (fun r => u e r 0 0) (s e) = _
    rw [heq.deriv_eq, (hBaseAt.fun_add hPow).deriv]
    dsimp only [K]
    ring
  have hg : HasDerivAt g ((h 0 0) * (-2 * G / R - ((m : ℝ) + 2) / R * C)) 0 := by
    have hBaseFlux := (hasDerivAt_const (0 : ℝ) K).fun_div (hs.pow 2) (by simp [hs0, hR.ne'])
    have hCoeff := (hasDerivAt_const (0 : ℝ) ((m : ℝ) + 2)).fun_div hs (by simp [hs0, hR.ne'])
    refine ((hBaseFlux.fun_sub (hCoeff.fun_mul hA)).congr_deriv ?_).congr_of_eventuallyEq hNearG
    simp only [Pi.pow_apply, hs0, hA0, zero_mul, mul_zero, zero_sub, zero_add,
      show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat, G, K, mullinsSekerkaBaseGradient]
    field_simp [hR.ne']
  let T₁ (e : ℝ) := mullinsSekerkaChartGradient u e (s e) 0
  let T₂ (e : ℝ) := mullinsSekerkaChartGradient u e (s e) 1
  have hT₁Zero : T₁ 0 = 0 := by
    change deriv (fun x => u 0 (s 0) x 0) 0 / s 0 = 0
    simp [hs0, hRadialBase]
  have hT₂Zero : T₂ 0 = 0 := by
    change deriv (fun y => u 0 (s 0) 0 y) 0 / s 0 = 0
    simp [hs0, hRadialBase]
  have hFlux := mullinsSekerka_chart_normal_flux_deriv R (h 0 0)
    (deriv (fun x => h x 0) 0) (deriv (fun y => h 0 y) 0) _ hR
    T₁ T₂ g hT₁ hT₂ hT₁Zero hT₂Zero hg
  have hv := (hFlux.const_mul M).congr_deriv
    (show M * ((h 0 0) * (-2 * G / R - ((m : ℝ) + 2) / R * C)) =
        h 0 0 * mullinsSekerkaModeGrowth m Δ Γ R M by
      unfold G C mullinsSekerkaModeGrowth
      ring)
  convert hv using 1
  funext e
  rfl

end Coelestis.Microstructure
