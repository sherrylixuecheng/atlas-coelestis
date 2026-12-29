import Coelestis.Microstructure.MullinsSekerkaMovingMode
import Coelestis.Microstructure.MullinsSekerkaSeparatedHarmonics

/-!
# MK-12 · The three scalar inputs from the linearized free-boundary problem, per mode

Version: one-sided quasistatic Mullins–Sekerka problem for a sphere of radius R, frozen
during the linear analysis, with capillary coefficient Γ, far-field driving Δ and positive
conversion factor M from exterior normal gradient to normal velocity. The base field is the
explicit radial field `mullinsSekerkaRadialField` (unique by MK-27.1). The interface is
displaced by h(t, u, φ) = δ(t) Y(u, φ), where Y is an angular eigenfunction of degree
ℓ = m + 1 in the chart u = cos θ (eigenvalue −ℓ(ℓ+1), supplied, nonzero at the angular
point used). The exterior disturbance is the separated field F(t, r) Y(u, φ).

Hypotheses, all explicit and taken at one angular point (u, φ) with Y(u, φ) ≠ 0:
- the disturbance is harmonic in the spherical chart for r > R and decays as r → ∞,
  and it is continuous up to the sphere from outside;
- linearized Gibbs–Thomson: u₀'(R) h + F(R) Y = Γ κ₁, with the linearized curvature
  κ₁ = −(2h + Δ_S h)/R² of a radial graph R + h over the sphere (the Jacobi operator of the
  sphere; MK-48 derives it for axisymmetric graphs, the general graph is an input here);
- linearized Stefan condition: ∂ₜh = M (u₀''(R) h + ∂ᵣ⁺(F Y)(R)), with the outer
  one-sided radial derivative.

Derived, not supplied: the curvature correction m(m+3)Γ/R² of the interfacial amplitude, the
exterior Dirichlet-to-Neumann multiplier −(m+2)/R (from uniqueness of decaying solutions of
the radial Euler equation), and the flux relation δ' = σ δ with σ =
`mullinsSekerkaModeGrowth`, so δ(t) = δ(0) e^{σt}. Together with MK-23.1 this gives the
Mullins–Sekerka threshold from the linearized problem.

Not covered: the curvature linearization of a non-axisymmetric graph, completeness of the
spherical-harmonic decomposition (the statement is per mode), the time dependence of R,
diffusion inside the particle, and nonlinear stability.

Proof sketch: the Wronskian of the radial equation against r^{-(m+2)} is constant, so
(m+2) f + r f' = C r^{m+1}; integrating, r^{m+2} f = D + C r^{2m+3}/(2m+3); decay forces
C = 0. The Gibbs–Thomson and Stefan relations are divided by Y(u, φ).

Local proof author: Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.Microstructure

/-- The radial base field has the Coulomb derivative off the origin. -/
theorem mullinsSekerka_radialField_hasDerivAt (Δ Γ R r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (mullinsSekerkaRadialField Δ Γ R) ((Δ - 2 * Γ / R) * R / r ^ 2) r := by
  have h := (((hasDerivAt_id' r).inv hr).const_mul ((Δ - 2 * Γ / R) * R)).const_sub Δ
  apply (show HasDerivAt (mullinsSekerkaRadialField Δ Γ R)
      (-((Δ - 2 * Γ / R) * R * (-1 / r ^ 2))) r by
    simpa only [mullinsSekerkaRadialField, div_eq_mul_inv, Pi.inv_apply] using! h).congr_deriv
  ring

/-- First and second radial derivatives of the base field at the sphere. -/
theorem mullinsSekerka_radialField_base_derivs (Δ Γ R : ℝ) (hR : 0 < R) :
    deriv (mullinsSekerkaRadialField Δ Γ R) R = mullinsSekerkaBaseGradient Δ Γ R ∧
    deriv (deriv (mullinsSekerkaRadialField Δ Γ R)) R =
      -2 * mullinsSekerkaBaseGradient Δ Γ R / R := by
  have hd : ∀ r : ℝ, r ≠ 0 →
      deriv (mullinsSekerkaRadialField Δ Γ R) r = (Δ - 2 * Γ / R) * R / r ^ 2 :=
    fun r hr => (mullinsSekerka_radialField_hasDerivAt Δ Γ R r hr).deriv
  have hev : deriv (mullinsSekerkaRadialField Δ Γ R) =ᶠ[𝓝 R]
      fun r => (Δ - 2 * Γ / R) * R / r ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hR.ne'] with r hr
    exact hd r hr
  have h2 : HasDerivAt (fun r : ℝ => (Δ - 2 * Γ / R) * R / r ^ 2)
      (-2 * ((Δ - 2 * Γ / R) * R) / R ^ 3) R := by
    have h := ((hasDerivAt_pow 2 R).inv (pow_ne_zero 2 hR.ne')).const_mul ((Δ - 2 * Γ / R) * R)
    convert h using 1
    · funext r
      simp [div_eq_mul_inv]
    · simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      field_simp
  constructor
  · rw [hd R hR.ne']
    unfold mullinsSekerkaBaseGradient
    field_simp
  · rw [hev.deriv_eq, h2.deriv]
    unfold mullinsSekerkaBaseGradient
    field_simp

/-- The chart angular Laplacian is linear under constant amplitudes. -/
theorem mullinsSekerka_angularLaplace_const_mul (c : ℝ) (Y : ℝ → ℝ → ℝ) (u φ : ℝ) :
    mullinsSekerkaAngularLaplace (fun u' φ' => c * Y u' φ') u φ =
      c * mullinsSekerkaAngularLaplace Y u φ := by
  have h3 : deriv (fun w => c * Y w φ) = fun v => c * deriv (fun w => Y w φ) v :=
    deriv_const_mul_field' _
  have h4 : deriv (fun w => c * Y u w) = fun v => c * deriv (Y u) v :=
    deriv_const_mul_field' _
  have h5 : (fun v => (1 - v ^ 2) * (c * deriv (fun w => Y w φ) v)) =
      fun v => c * ((1 - v ^ 2) * deriv (fun w => Y w φ) v) := by
    funext v
    ring
  change deriv (fun v => (1 - v ^ 2) * deriv (fun w => c * Y w φ) v) u +
      (1 - u ^ 2)⁻¹ * deriv (deriv (fun w => c * Y u w)) φ =
    c * (deriv (fun v => (1 - v ^ 2) * deriv (fun w => Y w φ) v) u +
      (1 - u ^ 2)⁻¹ * deriv (deriv (Y u)) φ)
  rw [h3, h5, deriv_const_mul_field, h4, deriv_const_mul_field]
  ring

/-- The spherical-chart Laplacian of a separated field f(r) Y(u, φ). -/
theorem mullinsSekerka_separated_laplace_reduce (f : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (r u φ : ℝ) :
    r ^ 2 * deriv (deriv fun s => f s * Y u φ) r + 2 * r * deriv (fun s => f s * Y u φ) r +
      mullinsSekerkaAngularLaplace (fun u' φ' => f r * Y u' φ') u φ =
    (r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r) * Y u φ +
      f r * mullinsSekerkaAngularLaplace Y u φ := by
  have h1' : deriv (fun s => f s * Y u φ) r = deriv f r * Y u φ :=
    deriv_mul_const_field _
  have h1 : deriv (fun s => f s * Y u φ) = fun s => deriv f s * Y u φ :=
    deriv_mul_const_field' _
  have h2 : deriv (fun s => deriv f s * Y u φ) r = deriv (deriv f) r * Y u φ :=
    deriv_mul_const_field _
  rw [h1', h1, h2, mullinsSekerka_angularLaplace_const_mul]
  ring

/-- Decaying exterior solutions of the radial Euler equation of degree m + 1 are the
pure Coulomb-type powers: f(r) = f(R) (R/r)^(m+2) for r ≥ R. -/
theorem mullinsSekerka_exterior_radial_unique (m : ℕ) (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ)
    (hf : ∀ r > R, DifferentiableAt ℝ f r)
    (hf' : ∀ r > R, DifferentiableAt ℝ (deriv f) r)
    (hODE : ∀ r > R, r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r =
      ((m : ℝ) + 1) * ((m : ℝ) + 2) * f r)
    (hDecay : Tendsto f atTop (𝓝 0))
    (hCont : ContinuousWithinAt f (Ici R) R) :
    ∀ r ≥ R, f r = f R * (R / r) ^ (m + 2) := by
  -- Step 1: the Wronskian-type quantity ((m+2) f + r f') / r^(m+1) is constant.
  let Q : ℝ → ℝ := fun r => (((m : ℝ) + 2) * f r + r * deriv f r) / r ^ (m + 1)
  have hQ : ∀ r ∈ Ioi R, HasDerivAt Q 0 r := by
    intro r hr
    have hr0 : r ≠ 0 := (hR.trans hr).ne'
    have hA := ((hf r hr).hasDerivAt.const_mul ((m : ℝ) + 2)).add
      ((hasDerivAt_id' r).mul (hf' r hr).hasDerivAt)
    have hP := hasDerivAt_pow (m + 1) r
    have hdiv := hA.div hP (pow_ne_zero _ hr0)
    apply hdiv.congr_deriv
    rw [div_eq_zero_iff]
    left
    have hO := hODE r hr
    simp only [Pi.add_apply, Pi.mul_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    linear_combination (r ^ m) * hO
  have hQc : EqOn Q (fun _ => Q (R + 1)) (Ioi R) := by
    apply isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi R).isPreconnected
    · exact fun x hx => (hQ x hx).differentiableAt.differentiableWithinAt
    · exact differentiableOn_const _
    · exact fun x hx => by rw [(hQ x hx).deriv, deriv_const]
    · show R < R + 1
      linarith
    · rfl
  set C := Q (R + 1) with hC
  clear_value C
  have hA : ∀ r ∈ Ioi R, ((m : ℝ) + 2) * f r + r * deriv f r = C * r ^ (m + 1) := by
    intro r hr
    have h := hQc hr
    have hr0 : r ^ (m + 1) ≠ 0 := pow_ne_zero _ (hR.trans hr).ne'
    simp only [Q] at h
    rw [div_eq_iff hr0] at h
    exact h
  -- Step 2: integrate (r^(m+2) f)' = C r^(2m+2).
  let P : ℝ → ℝ := fun r => r ^ (m + 2) * f r - C * r ^ (2 * m + 3) / (2 * (m : ℝ) + 3)
  have hP : ∀ r ∈ Ioi R, HasDerivAt P 0 r := by
    intro r hr
    have h1 := (hasDerivAt_pow (m + 2) r).mul (hf r hr).hasDerivAt
    have h2 := ((hasDerivAt_pow (2 * m + 3) r).const_mul C).div_const (2 * (m : ℝ) + 3)
    apply (h1.sub h2).congr_deriv
    have hAr := hA r hr
    have h3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    simp only [show m + 2 - 1 = m + 1 by omega,
      show 2 * m + 3 - 1 = 2 * m + 2 by omega]
    push_cast
    rw [mul_div_assoc, mul_div_cancel_left₀ _ h3]
    linear_combination r ^ (m + 1) * hAr
  have hPc : EqOn P (fun _ => P (R + 1)) (Ioi R) := by
    apply isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi R).isPreconnected
    · exact fun x hx => (hP x hx).differentiableAt.differentiableWithinAt
    · exact differentiableOn_const _
    · exact fun x hx => by rw [(hP x hx).deriv, deriv_const]
    · show R < R + 1
      linarith
    · rfl
  set D := P (R + 1) with hD
  clear_value D
  have hfr : ∀ r ∈ Ioi R,
      f r = D / r ^ (m + 2) + C * r ^ (m + 1) / (2 * (m : ℝ) + 3) := by
    intro r hr
    have h := hPc hr
    have hr0 : r ≠ 0 := (hR.trans hr).ne'
    simp only [P] at h
    have h3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    have hr0' : r ^ (m + 2) ≠ 0 := pow_ne_zero _ hr0
    have e : r ^ (m + 2) * f r = D + C * r ^ (2 * m + 3) / (2 * (m : ℝ) + 3) := by
      linarith
    calc f r = r ^ (m + 2) * f r / r ^ (m + 2) := (mul_div_cancel_left₀ (f r) hr0').symm
      _ = (D + C * r ^ (2 * m + 3) / (2 * (m : ℝ) + 3)) / r ^ (m + 2) := by rw [e]
      _ = D / r ^ (m + 2) + C * r ^ (m + 1) / (2 * (m : ℝ) + 3) := by
        field_simp
        ring
  -- Step 3: decay forces C = 0.
  have hC0 : C = 0 := by
    by_contra hCne
    have hε : 0 < |C| / (2 * (m : ℝ) + 3) := by positivity
    have hpowT : Tendsto (fun r : ℝ => r ^ (m + 2)) atTop atTop :=
      tendsto_pow_atTop (by omega)
    have hDT : Tendsto (fun r : ℝ => D / r ^ (m + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpowT
    have hT : Tendsto (fun r => f r - D / r ^ (m + 2)) atTop (𝓝 0) := by
      simpa using hDecay.sub hDT
    have hev := (hT.eventually (Metric.ball_mem_nhds 0 hε)).and
      ((eventually_gt_atTop R).and (eventually_ge_atTop 1))
    obtain ⟨r, hball, hrR, hr1⟩ := hev.exists
    have hr0 : 0 < r := hR.trans hrR
    simp only [Real.dist_eq, sub_zero] at hball
    have hk : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
    have key : f r - D / r ^ (m + 2) = C * r ^ (m + 1) / (2 * (m : ℝ) + 3) := by
      rw [hfr r hrR]
      ring
    rw [key, abs_div, abs_mul, abs_of_pos (pow_pos hr0 _), abs_of_pos hk,
      div_lt_div_iff_of_pos_right hk] at hball
    have hpow : (1 : ℝ) ≤ r ^ (m + 1) := one_le_pow₀ hr1
    nlinarith [abs_nonneg C]
  -- Step 4: continuity at the sphere fixes the constant.
  have hfD : ∀ r ∈ Ioi R, f r = D / r ^ (m + 2) := by
    intro r hr
    rw [hfr r hr, hC0]
    ring
  have hfR : f R = D / R ^ (m + 2) := by
    have h1 : Tendsto f (𝓝[>] R) (𝓝 (f R)) := hCont.mono Ioi_subset_Ici_self
    have h2 : Tendsto (fun r : ℝ => D / r ^ (m + 2)) (𝓝[>] R) (𝓝 (D / R ^ (m + 2))) :=
      (continuousAt_const.div (continuous_pow (m + 2)).continuousAt
        (pow_ne_zero _ hR.ne')).tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto f (𝓝[>] R) (𝓝 (D / R ^ (m + 2))) :=
      h2.congr' (eventually_nhdsWithin_of_forall fun r hr => (hfD r hr).symm)
    exact tendsto_nhds_unique h1 h3
  intro r hr
  rcases hr.lt_or_eq with hlt | heq
  · have hr0 : r ≠ 0 := (hR.trans hlt).ne'
    rw [hfD r hlt, hfR, div_pow]
    field_simp
  · subst heq
    rw [div_self hR.ne', one_pow, mul_one]

/-- Exterior Dirichlet-to-Neumann multiplier for a decaying mode: the outer radial
derivative at the sphere is −(m+2)/R times the trace. -/
theorem mullinsSekerka_exterior_dtn (m : ℕ) (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ)
    (hfR : ∀ r ≥ R, f r = f R * (R / r) ^ (m + 2)) :
    HasDerivWithinAt f (-((m : ℝ) + 2) / R * f R) (Ici R) R := by
  have h := ((mullinsSekerka_exterior_mode_deriv m R hR).const_mul (f R)).hasDerivWithinAt
    (s := Ici R)
  exact (h.congr (fun r hr => hfR r hr) (hfR R le_rfl)).congr_deriv (by ring)

/-- MK-12, per mode: the linearized one-sided quasistatic free-boundary problem yields the
three scalar inputs of the Mullins–Sekerka mode law (curvature correction of the interfacial
amplitude, exterior Dirichlet-to-Neumann multiplier, flux relation) and the exponential
evolution δ(t) = δ(0) e^{σt} of the shape amplitude, σ = `mullinsSekerkaModeGrowth`. -/
theorem mullinsSekerka_linearized_mode_law
    (m : ℕ) (Δ Γ R M : ℝ) (hR : 0 < R) (Y : ℝ → ℝ → ℝ) (u φ : ℝ)
    (hY : mullinsSekerkaAngularLaplace Y u φ = -((m : ℝ) + 1) * ((m : ℝ) + 2) * Y u φ)
    (hY0 : Y u φ ≠ 0)
    (δ : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hF : ∀ t, ∀ r > R, DifferentiableAt ℝ (F t) r)
    (hF' : ∀ t, ∀ r > R, DifferentiableAt ℝ (deriv (F t)) r)
    (hHarm : ∀ t, ∀ r > R,
      r ^ 2 * deriv (deriv fun s => F t s * Y u φ) r + 2 * r * deriv (fun s => F t s * Y u φ) r +
        mullinsSekerkaAngularLaplace (fun u' φ' => F t r * Y u' φ') u φ = 0)
    (hDecay : ∀ t, Tendsto (F t) atTop (𝓝 0))
    (hCont : ∀ t, ContinuousWithinAt (F t) (Ici R) R)
    (hGT : ∀ t, deriv (mullinsSekerkaRadialField Δ Γ R) R * (δ t * Y u φ) + F t R * Y u φ =
      -Γ * (2 * (δ t * Y u φ) +
        mullinsSekerkaAngularLaplace (fun u' φ' => δ t * Y u' φ') u φ) / R ^ 2)
    (hδ : Differentiable ℝ δ)
    (hStefan : ∀ t, deriv δ t * Y u φ =
      M * (deriv (deriv (mullinsSekerkaRadialField Δ Γ R)) R * (δ t * Y u φ) +
        derivWithin (F t) (Ici R) R * Y u φ)) :
    (∀ t, F t R =
      ((m : ℝ) * ((m : ℝ) + 3) * Γ / R ^ 2 - mullinsSekerkaBaseGradient Δ Γ R) * δ t) ∧
    (∀ t, ∀ r ≥ R, F t r = F t R * (R / r) ^ (m + 2)) ∧
    (∀ t, derivWithin (F t) (Ici R) R = -((m : ℝ) + 2) / R * F t R) ∧
    (∀ t, deriv δ t = mullinsSekerkaModeGrowth m Δ Γ R M * δ t) ∧
    (∀ t, δ t = δ 0 * Real.exp (mullinsSekerkaModeGrowth m Δ Γ R M * t)) := by
  obtain ⟨hG, hG2⟩ := mullinsSekerka_radialField_base_derivs Δ Γ R hR
  have hAmp : ∀ t, F t R =
      ((m : ℝ) * ((m : ℝ) + 3) * Γ / R ^ 2 - mullinsSekerkaBaseGradient Δ Γ R) * δ t := by
    intro t
    have h := hGT t
    rw [hG, mullinsSekerka_angularLaplace_const_mul, hY] at h
    apply mul_right_cancel₀ hY0
    linear_combination h
  have hRad : ∀ t, ∀ r ≥ R, F t r = F t R * (R / r) ^ (m + 2) := by
    intro t
    apply mullinsSekerka_exterior_radial_unique m R hR (F t) (hF t) (hF' t) _ (hDecay t) (hCont t)
    intro r hr
    have h := hHarm t r hr
    rw [mullinsSekerka_separated_laplace_reduce, hY] at h
    apply mul_right_cancel₀ hY0
    linear_combination h
  have hDtN : ∀ t, derivWithin (F t) (Ici R) R = -((m : ℝ) + 2) / R * F t R := fun t =>
    (mullinsSekerka_exterior_dtn m R hR (F t) (hRad t)).derivWithin (uniqueDiffWithinAt_Ici R)
  have hGrowth : ∀ t, deriv δ t = mullinsSekerkaModeGrowth m Δ Γ R M * δ t := by
    intro t
    have h := hStefan t
    rw [hG2, hDtN t, hAmp t] at h
    apply mul_right_cancel₀ hY0
    unfold mullinsSekerkaModeGrowth
    linear_combination h
  refine ⟨hAmp, hRad, hDtN, hGrowth, ?_⟩
  set σ := mullinsSekerkaModeGrowth m Δ Γ R M
  have hg : ∀ t, HasDerivAt (fun s => δ s * Real.exp (-(σ * s))) 0 t := by
    intro t
    have h1 := (hδ t).hasDerivAt
    have h2 := ((hasDerivAt_id' t).const_mul σ).neg.exp
    convert h1.mul h2 using 1
    rw [hGrowth t]
    ring
  intro t
  have hc := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hc
  calc δ t = δ t * Real.exp (-(σ * t)) * Real.exp (σ * t) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ = δ 0 * Real.exp (σ * t) := by rw [hc]

end Coelestis.Microstructure
