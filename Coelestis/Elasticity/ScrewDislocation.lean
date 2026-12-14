import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# EA-05 · Volterra screw dislocation fields (proof)

Proofs of the statements in `CoelestisStatements/Elasticity/ScrewDislocation.lean`, under the same
names. Catalogue id EA-05.

**Theory.** Volterra (1907): cutting a hollow elastic cylinder along a half-plane, displacing the
faces rigidly by a vector `b` and re-welding gives a self-stressed body (a *distortion*, later a
*dislocation*). For a straight screw dislocation along the `z` axis in an infinite isotropic
linear-elastic medium with shear modulus `μ`, the displacement is anti-plane,
`u_z = b θ / (2π)` (`θ` the polar angle), which is multivalued: it jumps by `b` across the cut and
its gradient closes to `∮ du_z = b` around the line. In Cartesian form (no angle function)
`∂ₓu_z = −b y / (2π r²)`, `∂ᵧu_z = b x / (2π r²)`, and Hooke's law for anti-plane shear
(`σ_xz = 2μ ε_xz = μ ∂ₓu_z`, `σ_yz = μ ∂ᵧu_z`) gives
`σ_xz = −μ b y / (2π r²)`, `σ_yz = μ b x / (2π r²)`, `r² = x² + y²`.
These stresses satisfy equilibrium `∂ₓσ_xz + ∂ᵧσ_yz = 0` for `r > 0`, have magnitude
`μ b / (2π r)`, and store the energy density `W = (σ_xz² + σ_yz²)/(2μ) = μ b² / (8π² r²)`;
integrating over the annulus `r₀ < r < R` gives the line energy `(μ b² / 4π) ln(R / r₀)`.

**Setting and assumptions (continuum).** Straight screw dislocation along the `z` axis with Burgers
vector `b` (along `z`) in an infinite, homogeneous, isotropic linear-elastic medium with shear
modulus `μ`; points of the cross-section are `(x, y) ∈ ℝ²`, `r² = x² + y²`. The fields are given in
Cartesian form; the multivalued displacement is represented by its principal branch
`b · arg(x + i y) / (2π)` with the Volterra cut on the negative `x` axis. Partial derivatives are
one-variable derivatives (`HasDerivAt`, `deriv`) in `x` or `y` with the other coordinate fixed.
`r > 0` (off the line) and `μ ≠ 0` are explicit hypotheses where needed. Only the anti-plane
components `σ_xz`, `σ_yz` are non-zero for a screw dislocation; the other stress components and
equilibrium equations vanish identically and are not written out. The line energy is the
iterated integral in polar coordinates (area element `r dr dθ`) over the annulus `r₀ < r < R`,
and in the radial form `∫ W · 2π r dr`; the change of variables from the Lebesgue integral over
the planar annulus is not formalized.

**Not covered.** The edge and mixed dislocations (plane-strain fields with Poisson's ratio);
general Volterra distortions (rotational/disclinations) and Volterra's existence theory for
multiply connected bodies; the core region `r < r₀` and core energy; free surfaces, image
stresses and finite cylinders (the traction on `r = R` is not removed); anisotropic media;
uniqueness of the elastic solution; the derivation of Hooke's law itself.

**Proof sketch.** The displacement is `b · Im(log(x + i y)) / (2π)`; the partial derivatives
come from the derivative of the complex logarithm on the slit plane (`HasDerivAt.clog_real`)
and `Im(1/z) = −y/r²`, `Im(i/z) = x/r²`. Equilibrium and the closure integral are direct
calculus; the jump across the cut is Mathlib's limit `arg → −π` from below the negative real
axis; the energy integrals reduce to `∫ r⁻¹ = log(R / r₀)` (`integral_inv_of_pos`).
-/

namespace Coelestis.Elasticity

open Real Filter Topology

/-- **Screw-dislocation displacement** `u_z = b θ / (2π)` at the point `(x, y)` of the plane
normal to a dislocation line along `z`, with `θ = arg(x + i y) ∈ (−π, π]`: the principal branch,
with the Volterra cut along the negative `x` axis (`x < 0`, `y = 0`). -/
noncomputable def screwDisplacement (b x y : ℝ) : ℝ :=
  b * Complex.arg (x + y * Complex.I) / (2 * π)

/-- `x`-component of the displacement gradient `∂ₓu_z = −b y / (2π r²)`, single-valued on the
plane minus the line (twice the shear strain `ε_xz`). -/
noncomputable def screwGradX (b x y : ℝ) : ℝ := -(b * y) / (2 * π * (x ^ 2 + y ^ 2))

/-- `y`-component of the displacement gradient `∂ᵧu_z = b x / (2π r²)` (twice `ε_yz`). -/
noncomputable def screwGradY (b x y : ℝ) : ℝ := b * x / (2 * π * (x ^ 2 + y ^ 2))

/-- **Screw-dislocation shear stress** `σ_xz = −μ b y / (2π r²)`. -/
noncomputable def screwStressXZ (μ b x y : ℝ) : ℝ := -(μ * b * y) / (2 * π * (x ^ 2 + y ^ 2))

/-- **Screw-dislocation shear stress** `σ_yz = μ b x / (2π r²)`. -/
noncomputable def screwStressYZ (μ b x y : ℝ) : ℝ := μ * b * x / (2 * π * (x ^ 2 + y ^ 2))

/-- **Elastic energy density** of anti-plane shear in an isotropic medium,
`W = (σ_xz² + σ_yz²) / (2μ)` (equal to `σ_xz ε_xz + σ_yz ε_yz` with `σ = 2 μ ε`). -/
noncomputable def screwEnergyDensity (μ b x y : ℝ) : ℝ :=
  (screwStressXZ μ b x y ^ 2 + screwStressYZ μ b x y ^ 2) / (2 * μ)

private lemma mem_slitPlane_of (x y : ℝ) (hcut : 0 < x ∨ y ≠ 0) :
    ((x : ℂ) + y * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; simpa using hcut

private lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t := by
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  exact this

private lemma ne_zero_of_cut {x y : ℝ} (hcut : 0 < x ∨ y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  rcases hcut with h | h <;> positivity

/-- **The gradient is the gradient of `u_z` in `x`.** Off the cut (`x > 0` or `y ≠ 0`),
`∂ₓ(b θ / 2π) = −b y / (2π r²)`. -/
theorem hasDerivAt_screwDisplacement_x (b x y : ℝ) (hcut : 0 < x ∨ y ≠ 0) :
    HasDerivAt (fun x' => screwDisplacement b x' y) (screwGradX b x y) x := by
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ) + y * Complex.I) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
  have hl := hasDerivAt_im (hd.clog_real (mem_slitPlane_of x y hcut))
  have hr := ne_zero_of_cut hcut
  have key : (1 / ((x : ℂ) + y * Complex.I)).im = -y / (x ^ 2 + y ^ 2) := by
    rw [one_div, Complex.inv_im]; simp [Complex.normSq_apply]; ring
  rw [key] at hl
  have := (hl.const_mul b).div_const (2 * π)
  simp only [Complex.log_im] at this
  refine this.congr_deriv ?_
  unfold screwGradX; field_simp

/-- **The gradient is the gradient of `u_z` in `y`.** Off the cut,
`∂ᵧ(b θ / 2π) = b x / (2π r²)`. -/
theorem hasDerivAt_screwDisplacement_y (b x y : ℝ) (hcut : 0 < x ∨ y ≠ 0) :
    HasDerivAt (fun y' => screwDisplacement b x y') (screwGradY b x y) y := by
  have hd : HasDerivAt (fun t : ℝ => (x : ℂ) + t * Complex.I) Complex.I y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
  have hl := hasDerivAt_im (hd.clog_real (mem_slitPlane_of x y hcut))
  have hr := ne_zero_of_cut hcut
  have key : (Complex.I / ((x : ℂ) + y * Complex.I)).im = x / (x ^ 2 + y ^ 2) := by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re]
    simp [Complex.normSq_apply]; ring
  rw [key] at hl
  have := (hl.const_mul b).div_const (2 * π)
  simp only [Complex.log_im] at this
  refine this.congr_deriv ?_
  unfold screwGradY; field_simp

/-- **Hooke's law for anti-plane shear.** `σ_xz = μ ∂ₓu_z` and `σ_yz = μ ∂ᵧu_z`. -/
theorem screwStress_eq_hooke (μ b x y : ℝ) :
    screwStressXZ μ b x y = μ * screwGradX b x y ∧
      screwStressYZ μ b x y = μ * screwGradY b x y := by
  unfold screwStressXZ screwStressYZ screwGradX screwGradY
  constructor <;> ring

/-- `∂ₓσ_xz = μ b x y / (π r⁴)` for `r > 0`. -/
theorem hasDerivAt_screwStressXZ_x (μ b x y : ℝ) (hr : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun x' => screwStressXZ μ b x' y)
      (μ * b * x * y / (π * (x ^ 2 + y ^ 2) ^ 2)) x := by
  have hd : HasDerivAt (fun t : ℝ => 2 * π * (t ^ 2 + y ^ 2)) (2 * π * (2 * x)) x := by
    have := ((hasDerivAt_pow 2 x).add_const (y ^ 2)).const_mul (2 * π)
    simpa using this
  have hne : 2 * π * (x ^ 2 + y ^ 2) ≠ 0 := by positivity
  have := (hasDerivAt_const x (-(μ * b * y))).div hd hne
  refine this.congr_deriv ?_
  field_simp; ring

/-- `∂ᵧσ_yz = −μ b x y / (π r⁴)` for `r > 0`. -/
theorem hasDerivAt_screwStressYZ_y (μ b x y : ℝ) (hr : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun y' => screwStressYZ μ b x y')
      (-(μ * b * x * y) / (π * (x ^ 2 + y ^ 2) ^ 2)) y := by
  have hd : HasDerivAt (fun t : ℝ => 2 * π * (x ^ 2 + t ^ 2)) (2 * π * (2 * y)) y := by
    have := ((hasDerivAt_pow 2 y).const_add (x ^ 2)).const_mul (2 * π)
    simpa using this
  have hne : 2 * π * (x ^ 2 + y ^ 2) ≠ 0 := by positivity
  have := (hasDerivAt_const y (μ * b * x)).div hd hne
  refine this.congr_deriv ?_
  field_simp; ring

/-- **Equilibrium.** `∂ₓσ_xz + ∂ᵧσ_yz = 0` everywhere off the dislocation line (`r > 0`): the
only non-trivial equation of `div σ = 0` for anti-plane stress (no body force). -/
theorem screwStress_equilibrium (μ b x y : ℝ) (hr : 0 < x ^ 2 + y ^ 2) :
    deriv (fun x' => screwStressXZ μ b x' y) x +
      deriv (fun y' => screwStressYZ μ b x y') y = 0 := by
  rw [(hasDerivAt_screwStressXZ_x μ b x y hr).deriv, (hasDerivAt_screwStressYZ_y μ b x y hr).deriv]
  ring

/-- **Closure (Burgers circuit).** The circulation of the displacement gradient around any circle
of radius `R > 0` about the line, traversed anticlockwise, `∮ du_z = ∫₀^{2π} ∇u_z · dℓ`, equals
the Burgers vector `b`. -/
theorem screwGrad_circulation (b R : ℝ) (hR : 0 < R) :
    ∫ t in (0 : ℝ)..2 * π,
        (screwGradX b (R * cos t) (R * sin t) * (-(R * sin t)) +
          screwGradY b (R * cos t) (R * sin t) * (R * cos t)) = b := by
  have h : ∀ t : ℝ, screwGradX b (R * cos t) (R * sin t) * (-(R * sin t)) +
      screwGradY b (R * cos t) (R * sin t) * (R * cos t) = b / (2 * π) := by
    intro t
    have hs : (R * cos t) ^ 2 + (R * sin t) ^ 2 = R ^ 2 := by
      have := sin_sq_add_cos_sq t; linear_combination R ^ 2 * this
    unfold screwGradX screwGradY
    rw [hs]; field_simp
    have := sin_sq_add_cos_sq t; linear_combination b * this
  simp_rw [h, intervalIntegral.integral_const, smul_eq_mul]
  field_simp; ring

/-- On the negative `x` axis (the upper face of the cut) the displacement is `u_z = b / 2`. -/
theorem screwDisplacement_cut (b x : ℝ) (hx : x < 0) : screwDisplacement b x 0 = b / 2 := by
  unfold screwDisplacement
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  rw [Complex.arg_ofReal_of_neg hx]; field_simp

/-- **Volterra jump.** Approaching the cut (`x < 0`, `y = 0`) from below, `u_z → u_z(x, 0) − b`:
the displacement jumps by the Burgers vector `b` across the cut. -/
theorem screwDisplacement_jump (b x : ℝ) (hx : x < 0) :
    Tendsto (fun y => screwDisplacement b x y) (𝓝[<] 0) (𝓝 (screwDisplacement b x 0 - b)) := by
  rw [screwDisplacement_cut b x hx]
  have hz : ((x : ℂ) + (0 : ℝ) * Complex.I).re < 0 := by simpa using hx
  have hzi : ((x : ℂ) + (0 : ℝ) * Complex.I).im = 0 := by simp
  have harg := Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hz hzi
  have hmap : Tendsto (fun y : ℝ => (x : ℂ) + y * Complex.I) (𝓝[<] 0)
      (𝓝[{ z : ℂ | z.im < 0 }] ((x : ℂ) + (0 : ℝ) * Complex.I)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Continuous (fun y : ℝ => (x : ℂ) + y * Complex.I) := by fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      simpa using hy
  have := ((harg.comp hmap).const_mul b).div_const (2 * π)
  rw [show b / 2 - b = b * -π / (2 * π) by field_simp; ring]
  exact this

/-- **Stress magnitude.** `√(σ_xz² + σ_yz²) = |μ b| / (2π r)` for `r > 0`. -/
theorem screwStress_magnitude (μ b x y : ℝ) (hr : 0 < x ^ 2 + y ^ 2) :
    √(screwStressXZ μ b x y ^ 2 + screwStressYZ μ b x y ^ 2) =
      |μ * b| / (2 * π * √(x ^ 2 + y ^ 2)) := by
  have hs : screwStressXZ μ b x y ^ 2 + screwStressYZ μ b x y ^ 2 =
      (|μ * b| / (2 * π * √(x ^ 2 + y ^ 2))) ^ 2 := by
    unfold screwStressXZ screwStressYZ
    rw [div_pow |μ * b|, mul_pow, sq_abs, sq_sqrt hr.le]
    field_simp; ring
  rw [hs, sqrt_sq (by positivity)]

/-- **Stress magnitude, physical signs.** For `μ, b ≥ 0`, `|σ| = μ b / (2π r)`. -/
theorem screwStress_magnitude_of_nonneg (μ b x y : ℝ) (hμ : 0 ≤ μ) (hb : 0 ≤ b)
    (hr : 0 < x ^ 2 + y ^ 2) :
    √(screwStressXZ μ b x y ^ 2 + screwStressYZ μ b x y ^ 2) =
      μ * b / (2 * π * √(x ^ 2 + y ^ 2)) := by
  rw [screwStress_magnitude μ b x y hr, abs_of_nonneg (mul_nonneg hμ hb)]

/-- **Energy density.** `W = μ b² / (8 π² r²)` for `μ ≠ 0`, `r > 0`. -/
theorem screwEnergyDensity_eq (μ b x y : ℝ) (hμ : μ ≠ 0) (hr : 0 < x ^ 2 + y ^ 2) :
    screwEnergyDensity μ b x y = μ * b ^ 2 / (8 * π ^ 2 * (x ^ 2 + y ^ 2)) := by
  unfold screwEnergyDensity screwStressXZ screwStressYZ
  field_simp; ring

/-- **Line energy, radial integral.**
`∫_{r₀}^{R} (μ b² / (8π² r²)) · 2π r dr = (μ b² / 4π) ln(R / r₀)` for `0 < r₀`, `0 < R`. -/
theorem screwLineEnergy_radial (μ b r₀ R : ℝ) (hr₀ : 0 < r₀) (hR : 0 < R) :
    ∫ r in r₀..R, μ * b ^ 2 / (8 * π ^ 2 * r ^ 2) * (2 * π * r) =
      μ * b ^ 2 / (4 * π) * log (R / r₀) := by
  have hpos : ∀ r ∈ Set.uIcc r₀ R, 0 < r := fun r hr =>
    lt_of_lt_of_le (lt_min hr₀ hR) hr.1
  have h : Set.EqOn (fun r : ℝ => μ * b ^ 2 / (8 * π ^ 2 * r ^ 2) * (2 * π * r))
      (fun r : ℝ => μ * b ^ 2 / (4 * π) * r⁻¹) (Set.uIcc r₀ R) := by
    intro r hr
    have := (hpos r hr).ne'
    simp only; field_simp; ring
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hr₀ hR]

/-- **Line energy of the annulus in polar coordinates.** Integrating the energy density over
`r₀ < r < R`, `0 < θ < 2π` with area element `r dr dθ`:
`∫_{r₀}^{R} ∫_0^{2π} W(r cos θ, r sin θ) r dθ dr = (μ b² / 4π) ln(R / r₀)` (energy per unit length
of dislocation line), for `μ ≠ 0`, `0 < r₀`, `0 < R`. -/
theorem screwLineEnergy_polar (μ b r₀ R : ℝ) (hμ : μ ≠ 0) (hr₀ : 0 < r₀) (hR : 0 < R) :
    ∫ r in r₀..R, ∫ θ in (0 : ℝ)..2 * π, screwEnergyDensity μ b (r * cos θ) (r * sin θ) * r =
      μ * b ^ 2 / (4 * π) * log (R / r₀) := by
  have hpos : ∀ r ∈ Set.uIcc r₀ R, 0 < r := fun r hr =>
    lt_of_lt_of_le (lt_min hr₀ hR) hr.1
  rw [← screwLineEnergy_radial μ b r₀ R hr₀ hR]
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' := hpos r hr
  have hθ : ∀ θ : ℝ, screwEnergyDensity μ b (r * cos θ) (r * sin θ) * r =
      μ * b ^ 2 / (8 * π ^ 2 * r ^ 2) * r := by
    intro θ
    have hs : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
      have := sin_sq_add_cos_sq θ; linear_combination r ^ 2 * this
    rw [screwEnergyDensity_eq μ b _ _ hμ (by rw [hs]; positivity), hs]
  simp only
  simp_rw [hθ, intervalIntegral.integral_const, smul_eq_mul]
  ring

end Coelestis.Elasticity
