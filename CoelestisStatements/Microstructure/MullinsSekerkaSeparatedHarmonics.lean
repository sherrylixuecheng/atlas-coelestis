import CoelestisStatements.Microstructure.MullinsSekerkaOneSided

/-!
# MK-12 · Exterior harmonic extension of a spherical angular eigenmode

At a sphere of radius R, every angular eigenfunction with eigenvalue
−ℓ(ℓ+1) has an exterior extension (R/r)^(ℓ+1)Y. Compute its
Laplacian in the spherical chart (u, φ), where u = cos θ and |u| < 1,
and its value, decay, and radial derivative at the reference sphere.
The angular eigenfunction is supplied. Construction and completeness
of the spherical eigenspaces and uniqueness of the exterior problem are
separate.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Microstructure

/-- The angular Laplacian in the chart u = cos θ, away from the poles. -/
noncomputable def mullinsSekerkaAngularLaplace (Y : ℝ → ℝ → ℝ) (u φ : ℝ) : ℝ :=
  deriv (fun v => (1 - v ^ 2) * deriv (fun w => Y w φ) v) u +
    (1 - u ^ 2)⁻¹ * deriv (deriv (Y u)) φ

/-- The exterior disturbance whose angular profile is Y and mode degree is m + 1. -/
noncomputable def mullinsSekerkaSeparatedMode (m : ℕ) (R : ℝ)
    (Y : ℝ → ℝ → ℝ) (r u φ : ℝ) : ℝ :=
  (R / r) ^ (m + 2) * Y u φ

private theorem mullins_sekerka_radial_laplace (m : ℕ) (R r A : ℝ) (hr : r ≠ 0) :
    let F := fun s : ℝ => (R / s) ^ (m + 2) * A
    r ^ 2 * deriv (deriv F) r + 2 * r * deriv F r =
      ((m : ℝ) + 1) * ((m : ℝ) + 2) * F r := by
  let k : ℤ := -((m : ℤ) + 2)
  let B : ℝ := R ^ (m + 2) * A
  have he : (fun s : ℝ => (R / s) ^ (m + 2) * A) = fun s => B * s ^ k := by
    funext s
    simp only [k, B, div_pow, div_eq_mul_inv, zpow_neg]
    rw [show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by simp, zpow_natCast]
    ring
  dsimp only
  rw [he]
  have hd (s : ℝ) (hs : s ≠ 0) :
      HasDerivAt (fun x : ℝ => B * x ^ k) (B * (k : ℝ) * s ^ (k - 1)) s := by
    simpa only [mul_assoc] using (hasDerivAt_zpow k s (Or.inl hs)).const_mul B
  have hdd :
      HasDerivAt (deriv fun x : ℝ => B * x ^ k)
        (B * (k : ℝ) * ((k - 1 : ℤ) : ℝ) * r ^ (k - 1 - 1)) r := by
    have hh : HasDerivAt (fun s : ℝ => (B * (k : ℝ)) * s ^ (k - 1))
        (B * (k : ℝ) * ((k - 1 : ℤ) : ℝ) * r ^ (k - 1 - 1)) r := by
      simpa only [mul_assoc] using
        (hasDerivAt_zpow (k - 1) r (Or.inl hr)).const_mul (B * (k : ℝ))
    apply hh.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    exact (hd s hs).deriv
  have h₁ : r * r ^ (k - 1) = r ^ k := by
    calc
      _ = r ^ (1 : ℤ) * r ^ (k - 1) := by rw [zpow_one]
      _ = _ := by rw [← zpow_add₀ hr]; congr 1 <;> omega
  have h₂ : r ^ 2 * r ^ (k - 1 - 1) = r ^ k := by
    calc
      _ = r ^ (2 : ℤ) * r ^ (k - 1 - 1) := by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      _ = _ := by rw [← zpow_add₀ hr]; congr 1 <;> omega
  rw [(hd r hr).deriv, hdd.deriv]
  calc
    _ = B * (k : ℝ) * ((k - 1 : ℤ) : ℝ) * (r ^ 2 * r ^ (k - 1 - 1)) +
          2 * B * (k : ℝ) * (r * r ^ (k - 1)) := by ring
    _ = _ := by
      have hk : (k : ℝ) = -((m : ℝ) + 2) := by simp [k]
      rw [h₁, h₂, Int.cast_sub, Int.cast_one, hk]
      have hvalue : (R / r) ^ (m + 2) * A = B * r ^ k := congrFun he r
      rw [hvalue]
      ring

/-- A separated spherical eigenmode gives an actual exterior harmonic function in the chart. -/
theorem mullinsSekerka_separated_harmonic (m : ℕ) (R r u φ : ℝ)
    (Y : ℝ → ℝ → ℝ) (hr : 0 < r)
    (hu : Differentiable ℝ (fun v => Y v φ)) (hφ : Differentiable ℝ (Y u))
    (hflux : DifferentiableAt ℝ (fun v => (1 - v ^ 2) * deriv (fun w => Y w φ) v) u)
    (hφ₂ : DifferentiableAt ℝ (deriv (Y u)) φ)
    (hY : mullinsSekerkaAngularLaplace Y u φ =
      -((m : ℝ) + 1) * ((m : ℝ) + 2) * Y u φ) :
    let F := mullinsSekerkaSeparatedMode m R Y
    r ^ 2 * deriv (deriv fun s => F s u φ) r + 2 * r * deriv (fun s => F s u φ) r +
      mullinsSekerkaAngularLaplace (F r) u φ = 0 := by
  let b := (R / r) ^ (m + 2)
  have hu' (v : ℝ) :
      deriv (fun w => b * Y w φ) v = b * deriv (fun w => Y w φ) v :=
    (((hu v).hasDerivAt).const_mul b).deriv
  have hφ' : deriv (fun w => b * Y u w) = fun v => b * deriv (Y u) v :=
    funext fun v => (((hφ v).hasDerivAt).const_mul b).deriv
  have hAngular : mullinsSekerkaAngularLaplace (mullinsSekerkaSeparatedMode m R Y r) u φ =
      b * mullinsSekerkaAngularLaplace Y u φ := by
    unfold mullinsSekerkaAngularLaplace
    change deriv (fun v => (1 - v ^ 2) * deriv (fun w => b * Y w φ) v) u +
      (1 - u ^ 2)⁻¹ * deriv (deriv (fun w => b * Y u w)) φ = _
    simp_rw [hu', hφ']
    rw [show (fun v => (1 - v ^ 2) * (b * deriv (fun w => Y w φ) v)) =
      (fun v => b * ((1 - v ^ 2) * deriv (fun w => Y w φ) v)) by funext v; ring,
      (hflux.hasDerivAt.const_mul b).deriv, (hφ₂.hasDerivAt.const_mul b).deriv]
    ring
  dsimp only
  rw [hAngular, hY]
  change r ^ 2 * deriv (deriv fun s : ℝ => (R / s) ^ (m + 2) * Y u φ) r +
    2 * r * deriv (fun s : ℝ => (R / s) ^ (m + 2) * Y u φ) r + _ = _
  rw [mullins_sekerka_radial_laplace m R r (Y u φ) hr.ne']
  dsimp only [b]
  ring

/-- The exterior mode decays and realizes its Dirichlet and Neumann traces. -/
theorem mullinsSekerka_separated_trace (m : ℕ) (R u φ : ℝ)
    (Y : ℝ → ℝ → ℝ) (hR : 0 < R) :
    Tendsto (fun r => mullinsSekerkaSeparatedMode m R Y r u φ) atTop (𝓝 0) ∧
    mullinsSekerkaSeparatedMode m R Y R u φ = Y u φ ∧
    HasDerivAt (fun r => mullinsSekerkaSeparatedMode m R Y r u φ)
      (-((m : ℝ) + 2) / R * Y u φ) R := by
  refine ⟨?_, by simp [mullinsSekerkaSeparatedMode, hR.ne'], ?_⟩
  · have h := ((tendsto_inv_atTop_zero.const_mul R).pow (m + 2)).mul_const (Y u φ)
    simpa [mullinsSekerkaSeparatedMode, div_eq_mul_inv] using h
  · exact (mullinsSekerka_exterior_mode_deriv m R hR).mul_const (Y u φ)

end Coelestis.Microstructure
