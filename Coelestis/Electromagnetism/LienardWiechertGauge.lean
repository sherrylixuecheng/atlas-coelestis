import Coelestis.Electromagnetism.LienardWiechert
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# EL-14 · Lorenz gauge condition for the Liénard–Wiechert potentials

**Theory.** The Liénard–Wiechert potentials of a point charge satisfy the Lorenz gauge condition
`c⁻² ∂ₜΦ + ∇·A = 0`.

**Version.** Pointwise, at every event `(x, t)` off the worldline (`x ≠ z(t_r)`), where the
velocity `ż` is differentiable at the retarded time `t_r`. The divergence is the sum of the three
coordinate partial derivatives `∂A_i/∂x_i`, each an ordinary derivative along the coordinate line.
The trajectory is differentiable everywhere with global Lipschitz bound `k < c`; `c > 0`, `ε₀ > 0`.
The potentials are `lwScalarField` and `lwVectorField` of `Electromagnetism.LienardWiechert`.

**Extra assumption.** `DifferentiableAt ℝ (deriv z) t_r`: the acceleration at the retarded time
exists. It is needed because `∇·A` differentiates `ż(t_r(x, t))`.

**Proof sketch.** Along any curve `r ↦ (Y r, T r)` through `(x, t)` with velocity `(h, θ)`, the
retarded time has derivative `σ = κ⁻¹ (θ - w·h/(c R))` (EL-14.11). The chain rule gives the
derivatives of `R = |x - z(t_r)|`, of `w·ż(t_r)` and of `ż(t_r)` (rate `σ a`, `a = z̈(t_r)`). Taking
`(h, θ) = (0, 1)` and `(e_i, 0)` and summing gives
`c⁻² ∂ₜΦ + ∇·A = (K / (c² D²)) (-(∂ₜD + v·∇D) + D a·∇t_r) = 0`, a rational identity in the
coordinates, with `D = R - w·v/c`.

**Not covered.** The distributional form of the gauge condition on test fields.

Catalogue: EL-14.18 (`lw_lorenz_gauge`).
-/

namespace Coelestis.Electromagnetism

open scoped NNReal InnerProductSpace

set_option autoImplicit false

-- ==== R-EL14 gauge (Claude Opus 5.5 medium, 2026-12-26) ====

/-- Proof auxiliary: a real inner product on `EuclideanSpace ℝ (Fin 3)` in coordinates. -/
theorem lw_inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- **Lorenz gauge condition for the Liénard–Wiechert potentials.** At an event `(x, t)` off the
worldline, where `z` is twice differentiable at the retarded time,
`c⁻² ∂ₜΦ_LW + ∇·A_LW = 0`, with the divergence the sum of the coordinate partial derivatives
`∂A_i/∂x_i`. -/
theorem lw_lorenz_gauge (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c ε₀ t : ℝ} {k : ℝ≥0} (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c)
    (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    (hd2 : DifferentiableAt ℝ (deriv z) (lwRetardedTime z x c t))
    (hx : x ≠ z (lwRetardedTime z x c t)) :
    (c ^ 2)⁻¹ * deriv (fun τ => lwScalarField z x c ε₀ q τ) t +
      ∑ i, deriv (fun r : ℝ =>
        lwVectorField z (x + r • EuclideanSpace.single i (1 : ℝ)) c ε₀ q t i) 0 = 0 := by
  have hS := hasFDerivAt_lwRetardedTime z x hc hk hz (hd _) hx
  have hκ := (lw_arrival_time_derivative z x hc hk hz (hd _) hx).2
  set s := lwRetardedTime z x c t with hs
  set w := x - z s with hw
  set v := deriv z s with hv
  set a := deriv (deriv z) s with ha
  set R := ‖w‖ with hR
  have hRpos : 0 < R := norm_pos_iff.2 (sub_ne_zero.2 hx)
  set κ := 1 - ⟪w, v⟫_ℝ / (c * R) with hκdef
  set D := R - ⟪w, v⟫_ℝ / c with hDdef
  have hDκ : D = R * κ := by rw [hDdef, hκdef]; field_simp
  have hDpos : 0 < D := hDκ ▸ mul_pos hRpos hκ
  obtain ⟨σf, hσf⟩ : ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ,
      f = fun h θ => κ⁻¹ * (θ - (c * R)⁻¹ * ⟪w, h⟫_ℝ) := ⟨_, rfl⟩
  obtain ⟨Df, hDf⟩ : ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ,
      f = fun h θ => ⟪w, h - σf h θ • v⟫_ℝ / R -
        (⟪w, σf h θ • a⟫_ℝ + ⟪h - σf h θ • v, v⟫_ℝ) / c := ⟨_, rfl⟩
  have hΦ0 : lwScalarField z x c ε₀ q t = q / (4 * Real.pi * ε₀ * D) := rfl
  have key : ∀ {Y : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ → ℝ} {r₀ : ℝ}
      {h : EuclideanSpace ℝ (Fin 3)} {θ : ℝ},
      HasDerivAt Y h r₀ → HasDerivAt T θ r₀ → Y r₀ = x → T r₀ = t →
      HasDerivAt (fun r => lwScalarField z (Y r) c ε₀ q (T r))
          (-(q * (4 * Real.pi * ε₀ * Df h θ)) / (4 * Real.pi * ε₀ * D) ^ 2) r₀ ∧
        ∀ i : Fin 3, HasDerivAt (fun r => lwVectorField z (Y r) c ε₀ q (T r) i)
          (-(q * (4 * Real.pi * ε₀ * Df h θ)) / (4 * Real.pi * ε₀ * D) ^ 2 / c ^ 2 * v i +
            q / (4 * Real.pi * ε₀ * D) / c ^ 2 * (σf h θ * a i)) r₀ := by
    intro Y T r₀ h θ hY hT hY0 hT0
    have hS0 : lwRetardedTime z (Y r₀) c (T r₀) = s := by rw [hY0, hT0]
    have hSr : HasDerivAt (fun r => lwRetardedTime z (Y r) c (T r)) (σf h θ) r₀ := by
      have h1 := hS.comp_hasDerivAt_of_eq r₀ (HasDerivAt.prodMk hY hT) (by rw [hY0, hT0])
      refine h1.congr_deriv ?_
      rw [hσf]
      simp [smul_eq_mul]
    have hz' : HasDerivAt z v (lwRetardedTime z (Y r₀) c (T r₀)) := by
      rw [hS0]; exact (hd s).hasDerivAt
    have hv' : HasDerivAt (deriv z) a (lwRetardedTime z (Y r₀) c (T r₀)) := by
      rw [hS0]; exact hd2.hasDerivAt
    have hzS : HasDerivAt (fun r => z (lwRetardedTime z (Y r) c (T r))) (σf h θ • v) r₀ :=
      hz'.scomp r₀ hSr
    have hvS : HasDerivAt (fun r => deriv z (lwRetardedTime z (Y r) c (T r))) (σf h θ • a) r₀ := by
      have hvS0 := hv'.scomp r₀ hSr
      exact hvS0
    have hW : HasDerivAt (fun r => Y r - z (lwRetardedTime z (Y r) c (T r))) (h - σf h θ • v) r₀ :=
      hY.sub hzS
    have hW0 : Y r₀ - z (lwRetardedTime z (Y r₀) c (T r₀)) = w := by rw [hS0, hY0]
    have hV0 : deriv z (lwRetardedTime z (Y r₀) c (T r₀)) = v := by rw [hS0]
    have hnorm : HasDerivAt (fun r => ‖Y r - z (lwRetardedTime z (Y r) c (T r))‖)
        (⟪w, h - σf h θ • v⟫_ℝ / R) r₀ := by
      have h0 : ‖Y r₀ - z (lwRetardedTime z (Y r₀) c (T r₀))‖ ^ 2 ≠ 0 := by
        rw [hW0]; exact pow_ne_zero 2 hRpos.ne'
      have hsq := hW.norm_sq.sqrt h0
      have e : (fun r => √(‖Y r - z (lwRetardedTime z (Y r) c (T r))‖ ^ 2)) =
          fun r => ‖Y r - z (lwRetardedTime z (Y r) c (T r))‖ :=
        funext fun r => Real.sqrt_sq (norm_nonneg _)
      rw [e, hW0, Real.sqrt_sq (norm_nonneg _)] at hsq
      convert hsq using 1
      rw [← hR]
      field_simp
    have hinner := hW.inner ℝ hvS
    have hD : HasDerivAt (fun r => ‖Y r - z (lwRetardedTime z (Y r) c (T r))‖ -
        ⟪Y r - z (lwRetardedTime z (Y r) c (T r)), deriv z (lwRetardedTime z (Y r) c (T r))⟫_ℝ / c)
        (Df h θ) r₀ := by
      convert hnorm.sub (hinner.div_const c) using 1
      simp only [hW0, hV0, hDf]
    have hD0 : ‖Y r₀ - z (lwRetardedTime z (Y r₀) c (T r₀))‖ -
        ⟪Y r₀ - z (lwRetardedTime z (Y r₀) c (T r₀)),
          deriv z (lwRetardedTime z (Y r₀) c (T r₀))⟫_ℝ / c = D := by rw [hW0, hV0]
    have hne : 4 * Real.pi * ε₀ * (‖Y r₀ - z (lwRetardedTime z (Y r₀) c (T r₀))‖ -
        ⟪Y r₀ - z (lwRetardedTime z (Y r₀) c (T r₀)),
          deriv z (lwRetardedTime z (Y r₀) c (T r₀))⟫_ℝ / c) ≠ 0 := by
      rw [hD0]; positivity
    have hΦ : HasDerivAt (fun r => lwScalarField z (Y r) c ε₀ q (T r))
        (-(q * (4 * Real.pi * ε₀ * Df h θ)) / (4 * Real.pi * ε₀ * D) ^ 2) r₀ := by
      have h2 := HasDerivAt.fun_div (hasDerivAt_const r₀ q) (hD.const_mul (4 * Real.pi * ε₀)) hne
      convert h2 using 1
      · rfl
      · rw [hD0]
        ring
    refine ⟨hΦ, fun i => ?_⟩
    have hvi : HasDerivAt (fun r => deriv z (lwRetardedTime z (Y r) c (T r)) i)
        (σf h θ * a i) r₀ := by
      have h3 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        r₀ hvS
      simpa [Function.comp_def] using h3
    have h4 := (hΦ.div_const (c ^ 2)).mul hvi
    have hfun : (fun r => lwVectorField z (Y r) c ε₀ q (T r) i) = fun r =>
        lwScalarField z (Y r) c ε₀ q (T r) / c ^ 2 * deriv z (lwRetardedTime z (Y r) c (T r)) i := by
      funext r
      simp [lwVectorField, smul_eq_mul]
    rw [hfun]
    convert h4 using 1
    have hΦr0 : lwScalarField z (Y r₀) c ε₀ q (T r₀) = q / (4 * Real.pi * ε₀ * D) := by
      rw [hY0, hT0]; exact hΦ0
    rw [hΦr0, hV0]
  -- time derivative
  have ht := (key (hasDerivAt_const t x) (hasDerivAt_id' t) rfl rfl).1
  -- spatial partial derivatives
  have hxi : ∀ i : Fin 3, HasDerivAt (fun r : ℝ =>
      lwVectorField z (x + r • EuclideanSpace.single i (1 : ℝ)) c ε₀ q t i)
      (-(q * (4 * Real.pi * ε₀ * Df (EuclideanSpace.single i 1) 0)) /
          (4 * Real.pi * ε₀ * D) ^ 2 / c ^ 2 * v i +
        q / (4 * Real.pi * ε₀ * D) / c ^ 2 * (σf (EuclideanSpace.single i 1) 0 * a i)) 0 := by
    intro i
    have hY : HasDerivAt (fun r : ℝ => x + r • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
    exact (key hY (hasDerivAt_const 0 t) (by simp) rfl).2 i
  rw [ht.deriv, Finset.sum_congr rfl fun i _ => (hxi i).deriv]
  simp only [hDf, hσf, Fin.sum_univ_three, inner_sub_right, inner_sub_left, inner_smul_right,
    inner_smul_left, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
    inner_zero_right, inner_zero_left, real_inner_self_eq_norm_sq, conj_trivial, one_mul]
  have hcR : c * R - ⟪w, v⟫_ℝ ≠ 0 := by
    have : 0 < c * R - ⟪w, v⟫_ℝ := by
      have h5 : ⟪w, v⟫_ℝ / (c * R) < 1 := by linarith
      have := (div_lt_one (mul_pos hc hRpos)).1 h5
      linarith
    exact this.ne'
  rw [hDκ, hκdef]
  rw [lw_inner_fin3 w v, lw_inner_fin3 w a, ← real_inner_self_eq_norm_sq, lw_inner_fin3 v v] 
  rw [lw_inner_fin3 w v] at hcR
  field_simp
  ring

end Coelestis.Electromagnetism
