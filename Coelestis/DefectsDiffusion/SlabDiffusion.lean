import Mathlib
import PDE.Parabolic.Heat.Spectral.IntervalCauchy

/-!
# Diffusion in a finite slab with absorbing faces (DD-06 extension)

Fick's second law `∂ₜc = D ∂ₓ²c` on the slab `0 ≤ x ≤ L` with both faces held at zero
concentration, `c(t, 0) = c(t, L) = 0`, and initial profile `c₀`.

Setting and assumptions: slab thickness `L > 0` and constant diffusivity `D > 0` are explicit
hypotheses. The initial profile is `C²` on `[0, L]` and vanishes at both faces (compatible
data). Index `n : ℕ` labels the mode number `n + 1`, so that `slabMode L D n` is
`sin((n+1)πx/L) exp(-((n+1)π/L)² D t)` and `slabCoefficient L c₀ n` is
`(2/L) ∫₀ᴸ c₀(x) sin((n+1)πx/L) dx`.

Version: classical solutions with `C²` compatible data. A classical solution on `[0, T]` is
continuous on `[0, T] × [0, L]`, has `c_x`, `c_xx`, `c_t` continuous on `(0, T) × [0, L]`
(given as explicit functions) and satisfies the equation on `(0, T) × (0, L)`.

* `slab_exists_classical_solution`: the sine series converges for `t ≥ 0`, its sum is a
  classical solution on every `[0, T]`, vanishes at both faces, equals `c₀` at `t = 0` and
  tends to `c₀` uniformly on `[0, L]` as `t → 0⁺`.
* `slab_solution_unique`: two classical solutions on `[0, T]` with equal initial data and
  equal face values coincide on `[0, T] × [0, L]` (energy method).
* `slab_slowest_mode_decay`: with `τ = L² / (π² D)`, the series differs from its slowest mode
  `b₁ sin(πx/L) e^{-t/τ}` by at most `C e^{-4t/τ}` for all `t ≥ 0`.

Proof sketch: existence is the vendored PDEAtlas unit-interval theorem
`HeatEquation.exists_classical_intervalHeatSolution_of_contDiffOn` applied to
`y ↦ c₀(L y)`, rescaled by `c(t, x) = u(D t / L², x / L)`. Uniqueness: for the difference `w`,
`E(t) = ∫₀ᴸ w²` is continuous on `[0, T]`, and dominated differentiation plus integration by
parts with `w = 0` at both faces give `E' = -2D ∫₀ᴸ w_x² ≤ 0`, so `E ≡ 0`. Decay: the
coefficients are absolutely summable (upstream) and every mode beyond the first is bounded
by `e^{-4t/τ}`.

Not covered: incompatible or merely `L²` initial data (e.g. constant `c₀ ≠ 0`, the classical
desorption problem), which waits for the upstream `L2Cauchy` port; inhomogeneous face values;
flux (Neumann) faces; concentration-dependent `D`.

Catalogue id: DD-27 (extension of DD-06). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

open MeasureTheory Set Filter
open scoped Topology

/-- Sine coefficient of mode number `n + 1` on the slab `[0, L]`:
`(2/L) ∫₀ᴸ c₀(x) sin((n+1)πx/L) dx`. -/
noncomputable def slabCoefficient (L : ℝ) (c₀ : ℝ → ℝ) (n : ℕ) : ℝ :=
  2 / L * ∫ x in (0 : ℝ)..L, c₀ x * Real.sin (((n : ℝ) + 1) * Real.pi * x / L)

/-- Separated Dirichlet mode of mode number `n + 1`:
`sin((n+1)πx/L) exp(-((n+1)π/L)² D t)`. -/
noncomputable def slabMode (L D : ℝ) (n : ℕ) (t x : ℝ) : ℝ :=
  Real.sin (((n : ℝ) + 1) * Real.pi * x / L) *
    Real.exp (-(((n : ℝ) + 1) * Real.pi / L) ^ 2 * D * t)

/-- Relaxation time of the slowest slab mode, `τ = L² / (π² D)`. -/
noncomputable def slabRelaxationTime (L D : ℝ) : ℝ :=
  L ^ 2 / (Real.pi ^ 2 * D)

/-- `c` is a classical solution of `c_t = D c_xx` on the slab `[0, T] × [0, L]`: `c` is
continuous on the closed rectangle; `cx`, `cxx`, `ct` are continuous on `(0, T) × [0, L]` and
are the derivatives `c_x`, `c_xx`, `c_t` on the open rectangle, where the equation holds. -/
structure IsClassicalSlabSolution (L D T : ℝ) (c cx cxx ct : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2) (Icc 0 T ×ˢ Icc 0 L)
  cont_dx : ContinuousOn (fun p : ℝ × ℝ => cx p.1 p.2) (Ioo 0 T ×ˢ Icc 0 L)
  cont_dxx : ContinuousOn (fun p : ℝ × ℝ => cxx p.1 p.2) (Ioo 0 T ×ˢ Icc 0 L)
  cont_dt : ContinuousOn (fun p : ℝ × ℝ => ct p.1 p.2) (Ioo 0 T ×ˢ Icc 0 L)
  hasDerivAt_dx : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 L, HasDerivAt (c t) (cx t x) x
  hasDerivAt_dxx : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 L, HasDerivAt (cx t) (cxx t x) x
  hasDerivAt_dt : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 L, HasDerivAt (fun s => c s x) (ct t x) t
  heat : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 L, ct t x = D * cxx t x

/-! ### Bridge to the vendored unit-interval sine series -/

private theorem slabCoefficient_eq_intervalCoefficient {L : ℝ} (hL : L ≠ 0) (c₀ : ℝ → ℝ)
    (n : ℕ) :
    slabCoefficient L c₀ n =
      PDE.Analysis.Fourier.SineSeries.intervalCoefficient (fun y => c₀ (L * y)) n := by
  have hk : ((n.succ : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
  have hpt : ∀ y : ℝ, c₀ (L * y) * PDE.Representations.intervalDirichletSineMode n y =
      (fun x => c₀ x * Real.sin (((n : ℝ) + 1) * Real.pi * x / L)) (L * y) := by
    intro y
    simp only [PDE.Representations.intervalDirichletSineMode, hk]
    rw [show ((n : ℝ) + 1) * Real.pi * (L * y) = ((n : ℝ) + 1) * Real.pi * y * L by ring,
      mul_div_cancel_right₀ _ hL]
  rw [PDE.Analysis.Fourier.SineSeries.intervalCoefficient,
    intervalIntegral.integral_congr (fun y _ => hpt y),
    intervalIntegral.integral_comp_mul_left
      (fun x => c₀ x * Real.sin (((n : ℝ) + 1) * Real.pi * x / L)) hL,
    mul_zero, mul_one, smul_eq_mul, slabCoefficient]
  ring

private theorem slabMode_eq_intervalHeatMode (L D : ℝ) (n : ℕ) (t x : ℝ) :
    slabMode L D n t x = HeatEquation.intervalHeatMode n (D / L ^ 2 * t) (x / L) := by
  have hk : ((n.succ : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
  have hsin : ((n.succ : ℝ) * Real.pi) * (x / L) = ((n : ℝ) + 1) * Real.pi * x / L := by
    rw [hk]
    ring
  have hexp : -(((n.succ : ℝ) * Real.pi) ^ 2) * (D / L ^ 2 * t) =
      -(((n : ℝ) + 1) * Real.pi / L) ^ 2 * D * t := by
    rw [hk]
    ring
  show slabMode L D n t x = Real.sin (((n.succ : ℝ) * Real.pi) * (x / L)) *
    Real.exp (-(((n.succ : ℝ) * Real.pi) ^ 2) * (D / L ^ 2 * t))
  rw [hsin, hexp, slabMode]

/-- The rescaled initial profile `y ↦ c₀ (L y)` satisfies the upstream hypotheses. -/
private theorem rescaled_data {L : ℝ} (hL : 0 < L) {c₀ : ℝ → ℝ}
    (hReg : ContDiffOn ℝ 2 c₀ (Icc 0 L)) (hLeft : c₀ 0 = 0) (hRight : c₀ L = 0) :
    ContDiffOn ℝ 2 (fun y => c₀ (L * y)) (Icc 0 1) ∧ c₀ (L * 0) = 0 ∧ c₀ (L * 1) = 0 := by
  have hg := hReg.comp (s := Icc (0 : ℝ) 1) ((contDiff_const (c := L)).mul contDiff_id).contDiffOn
    (fun y (hy : y ∈ Icc (0 : ℝ) 1) =>
      (⟨mul_nonneg hL.le hy.1, mul_le_of_le_one_right hL.le hy.2⟩ : L * y ∈ Icc 0 L))
  refine ⟨hg, ?_, ?_⟩
  · rw [mul_zero]
    exact hLeft
  · rw [mul_one]
    exact hRight

/-! ### (i) Existence by rescaling the upstream interval solution -/

/-- **Existence.** For `C²` initial data vanishing at both faces, the slab sine series
converges for `t ≥ 0` to a classical solution of `c_t = D c_xx` on every `[0, T]`, with zero
face values, initial value `c₀` and uniform attainment of `c₀` as `t → 0⁺`. -/
theorem slab_exists_classical_solution {L D : ℝ} (hL : 0 < L) (hD : 0 < D) (c₀ : ℝ → ℝ)
    (hReg : ContDiffOn ℝ 2 c₀ (Icc 0 L)) (hLeft : c₀ 0 = 0) (hRight : c₀ L = 0) :
    ∃ c : ℝ → ℝ → ℝ,
      (∀ t, 0 ≤ t → ∀ x,
        HasSum (fun n => slabCoefficient L c₀ n * slabMode L D n t x) (c t x)) ∧
      (∀ T, IsClassicalSlabSolution L D T c (fun t x => deriv (c t) x)
        (fun t x => deriv (deriv (c t)) x) (fun t x => deriv (fun s => c s x) t)) ∧
      (∀ t, 0 ≤ t → c t 0 = 0 ∧ c t L = 0) ∧
      EqOn (c 0) c₀ (Icc 0 L) ∧
      TendstoUniformlyOn c c₀ (𝓝[Ici 0] 0) (Icc 0 L) := by
  obtain ⟨hg, h0, h1⟩ := rescaled_data hL hReg hLeft hRight
  obtain ⟨u, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9, hu10⟩ :=
    HeatEquation.exists_classical_intervalHeatSolution_of_contDiffOn (fun y => c₀ (L * y))
      hg h0 h1
  have hσ : 0 < D / L ^ 2 := div_pos hD (pow_pos hL 2)
  have hφ : Continuous (fun p : ℝ × ℝ => (D / L ^ 2 * p.1, p.2 / L)) := by fun_prop
  -- Upstream derivatives in `HasDerivAt` form.
  have hdu : ∀ s, 0 < s → ∀ y, HasDerivAt (u s) (deriv (u s) y) y := fun s hs y =>
    (hu3 s hs y).1.differentiableAt.hasDerivAt
  have hdu2 : ∀ s, 0 < s → ∀ y, HasDerivAt (deriv (u s)) (deriv (deriv (u s)) y) y :=
    fun s hs y => (hu3 s hs y).2.1.differentiableAt.hasDerivAt
  have hdut : ∀ s, 0 < s → ∀ y,
      HasDerivAt (fun r => u r y) (deriv (fun r => u r y) s) s := fun s hs y =>
    (hu3 s hs y).2.2.differentiableAt.hasDerivAt
  -- Derivatives of the rescaled function.
  have hX : ∀ t, 0 < t → ∀ x, HasDerivAt (fun y => u (D / L ^ 2 * t) (y / L))
      (deriv (u (D / L ^ 2 * t)) (x / L) * (1 / L)) x := fun t ht x =>
    (hdu _ (mul_pos hσ ht) (x / L)).comp x ((hasDerivAt_id x).div_const L)
  have hDX : ∀ t, 0 < t → deriv (fun y => u (D / L ^ 2 * t) (y / L)) =
      fun x => deriv (u (D / L ^ 2 * t)) (x / L) * (1 / L) := fun t ht =>
    funext fun x => (hX t ht x).deriv
  have hXX : ∀ t, 0 < t → ∀ x, HasDerivAt (deriv (fun y => u (D / L ^ 2 * t) (y / L)))
      (deriv (deriv (u (D / L ^ 2 * t))) (x / L) * (1 / L) * (1 / L)) x := by
    intro t ht x
    rw [hDX t ht]
    exact ((hdu2 _ (mul_pos hσ ht) (x / L)).comp x ((hasDerivAt_id x).div_const L)).mul_const
      (1 / L)
  have hTd : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => u (D / L ^ 2 * s) (x / L))
      (deriv (fun r => u r (x / L)) (D / L ^ 2 * t) * (D / L ^ 2)) t := by
    intro t ht x
    have h := (hdut _ (mul_pos hσ ht) (x / L)).comp t ((hasDerivAt_id t).const_mul (D / L ^ 2))
    exact h.congr_deriv (by ring)
  refine ⟨fun t x => u (D / L ^ 2 * t) (x / L), ?_, fun T => ?_, ?_, ?_, ?_⟩
  · -- series representation
    intro t ht x
    have hfun : (fun n => slabCoefficient L c₀ n * slabMode L D n t x) = fun n =>
        PDE.Analysis.Fourier.SineSeries.intervalCoefficient (fun y => c₀ (L * y)) n *
          HeatEquation.intervalHeatMode n (D / L ^ 2 * t) (x / L) := by
      funext n
      rw [slabCoefficient_eq_intervalCoefficient hL.ne', slabMode_eq_intervalHeatMode]
    rw [hfun]
    exact hu1 _ (mul_nonneg hσ.le ht) _
  · -- classical solution on `[0, T]`
    have hc := hu2.comp hφ.continuousOn
      (fun p (hp : p ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) L) =>
        (show 0 ≤ D / L ^ 2 * p.1 from mul_nonneg hσ.le hp.1.1))
    have hmaps : MapsTo (fun p : ℝ × ℝ => (D / L ^ 2 * p.1, p.2 / L))
        (Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) L) {p : ℝ × ℝ | 0 < p.1} :=
      fun p hp => (show 0 < D / L ^ 2 * p.1 from mul_pos hσ hp.1.1)
    have hc_dx : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u (D / L ^ 2 * p.1) (y / L)) p.2)
        (Ioo 0 T ×ˢ Icc 0 L) := by
      have h := (hu4.comp hφ.continuousOn hmaps).mul (continuousOn_const (c := 1 / L))
      refine h.congr (fun p hp => ?_)
      exact (hX p.1 hp.1.1 p.2).deriv
    have hc_dxx : ContinuousOn
        (fun p : ℝ × ℝ => deriv (deriv (fun y => u (D / L ^ 2 * p.1) (y / L))) p.2)
        (Ioo 0 T ×ˢ Icc 0 L) := by
      have h := ((hu5.comp hφ.continuousOn hmaps).mul (continuousOn_const (c := 1 / L))).mul
        (continuousOn_const (c := 1 / L))
      refine h.congr (fun p hp => ?_)
      exact (hXX p.1 hp.1.1 p.2).deriv
    have hc_dt : ContinuousOn
        (fun p : ℝ × ℝ => deriv (fun s => u (D / L ^ 2 * s) (p.2 / L)) p.1)
        (Ioo 0 T ×ˢ Icc 0 L) := by
      have h := (hu6.comp hφ.continuousOn hmaps).mul (continuousOn_const (c := D / L ^ 2))
      refine h.congr (fun p hp => ?_)
      exact (hTd p.1 hp.1.1 p.2).deriv
    exact
      { cont := hc
        cont_dx := hc_dx
        cont_dxx := hc_dxx
        cont_dt := hc_dt
        hasDerivAt_dx := fun t ht x _ => (hX t ht.1 x).differentiableAt.hasDerivAt
        hasDerivAt_dxx := fun t ht x _ => (hXX t ht.1 x).differentiableAt.hasDerivAt
        hasDerivAt_dt := fun t ht x _ => (hTd t ht.1 x).differentiableAt.hasDerivAt
        heat := fun t ht x _ => by
          show deriv (fun s => u (D / L ^ 2 * s) (x / L)) t =
            D * deriv (deriv (fun y => u (D / L ^ 2 * t) (y / L))) x
          rw [(hTd t ht.1 x).deriv, (hXX t ht.1 x).deriv, hu7 _ (mul_pos hσ ht.1) (x / L)]
          ring }
  · -- zero face values
    intro t ht
    have hs := mul_nonneg hσ.le ht
    refine ⟨?_, ?_⟩
    · show u (D / L ^ 2 * t) (0 / L) = 0
      rw [zero_div]
      exact (hu8 _ hs).1
    · show u (D / L ^ 2 * t) (L / L) = 0
      rw [div_self hL.ne']
      exact (hu8 _ hs).2
  · -- initial value
    intro x hx
    show u (D / L ^ 2 * 0) (x / L) = c₀ x
    have hy : x / L ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1 hL.le, (div_le_one hL).mpr hx.2⟩
    rw [mul_zero, hu9 hy]
    show c₀ (L * (x / L)) = c₀ x
    rw [mul_div_cancel₀ x hL.ne']
  · -- uniform attainment of the initial profile
    rw [Metric.tendstoUniformlyOn_iff] at hu10 ⊢
    intro ε hε
    have hσt : Tendsto (fun t : ℝ => D / L ^ 2 * t) (𝓝[Ici 0] 0) (𝓝[Ici 0] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall
        (fun t (ht : t ∈ Ici (0 : ℝ)) => (mul_nonneg hσ.le ht : D / L ^ 2 * t ∈ Ici 0))⟩
      have h : Tendsto (fun t : ℝ => D / L ^ 2 * t) (𝓝 0) (𝓝 (D / L ^ 2 * 0)) :=
        (continuous_id.const_mul (D / L ^ 2)).tendsto 0
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [hσt.eventually (hu10 ε hε)] with t ht x hx
    have hy : x / L ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1 hL.le, (div_le_one hL).mpr hx.2⟩
    have h := ht (x / L) hy
    simpa only [mul_div_cancel₀ x hL.ne'] using h

/-! ### (ii) Uniqueness by the energy method -/

/-- The energy `∫₀ᴸ w(s, x)² dx`. -/
private noncomputable def slabEnergy (L : ℝ) (w : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, w s x * w s x

/-- A classical slab solution with zero initial data and zero face values vanishes. -/
private theorem slab_energy_zero {L D T : ℝ} (hL : 0 < L) (hD : 0 < D)
    (w wx wxx wt : ℝ → ℝ → ℝ) (hw : IsClassicalSlabSolution L D T w wx wxx wt)
    (hBdry : ∀ t ∈ Icc 0 T, w t 0 = 0 ∧ w t L = 0)
    (hInit : ∀ x ∈ Icc 0 L, w 0 x = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, w t x = 0 := by
  intro t₀ ht₀ x₀ hx₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hL0 : 0 ≤ L := hL.le
  have hIcc : uIcc (0 : ℝ) L = Icc 0 L := uIcc_of_le hL0
  have hIoc : uIoc (0 : ℝ) L = Ioc 0 L := uIoc_of_le hL0
  -- Spatial slices of the solution and of its derivatives.
  have hSlice : ∀ s ∈ Icc 0 T, ContinuousOn (w s) (Icc 0 L) := by
    intro s hs
    have h := hw.cont.comp (by fun_prop : Continuous fun y : ℝ => (s, y)).continuousOn
      (fun y (hy : y ∈ Icc (0 : ℝ) L) => mk_mem_prod hs hy)
    exact h
  have hSliceX : ∀ s ∈ Ioo 0 T, ContinuousOn (wx s) (Icc 0 L) := by
    intro s hs
    have h := hw.cont_dx.comp (by fun_prop : Continuous fun y : ℝ => (s, y)).continuousOn
      (fun y (hy : y ∈ Icc (0 : ℝ) L) => mk_mem_prod hs hy)
    exact h
  have hSliceXX : ∀ s ∈ Ioo 0 T, ContinuousOn (wxx s) (Icc 0 L) := by
    intro s hs
    have h := hw.cont_dxx.comp (by fun_prop : Continuous fun y : ℝ => (s, y)).continuousOn
      (fun y (hy : y ∈ Icc (0 : ℝ) L) => mk_mem_prod hs hy)
    exact h
  have hSliceT : ∀ s ∈ Ioo 0 T, ContinuousOn (wt s) (Icc 0 L) := by
    intro s hs
    have h := hw.cont_dt.comp (by fun_prop : Continuous fun y : ℝ => (s, y)).continuousOn
      (fun y (hy : y ∈ Icc (0 : ℝ) L) => mk_mem_prod hs hy)
    exact h
  -- Continuity of the energy on `[0, T]`, through the clamped extension of `w`.
  have hEcont : ContinuousOn (slabEnergy L w) (Icc 0 T) := by
    have hP : Continuous (fun p : ℝ × ℝ =>
        ((projIcc (0 : ℝ) T hT p.1 : ℝ), (projIcc (0 : ℝ) L hL0 p.2 : ℝ))) := by fun_prop
    have hW := hw.cont.comp_continuous hP
      (fun p => mk_mem_prod (projIcc (0 : ℝ) T hT p.1).2 (projIcc (0 : ℝ) L hL0 p.2).2)
    have hG := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume)
      (f := fun s x => w (projIcc (0 : ℝ) T hT s : ℝ) (projIcc (0 : ℝ) L hL0 x : ℝ) *
        w (projIcc (0 : ℝ) T hT s : ℝ) (projIcc (0 : ℝ) L hL0 x : ℝ))
      (hW.mul hW) 0 L
    refine hG.continuousOn.congr (fun s hs => ?_)
    show ∫ x in (0 : ℝ)..L, w s x * w s x =
      ∫ x in (0 : ℝ)..L, w (projIcc (0 : ℝ) T hT s : ℝ) (projIcc (0 : ℝ) L hL0 x : ℝ) *
        w (projIcc (0 : ℝ) T hT s : ℝ) (projIcc (0 : ℝ) L hL0 x : ℝ)
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [hIcc] at hx
    show w s x * w s x =
      w (projIcc (0 : ℝ) T hT s : ℝ) (projIcc (0 : ℝ) L hL0 x : ℝ) *
        w (projIcc (0 : ℝ) T hT s : ℝ) (projIcc (0 : ℝ) L hL0 x : ℝ)
    rw [projIcc_of_mem hT hs, projIcc_of_mem hL0 hx]
  -- Derivative of the energy in the interior, by dominated differentiation.
  have hEder : ∀ t ∈ Ioo 0 T,
      HasDerivAt (slabEnergy L w) (∫ x in (0 : ℝ)..L, 2 * w t x * wt t x) t := by
    intro t ht
    have htT : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hKsub : Icc (t / 2) ((t + T) / 2) ⊆ Ioo 0 T := fun s hs =>
      ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
    have hK : IsCompact (Icc (t / 2) ((t + T) / 2) ×ˢ Icc (0 : ℝ) L) :=
      isCompact_Icc.prod isCompact_Icc
    have hFc : ContinuousOn (fun p : ℝ × ℝ => 2 * w p.1 p.2 * wt p.1 p.2)
        (Icc (t / 2) ((t + T) / 2) ×ˢ Icc (0 : ℝ) L) :=
      (continuousOn_const.mul (hw.cont.mono (prod_mono
        (fun s hs => Ioo_subset_Icc_self (hKsub hs)) subset_rfl))).mul
        (hw.cont_dt.mono (prod_mono hKsub subset_rfl))
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hFc
    have hS : Ioo (t / 2) ((t + T) / 2) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    have hdiff : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc (0 : ℝ) L →
        ∀ s ∈ Ioo (t / 2) ((t + T) / 2),
          HasDerivAt (fun s => w s x * w s x) (2 * w s x * wt s x) s := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) L)]
        with x hxL hx s hs
      rw [hIoc] at hx
      have hxI : x ∈ Ioo 0 L := ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩
      have hst := hw.hasDerivAt_dt s (hKsub (Ioo_subset_Icc_self hs)) x hxI
      exact (hst.mul hst).congr_deriv (by ring)
    have hbound : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc (0 : ℝ) L →
        ∀ s ∈ Ioo (t / 2) ((t + T) / 2), ‖2 * w s x * wt s x‖ ≤ M := by
      refine Filter.Eventually.of_forall (fun x hx s hs => ?_)
      rw [hIoc] at hx
      exact hM (s, x) (mk_mem_prod (Ioo_subset_Icc_self hs) (Ioc_subset_Icc_self hx))
    have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x => w s x * w s x)
        (volume.restrict (uIoc (0 : ℝ) L)) := by
      filter_upwards [hS] with s hs
      have hsT : s ∈ Icc 0 T := Ioo_subset_Icc_self (hKsub (Ioo_subset_Icc_self hs))
      rw [hIoc]
      exact (((hSlice s hsT).mul (hSlice s hsT)).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
    have hint : IntervalIntegrable (fun x => w t x * w t x) volume 0 L :=
      ContinuousOn.intervalIntegrable (by rw [hIcc]; exact (hSlice t htT).mul (hSlice t htT))
    have hmeas' : AEStronglyMeasurable (fun x => 2 * w t x * wt t x)
        (volume.restrict (uIoc (0 : ℝ) L)) := by
      rw [hIoc]
      exact (((continuousOn_const.mul (hSlice t htT)).mul (hSliceT t ht)).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x => w s x * w s x) (F' := fun s x => 2 * w s x * wt s x)
      (bound := fun _ => M) hS hmeas hint hmeas' hbound intervalIntegrable_const hdiff).2
  -- The energy derivative is `-2D ∫ w_x² ≤ 0`.
  have hEneg : ∀ t ∈ Ioo 0 T, (∫ x in (0 : ℝ)..L, 2 * w t x * wt t x) ≤ 0 := by
    intro t ht
    have htT : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hcongr : EqOn (fun x => 2 * w t x * wt t x) (fun x => 2 * D * (w t x * wxx t x))
        (uIcc 0 L) := by
      intro x hx
      rw [hIcc] at hx
      show 2 * w t x * wt t x = 2 * D * (w t x * wxx t x)
      rcases eq_or_lt_of_le hx.1 with h0 | h0
      · rw [← h0, (hBdry t htT).1]
        ring
      rcases eq_or_lt_of_le hx.2 with h1 | h1
      · rw [h1, (hBdry t htT).2]
        ring
      rw [hw.heat t ht x ⟨h0, h1⟩]
      ring
    have hIBP : ∫ x in (0 : ℝ)..L, w t x * wxx t x =
        w t L * wx t L - w t 0 * wx t 0 - ∫ x in (0 : ℝ)..L, wx t x * wx t x :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (by rw [hIcc]; exact hSlice t htT) (by rw [hIcc]; exact hSliceX t ht)
        (by rw [min_eq_left hL0, max_eq_right hL0]; exact fun x hx => hw.hasDerivAt_dx t ht x hx)
        (by rw [min_eq_left hL0, max_eq_right hL0]; exact fun x hx => hw.hasDerivAt_dxx t ht x hx)
        (ContinuousOn.intervalIntegrable (by rw [hIcc]; exact hSliceX t ht))
        (ContinuousOn.intervalIntegrable (by rw [hIcc]; exact hSliceXX t ht))
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..L, wx t x * wx t x :=
      intervalIntegral.integral_nonneg hL0 (fun x _ => mul_self_nonneg _)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hIBP,
      (hBdry t htT).1, (hBdry t htT).2]
    nlinarith [mul_nonneg hD.le hnn]
  -- The energy is antitone on `[0, T]` and starts at zero.
  have hAnti : AntitoneOn (slabEnergy L w) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hEcont
    · rw [interior_Icc]
      exact fun s hs => (hEder s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hEder s hs).deriv]
      exact hEneg s hs
  have hE0 : slabEnergy L w 0 = 0 := by
    show ∫ x in (0 : ℝ)..L, w 0 x * w 0 x = 0
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => by
      rw [hIcc] at hx
      show w 0 x * w 0 x = 0
      rw [hInit x hx, mul_zero])]
    simp
  have hEt : slabEnergy L w t₀ = 0 := by
    have h1 : slabEnergy L w t₀ ≤ slabEnergy L w 0 := hAnti ⟨le_rfl, hT⟩ ht₀ ht₀.1
    have h2 : 0 ≤ slabEnergy L w t₀ :=
      intervalIntegral.integral_nonneg hL0 (fun x _ => mul_self_nonneg _)
    linarith
  -- Zero energy forces `w(t₀, ·) = 0`.
  have hae : (fun x => w t₀ x * w t₀ x) =ᵐ[volume.restrict (Ioc 0 L)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae
      (f := fun x => w t₀ x * w t₀ x) hL0
      (Filter.Eventually.of_forall (fun x => mul_self_nonneg (w t₀ x)))
      (ContinuousOn.intervalIntegrable
        (by rw [hIcc]; exact (hSlice t₀ ht₀).mul (hSlice t₀ ht₀)))).mp hEt
  have hEq : EqOn (fun x => w t₀ x * w t₀ x) (fun _ => (0 : ℝ)) (Ioo 0 L) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae)
      isOpen_Ioo (((hSlice t₀ ht₀).mul (hSlice t₀ ht₀)).mono Ioo_subset_Icc_self)
      continuousOn_const
  rcases eq_or_lt_of_le hx₀.1 with h0 | h0
  · rw [← h0]
    exact (hBdry t₀ ht₀).1
  rcases eq_or_lt_of_le hx₀.2 with h1 | h1
  · rw [h1]
    exact (hBdry t₀ ht₀).2
  exact mul_self_eq_zero.mp (hEq ⟨h0, h1⟩)

/-- **Uniqueness.** Two classical solutions of `c_t = D c_xx` on `[0, T] × [0, L]` with the
same initial profile and the same face values coincide on the closed rectangle. -/
theorem slab_solution_unique {L D T : ℝ} (hL : 0 < L) (hD : 0 < D)
    (c₁ c₁x c₁xx c₁t c₂ c₂x c₂xx c₂t : ℝ → ℝ → ℝ)
    (hSol₁ : IsClassicalSlabSolution L D T c₁ c₁x c₁xx c₁t)
    (hSol₂ : IsClassicalSlabSolution L D T c₂ c₂x c₂xx c₂t)
    (hFaces : ∀ t ∈ Icc 0 T, c₁ t 0 = c₂ t 0 ∧ c₁ t L = c₂ t L)
    (hInitial : ∀ x ∈ Icc 0 L, c₁ 0 x = c₂ 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, c₁ t x = c₂ t x := by
  have hw : IsClassicalSlabSolution L D T (fun t x => c₁ t x - c₂ t x)
      (fun t x => c₁x t x - c₂x t x) (fun t x => c₁xx t x - c₂xx t x)
      (fun t x => c₁t t x - c₂t t x) :=
    { cont := hSol₁.cont.sub hSol₂.cont
      cont_dx := hSol₁.cont_dx.sub hSol₂.cont_dx
      cont_dxx := hSol₁.cont_dxx.sub hSol₂.cont_dxx
      cont_dt := hSol₁.cont_dt.sub hSol₂.cont_dt
      hasDerivAt_dx := fun t ht x hx =>
        (hSol₁.hasDerivAt_dx t ht x hx).sub (hSol₂.hasDerivAt_dx t ht x hx)
      hasDerivAt_dxx := fun t ht x hx =>
        (hSol₁.hasDerivAt_dxx t ht x hx).sub (hSol₂.hasDerivAt_dxx t ht x hx)
      hasDerivAt_dt := fun t ht x hx =>
        (hSol₁.hasDerivAt_dt t ht x hx).sub (hSol₂.hasDerivAt_dt t ht x hx)
      heat := fun t ht x hx => by
        show c₁t t x - c₂t t x = D * (c₁xx t x - c₂xx t x)
        rw [hSol₁.heat t ht x hx, hSol₂.heat t ht x hx]
        ring }
  have hzero := slab_energy_zero hL hD _ _ _ _ hw
    (fun t ht => ⟨sub_eq_zero.mpr (hFaces t ht).1, sub_eq_zero.mpr (hFaces t ht).2⟩)
    (fun x hx => sub_eq_zero.mpr (hInitial x hx))
  intro t ht x hx
  exact sub_eq_zero.mp (hzero t ht x hx)

/-! ### (iii) Slowest-mode decay with `τ = L² / (π² D)` -/

private theorem abs_slabMode_succ_le {L D : ℝ} (hD : 0 < D) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (x : ℝ) :
    |slabMode L D (n + 1) t x| ≤ Real.exp (-4 * t / slabRelaxationTime L D) := by
  have hm : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    push_cast
    linarith
  have hK : 0 ≤ Real.pi ^ 2 * D * t / L ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hD.le) ht) (sq_nonneg _)
  have h4 : 4 * (Real.pi ^ 2 * D * t / L ^ 2) ≤
      (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (Real.pi ^ 2 * D * t / L ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [hm]) hK
  have hexp : -((((n + 1 : ℕ) : ℝ) + 1) * Real.pi / L) ^ 2 * D * t ≤
      -4 * t / slabRelaxationTime L D := by
    rw [slabRelaxationTime, div_div_eq_mul_div]
    calc -((((n + 1 : ℕ) : ℝ) + 1) * Real.pi / L) ^ 2 * D * t
        = -((((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (Real.pi ^ 2 * D * t / L ^ 2)) := by ring
      _ ≤ -(4 * (Real.pi ^ 2 * D * t / L ^ 2)) := neg_le_neg h4
      _ = -4 * t * (Real.pi ^ 2 * D) / L ^ 2 := by ring
  rw [slabMode, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)).trans ?_
  exact Real.exp_le_exp.mpr hexp

/-- **Slowest-mode decay.** For `C²` initial data vanishing at both faces, any function given
by the slab sine series for `t ≥ 0` differs from its slowest mode
`b₁ sin(πx/L) e^{-t/τ}`, `τ = L²/(π² D)`, by at most `C e^{-4t/τ}` for all `t ≥ 0`. -/
theorem slab_slowest_mode_decay {L D : ℝ} (hL : 0 < L) (hD : 0 < D) (c₀ : ℝ → ℝ)
    (hReg : ContDiffOn ℝ 2 c₀ (Icc 0 L)) (hLeft : c₀ 0 = 0) (hRight : c₀ L = 0)
    (c : ℝ → ℝ → ℝ)
    (hSeries : ∀ t, 0 ≤ t → ∀ x,
      HasSum (fun n => slabCoefficient L c₀ n * slabMode L D n t x) (c t x)) :
    ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → ∀ x,
      |c t x - slabCoefficient L c₀ 0 * Real.sin (Real.pi * x / L) *
          Real.exp (-t / slabRelaxationTime L D)| ≤
        C * Real.exp (-4 * t / slabRelaxationTime L D) := by
  obtain ⟨hg, h0, h1⟩ := rescaled_data hL hReg hLeft hRight
  have hsum : Summable (fun n => ‖slabCoefficient L c₀ n‖) := by
    have h := PDE.Analysis.Fourier.SineSeries.summable_norm_intervalCoefficient hg h0 h1
    simpa only [← slabCoefficient_eq_intervalCoefficient hL.ne' c₀] using h
  have hsum' : Summable (fun n => ‖slabCoefficient L c₀ (n + 1)‖) :=
    (summable_nat_add_iff (f := fun n => ‖slabCoefficient L c₀ n‖) 1).mpr hsum
  refine ⟨∑' n, ‖slabCoefficient L c₀ (n + 1)‖, tsum_nonneg (fun n => norm_nonneg _), ?_⟩
  intro t ht x
  have hmode0 : slabMode L D 0 t x =
      Real.sin (Real.pi * x / L) * Real.exp (-t / slabRelaxationTime L D) := by
    have hsarg : (((0 : ℕ) : ℝ) + 1) * Real.pi * x / L = Real.pi * x / L := by
      rw [Nat.cast_zero, zero_add, one_mul]
    have harg : -((((0 : ℕ) : ℝ) + 1) * Real.pi / L) ^ 2 * D * t =
        -t * (Real.pi ^ 2 * D) / L ^ 2 := by
      rw [Nat.cast_zero, zero_add]
      ring
    rw [slabMode, hsarg, harg, slabRelaxationTime, div_div_eq_mul_div]
  have hTail : HasSum (fun n => slabCoefficient L c₀ (n + 1) * slabMode L D (n + 1) t x)
      (c t x - slabCoefficient L c₀ 0 * slabMode L D 0 t x) := by
    have h := (hasSum_nat_add_iff' 1).mpr (hSeries t ht x)
    simpa only [Finset.sum_range_one] using h
  have hG : HasSum
      (fun n => ‖slabCoefficient L c₀ (n + 1)‖ * Real.exp (-4 * t / slabRelaxationTime L D))
      ((∑' n, ‖slabCoefficient L c₀ (n + 1)‖) * Real.exp (-4 * t / slabRelaxationTime L D)) :=
    hsum'.hasSum.mul_right _
  have hterm : ∀ n, |slabCoefficient L c₀ (n + 1) * slabMode L D (n + 1) t x| ≤
      ‖slabCoefficient L c₀ (n + 1)‖ * Real.exp (-4 * t / slabRelaxationTime L D) := by
    intro n
    rw [abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_slabMode_succ_le hD n ht x) (abs_nonneg _)
  have hup := hasSum_le (fun n => (le_abs_self _).trans (hterm n)) hTail hG
  have hlo := hasSum_le (fun n => (neg_le_abs _).trans (hterm n)) hTail.neg hG
  rw [show c t x - slabCoefficient L c₀ 0 * Real.sin (Real.pi * x / L) *
      Real.exp (-t / slabRelaxationTime L D) =
      c t x - slabCoefficient L c₀ 0 * slabMode L D 0 t x by rw [hmode0]; ring]
  exact abs_le.mpr ⟨by linarith, hup⟩

end Coelestis.DefectsDiffusion
