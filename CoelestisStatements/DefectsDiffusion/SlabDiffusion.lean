import Mathlib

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
  sorry

/-- **Uniqueness.** Two classical solutions of `c_t = D c_xx` on `[0, T] × [0, L]` with the
same initial profile and the same face values coincide on the closed rectangle. -/
theorem slab_solution_unique {L D T : ℝ} (hL : 0 < L) (hD : 0 < D)
    (c₁ c₁x c₁xx c₁t c₂ c₂x c₂xx c₂t : ℝ → ℝ → ℝ)
    (hSol₁ : IsClassicalSlabSolution L D T c₁ c₁x c₁xx c₁t)
    (hSol₂ : IsClassicalSlabSolution L D T c₂ c₂x c₂xx c₂t)
    (hFaces : ∀ t ∈ Icc 0 T, c₁ t 0 = c₂ t 0 ∧ c₁ t L = c₂ t L)
    (hInitial : ∀ x ∈ Icc 0 L, c₁ 0 x = c₂ 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, c₁ t x = c₂ t x := by
  sorry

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
  sorry

end Coelestis.DefectsDiffusion
