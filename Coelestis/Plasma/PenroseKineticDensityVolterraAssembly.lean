import Coelestis.Plasma.VlasovModeDuhamel

/-!
# PL-13 · Density reduction of the single Fourier mode initial-value problem

For a real nonzero spatial wave number, the normalized linearized
Vlasov–Poisson mode streams at frequency `kv`. Its source is the velocity
derivative of the equilibrium multiplied by the charge density and the
Poisson factor `i/k`. An integrable initial profile and integrable
equilibrium derivative permit velocity integration of the Duhamel formula.
Continuity of the density supplies integrability on each finite time
interval. Fubini then yields a Volterra law with the Fourier transform
of the equilibrium derivative as its kernel.

Conversely, a continuous density satisfying that law reconstructs the
classical-in-time kinetic mode with the prescribed initial profile. For
a fixed density the reconstruction is unique on forward times. The
equivalence is conditional on a continuous solution of the scalar
Volterra equation.

Catalogue id: PL-13. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set

namespace Coelestis.Plasma

/-- The free-streaming factor at wave number `k`, time lag `t` and velocity `v`. -/
noncomputable def penroseKineticStream (k t v : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ)) * (v : ℂ))

/-- Velocity integration of a free-streaming profile. -/
noncomputable def penroseStreamingDensity (F : ℝ → ℂ) (k t : ℝ) : ℂ :=
  ∫ v, penroseKineticStream k t v * F v

/-- Duhamel reconstruction for an initial perturbation and a prescribed density history. -/
noncomputable def penroseKineticDuhamelMode (D f₀ ρ : ℝ → ℂ) (k t v : ℝ) : ℂ :=
  penroseKineticStream k t v * f₀ v +
    ∫ s in (0 : ℝ)..t, penroseKineticStream k (t - s) v * (Complex.I / (k : ℂ) * ρ s * D v)

/-- The scalar charge-density equation with the general equilibrium memory kernel. -/
def PenroseDensityVolterra (D f₀ ρ : ℝ → ℂ) (k : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ρ t = penroseStreamingDensity f₀ k t +
      ∫ s in (0 : ℝ)..t, (Complex.I / (k : ℂ) * penroseStreamingDensity D k (t - s)) * ρ s

/-- A classical-in-time forward kinetic mode with the given initial
profile and self-consistent, prescribed charge-density history. -/
def PenroseKineticInitialMode (D f₀ ρ : ℝ → ℂ) (k : ℝ) (f : ℝ → ℝ → ℂ) : Prop :=
  k ≠ 0 ∧ (∀ v, f 0 v = f₀ v) ∧
  ∀ t : ℝ, 0 ≤ t →
    Integrable (f t) ∧ ρ t = (∫ v, f t v) ∧
    ∀ v : ℝ, HasDerivAt (fun s => f s v)
      (Complex.I / (k : ℂ) * ρ t * D v - (Complex.I * (k : ℂ) * (v : ℂ)) * f t v) t

private theorem penrose_duhamel_factor_hasDerivAt (α c : ℂ) (S : ℝ → ℂ) (hS : Continuous S) (t : ℝ) :
    HasDerivAt (fun r : ℝ => Complex.exp (α * r) *
        (c + ∫ s in (0 : ℝ)..r, Complex.exp (-α * s) * S s))
      (S t + α * (Complex.exp (α * t) *
        (c + ∫ s in (0 : ℝ)..t, Complex.exp (-α * s) * S s))) t := by
  have hcont : Continuous (fun s : ℝ => Complex.exp (-α * s) * S s) := by fun_prop
  have hI := (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hlin : HasDerivAt (fun r : ℝ => α * (r : ℂ)) α t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.const_mul α)
  have hE := hlin.cexp
  have hP := hE.mul ((hasDerivAt_const t c).add hI)
  apply hP.congr_deriv
  simp only [Pi.add_apply]
  have he : Complex.exp (α * t) * Complex.exp (-α * t) = 1 := by
    rw [← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero
  linear_combination (S t) * he

/-- The Duhamel formula at fixed velocity solves the forced streaming equation. -/
private theorem penrose_duhamel_scalar_hasDerivAt (k v : ℝ) (c : ℂ) (S : ℝ → ℂ) (hS : Continuous S)
    (t : ℝ) :
    HasDerivAt (fun r : ℝ => Complex.exp (-(Complex.I * k * r) * (v : ℂ)) * c +
        ∫ s in (0 : ℝ)..r, Complex.exp (-(Complex.I * k * ((r - s : ℝ) : ℂ)) * (v : ℂ)) * S s)
      (S t - (Complex.I * k * (v : ℂ)) *
        (Complex.exp (-(Complex.I * k * t) * (v : ℂ)) * c +
          ∫ s in (0 : ℝ)..t, Complex.exp (-(Complex.I * k * ((t - s : ℝ) : ℂ)) * (v : ℂ)) * S s))
      t := by
  have hfac (r : ℝ) : Complex.exp (-(Complex.I * k * r) * (v : ℂ)) * c +
        ∫ s in (0 : ℝ)..r, Complex.exp (-(Complex.I * k * ((r - s : ℝ) : ℂ)) * (v : ℂ)) * S s =
      Complex.exp (-(Complex.I * k * v) * r) *
        (c + ∫ s in (0 : ℝ)..r, Complex.exp (-(-(Complex.I * k * v)) * s) * S s) := by
    rw [mul_add, ← intervalIntegral.integral_const_mul]
    refine congrArg₂ (· + ·) ?_ (intervalIntegral.integral_congr fun s _ => ?_)
    · rw [show -(Complex.I * k * (r : ℂ)) * (v : ℂ) = -(Complex.I * k * v) * r by ring]
    · have hexp : -(Complex.I * k * ((r - s : ℝ) : ℂ)) * (v : ℂ) =
          -(Complex.I * k * v) * r + -(-(Complex.I * k * v)) * s := by
        push_cast
        ring
      rw [hexp, Complex.exp_add, mul_assoc]
  rw [show (fun r : ℝ => Complex.exp (-(Complex.I * k * r) * (v : ℂ)) * c +
        ∫ s in (0 : ℝ)..r, Complex.exp (-(Complex.I * k * ((r - s : ℝ) : ℂ)) * (v : ℂ)) * S s) =
      fun r : ℝ => Complex.exp (-(Complex.I * k * v) * r) *
        (c + ∫ s in (0 : ℝ)..r, Complex.exp (-(-(Complex.I * k * v)) * s) * S s) from
    funext hfac, hfac t]
  apply (penrose_duhamel_factor_hasDerivAt (-(Complex.I * k * v)) c S hS t).congr_deriv
  ring

private theorem penrose_kinetic_duhamel_hasDerivAt (D f₀ ρ : ℝ → ℂ) (k : ℝ)
    (hρ : Continuous ρ) (t v : ℝ) :
    HasDerivAt (fun s => penroseKineticDuhamelMode D f₀ ρ k s v)
      (Complex.I / (k : ℂ) * ρ t * D v -
        (Complex.I * (k : ℂ) * (v : ℂ)) * penroseKineticDuhamelMode D f₀ ρ k t v) t := by
  have hS : Continuous (fun s => Complex.I / (k : ℂ) * ρ s * D v) :=
    (continuous_const.mul hρ).mul continuous_const
  exact penrose_duhamel_scalar_hasDerivAt k v (f₀ v) _ hS t

private theorem penrose_kinetic_stream_norm (k t v : ℝ) :
    ‖penroseKineticStream k t v‖ = 1 := by
  simp [penroseKineticStream, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- The Duhamel mode is integrable in velocity, and velocity integration
produces the free term and the Volterra convolution. -/
theorem penrose_kinetic_duhamel_density (D f₀ ρ : ℝ → ℂ) (k t : ℝ)
    (hD : Integrable D) (hf₀ : Integrable f₀) (hρ : Continuous ρ) (ht : 0 ≤ t) :
    Integrable (penroseKineticDuhamelMode D f₀ ρ k t) ∧
    (∫ v, penroseKineticDuhamelMode D f₀ ρ k t v) = penroseStreamingDensity f₀ k t +
      ∫ s in (0 : ℝ)..t, (Complex.I / (k : ℂ) * penroseStreamingDensity D k (t - s)) * ρ s := by
  let q : ℂ := Complex.I / (k : ℂ)
  let F (s v : ℝ) := penroseKineticStream k (t - s) v * (q * ρ s * D v)
  have hProd : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc 0 t)).prod volume) := by
    have hρi : Integrable (fun s => ‖ρ s‖) (volume.restrict (uIoc 0 t)) :=
      (hρ.norm.integrableOn_uIcc (a := 0) (b := t)).mono_set uIoc_subset_uIcc
    have hDi : Integrable (fun v => ‖q * D v‖) := (hD.const_mul q).norm
    have hWave : Continuous (fun p : ℝ × ℝ => penroseKineticStream k (t - p.1) p.2) := by
      unfold penroseKineticStream
      fun_prop
    have hSource : Continuous (fun p : ℝ × ℝ => q * ρ p.1) :=
      continuous_const.mul (hρ.comp continuous_fst)
    have hMeas : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (uIoc 0 t)).prod volume) :=
      hWave.aestronglyMeasurable.mul
        (hSource.aestronglyMeasurable.mul hD.aestronglyMeasurable.comp_snd)
    refine (hρi.mul_prod hDi).mono' hMeas (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, F]
    rw [norm_mul, penrose_kinetic_stream_norm, one_mul,
      show q * ρ p.1 * D p.2 = ρ p.1 * (q * D p.2) by ring, norm_mul]
  have hFree : Integrable (fun v => penroseKineticStream k t v * f₀ v) := by
    have hWave : Continuous (fun v => penroseKineticStream k t v) := by
      unfold penroseKineticStream
      fun_prop
    refine hf₀.norm.mono' (hWave.aestronglyMeasurable.mul hf₀.aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    rw [norm_mul, penrose_kinetic_stream_norm, one_mul]
  have hTime : Integrable (fun v => ∫ s in (0 : ℝ)..t, F s v) := by
    have h := hProd.integral_prod_right
    simpa only [Function.uncurry, intervalIntegral.integral_of_le ht, uIoc_of_le ht] using h
  refine ⟨hFree.add hTime, ?_⟩
  calc
    _ = penroseStreamingDensity f₀ k t + ∫ v, ∫ s in (0 : ℝ)..t, F s v := by
      unfold penroseStreamingDensity
      rw [← integral_add hFree hTime]
      rfl
    _ = penroseStreamingDensity f₀ k t + ∫ s in (0 : ℝ)..t, ∫ v, F s v := by
      rw [intervalIntegral_integral_swap hProd]
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro s _
      have hComm (v : ℝ) :
          F s v = (q * ρ s) * (penroseKineticStream k (t - s) v * D v) := by
        dsimp only [F]
        ring
      simp_rw [hComm, MeasureTheory.integral_const_mul]
      change (q * ρ s) * penroseStreamingDensity D k (t - s) =
        (q * penroseStreamingDensity D k (t - s)) * ρ s
      ring

/-- Every self-consistent forward mode equals the Duhamel reconstruction
from its initial profile and density history. -/
theorem penrose_kinetic_initial_mode_eq_duhamel (D f₀ ρ : ℝ → ℂ) (k : ℝ)
    (hρ : Continuous ρ) (f : ℝ → ℝ → ℂ) (hMode : PenroseKineticInitialMode D f₀ ρ k f)
    (t : ℝ) (ht : 0 ≤ t) :
    f t = penroseKineticDuhamelMode D f₀ ρ k t := by
  funext v
  let S := fun s => Complex.I / (k : ℂ) * ρ s * D v
  have hS : Continuous S := (continuous_const.mul hρ).mul continuous_const
  have hDuhamel := vlasov_mode_duhamel (Complex.I * (k : ℂ) * (v : ℂ)) (fun r => f r v)
    S t (fun s hs => by
      rw [uIcc_of_le ht] at hs
      exact (hMode.2.2 s hs.1).2.2 v) hS
  have hInitial : -(Complex.I * (k : ℂ) * (v : ℂ)) * (t : ℂ) =
      -(Complex.I * (k : ℂ) * (t : ℂ)) * (v : ℂ) := by ring
  have hPhase (s : ℝ) : -(Complex.I * (k : ℂ) * (v : ℂ)) * ((t : ℂ) - (s : ℂ)) =
      -(Complex.I * (k : ℂ) * ((t - s : ℝ) : ℂ)) * (v : ℂ) := by push_cast <;> ring
  simpa only [hInitial, hPhase, S, penroseKineticDuhamelMode, penroseKineticStream, hMode.2.1 v]
    using hDuhamel

/-- Solving the scalar Volterra law for a continuous density is equivalent
to realizing that density by a forward kinetic mode with the given initial profile. -/
theorem penrose_kinetic_initial_mode_iff_volterra (D f₀ ρ : ℝ → ℂ) (k : ℝ) (hk : k ≠ 0)
    (hD : Integrable D) (hf₀ : Integrable f₀) (hρ : Continuous ρ) :
    (∃ f : ℝ → ℝ → ℂ, PenroseKineticInitialMode D f₀ ρ k f) ↔
      PenroseDensityVolterra D f₀ ρ k := by
  constructor
  · rintro ⟨f, hMode⟩ t ht
    have hEq := (hMode.2.2 t ht).2.1
    rw [penrose_kinetic_initial_mode_eq_duhamel D f₀ ρ k hρ f hMode t ht] at hEq
    exact hEq.trans (penrose_kinetic_duhamel_density D f₀ ρ k t hD hf₀ hρ ht).2
  · intro hVolterra
    refine ⟨penroseKineticDuhamelMode D f₀ ρ k, hk, ?_, ?_⟩
    · intro v
      simp [penroseKineticDuhamelMode, penroseKineticStream]
    · intro t ht
      obtain ⟨hInt, hEq⟩ := penrose_kinetic_duhamel_density D f₀ ρ k t hD hf₀ hρ ht
      exact ⟨hInt, (hVolterra t ht).trans hEq.symm,
        fun v => penrose_kinetic_duhamel_hasDerivAt D f₀ ρ k hρ t v⟩

end Coelestis.Plasma
