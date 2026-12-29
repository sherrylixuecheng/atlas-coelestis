import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.ClosedForm.MasslessSpace
import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.FreeEvolution

/-!
# EL-16 · Kirchhoff's formula solves the Cauchy problem for the 3D wave equation

**Theory.** Kirchhoff's formula: for initial displacement `a` and initial velocity `b` on
`ℝ³`, the function `u(t) = ∂ₜ S_c(t) a + S_c(t) b`, with the spherical-mean propagator
`S_c(t) f (x) = (t / 4π) ∫_{S²} f(x + c t n) dσ(n)`, solves `∂ₜ²u = c² Δu`, `u(0) = a`,
`∂ₜu(0) = b`.

**Version.** Three space dimensions, wave speed `c > 0`, complex-valued Schwartz data `a`, `b`,
every real time `t` (both signs), classical pointwise time derivatives and the classical
Laplacian of the spatial slice `u t`. The solution is Physlib's `waveEvolution` (the
Kirchhoff formula with Lean's `deriv` for `∂ₜ`), not a new definition.

**Setting and assumptions.** `Space 3` from Physlib; `c > 0`; `a b : 𝓢(Space 3, ℂ)`.

**Results.**
* `waveEvolution_eq_evolveU`: the Kirchhoff solution equals Physlib's Fourier-multiplier
  Klein–Gordon evolution at mass `0`, evaluated at the rescaled time `c t` with velocity
  datum `c⁻¹ b`: `u(t) = cos(c t ω) a + sin(c t ω)/ω (c⁻¹ b)`.
* `kirchhoff_cauchy_problem`: `u(0) = a`, `∂ₜu(0) = b` and, for every `t` and `x`,
  `∂ₜ(∂ₜu)(t, x) = c² Δ(u t)(x)` (the time derivative of `deriv (u · x)` exists and equals
  `c² Δ (u t) x`).

**Proof sketch.** Scaling, `S_c(t) = c⁻¹ S_1(c t)`. Physlib's `sineEvolution_zero_mass_three`
identifies `S_1(t)` with the massless sine evolution on Schwartz functions; its time derivative
is the cosine evolution (`hasDerivAt_sineEvolution_apply`), so `u(t) = evolveU 0 (c t) a (c⁻¹ b)`.
Then `hasDerivAt_evolveU`, `hasDerivAt_evolveV` give the first and second time derivatives,
`frequencySqOperator_eq` identifies `ω²` with `-Δ` at mass `0`, and `cosEvolution_zero`,
`sineEvolution_zero` give the initial data.

**Not covered.** Uniqueness of the Cauchy problem; data that are only `C²`/`C³` rather than
Schwartz; the inhomogeneous problem (EL-08 covers the retarded part); the failure of Huygens'
principle in even dimensions.

Catalogue id EL-16 (proposed EL-16.5, EL-16.6).
-/

set_option autoImplicit false

open scoped SchwartzMap Laplacian
open WaveEquation.Kirchhoff

namespace Coelestis.Electromagnetism

/-- Kirchhoff's solution is the massless Klein–Gordon evolution at the rescaled time `c t`
with velocity datum `c⁻¹ b`. -/
theorem waveEvolution_eq_evolveU {c : ℝ} (hc : 0 < c) (a b : 𝓢(Space 3, ℂ)) (t : ℝ)
    (x : Space 3) :
    waveEvolution c a b t x = KleinGordon.evolveU 0 (c * t) a ((c : ℂ)⁻¹ • b) x := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  -- scaling of the spherical-mean propagator: `S_c(τ) = c⁻¹ S_1(c τ)`
  have hscale : ∀ (τ : ℝ) (f : Space 3 → ℂ) (y : Space 3),
      wavePropagator c τ f y = (c : ℂ)⁻¹ * wavePropagator 1 (c * τ) f y := by
    intro τ f y
    unfold wavePropagator
    rw [one_mul]
    have e : (((c * τ) / (4 * Real.pi) : ℝ) : ℂ) = (c : ℂ) * ((τ / (4 * Real.pi) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc', one_mul]
  have hlin : HasDerivAt (fun s : ℝ => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  -- the displacement part: `∂ₜ S_c(t) a = cos(c t ω) a`
  have hderiv : HasDerivAt (fun τ => wavePropagator c τ a x)
      (KleinGordon.cosEvolution ℂ (c * t) 0 a x) t := by
    have h1 : HasDerivAt (fun τ : ℝ => (c : ℂ)⁻¹ * KleinGordon.sineEvolution ℂ (c * τ) 0 a x)
        ((c : ℂ)⁻¹ * ((c : ℝ) • KleinGordon.cosEvolution ℂ (c * t) 0 a x)) t :=
      ((KleinGordon.hasDerivAt_sineEvolution_apply (F := ℂ) (le_refl (0 : ℝ)) a x
        (c * t)).scomp t hlin).const_mul _
    rw [Complex.real_smul, ← mul_assoc, inv_mul_cancel₀ hc', one_mul] at h1
    have hfun : (fun τ => wavePropagator c τ a x) =
        fun τ : ℝ => (c : ℂ)⁻¹ * KleinGordon.sineEvolution ℂ (c * τ) 0 a x := by
      funext τ
      rw [hscale, KleinGordon.sineEvolution_zero_mass_three]
    rw [hfun]
    exact h1
  -- the velocity part: `S_c(t) b = sin(c t ω)/ω (c⁻¹ b)`
  have hb : wavePropagator c t b x =
      KleinGordon.sineEvolution ℂ (c * t) 0 ((c : ℂ)⁻¹ • b) x := by
    rw [hscale, ← KleinGordon.sineEvolution_zero_mass_three, map_smul, smul_apply, smul_eq_mul]
  unfold waveEvolution
  rw [hderiv.deriv, hb]
  simp only [KleinGordon.evolveU, add_apply]

/-- **Kirchhoff's formula solves the Cauchy problem.** For `c > 0` and Schwartz data `a`, `b`,
`u = waveEvolution c a b` has `u(0) = a`, `∂ₜu(0) = b`, and `∂ₜ²u = c² Δu` at every time and
point. -/
theorem kirchhoff_cauchy_problem {c : ℝ} (hc : 0 < c) (a b : 𝓢(Space 3, ℂ)) :
    (∀ x, waveEvolution c a b 0 x = a x) ∧
      (∀ x, HasDerivAt (fun t => waveEvolution c a b t x) (b x) 0) ∧
      ∀ t x, HasDerivAt (fun τ => deriv (fun s => waveEvolution c a b s x) τ)
        ((c : ℂ) ^ 2 * Δ (waveEvolution c a b t) x) t := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  set b' : 𝓢(Space 3, ℂ) := (c : ℂ)⁻¹ • b with hb'
  have hu : ∀ t x, waveEvolution c a b t x = KleinGordon.evolveU 0 (c * t) a b' x :=
    fun t x => waveEvolution_eq_evolveU hc a b t x
  have hlin : ∀ τ : ℝ, HasDerivAt (fun s : ℝ => c * s) c τ := fun τ => by
    simpa using (hasDerivAt_id τ).const_mul c
  -- first time derivative: `∂ₜu(τ) = c · v(c τ)` with Physlib's velocity `evolveV`
  have hvel : ∀ τ x, HasDerivAt (fun s => waveEvolution c a b s x)
      ((c : ℂ) * KleinGordon.evolveV 0 (c * τ) a b' x) τ := by
    intro τ x
    have h : HasDerivAt (fun s : ℝ => KleinGordon.evolveU 0 (c * s) a b' x)
        ((c : ℝ) • KleinGordon.evolveV 0 (c * τ) a b' x) τ :=
      (KleinGordon.hasDerivAt_evolveU (F := ℂ) (le_refl (0 : ℝ)) a b' x (c * τ)).scomp τ (hlin τ)
    have hfun : (fun s => waveEvolution c a b s x) =
        fun s : ℝ => KleinGordon.evolveU 0 (c * s) a b' x := funext fun s => hu s x
    rw [hfun, ← Complex.real_smul]
    exact h
  -- the spatial Laplacian of a slice is `-ω²` of the Schwartz evolution at mass `0`
  have hΔ : ∀ t x, Δ (waveEvolution c a b t) x =
      -(KleinGordon.frequencySqOperator ℂ 0 (KleinGordon.evolveU 0 (c * t) a b') x) := by
    intro t x
    have hfun : waveEvolution c a b t = ⇑(KleinGordon.evolveU 0 (c * t) a b') :=
      funext (hu t)
    rw [hfun, ← SchwartzMap.laplacian_apply, KleinGordon.frequencySqOperator_eq]
    simp
  refine ⟨fun x => ?_, fun x => ?_, fun t x => ?_⟩
  · -- initial displacement
    rw [hu, mul_zero]
    simp [KleinGordon.evolveU, KleinGordon.cosEvolution_zero, KleinGordon.sineEvolution_zero]
  · -- initial velocity
    have h := hvel 0 x
    have hv : (c : ℂ) * KleinGordon.evolveV 0 (c * 0) a b' x = b x := by
      rw [mul_zero]
      simp [KleinGordon.evolveV, KleinGordon.cosEvolution_zero, KleinGordon.sineEvolution_zero,
        hb', hc']
    rwa [hv] at h
  · -- the wave equation `∂ₜ²u = c² Δu`
    have hfun : (fun τ => deriv (fun s => waveEvolution c a b s x) τ) =
        fun τ : ℝ => (c : ℂ) * KleinGordon.evolveV 0 (c * τ) a b' x :=
      funext fun τ => (hvel τ x).deriv
    have h : HasDerivAt (fun τ : ℝ => (c : ℂ) * KleinGordon.evolveV 0 (c * τ) a b' x)
        ((c : ℂ) * ((c : ℝ) • -(KleinGordon.frequencySqOperator ℂ 0
          (KleinGordon.evolveU 0 (c * t) a b') x))) t :=
      ((KleinGordon.hasDerivAt_evolveV (F := ℂ) (le_refl (0 : ℝ)) a b' x (c * t)).scomp t
        (hlin t)).const_mul _
    rw [hfun, hΔ]
    rw [Complex.real_smul] at h
    convert h using 1
    ring

end Coelestis.Electromagnetism
