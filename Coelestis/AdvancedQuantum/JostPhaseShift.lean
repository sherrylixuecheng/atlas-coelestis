import Coelestis.AdvancedQuantum.JostLevinson
import Coelestis.AdvancedQuantum.CompactSupportJostMatching

/-!
# QA-07 · Levinson's theorem for the scattering phase shift of a compactly supported s-wave potential

**Theory.** For the s-wave radial Schrödinger equation `-u'' + V u = k² u` with a potential
supported in `[0, R]`, the physical regular solution is the regular solution `φ(k, ·)` of QA-43 on
`[0, R]`, continued beyond `R` as the free solution with the same value and slope at `R`
(`exteriorRegularSolution`). For real `V` and real `k > 0` this exterior wave has the standard
asymptotic form
`u(r) = A(k) sin(k r + δ(k))`, `r ≥ R`, with `A(k) = |F(k)|/k > 0` and `δ(k) = π - θ(k)`,
where `F` is the Jost function and `θ` an argument of `F` (`exteriorRegularSolution_eq_sin`).
So the scattering phase shift `δ`, defined from the wave function, is `π` minus the argument of
the Jost function (the free potential has `F ≡ -1`, `θ ≡ π`, `δ ≡ 0`). A continuous phase shift
exists (`exists_continuous_phaseShift`), and **Levinson's theorem** holds in its usual form
(`phaseShift_levinson`): for every continuous `δ` and positive amplitude `A` describing the
exterior wave, `δ` has limits at `0+` and `+∞` and
`δ(0+) - δ(∞) = π (N + ½·[F(0) = 0])`,
where `N` is the number of bound states (zeros of `F` in the open upper half-plane) and the half
counts a zero-energy resonance.

**Setting and assumptions.** `0 ≤ R`; `V : ℝ → ℂ` continuous and real-valued on `[0, R]` (values
outside `[0, R]` are not used; the potential is taken to vanish for `r > R`, which is built into
the exterior free continuation). s-wave only. The exterior uniqueness statement
(`exteriorRegularSolution_unique`) records that any solution of the free equation on `[R, ∞)` with
the regular solution's Cauchy data at `R` is this exterior wave, so the phase shift is the one of
the physical solution.

**Proof sketch.** Uniqueness: the Wronskians of `u` with `cos(k(r - R))` and `sin(k(r - R))/k`
are constant (QA-61), which expresses `u` through its data at `R`. The sine form: `φ(R)`, `φ'(R)`
are real for real `V` and `k`, and `|F| cos θ`, `|F| sin θ` are the real and imaginary parts of
`F = e^{ikR}(ik φ(R) - φ'(R))`; expanding `sin(kr + π - θ)` gives the exterior wave. Levinson:
two positive-amplitude sinusoids that agree on `[R, ∞)` have equal amplitude and equal phase mod
`2π`, so `π - δ` is a continuous argument of `F`; apply `jostFunction_levinson` (JostLevinson).

**Not covered.** Potentials without compact support; higher partial waves; complex potentials.

Catalogue: partial QA-07 (proposed QA-07.4–QA-07.5), built on QA-43, QA-61 and JostLevinson.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- Free continuation of the regular solution beyond the edge `R`: the solution of `-u'' = k² u`
with the value and slope of `φ(k, ·)` at `R`,
`φ(k, R) cos(k (r - R)) + φ'(k, R) sin(k (r - R)) / k`. -/
noncomputable def exteriorRegularSolution (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  regularSolution R V k R * Complex.cos (k * ((r : ℂ) - R)) +
    regularSolutionDeriv R V k R * (Complex.sin (k * ((r : ℂ) - R)) / k)

/-- Radial derivative of `exteriorRegularSolution` (for `k ≠ 0`). -/
noncomputable def exteriorRegularSolutionDeriv (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (r : ℝ) : ℂ :=
  -(regularSolution R V k R * k * Complex.sin (k * ((r : ℂ) - R))) +
    regularSolutionDeriv R V k R * Complex.cos (k * ((r : ℂ) - R))

private lemma ext_cos_hasDerivAt (k : ℂ) (R r : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.cos (k * ((s : ℂ) - R)))
      (-(k * Complex.sin (k * ((r : ℂ) - R)))) r := by
  have h : HasDerivAt (fun z : ℂ => k * (z - R)) k (r : ℂ) := by
    simpa using ((hasDerivAt_id (r : ℂ)).sub_const (R : ℂ)).const_mul k
  have := (h.ccos).comp_ofReal
  refine this.congr_deriv ?_
  ring

private lemma ext_sin_hasDerivAt (k : ℂ) (R r : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.sin (k * ((s : ℂ) - R)))
      (k * Complex.cos (k * ((r : ℂ) - R))) r := by
  have h : HasDerivAt (fun z : ℂ => k * (z - R)) k (r : ℂ) := by
    simpa using ((hasDerivAt_id (r : ℂ)).sub_const (R : ℂ)).const_mul k
  have := (h.csin).comp_ofReal
  refine this.congr_deriv ?_
  ring

/-- At the edge `R` the exterior wave has the regular solution's value and slope. -/
theorem exteriorRegularSolution_edge (R : ℝ) (V : ℝ → ℂ) (k : ℂ) :
    exteriorRegularSolution R V k R = regularSolution R V k R ∧
      exteriorRegularSolutionDeriv R V k R = regularSolutionDeriv R V k R := by
  constructor <;> simp [exteriorRegularSolution, exteriorRegularSolutionDeriv]

/-- For `k ≠ 0` the exterior wave solves the free radial equation `u'' = -k² u` on all of `ℝ`. -/
theorem exteriorRegularSolution_hasDerivAt (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (hk : k ≠ 0) (r : ℝ) :
    HasDerivAt (exteriorRegularSolution R V k) (exteriorRegularSolutionDeriv R V k r) r ∧
      HasDerivAt (exteriorRegularSolutionDeriv R V k)
        (-(k ^ 2) * exteriorRegularSolution R V k r) r := by
  have hc := ext_cos_hasDerivAt k R r
  have hs := ext_sin_hasDerivAt k R r
  constructor
  · have := (hc.const_mul (regularSolution R V k R)).add
      ((hs.div_const k).const_mul (regularSolutionDeriv R V k R))
    refine this.congr_deriv ?_
    simp only [exteriorRegularSolutionDeriv]
    field_simp
  · have := ((hs.const_mul (regularSolution R V k R * k)).neg).add
      (hc.const_mul (regularSolutionDeriv R V k R))
    refine this.congr_deriv ?_
    simp only [exteriorRegularSolution]
    field_simp
    ring

/-- Exterior uniqueness: for `k ≠ 0`, every solution of `u'' = -k² u` on `[R, ∞)` with the value
and slope of the regular solution at `R` is the exterior wave there. -/
theorem exteriorRegularSolution_unique (R : ℝ) (V : ℝ → ℂ) (k : ℂ) (hk : k ≠ 0)
    (u du : ℝ → ℂ)
    (hu : ∀ r ∈ Ici R, HasDerivAt u (du r) r)
    (hdu : ∀ r ∈ Ici R, HasDerivAt du (-(k ^ 2) * u r) r)
    (huR : u R = regularSolution R V k R) (hduR : du R = regularSolutionDeriv R V k R) :
    ∀ r ∈ Ici R, u r = exteriorRegularSolution R V k r := by
  intro r hr
  have hRr : R ≤ r := hr
  let c : ℝ → ℂ := fun s => Complex.cos (k * ((s : ℂ) - R))
  let dc : ℝ → ℂ := fun s => -(k * Complex.sin (k * ((s : ℂ) - R)))
  let sn : ℝ → ℂ := fun s => Complex.sin (k * ((s : ℂ) - R)) / k
  let dsn : ℝ → ℂ := fun s => Complex.cos (k * ((s : ℂ) - R))
  have hc : ∀ s ∈ Icc R r, HasDerivAt c (dc s) s := fun s _ => ext_cos_hasDerivAt k R s
  have hdc : ∀ s ∈ Icc R r, HasDerivAt dc ((fun _ => -(k ^ 2)) s * c s) s := by
    intro s _
    have := (ext_sin_hasDerivAt k R s).const_mul k
    refine this.neg.congr_deriv ?_
    simp only [c]
    ring
  have hsn : ∀ s ∈ Icc R r, HasDerivAt sn (dsn s) s := by
    intro s _
    refine ((ext_sin_hasDerivAt k R s).div_const k).congr_deriv ?_
    simp only [dsn]
    field_simp
  have hdsn : ∀ s ∈ Icc R r, HasDerivAt dsn ((fun _ => -(k ^ 2)) s * sn s) s := by
    intro s _
    refine (ext_cos_hasDerivAt k R s).congr_deriv ?_
    simp only [sn]
    field_simp
  have hu' : ∀ s ∈ Icc R r, HasDerivAt u (du s) s := fun s hs => hu s hs.1
  have hdu' : ∀ s ∈ Icc R r, HasDerivAt du ((fun _ => -(k ^ 2)) s * u s) s :=
    fun s hs => hdu s hs.1
  have hrI : r ∈ Icc R r := ⟨hRr, le_rfl⟩
  have W1 := radial_schrodinger_wronskian_constant u du sn dsn (fun _ => -(k ^ 2)) R r
    hu' hsn hdu' hdsn r hrI
  have W2 := radial_schrodinger_wronskian_constant u du c dc (fun _ => -(k ^ 2)) R r
    hu' hc hdu' hdc r hrI
  simp only [c, dc, sn, dsn, sub_self, mul_zero, Complex.sin_zero, Complex.cos_zero,
    zero_div, mul_one, neg_zero, huR, hduR, sub_zero, zero_sub] at W1 W2
  have hpy := Complex.sin_sq_add_cos_sq (k * ((r : ℂ) - R))
  simp only [exteriorRegularSolution]
  have hkk : k * k⁻¹ = 1 := mul_inv_cancel₀ hk
  rw [div_eq_mul_inv] at W1 ⊢
  linear_combination (Complex.cos (k * ((r : ℂ) - R))) * W1 -
    (Complex.sin (k * ((r : ℂ) - R)) * k⁻¹) * W2 - u r * hpy -
    u r * Complex.sin (k * ((r : ℂ) - R)) ^ 2 * hkk

/-- **Exterior wave in phase-shift form.** For a real potential on `[0, R]` and real `k > 0`,
if `θ` is an argument of the Jost function at `k`, then for every `r`
`exteriorRegularSolution R V k r = (|F(k)|/k) sin(k r + (π - θ))`. -/
theorem exteriorRegularSolution_eq_sin (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℝ) (hk : 0 < k)
    (θ : ℝ) (hθ : jostFunction R V k = ‖jostFunction R V k‖ * exp (θ * I)) (r : ℝ) :
    exteriorRegularSolution R V k r =
      ((‖jostFunction R V k‖ / k * Real.sin (k * r + (π - θ)) : ℝ) : ℂ) := by
  -- the edge data are real
  have hconj := regularSolution_conj R V hR hV hReal (k : ℂ) R
  rw [Complex.conj_ofReal] at hconj
  set a := (regularSolution R V k R).re with ha
  set b := (regularSolutionDeriv R V k R).re with hb
  have hφ : regularSolution R V k R = (a : ℂ) :=
    (Complex.conj_eq_iff_re.mp hconj.1.symm).symm
  have hφ' : regularSolutionDeriv R V k R = (b : ℂ) :=
    (Complex.conj_eq_iff_re.mp hconj.2.symm).symm
  set M := ‖jostFunction R V k‖ with hM
  -- real and imaginary parts of F
  have hF : jostFunction R V k = ((-(b * Real.cos (k * R)) - a * k * Real.sin (k * R) : ℝ) : ℂ) +
      ((a * k * Real.cos (k * R) - b * Real.sin (k * R) : ℝ) : ℂ) * I := by
    rw [jostFunction_eq_edge, hφ, hφ']
    have he : exp (I * (k : ℂ) * (R : ℂ)) = (Real.cos (k * R) : ℂ) + (Real.sin (k * R) : ℂ) * I := by
      rw [show I * (k : ℂ) * (R : ℂ) = ((k * R : ℝ) : ℂ) * I by push_cast; ring]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [he]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hre : M * Real.cos θ = -(b * Real.cos (k * R)) - a * k * Real.sin (k * R) := by
    have := congrArg Complex.re hθ
    rw [hF] at this
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at this
    linarith
  have him : M * Real.sin θ = a * k * Real.cos (k * R) - b * Real.sin (k * R) := by
    have := congrArg Complex.im hθ
    rw [hF] at this
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at this
    linarith
  -- the exterior wave as a real function
  have hext : exteriorRegularSolution R V k r =
      ((a * Real.cos (k * (r - R)) + b * (Real.sin (k * (r - R)) / k) : ℝ) : ℂ) := by
    simp only [exteriorRegularSolution, hφ, hφ']
    push_cast
    ring
  rw [hext]
  congr 1
  have hk0 : k ≠ 0 := hk.ne'
  rw [show k * r + (π - θ) = (π - (θ - k * r)) by ring, Real.sin_pi_sub, Real.sin_sub,
    show k * (r - R) = k * r - k * R by ring, Real.cos_sub, Real.sin_sub]
  have hkk : k * k⁻¹ = 1 := mul_inv_cancel₀ hk0
  linear_combination (-(Real.cos (k * r) * k⁻¹)) * him + (Real.sin (k * r) * k⁻¹) * hre -
    a * (Real.cos (k * r) * Real.cos (k * R) + Real.sin (k * r) * Real.sin (k * R)) * hkk

/-- A continuous phase shift with positive amplitude exists: for a real potential on `[0, R]`
there are `δ` continuous on `(0, ∞)` and `A > 0` with
`exteriorRegularSolution R V k r = A(k) sin(k r + δ(k))` for all `k > 0` and `r ≥ R`. -/
theorem exists_continuous_phaseShift (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    ∃ δ A : ℝ → ℝ, ContinuousOn δ (Ioi 0) ∧ ∀ k : ℝ, 0 < k → 0 < A k ∧
      ∀ r : ℝ, R ≤ r → exteriorRegularSolution R V k r = ((A k * Real.sin (k * r + δ k) : ℝ) : ℂ) := by
  obtain ⟨θ, hθc, hθ⟩ := jostFunction_continuous_arg_exists R V hR hV hReal
  refine ⟨fun k => π - θ k, fun k => ‖jostFunction R V k‖ / k,
    continuousOn_const.sub hθc, fun k hk => ⟨?_, fun r _ => ?_⟩⟩
  · exact div_pos (norm_pos_iff.mpr (jostFunction_ne_zero_of_real R V hR hV hReal k hk)) hk
  · exact exteriorRegularSolution_eq_sin R V hR hV hReal k hk (θ k) (hθ k hk) r

/-- Two positive-amplitude sinusoids of frequency `k > 0` that agree on `[R, ∞)` have the same
amplitude and the same phase modulo `2π`. -/
private lemma sinusoid_eq (k R A A' d d' : ℝ) (hk : 0 < k) (hA : 0 < A) (hA' : 0 < A')
    (h : ∀ r : ℝ, R ≤ r → A * Real.sin (k * r + d) = A' * Real.sin (k * r + d')) :
    exp ((d : ℂ) * I) = exp ((d' : ℂ) * I) := by
  have h1 := h R le_rfl
  have hle : R ≤ R + π / (2 * k) := by
    have : 0 < π / (2 * k) := by have := Real.pi_pos; positivity
    linarith
  have h2 := h (R + π / (2 * k)) hle
  have hx : k * (R + π / (2 * k)) = k * R + π / 2 := by field_simp
  rw [hx, show k * R + π / 2 + d = (k * R + d) + π / 2 by ring,
    show k * R + π / 2 + d' = (k * R + d') + π / 2 by ring, Real.sin_add_pi_div_two,
    Real.sin_add_pi_div_two] at h2
  have hsq : A ^ 2 = A' ^ 2 := by
    calc A ^ 2 = (A * Real.sin (k * R + d)) ^ 2 + (A * Real.cos (k * R + d)) ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
      _ = (A' * Real.sin (k * R + d')) ^ 2 + (A' * Real.cos (k * R + d')) ^ 2 := by rw [h1, h2]
      _ = A' ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  have hAA : A = A' := by nlinarith
  subst hAA
  have hs := mul_left_cancel₀ hA.ne' h1
  have hc := mul_left_cancel₀ hA.ne' h2
  have hz : exp (((k * R + d : ℝ) : ℂ) * I) = exp (((k * R + d' : ℝ) : ℂ) * I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs, hc]
  have : exp (((k * R : ℝ) : ℂ) * I) * exp ((d : ℂ) * I) =
      exp (((k * R : ℝ) : ℂ) * I) * exp ((d' : ℂ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    convert hz using 2 <;> push_cast <;> ring
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) this

/-- **Levinson's theorem for the scattering phase shift** (real continuous s-wave potential
supported in `[0, R]`). Let `δ` be continuous on `(0, ∞)` and `A > 0` with
`exteriorRegularSolution R V k r = A(k) sin(k r + δ(k))` for `k > 0`, `r ≥ R`. Then `δ` has limits
`δ(0+)` and `δ(∞)`, and `δ(0+) - δ(∞) = π (N + ½·[F(0) = 0])`, with `N` the number of zeros of the
Jost function in the open upper half-plane (bound states). -/
theorem phaseShift_levinson (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (δ A : ℝ → ℝ)
    (hδc : ContinuousOn δ (Ioi 0)) (hA : ∀ k : ℝ, 0 < k → 0 < A k)
    (hwave : ∀ k : ℝ, 0 < k → ∀ r : ℝ, R ≤ r →
      exteriorRegularSolution R V k r = ((A k * Real.sin (k * r + δ k) : ℝ) : ℂ)) :
    ∃ δ₀ δ₁ : ℝ, Tendsto δ (𝓝[>] 0) (𝓝 δ₀) ∧ Tendsto δ atTop (𝓝 δ₁) ∧
      δ₀ - δ₁ = π * ((Set.ncard {k : ℂ | 0 < k.im ∧ jostFunction R V k = 0} : ℝ) +
        (if jostFunction R V 0 = 0 then 1 / 2 else 0)) := by
  -- `π - δ` is a continuous argument of the Jost function
  have harg : ∀ k : ℝ, 0 < k →
      jostFunction R V k = ‖jostFunction R V k‖ * exp (((π - δ k : ℝ) : ℂ) * I) := by
    intro k hk
    set F := jostFunction R V k with hFdef
    have hF0 : F ≠ 0 := jostFunction_ne_zero_of_real R V hR hV hReal k hk
    have hθ : F = ‖F‖ * exp ((Complex.arg F : ℂ) * I) :=
      (Complex.norm_mul_exp_arg_mul_I F).symm
    have hpos : 0 < ‖F‖ / k := div_pos (norm_pos_iff.mpr hF0) hk
    have hsame := sinusoid_eq k R (A k) (‖F‖ / k) (δ k) (π - Complex.arg F) hk (hA k hk) hpos
      (fun r hr => by
        have h1 := hwave k hk r hr
        have h2 := exteriorRegularSolution_eq_sin R V hR hV hReal k hk _ hθ r
        exact_mod_cast h1.symm.trans h2)
    have : exp (((π - δ k : ℝ) : ℂ) * I) = exp ((Complex.arg F : ℂ) * I) := by
      have e1 : exp (((π - δ k : ℝ) : ℂ) * I) = exp ((π : ℂ) * I) * (exp ((δ k : ℂ) * I))⁻¹ := by
        rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : exp ((Complex.arg F : ℂ) * I) =
          exp ((π : ℂ) * I) * (exp (((π - Complex.arg F : ℝ) : ℂ) * I))⁻¹ := by
        rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [e1, e2, hsame]
    rw [this]
    exact hθ
  obtain ⟨θ₀, θ₁, h0, h1, hcount⟩ := jostFunction_levinson R V hR hV hReal
    (fun k => π - δ k) (continuousOn_const.sub hδc) harg
  refine ⟨π - θ₀, π - θ₁, ?_, ?_, ?_⟩
  · have := h0.const_sub π
    simpa using this
  · have := h1.const_sub π
    simpa using this
  · rw [← hcount]; ring

end Coelestis.AdvancedQuantum
