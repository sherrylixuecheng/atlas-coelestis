import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# EL-26 · Skin depth in a good conductor

A time-harmonic plane wave enters a homogeneous ohmic conductor (conductivity `σ`, permeability `μ`)
filling the half-space `z > 0`. With the convention `E(z, t) = Re(E(z) e^{−iωt}) x̂`,
`H(z, t) = Re(H(z) e^{−iωt}) ŷ` and the displacement current neglected (`σ ≫ ωε`), Faraday's law
`E′ = iωμ H` and Ampère's law `−H′ = σ E` give the diffusion equation `E″ = −iωμσ E`. With
`δ = √(2/(μσω))` and `k = (1 + i)/δ` (`k² = iμσω`) the solution bounded in the conductor is
`E(z) = E₀ e^{ikz} = E₀ e^{−(1−i)z/δ}`: it decays as `e^{−z/δ}` with phase lag `z/δ`, and the surface
impedance is `E(0)/H(0) = (1 − i)/(σδ)`. With displacement current, `k² = μεω² + iμσω`, and its root
tends to `(1 + i)/δ` as `ωε/σ → 0`. Statements, setting and what is not covered:
`CoelestisStatements/Electromagnetism/SkinDepth.lean`.

**Proof sketch.** `((1 + i)/δ)² = 2i/δ² = iμσω`. The derivative of `E₀ e^{ikz}` is `ik E₀ e^{ikz}`
(Mathlib `HasDerivAt.cexp`). For the general solution of `f″ = −k² f` (`k ≠ 0`), `p = f′ + ikf` and
`q = f′ − ikf` satisfy `p′ = ikp`, `q′ = −ikq`, so `p e^{−ikz}` and `q e^{ikz}` are constant
(`is_const_of_deriv_eq_zero`) and `f = (p − q)/(2ik)`. Since `|e^{−ikz}| = e^{z/δ}` grows without
bound, a solution bounded on `z ≥ 0` has no `e^{−ikz}` part. The impedance is
`ωμ/k = ωμδ(1 − i)/2` and `ωμδ/2 = 1/(σδ)`. The real fields are real parts of differentiable
phasors (`Complex.reCLM`). The exact root is `k(ε) = ((1 + i)/δ) (1 − iωε/σ)^{1/2}` with the
principal power, continuous at `1` (`continuousAt_cpow_const`).

Catalogue id EL-26 (propositions EL-26.1 – EL-26.10).
-/

namespace Coelestis.Electromagnetism

open Complex Filter Topology

/-- The skin depth `δ = √(2/(μσω))`. -/
noncomputable def skinDepth (μ σ ω : ℝ) : ℝ := Real.sqrt (2 / (μ * σ * ω))

/-- The quasi-static wavenumber `k = (1 + i)/δ` in the conductor. -/
noncomputable def skinWavenumber (δ : ℝ) : ℂ := (1 + I) / (δ : ℂ)

/-- The penetrating field amplitude `E(z) = E₀ e^{−(1−i)z/δ}`. -/
noncomputable def skinField (E₀ : ℂ) (δ z : ℝ) : ℂ := E₀ * cexp (-(1 - I) * (z : ℂ) / (δ : ℂ))

/-- The magnetic amplitude from Faraday's law `E′ = iωμ H`: `H(z) = E′(z)/(iωμ)`, where
`E′ = ik E` (EL-26.2). -/
noncomputable def skinMagnetic (μ ω : ℝ) (E₀ : ℂ) (δ z : ℝ) : ℂ :=
  I * skinWavenumber δ * skinField E₀ δ z / (I * (ω : ℂ) * (μ : ℂ))

/-- The surface impedance `Z_s = (1 − i)/(σδ)` (convention `e^{−iωt}`). -/
noncomputable def surfaceImpedance (σ δ : ℝ) : ℂ := (1 - I) / ((σ : ℂ) * (δ : ℂ))

/-- The real time-domain field of a phasor: `Re(F e^{−iωt})`. -/
noncomputable def realField (ω : ℝ) (F : ℂ) (t : ℝ) : ℝ := (F * cexp (-(I * (ω : ℂ) * (t : ℂ)))).re

/-- The root of the full dispersion relation `k² = μεω² + iμσω` (displacement current kept),
written as `k = ((1 + i)/δ) (1 − iωε/σ)^{1/2}` with the principal square root. -/
noncomputable def exactWavenumber (μ ε σ ω : ℝ) : ℂ :=
  skinWavenumber (skinDepth μ σ ω) * (1 - I * ((ω * ε / σ : ℝ) : ℂ)) ^ (1 / 2 : ℂ)

private lemma skinDepth_pos {μ σ ω : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hω : 0 < ω) : 0 < skinDepth μ σ ω :=
  Real.sqrt_pos.2 (by positivity)

private lemma skinDepth_sq {μ σ ω : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hω : 0 < ω) :
    skinDepth μ σ ω ^ 2 = 2 / (μ * σ * ω) :=
  Real.sq_sqrt (by positivity)

/-- EL-26.1 · The wavenumber `k = (1 + i)/δ` satisfies `k² = iμσω`, the quasi-static dispersion
relation, and `δ > 0`. -/
theorem skinWavenumber_sq {μ σ ω : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hω : 0 < ω) :
    0 < skinDepth μ σ ω ∧
      skinWavenumber (skinDepth μ σ ω) ^ 2 = I * ((μ * σ * ω : ℝ) : ℂ) := by
  refine ⟨skinDepth_pos hμ hσ hω, ?_⟩
  have hδ := skinDepth_pos hμ hσ hω
  have hsq := skinDepth_sq hμ hσ hω
  have hδc : ((skinDepth μ σ ω : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hsqc : ((skinDepth μ σ ω : ℝ) : ℂ) ^ 2 = 2 / ((μ * σ * ω : ℝ) : ℂ) := by
    rw [← ofReal_pow, hsq]; push_cast; ring
  have hm : ((μ * σ * ω : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0:ℝ) < μ * σ * ω).ne'
  rw [skinWavenumber, div_pow, hsqc]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `I * k = −(1 − i)/δ`, so `E₀ e^{ikz}` is the field `E₀ e^{−(1−i)z/δ}`. -/
private lemma I_mul_skinWavenumber (δ : ℝ) :
    I * skinWavenumber δ = -(1 - I) / (δ : ℂ) := by
  rw [skinWavenumber, mul_div_assoc', mul_add, mul_one, I_mul_I]
  ring

private lemma skinField_eq_exp (E₀ : ℂ) (δ z : ℝ) :
    skinField E₀ δ z = E₀ * cexp (I * skinWavenumber δ * (z : ℂ)) := by
  rw [skinField, I_mul_skinWavenumber]
  ring_nf

private lemma hasDerivAt_exp_mul (c : ℂ) (z : ℝ) :
    HasDerivAt (fun y : ℝ => cexp (c * (y : ℂ))) (c * cexp (c * (z : ℂ))) z := by
  have h : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c z := by
    simpa using ((hasDerivAt_id z).ofReal_comp).const_mul c
  have := h.cexp
  simpa [mul_comm] using this

/-- EL-26.2 · The penetrating field `E(z) = E₀ e^{−(1−i)z/δ}` satisfies `E′ = ik E` and solves the
diffusion equation `E″ = −iμσω E` for `δ = √(2/(μσω))`. -/
theorem skinField_solves {μ σ ω : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hω : 0 < ω) (E₀ : ℂ) (z : ℝ) :
    HasDerivAt (skinField E₀ (skinDepth μ σ ω))
        (I * skinWavenumber (skinDepth μ σ ω) * skinField E₀ (skinDepth μ σ ω) z) z ∧
      HasDerivAt (fun y => I * skinWavenumber (skinDepth μ σ ω) * skinField E₀ (skinDepth μ σ ω) y)
        (-(I * ((μ * σ * ω : ℝ) : ℂ)) * skinField E₀ (skinDepth μ σ ω) z) z := by
  set δ := skinDepth μ σ ω
  have hk := (skinWavenumber_sq hμ hσ hω).2
  have hfun : skinField E₀ δ = fun y : ℝ => E₀ * cexp (I * skinWavenumber δ * (y : ℂ)) :=
    funext (skinField_eq_exp E₀ δ)
  have hd : ∀ y : ℝ, HasDerivAt (skinField E₀ δ)
      (I * skinWavenumber δ * skinField E₀ δ y) y := by
    intro y
    rw [hfun]
    have := (hasDerivAt_exp_mul (I * skinWavenumber δ) y).const_mul E₀
    convert this using 1
    ring
  refine ⟨hd z, ?_⟩
  have := (hd z).const_mul (I * skinWavenumber δ)
  convert this using 1
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  have : I * skinWavenumber δ * I * skinWavenumber δ = I ^ 2 * skinWavenumber δ ^ 2 := by ring
  rw [this, hk, I_sq]
  ring

/-- EL-26.3 · Exponential decay: `|E(z)| = |E₀| e^{−z/δ}`. -/
theorem norm_skinField (E₀ : ℂ) (δ z : ℝ) :
    ‖skinField E₀ δ z‖ = ‖E₀‖ * Real.exp (-z / δ) := by
  rw [skinField, norm_mul, norm_exp]
  congr 2
  have : -(1 - I) * (z : ℂ) / (δ : ℂ) = ((-z / δ : ℝ) : ℂ) + ((z / δ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- The phasor factorization `E(z) = (E₀ e^{−z/δ}) e^{iz/δ}`. -/
private lemma skinField_eq_polar (E₀ : ℂ) (δ z : ℝ) :
    skinField E₀ δ z = E₀ * (Real.exp (-z / δ) : ℂ) * cexp ((z / δ : ℝ) * I) := by
  rw [skinField, mul_assoc, ofReal_exp, ← Complex.exp_add]
  push_cast; ring_nf

/-- EL-26.4 · Attenuation with phase lag `z/δ`: the real field at depth `z` is the surface field,
damped by `e^{−z/δ}` and delayed by `z/(ωδ)` (phase `z/δ`):
`Re(E(z) e^{−iωt}) = e^{−z/δ} Re(E₀ e^{−iω(t − z/(ωδ))})`. -/
theorem realField_skinField (E₀ : ℂ) {δ ω : ℝ} (hω : ω ≠ 0) (z t : ℝ) :
    realField ω (skinField E₀ δ z) t =
      Real.exp (-z / δ) * realField ω E₀ (t - z / (ω * δ)) := by
  rw [realField, realField, skinField_eq_polar, ← re_ofReal_mul]
  congr 1
  rw [mul_assoc, mul_assoc, ← Complex.exp_add]
  have : ((z / δ : ℝ) : ℂ) * I + -(I * (ω : ℂ) * (t : ℂ)) =
      -(I * (ω : ℂ) * ((t - z / (ω * δ) : ℝ) : ℂ)) := by
    have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
    by_cases hδ : δ = 0
    · subst hδ; simp
    have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ
    push_cast; field_simp; ring
  rw [this]; ring

/-- EL-26.5 · General solution of `f″ = −k² f` (`k ≠ 0`, `f : ℝ → ℂ`) in the conductor `z > 0`:
`f(z) = A e^{ikz} + B e^{−ikz}`. -/
theorem helmholtz_general_solution {k : ℂ} (hk : k ≠ 0) {f f' : ℝ → ℂ}
    (hf : ∀ z, 0 < z → HasDerivAt f (f' z) z)
    (hf' : ∀ z, 0 < z → HasDerivAt f' (-(k ^ 2) * f z) z) :
    ∃ A B : ℂ, ∀ z : ℝ, 0 < z → f z = A * cexp (I * k * z) + B * cexp (-(I * k) * z) := by
  -- `p = f′ + ikf` satisfies `p′ = ikp`; `q = f′ − ikf` satisfies `q′ = −ikq`.
  have key : ∀ c : ℂ, c ^ 2 = -(k ^ 2) →
      ∃ a, ∀ z, 0 < z → (f' z + c * f z) * cexp (-c * z) = a := by
    intro c hc
    have hd : ∀ z, 0 < z →
        HasDerivAt (fun y : ℝ => (f' y + c * f y) * cexp (-c * y)) 0 z := by
      intro z hz
      have h1 := ((hf' z hz).add ((hf z hz).const_mul c)).mul (hasDerivAt_exp_mul (-c) z)
      convert h1 using 1
      simp only [Pi.add_apply]; rw [← hc]; ring
    exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd y hy).deriv)
  obtain ⟨a, hp⟩ := key (I * k) (by rw [mul_pow, I_sq]; ring)
  obtain ⟨b, hq⟩ := key (-(I * k)) (by rw [neg_sq, mul_pow, I_sq]; ring)
  have h2 : (2 * I * k) ≠ 0 := by simp [hk, I_ne_zero]
  refine ⟨a / (2 * I * k), -b / (2 * I * k), ?_⟩
  intro z hz
  have ep : f' z + I * k * f z = a * cexp (I * k * z) := by
    rw [← hp z hz, mul_assoc _ (cexp _), ← Complex.exp_add]; ring_nf; simp
  have eq : f' z + -(I * k) * f z = b * cexp (-(I * k) * z) := by
    rw [← hq z hz, mul_assoc _ (cexp _), ← Complex.exp_add]; ring_nf; simp
  have : f z = ((f' z + I * k * f z) - (f' z + -(I * k) * f z)) / (2 * I * k) := by
    field_simp; ring
  rw [this, ep, eq]
  field_simp
  ring

private lemma norm_exp_I_skin (δ z : ℝ) :
    ‖cexp (I * skinWavenumber δ * z)‖ = Real.exp (-z / δ) ∧
      ‖cexp (-(I * skinWavenumber δ) * z)‖ = Real.exp (z / δ) := by
  have h1 := norm_skinField 1 δ z
  rw [skinField_eq_exp, one_mul, norm_one, one_mul] at h1
  refine ⟨h1, ?_⟩
  rw [norm_exp]
  congr 1
  rw [I_mul_skinWavenumber]
  have : -(-(1 - I) / (δ : ℂ)) * (z : ℂ) = ((z / δ : ℝ) : ℂ) + ((-z / δ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- EL-26.6 · Uniqueness of the penetrating wave: a solution of `E″ = −iμσω E` in the conductor
`z > 0` that stays bounded there is `E(z) = E₀ e^{−(1−i)z/δ}` for some constant `E₀`, i.e. the
growing mode `e^{(1−i)z/δ}` is excluded. -/
theorem bounded_solution_eq_skinField {μ σ ω : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hω : 0 < ω)
    {f f' : ℝ → ℂ} (hf : ∀ z, 0 < z → HasDerivAt f (f' z) z)
    (hf' : ∀ z, 0 < z → HasDerivAt f' (-(I * ((μ * σ * ω : ℝ) : ℂ)) * f z) z)
    (hBounded : ∃ M, ∀ z, 0 < z → ‖f z‖ ≤ M) :
    ∃ E₀ : ℂ, ∀ z, 0 < z → f z = skinField E₀ (skinDepth μ σ ω) z := by
  set δ := skinDepth μ σ ω
  have hδ : 0 < δ := skinDepth_pos hμ hσ hω
  have hk2 := (skinWavenumber_sq hμ hσ hω).2
  have hk : skinWavenumber δ ≠ 0 := by
    intro h; rw [h] at hk2
    have hx : (0:ℝ) < μ * σ * ω := by positivity
    have : I * ((μ * σ * ω : ℝ) : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hx.ne')
    exact this (by rw [← hk2]; ring)
  obtain ⟨A, B, hAB⟩ := helmholtz_general_solution hk hf (by rw [hk2]; exact hf')
  obtain ⟨M, hM⟩ := hBounded
  have hB : B = 0 := by
    by_contra hB
    have hBpos : 0 < ‖B‖ := norm_pos_iff.2 hB
    -- `‖B‖ e^{z/δ} ≤ M + ‖A‖` for all `z > 0`, impossible.
    have hbound : ∀ z, 0 < z → ‖B‖ * Real.exp (z / δ) ≤ M + ‖A‖ := by
      intro z hz
      have e1 := (norm_exp_I_skin δ z).1
      have e2 := (norm_exp_I_skin δ z).2
      have : B * cexp (-(I * skinWavenumber δ) * z) =
          f z - A * cexp (I * skinWavenumber δ * z) := by rw [hAB z hz]; ring
      have hn := norm_sub_le (f z) (A * cexp (I * skinWavenumber δ * z))
      rw [← this, norm_mul, norm_mul, e1, e2] at hn
      have : Real.exp (-z / δ) ≤ 1 := Real.exp_le_one_iff.2 (by
        rw [neg_div]; exact neg_nonpos.2 (div_nonneg hz.le hδ.le))
      nlinarith [hM z hz, norm_nonneg A]
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 one_pos)
    set X := (M + ‖A‖) / ‖B‖
    have hX : 0 ≤ X := by positivity
    have hz : 0 < δ * (X + 1) := by positivity
    have h1 := hbound _ hz
    rw [mul_div_cancel_left₀ _ hδ.ne'] at h1
    have h2 := Real.add_one_le_exp (X + 1)
    have h3 : ‖B‖ * X = M + ‖A‖ := by
      simp only [X]; field_simp
    nlinarith
  refine ⟨A, fun z hz => ?_⟩
  rw [hAB z hz, hB, zero_mul, add_zero, skinField_eq_exp]

/-- EL-26.7 · Maxwell equations reduce to the diffusion equation: if the phasors satisfy Faraday's
law `E′ = iωμ H` and, at `z`, the quasi-static Ampère law `−H′ = σ E` (displacement current
neglected), then `E″(z) = −iωμσ E(z)`. -/
theorem diffusion_of_maxwell {μ σ ω : ℝ} {E H : ℝ → ℂ} (z : ℝ)
    (hFaraday : ∀ y, HasDerivAt E (I * (ω : ℂ) * (μ : ℂ) * H y) y)
    {H' : ℂ} (hH : HasDerivAt H H' z) (hAmpere : -H' = (σ : ℂ) * E z) :
    HasDerivAt (deriv E) (-(I * ((μ * σ * ω : ℝ) : ℂ)) * E z) z := by
  have hfun : deriv E = fun y => I * (ω : ℂ) * (μ : ℂ) * H y := funext fun y => (hFaraday y).deriv
  rw [hfun]
  convert hH.const_mul (I * (ω : ℂ) * (μ : ℂ)) using 1
  have : H' = -((σ : ℂ) * E z) := by rw [← hAmpere, neg_neg]
  rw [this]; push_cast; ring

/-- EL-26.8 · The magnetic field and the surface impedance: `H = E′/(iωμ)` satisfies Faraday's law
and the quasi-static Ampère law `−H′ = σ E`, and `Z_s = E(0)/H(0) = (1 − i)/(σδ)` for `E₀ ≠ 0`
(convention `e^{−iωt}`; with `e^{+iωt}` it is the conjugate `(1 + i)/(σδ)`). -/
theorem surfaceImpedance_eq {μ σ ω : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hω : 0 < ω) {E₀ : ℂ}
    (hE₀ : E₀ ≠ 0) :
    (∀ z, HasDerivAt (skinField E₀ (skinDepth μ σ ω))
        (I * (ω : ℂ) * (μ : ℂ) * skinMagnetic μ ω E₀ (skinDepth μ σ ω) z) z) ∧
      (∀ z, HasDerivAt (skinMagnetic μ ω E₀ (skinDepth μ σ ω))
        (-((σ : ℂ) * skinField E₀ (skinDepth μ σ ω) z)) z) ∧
      skinField E₀ (skinDepth μ σ ω) 0 / skinMagnetic μ ω E₀ (skinDepth μ σ ω) 0 =
        surfaceImpedance σ (skinDepth μ σ ω) := by
  set δ := skinDepth μ σ ω
  have hδ : 0 < δ := skinDepth_pos hμ hσ hω
  have hsq := skinDepth_sq hμ hσ hω
  have hωμ : I * (ω : ℂ) * (μ : ℂ) ≠ 0 := by
    simp [I_ne_zero, hω.ne', hμ.ne']
  have hfar : ∀ z, I * (ω : ℂ) * (μ : ℂ) * skinMagnetic μ ω E₀ δ z =
      I * skinWavenumber δ * skinField E₀ δ z := by
    intro z; rw [skinMagnetic]; field_simp
  refine ⟨fun z => by rw [hfar]; exact (skinField_solves hμ hσ hω E₀ z).1, ?_, ?_⟩
  · intro z
    have h2 : HasDerivAt (fun y => I * skinWavenumber δ * skinField E₀ δ y)
        (-(I * ((μ * σ * ω : ℝ) : ℂ)) * skinField E₀ δ z) z := (skinField_solves hμ hσ hω E₀ z).2
    have hfun : skinMagnetic μ ω E₀ δ =
        fun y => (I * (ω : ℂ) * (μ : ℂ))⁻¹ * (I * skinWavenumber δ * skinField E₀ δ y) := by
      funext y; rw [skinMagnetic]; field_simp
    rw [hfun]
    convert h2.const_mul (I * (ω : ℂ) * (μ : ℂ))⁻¹ using 1
    field_simp; push_cast; ring
  · have hf0 : skinField E₀ δ 0 ≠ 0 := by
      rw [skinField]; simp [hE₀]
    have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    -- `δ² ω μ σ = 2`
    have hreal : δ ^ 2 * ω * μ * σ = 2 := by
      rw [hsq]; field_simp
    have hprod : (δ : ℂ) ^ 2 * ω * μ * σ = 2 := by exact_mod_cast hreal
    rw [skinMagnetic, surfaceImpedance, skinWavenumber]
    have h1I : (1 + I) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    field_simp
    linear_combination hprod + I_sq

private lemma hasDerivAt_realField_t (ω : ℝ) (F : ℂ) (t : ℝ) :
    HasDerivAt (realField ω F) ((-(I * (ω : ℂ)) * F * cexp (-(I * (ω : ℂ) * (t : ℂ)))).re) t := by
  have h := (hasDerivAt_exp_mul (-(I * (ω : ℂ))) t).const_mul F
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  convert h2 using 1
  · funext s; simp [realField, Function.comp]
  · simp only [reCLM_apply]; ring_nf

private lemma hasDerivAt_realField_z (ω t : ℝ) {F : ℝ → ℂ} {F' : ℂ} {z : ℝ} (hF : HasDerivAt F F' z) :
    HasDerivAt (fun y => realField ω (F y) t) (realField ω F' t) z := by
  have h := hF.mul_const (cexp (-(I * (ω : ℂ) * (t : ℂ))))
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt z h

/-- The real electric field `e(z, t) = Re(E(z) e^{−iωt})` (along `x̂`) of the skin-effect wave. -/
noncomputable def skinE (μ σ ω : ℝ) (E₀ : ℂ) (z t : ℝ) : ℝ :=
  realField ω (skinField E₀ (skinDepth μ σ ω) z) t

/-- The real magnetic field `h(z, t) = Re(H(z) e^{−iωt})` (along `ŷ`) of the skin-effect wave. -/
noncomputable def skinH (μ σ ω : ℝ) (E₀ : ℂ) (z t : ℝ) : ℝ :=
  realField ω (skinMagnetic μ ω E₀ (skinDepth μ σ ω) z) t

private lemma skinField_eq_smul (E₀ : ℂ) (δ y : ℝ) : skinField E₀ δ y = E₀ * skinField 1 δ y := by
  simp [skinField]

private lemma skinMagnetic_eq_smul (μ ω : ℝ) (E₀ : ℂ) (δ y : ℝ) :
    skinMagnetic μ ω E₀ δ y = E₀ * skinMagnetic μ ω 1 δ y := by
  simp only [skinMagnetic, skinField]; ring

/-- EL-26.9 · Time domain: the real fields `e(z,t) = Re(E(z) e^{−iωt})`, `h(z,t) = Re(H(z) e^{−iωt})`
of the skin-effect solution satisfy Faraday's law `∂_z e = −μ ∂_t h`, the quasi-static Ampère law
`−∂_z h = σ e`, and the diffusion equation `∂_z² e = μσ ∂_t e`. -/
theorem realField_maxwell {μ σ ω : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hω : 0 < ω) (E₀ : ℂ)
    (z t : ℝ) :
    (∃ ez ht, HasDerivAt (fun y => skinE μ σ ω E₀ y t) ez z ∧
        HasDerivAt (skinH μ σ ω E₀ z) ht t ∧ ez = -(μ * ht)) ∧
      (∃ hz, HasDerivAt (fun y => skinH μ σ ω E₀ y t) hz z ∧ -hz = σ * skinE μ σ ω E₀ z t) ∧
      (∃ ez : ℝ → ℝ, (∀ y, HasDerivAt (fun y => skinE μ σ ω E₀ y t) (ez y) y) ∧
        ∃ ezz et, HasDerivAt ez ezz z ∧ HasDerivAt (skinE μ σ ω E₀ z) et t ∧
          ezz = μ * σ * et) := by
  set δ := skinDepth μ σ ω
  obtain ⟨hFar, hAmp, -⟩ := surfaceImpedance_eq (E₀ := 1) hμ hσ hω one_ne_zero
  have hFar' : ∀ y, HasDerivAt (skinField E₀ δ)
      (I * (ω : ℂ) * (μ : ℂ) * skinMagnetic μ ω E₀ δ y) y := by
    intro y
    have e1 : skinField E₀ δ = fun y => E₀ * skinField 1 δ y := funext (skinField_eq_smul E₀ δ)
    rw [e1, skinMagnetic_eq_smul]; convert (hFar y).const_mul E₀ using 1; ring
  have hAmp' : ∀ y, HasDerivAt (skinMagnetic μ ω E₀ δ) (-((σ : ℂ) * skinField E₀ δ y)) y := by
    intro y
    have e1 : skinMagnetic μ ω E₀ δ = fun y => E₀ * skinMagnetic μ ω 1 δ y :=
      funext (skinMagnetic_eq_smul μ ω E₀ δ)
    rw [e1, skinField_eq_smul]; convert (hAmp y).const_mul E₀ using 1; ring
  refine ⟨⟨_, _, hasDerivAt_realField_z ω t (hFar' z), hasDerivAt_realField_t ω _ t, ?_⟩,
    ⟨_, hasDerivAt_realField_z ω t (hAmp' z), ?_⟩,
    ⟨_, fun y => hasDerivAt_realField_z ω t (skinField_solves hμ hσ hω E₀ y).1, _, _,
      hasDerivAt_realField_z ω t (skinField_solves hμ hσ hω E₀ z).2,
      hasDerivAt_realField_t ω _ t, ?_⟩⟩
  · simp only [realField]
    rw [← re_ofReal_mul, ← neg_re]; congr 1; ring
  · simp only [skinE, realField]
    rw [← re_ofReal_mul, ← neg_re]; congr 1; ring
  · simp only [realField]
    rw [← re_ofReal_mul]; congr 1; push_cast; ring

/-- EL-26.10 · Displacement current restored: `k(ε) = ((1 + i)/δ) (1 − iωε/σ)^{1/2}` satisfies the
exact dispersion relation `k² = μεω² + iμσω`, and `k(ε) → (1 + i)/δ` as `ε → 0` (the good-conductor
limit `ωε/σ → 0` at fixed `μ, σ, ω`). -/
theorem exactWavenumber_sq_and_tendsto {μ σ ω : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hω : 0 < ω)
    (ε : ℝ) :
    exactWavenumber μ ε σ ω ^ 2 = ((μ * ε * ω ^ 2 : ℝ) : ℂ) + I * ((μ * σ * ω : ℝ) : ℂ) ∧
      Tendsto (fun ε => exactWavenumber μ ε σ ω) (𝓝 0)
        (𝓝 (skinWavenumber (skinDepth μ σ ω))) := by
  constructor
  · have hsqrt : ((1 - I * ((ω * ε / σ : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 =
        1 - I * ((ω * ε / σ : ℝ) : ℂ) := by
      rw [one_div]; exact_mod_cast cpow_ofNat_inv_pow _ 2
    rw [exactWavenumber, mul_pow, (skinWavenumber_sq hμ hσ hω).2, hsqrt]
    have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    push_cast
    field_simp
    linear_combination (-(↑ω * ↑ε) : ℂ) * I_sq
  · have hcont : ContinuousAt (fun w : ℂ => w ^ (1 / 2 : ℂ)) 1 :=
      continuousAt_cpow_const (by simp)
    have hlin : Tendsto (fun ε : ℝ => 1 - I * ((ω * ε / σ : ℝ) : ℂ)) (𝓝 0) (𝓝 1) := by
      have : Continuous (fun ε : ℝ => 1 - I * ((ω * ε / σ : ℝ) : ℂ)) := by fun_prop
      simpa using this.tendsto 0
    have := (hcont.tendsto.comp hlin).const_mul (skinWavenumber (skinDepth μ σ ω))
    simpa [exactWavenumber] using this

end Coelestis.Electromagnetism
