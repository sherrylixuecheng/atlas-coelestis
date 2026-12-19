import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

/-!
# AC-02 · Jeans instability criterion for a self-gravitating gas

**Physical model.** An isothermal self-gravitating gas with sound speed `cs`
(pressure `p = cs² ρ`), gravitational constant `G`, density `ρ`, velocity `v` and
Newtonian potential `Φ` obeys continuity `∂ₜρ + ∇·(ρv) = 0`, Euler
`∂ₜv + (v·∇)v = −cs² ∇ρ/ρ − ∇Φ` and Poisson `∇²Φ = 4πGρ`.

**Jeans swindle (explicit modelling choice).** We linearize about a uniform static
state `ρ = ρ₀ > 0`, `v = 0`, with no background gravitational force (`∇Φ₀ = 0`).
Such a state is not a solution of Poisson's equation (`∇²Φ₀ = 0 ≠ 4πGρ₀`); as in Jeans'
treatment, the unperturbed potential is ignored and only the perturbation `Φ₁` is kept
in Poisson's equation. This is the stated model, not a derived fact. Writing
`ρ = ρ₀ + ρ₁`, `v = v₁`, `Φ = Φ₀ + Φ₁` and dropping products of perturbations gives the
**linearized equations**, taken here as the model (`LinearizedJeansPDE`):

* `∂ₜρ₁ + ρ₀ ∇·v₁ = 0`,
* `∂ₜv₁ + (cs²/ρ₀) ∇ρ₁ + ∇Φ₁ = 0`,
* `∇²Φ₁ = 4πG ρ₁`.

Fields are complex-valued on `ℝ × ℝ³`; derivatives are ordinary derivatives in time
and partial derivatives along the coordinate axes of `EuclideanSpace ℝ (Fin 3)`.
Since the coefficients are real, physical (real) solutions are the real parts; that
step is standard and not formalized.

**Plane waves.** For `ρ₁ = δ e^{i(k·x − ωt)}`, `v₁ = u e^{i(k·x − ωt)}`,
`Φ₁ = φ e^{i(k·x − ωt)}` (real wave vector `k`, complex frequency `ω`) the equations
reduce to the amplitude equations `IsJeansMode`:
`−iωδ + iρ₀ k·u = 0`, `−iωu + ik(cs²δ/ρ₀ + φ) = 0`, `−|k|²φ = 4πGδ`.

**Results.**
* AC-02.1 `jeans_dispersion_iff`: for `k ≠ 0`, a mode with a nonzero density
  amplitude exists iff `ω² = cs²|k|² − 4πGρ₀` (the Jeans dispersion relation).
* AC-02.2 `planeWave_linearizedJeansPDE_iff`: for `rho0 > 0`, plane waves solve the linearized PDEs iff
  their amplitudes solve the amplitude equations. AC-02.3 `jeans_dispersion_of_planeWave`:
  hence a plane-wave PDE solution with `δ ≠ 0` obeys the dispersion relation.
* AC-02.4 `jeans_oscillatory_iff`: with `k_J = √(4πGρ₀)/cs`, any root `ω` of the
  dispersion relation at wavenumber `k ≥ 0` is real iff `k ≥ k_J`.
* AC-02.5 `jeansDispersion_neg_iff`: the dispersion value
  `D(k) = cs² k² − 4πGρ₀` is negative iff `k < k_J`. Combined with the
  dispersion relation, this is the statement that `ω² < 0` for a mode in the
  unstable band. AC-02.6 `jeans_growing_mode`: then the roots are exactly
  `ω = ±iγ`, `γ = √(4πGρ₀ − cs²k²) > 0`, and the mode with `ω = iγ` has
  modulus `|A| e^{γt}` (exponential growth).
* AC-02.7 `jeansLength_eq`: `λ_J = 2π/k_J = cs √(π/(Gρ₀))`.
* AC-02.8 `jeansMass_eq`: with the convention `M_J = (4π/3) ρ₀ (λ_J/2)³` (mass of a sphere
  of diameter `λ_J`), `M_J = π^{5/2} cs³ / (6 G^{3/2} ρ₀^{1/2})`. Other conventions
  (e.g. `ρ₀ λ_J³`, or radius `λ_J`) differ by numerical factors.

**Proof sketch.** Dotting the Euler amplitude equation with `k` gives
`ω (k·u) = |k|² (cs² δ/ρ₀ + φ)`; continuity gives `ωδ = ρ₀ k·u`; Poisson gives
`|k|²φ = −4πGδ`. Combining, `ω²δ = (cs²|k|² − 4πGρ₀) δ`, and `δ ≠ 0` cancels. Conversely
`δ = 1`, `φ = −4πG/|k|²`, `u = ω k/(ρ₀|k|²)` is a mode. For plane waves, `∂ₜ` and
`∂ⱼ` act as multiplication by `−iω` and `i kⱼ` (chain rule for `exp`), and the common
nonzero factor `e^{i(k·x − ωt)}` cancels. The classification writes `ω = a + ib`: the
imaginary part of `ω² = D` gives `ab = 0`, the real part `a² − b² = D`.

**Not covered.** Jeans' original spherical-nebula analysis, a background in
genuine equilibrium (no swindle), rotation, magnetic fields, non-isothermal
equations of state, expanding (cosmological) backgrounds, nonlinear evolution,
and general (non-plane-wave) solutions of the linearized PDEs.

Units: SI, `cs` in m/s, `ρ₀` in kg/m³, `G` in m³ kg⁻¹ s⁻², `k` in m⁻¹, `ω` in s⁻¹.
-/

namespace Coelestis.Astrophysics

open Complex
open scoped RealInnerProductSpace

/-- Dot product `k · u` of a real wave vector with a complex vector amplitude. -/
noncomputable def waveDot (k : EuclideanSpace ℝ (Fin 3)) (u : Fin 3 → ℂ) : ℂ :=
  ∑ j, (k j : ℂ) * u j

/-- Linearized Jeans equations for plane-wave amplitudes: density amplitude `δ`,
velocity amplitude `u`, potential amplitude `φ`, wave vector `k`, frequency `ω`
(the substitutions `∂ₜ ↦ −iω`, `∇ ↦ ik`). -/
def IsJeansMode (ρ₀ cs G : ℝ) (k : EuclideanSpace ℝ (Fin 3)) (ω δ φ : ℂ)
    (u : Fin 3 → ℂ) : Prop :=
  (-I * ω * δ + I * (ρ₀ : ℂ) * waveDot k u = 0) ∧
  (∀ j, -I * ω * u j + I * (k j : ℂ) * ((cs : ℂ) ^ 2 / ρ₀ * δ + φ) = 0) ∧
  (-((‖k‖ : ℂ) ^ 2) * φ = 4 * Real.pi * G * δ)

/-- Right-hand side of the Jeans dispersion relation, `cs² k² − 4πGρ₀`. -/
noncomputable def jeansDispersion (cs G ρ₀ k : ℝ) : ℝ :=
  cs ^ 2 * k ^ 2 - 4 * Real.pi * G * ρ₀

/-- Jeans wavenumber `k_J = √(4πGρ₀)/cs`. -/
noncomputable def jeansWavenumber (cs G ρ₀ : ℝ) : ℝ :=
  Real.sqrt (4 * Real.pi * G * ρ₀) / cs

/-- Jeans length `λ_J = 2π/k_J`. -/
noncomputable def jeansLength (cs G ρ₀ : ℝ) : ℝ :=
  2 * Real.pi / jeansWavenumber cs G ρ₀

/-- Jeans mass, convention: mass of a uniform sphere of diameter `λ_J`,
`M_J = (4π/3) ρ₀ (λ_J/2)³`. -/
noncomputable def jeansMass (cs G ρ₀ : ℝ) : ℝ :=
  4 * Real.pi / 3 * ρ₀ * (jeansLength cs G ρ₀ / 2) ^ 3

/-- Partial derivative along the `j`-th coordinate axis. -/
noncomputable def partialDeriv (j : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  deriv (fun s : ℝ => f (x + s • EuclideanSpace.single j (1 : ℝ))) 0

/-- Time derivative of a field on `ℝ × ℝ³`. -/
noncomputable def timeDeriv (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  deriv (fun s : ℝ => f s x) t

/-- The linearized isothermal self-gravitating gas equations about the uniform
static state `ρ₀` under the Jeans swindle: perturbations `ρ₁`, `v₁` (components
`v₁ j`) and `Φ₁`. -/
def LinearizedJeansPDE (ρ₀ cs G : ℝ) (ρ₁ Φ₁ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ)
    (v₁ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  ∀ t x,
    (timeDeriv ρ₁ t x + (ρ₀ : ℂ) * ∑ j, partialDeriv j (v₁ j t) x = 0) ∧
    (∀ j, timeDeriv (v₁ j) t x + (cs : ℂ) ^ 2 / ρ₀ * partialDeriv j (ρ₁ t) x
        + partialDeriv j (Φ₁ t) x = 0) ∧
    (∑ j, partialDeriv j (partialDeriv j (Φ₁ t)) x = 4 * Real.pi * G * ρ₁ t x)

/-- Plane wave `A e^{i(k·x − ωt)}`. -/
noncomputable def planeWave (k : EuclideanSpace ℝ (Fin 3)) (ω A : ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  A * Complex.exp (I * (((⟪k, x⟫ : ℝ) : ℂ) - ω * t))

lemma normSq_eq_sum (k : EuclideanSpace ℝ (Fin 3)) : ‖k‖ ^ 2 = ∑ j, k j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma normSq_eq_sum_complex (k : EuclideanSpace ℝ (Fin 3)) :
    ((‖k‖ : ℂ)) ^ 2 = ∑ j, (k j : ℂ) * (k j : ℂ) := by
  have := congrArg (fun r : ℝ => (r : ℂ)) (normSq_eq_sum k)
  simp only [ofReal_pow, ofReal_sum] at this
  rw [this]; simp [sq]

private lemma waveDot_smul (k : EuclideanSpace ℝ (Fin 3)) (c : ℂ) :
    waveDot k (fun j => c * k j) = c * (‖k‖ : ℂ) ^ 2 := by
  rw [normSq_eq_sum_complex, waveDot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma hasDerivAt_planeWave_time (k : EuclideanSpace ℝ (Fin 3)) (ω A : ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s : ℝ => planeWave k ω A s x) (-I * ω * planeWave k ω A t x) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h2 := (((h.const_mul (-I * ω)).const_add (I * ((⟪k, x⟫ : ℝ) : ℂ))).cexp).const_mul A
  convert h2 using 1
  · funext s; simp only [planeWave]; ring_nf
  · simp only [planeWave]; ring_nf

lemma hasDerivAt_planeWave_space (k : EuclideanSpace ℝ (Fin 3)) (ω A : ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    HasDerivAt (fun s : ℝ => planeWave k ω A t (x + s • EuclideanSpace.single j (1 : ℝ)))
      (I * k j * planeWave k ω A t x) 0 := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := (hasDerivAt_id (0:ℝ)).ofReal_comp
  have h2 := (((h.const_mul (I * k j)).const_add
    (I * (((⟪k, x⟫ : ℝ) : ℂ) - ω * t)))).cexp.const_mul A
  convert h2 using 1
  · funext s
    simp only [planeWave, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
    simp; ring_nf; simp
  · simp only [planeWave]; simp; ring_nf

lemma timeDeriv_planeWave (k : EuclideanSpace ℝ (Fin 3)) (ω A : ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    timeDeriv (planeWave k ω A) t x = -I * ω * planeWave k ω A t x :=
  (hasDerivAt_planeWave_time k ω A t x).deriv

lemma partialDeriv_planeWave (k : EuclideanSpace ℝ (Fin 3)) (ω A : ℂ) (t : ℝ) (j : Fin 3) :
    partialDeriv j (planeWave k ω A t) = fun x => I * k j * planeWave k ω A t x :=
  funext fun x => (hasDerivAt_planeWave_space k ω A t x j).deriv

private lemma partialDeriv_planeWave_mul (k : EuclideanSpace ℝ (Fin 3)) (ω A : ℂ) (t : ℝ) (j : Fin 3)
    (c : ℂ) :
    partialDeriv j (fun x => c * planeWave k ω A t x) =
      fun x => c * (I * k j * planeWave k ω A t x) := by
  have : (fun x => c * planeWave k ω A t x) = planeWave k ω (c * A) t := by
    funext x; simp only [planeWave]; ring
  rw [this, partialDeriv_planeWave]; funext x; simp only [planeWave]; ring

lemma dispersion_of_mode {ρ₀ cs G : ℝ} (hρ₀ : ρ₀ ≠ 0) {k : EuclideanSpace ℝ (Fin 3)}
    {ω δ φ : ℂ} {u : Fin 3 → ℂ} (hδ : δ ≠ 0) (h : IsJeansMode ρ₀ cs G k ω δ φ u) :
    ω ^ 2 = (jeansDispersion cs G ρ₀ ‖k‖ : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hρ : (ρ₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ₀
  set P : ℂ := (cs : ℂ) ^ 2 / ρ₀ * δ + φ with hP
  have hu : ∀ j, ω * u j = k j * P := fun j => by
    have : I * ((k j : ℂ) * P - ω * u j) = 0 := by linear_combination h2 j
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h I_ne_zero
    · linear_combination -h
  have hW : ω * waveDot k u = (‖k‖ : ℂ) ^ 2 * P := by
    rw [normSq_eq_sum_complex, waveDot, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by linear_combination (k j : ℂ) * hu j
  have hc : ω * δ = ρ₀ * waveDot k u := by
    have : I * ((ρ₀ : ℂ) * waveDot k u - ω * δ) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h I_ne_zero
    · linear_combination -h
  have hρP : (ρ₀ : ℂ) * P = cs ^ 2 * δ + ρ₀ * φ := by rw [hP]; field_simp
  refine mul_right_cancel₀ hδ ?_
  simp only [jeansDispersion]; push_cast
  linear_combination ω * hc + (ρ₀ : ℂ) * hW + (‖k‖ : ℂ) ^ 2 * hρP - (ρ₀ : ℂ) * h3

/-- AC-02.1: Jeans dispersion relation from the linearized amplitude equations.
For a nonzero wave vector, a mode with nonzero density amplitude exists iff
`ω² = cs²|k|² − 4πGρ₀`. -/
theorem jeans_dispersion_iff {ρ₀ cs G : ℝ} (hρ₀ : 0 < ρ₀)
    {k : EuclideanSpace ℝ (Fin 3)} (hk : k ≠ 0) (ω : ℂ) :
    (∃ δ φ : ℂ, ∃ u : Fin 3 → ℂ, δ ≠ 0 ∧ IsJeansMode ρ₀ cs G k ω δ φ u) ↔
      ω ^ 2 = (jeansDispersion cs G ρ₀ ‖k‖ : ℂ) := by
  constructor
  · rintro ⟨δ, φ, u, hδ, h⟩
    exact dispersion_of_mode hρ₀.ne' hδ h
  · intro hω
    have hρ : (ρ₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ₀.ne'
    have hK : ((‖k‖ : ℂ)) ^ 2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hk))
    simp only [jeansDispersion] at hω; push_cast at hω
    refine ⟨1, -(4 * Real.pi * G) / (‖k‖ : ℂ) ^ 2, fun j => ω / (ρ₀ * (‖k‖ : ℂ) ^ 2) * k j,
      one_ne_zero, ?_, ?_, ?_⟩
    · rw [waveDot_smul]; field_simp; ring
    · intro j
      field_simp
      linear_combination (-(I * (k j : ℂ))) * hω
    · field_simp

/-- AC-02.2: a plane wave solves the linearized PDEs iff its amplitudes solve the
amplitude equations. -/
theorem planeWave_linearizedJeansPDE_iff {ρ₀ cs G : ℝ} (_hρ₀ : 0 < ρ₀)
    (k : EuclideanSpace ℝ (Fin 3)) (ω δ φ : ℂ) (u : Fin 3 → ℂ) :
    LinearizedJeansPDE ρ₀ cs G (planeWave k ω δ) (planeWave k ω φ)
        (fun j => planeWave k ω (u j)) ↔
      IsJeansMode ρ₀ cs G k ω δ φ u := by
  have hsum : ∀ (A : Fin 3 → ℂ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      ∑ j, partialDeriv j (planeWave k ω (A j) t) x =
        I * waveDot k A * Complex.exp (I * (((⟪k, x⟫ : ℝ) : ℂ) - ω * t)) := by
    intro A t x
    simp only [partialDeriv_planeWave, waveDot, planeWave, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hlap : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      ∑ j, partialDeriv j (partialDeriv j (planeWave k ω φ t)) x =
        -((‖k‖ : ℂ) ^ 2) * planeWave k ω φ t x := by
    intro t x
    simp only [partialDeriv_planeWave, partialDeriv_planeWave_mul, normSq_eq_sum_complex,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (k j : ℂ) ^ 2 * planeWave k ω φ t x * I_sq
  simp only [LinearizedJeansPDE, timeDeriv_planeWave, hsum, hlap]
  simp only [partialDeriv_planeWave, IsJeansMode]
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h 0 0
    simp only [planeWave, inner_zero_right, ofReal_zero, ofReal_zero, mul_zero,
      sub_zero, Complex.exp_zero, mul_one] at h1 h2 h3
    refine ⟨by linear_combination h1, fun j => by linear_combination h2 j,
      by linear_combination h3⟩
  · rintro ⟨h1, h2, h3⟩ t x
    set E := Complex.exp (I * (((⟪k, x⟫ : ℝ) : ℂ) - ω * t))
    simp only [planeWave]
    refine ⟨by linear_combination E * h1, fun j => by linear_combination E * h2 j,
      by linear_combination E * h3⟩

/-- AC-02.3: Jeans dispersion relation from the linearized PDEs: a plane-wave
solution with nonzero density amplitude obeys `ω² = cs²|k|² − 4πGρ₀`. -/
theorem jeans_dispersion_of_planeWave {ρ₀ cs G : ℝ} (hρ₀ : 0 < ρ₀)
    (k : EuclideanSpace ℝ (Fin 3)) (ω δ φ : ℂ) (u : Fin 3 → ℂ) (hδ : δ ≠ 0)
    (hpde : LinearizedJeansPDE ρ₀ cs G (planeWave k ω δ) (planeWave k ω φ)
        (fun j => planeWave k ω (u j))) :
    ω ^ 2 = (jeansDispersion cs G ρ₀ ‖k‖ : ℂ) :=
  dispersion_of_mode hρ₀.ne' hδ ((planeWave_linearizedJeansPDE_iff hρ₀ k ω δ φ u).1 hpde)

lemma lt_jeansWavenumber_iff {cs G ρ₀ k : ℝ} (hcs : 0 < cs) (_hG : 0 < G) (_hρ₀ : 0 < ρ₀)
    (hk : 0 ≤ k) : k < jeansWavenumber cs G ρ₀ ↔ jeansDispersion cs G ρ₀ k < 0 := by
  rw [jeansWavenumber, lt_div_iff₀ hcs, Real.lt_sqrt (by positivity), jeansDispersion]
  constructor <;> intro h <;> nlinarith

/-- AC-02.5: the dispersion value `D(k) = cs² k² − 4πGρ₀` is negative iff
`k < k_J`; for a mode satisfying the dispersion relation this is equivalent
to `ω² < 0`. -/
theorem jeansDispersion_neg_iff {cs G ρ₀ k : ℝ} (hcs : 0 < cs) (hG : 0 < G)
    (hρ₀ : 0 < ρ₀) (hk : 0 ≤ k) :
    jeansDispersion cs G ρ₀ k < 0 ↔ k < jeansWavenumber cs G ρ₀ :=
  (lt_jeansWavenumber_iff hcs hG hρ₀ hk).symm

/-- AC-02.4: a root of the dispersion relation at wavenumber `k ≥ 0` is real
(oscillatory mode) iff `k ≥ k_J`. -/
theorem jeans_oscillatory_iff {cs G ρ₀ k : ℝ} (hcs : 0 < cs) (hG : 0 < G) (hρ₀ : 0 < ρ₀)
    (hk : 0 ≤ k) {ω : ℂ} (hω : ω ^ 2 = (jeansDispersion cs G ρ₀ k : ℂ)) :
    ω.im = 0 ↔ jeansWavenumber cs G ρ₀ ≤ k := by
  rw [← not_lt, lt_jeansWavenumber_iff hcs hG hρ₀ hk, not_lt]
  have hre := congrArg Complex.re hω
  have him := congrArg Complex.im hω
  simp only [sq, mul_re, mul_im, ofReal_re, ofReal_im] at hre him
  constructor
  · intro h; rw [h] at hre; nlinarith
  · intro hD
    by_contra hb
    have ha : ω.re = 0 := by
      have : 2 * ω.im * ω.re = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith : ω.im = 0) hb
      · exact h
    rw [ha] at hre
    have : 0 < ω.im * ω.im := mul_self_pos.2 hb
    linarith

/-- AC-02.6: below the Jeans wavenumber the roots are exactly `±iγ` with
`γ = √(4πGρ₀ − cs²k²) > 0`, and the mode with `ω = iγ` grows like `e^{γt}`. -/
theorem jeans_growing_mode {cs G ρ₀ k : ℝ} (hcs : 0 < cs) (hG : 0 < G) (hρ₀ : 0 < ρ₀)
    (hk : 0 ≤ k) (hkJ : k < jeansWavenumber cs G ρ₀) :
    let γ := Real.sqrt (4 * Real.pi * G * ρ₀ - cs ^ 2 * k ^ 2)
    0 < γ ∧ (I * γ) ^ 2 = (jeansDispersion cs G ρ₀ k : ℂ) ∧
      (∀ ω : ℂ, ω ^ 2 = (jeansDispersion cs G ρ₀ k : ℂ) → ω = I * γ ∨ ω = -(I * γ)) ∧
      ∀ (kv : EuclideanSpace ℝ (Fin 3)) (A : ℂ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
        ‖planeWave kv (I * γ) A t x‖ = ‖A‖ * Real.exp (γ * t) := by
  intro γ
  have hD := (lt_jeansWavenumber_iff hcs hG hρ₀ hk).1 hkJ
  have hX : 0 < 4 * Real.pi * G * ρ₀ - cs ^ 2 * k ^ 2 := by
    simp only [jeansDispersion] at hD; linarith
  have hsq : (I * γ) ^ 2 = (jeansDispersion cs G ρ₀ k : ℂ) := by
    have h := Real.sq_sqrt hX.le
    have h' : ((γ : ℂ)) ^ 2 = ((4 * Real.pi * G * ρ₀ - cs ^ 2 * k ^ 2 : ℝ) : ℂ) := by
      rw [← ofReal_pow]; exact congrArg _ h
    simp only [jeansDispersion]; push_cast at h' ⊢
    linear_combination (γ : ℂ) ^ 2 * I_sq - h'
  refine ⟨Real.sqrt_pos.2 hX, hsq, fun ω hω => ?_, fun kv A t x => ?_⟩
  · rw [← hsq] at hω; exact sq_eq_sq_iff_eq_or_eq_neg.1 hω
  · simp only [planeWave, norm_mul, Complex.norm_exp]
    congr 2
    simp [mul_re, sub_re, mul_im]

/-- AC-02.7: Jeans length `λ_J = 2π/k_J = cs √(π/(Gρ₀))`. -/
theorem jeansLength_eq {cs G ρ₀ : ℝ} (_hcs : 0 < cs) (hG : 0 < G) (hρ₀ : 0 < ρ₀) :
    jeansLength cs G ρ₀ = cs * Real.sqrt (Real.pi / (G * ρ₀)) := by
  have hprod : Real.sqrt (4 * Real.pi * G * ρ₀) * Real.sqrt (Real.pi / (G * ρ₀)) =
      2 * Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show 4 * Real.pi * G * ρ₀ * (Real.pi / (G * ρ₀)) = (2 * Real.pi) ^ 2 by
      field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hX : 0 < Real.sqrt (4 * Real.pi * G * ρ₀) := Real.sqrt_pos.2 (by positivity)
  rw [jeansLength, jeansWavenumber, div_div_eq_mul_div, div_eq_iff hX.ne', ← hprod]
  ring

/-- AC-02.8: Jeans mass with the convention `M_J = (4π/3) ρ₀ (λ_J/2)³`:
`M_J = π^{5/2} cs³ / (6 G^{3/2} ρ₀^{1/2})`. -/
theorem jeansMass_eq {cs G ρ₀ : ℝ} (hcs : 0 < cs) (hG : 0 < G) (hρ₀ : 0 < ρ₀) :
    jeansMass cs G ρ₀ =
      Real.pi ^ 2 * Real.sqrt Real.pi * cs ^ 3 /
        (6 * G * Real.sqrt G * Real.sqrt ρ₀) := by
  have hπ := Real.sq_sqrt Real.pi_pos.le
  have hGs := Real.sq_sqrt hG.le
  have hρs := Real.sq_sqrt hρ₀.le
  have hG' : 0 < Real.sqrt G := Real.sqrt_pos.2 hG
  have hρ' : 0 < Real.sqrt ρ₀ := Real.sqrt_pos.2 hρ₀
  rw [jeansMass, jeansLength_eq hcs hG hρ₀, Real.sqrt_div Real.pi_pos.le,
    Real.sqrt_mul hG.le]
  field_simp
  rw [hπ, hGs, hρs]
  ring

end Coelestis.Astrophysics
