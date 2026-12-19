import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# EL-25 · Modes and cutoff frequencies of a hollow rectangular waveguide (proof)

**Theory.** In an infinite straight hollow guide with perfectly conducting walls, homogeneous lossless
nondispersive filling of constant wave speed `c`, and cross-section `[0, a] × [0, b]`, a
time-harmonic field travelling along `z` has the form
`ψ(x, y) e^{i(k_z z − ω t)}`. TE modes have `E_z = 0` and `H_z = ψ` with `∂ψ/∂n = 0` on the walls
(Neumann); TM modes have `H_z = 0` and `E_z = ψ` with `ψ = 0` on the walls (Dirichlet); in both cases
`ψ` solves the 2D Helmholtz equation `Δ_t ψ + k_c² ψ = 0`. The separated scalar profiles are
`cos(mπx/a) cos(nπy/b)` (TE) and `sin(mπx/a) sin(nπy/b)` (TM) with
`k_c² = (mπ/a)² + (nπ/b)²`, the full field solves the wave equation iff
`k_z² = ω²/c² − k_c²`, it propagates iff `ω > c k_c`, the lowest cutoff among these modes for
`a ≥ b` is TE₁₀ at `ω = cπ/a`, and there is no TEM mode. Physical TE indices satisfy
`m, n ∈ ℕ₀` excluding `(0, 0)`; the constant TE₀₀ scalar Neumann eigenfunction does not produce a
nonzero time-harmonic Maxwell TE mode. Physical TM indices satisfy `m, n ≥ 1`; zero-index TM
profiles vanish. The profiles and guided field below are scalar formalizations, not a complete
vector Maxwell reconstruction. In SI interpretation, `a, b` are lengths, `c` is length/time,
`k_z, k_c` are inverse lengths, and `ω` is angular frequency, so the cutoff `c k_c` has units of
angular frequency. Statements and limitations: `CoelestisStatements/Electromagnetism/Waveguide.lean`.

**Proof sketch.** Modes: `(cos ks)'' = −k² cos ks`, `(sin ks)'' = −k² sin ks`, and the boundary
values are `sin 0 = sin(mπ) = 0`. The wave residual of a separable field is computed factor by
factor (`(e^{i k_z z})'' = −k_z² e^{i k_z z}`, `(e^{−iωt})'' = −ω² e^{−iωt}`). Cutoff ordering is
arithmetic in `m, n ∈ ℕ`. No TEM: the transverse field is curl-free, so by the divergence theorem on
the rectangles `[0, x] × [0, y]` (Mathlib, Green's form) the potential
`φ(x, y) = ∫₀^y E_y(x, t) dt` also equals `∫₀^x E_x(s, y) ds`; hence `∇φ = E_t`, `φ` is harmonic
(`∇·E_t = 0`) and vanishes on the walls (tangential `E = 0`). A weak maximum principle on the
rectangle (perturbation `φ + ε(x² + y²)` and the one-variable second-derivative test) gives `φ ≡ 0`,
so `E_t = ∇φ = 0`.

Catalogue id EL-25 (propositions EL-25.1 – EL-25.15).
-/

namespace Coelestis.Electromagnetism

open Real Set Filter Topology MeasureTheory

/-- Squared cutoff wavenumber `k_c² = (mπ/a)² + (nπ/b)²` of the `(m, n)` mode of the `a × b` guide. -/
noncomputable def cutoffWavenumberSq (a b : ℝ) (m n : ℕ) : ℝ :=
  (m * π / a) ^ 2 + (n * π / b) ^ 2

/-- Candidate TE separated scalar profile `cos(mπx/a) cos(nπy/b)`; physical modes exclude `(0,0)`. -/
noncomputable def teMode (a b : ℝ) (m n : ℕ) (x y : ℝ) : ℝ :=
  Real.cos (m * π / a * x) * Real.cos (n * π / b * y)

/-- Candidate TM separated scalar profile; physical modes have `m,n ≥ 1`. -/
noncomputable def tmMode (a b : ℝ) (m n : ℕ) (x y : ℝ) : ℝ :=
  Real.sin (m * π / a * x) * Real.sin (n * π / b * y)

/-- Scalar guided ansatz `ψ(x, y) e^{i(k_z z − ω t)}`; not a full Maxwell vector field. -/
noncomputable def guidedField (ψ : ℝ → ℝ → ℝ) (kz : ℂ) (ω : ℝ) (x y z t : ℝ) : ℂ :=
  (ψ x y : ℂ) * Complex.exp (Complex.I * (kz * z - ω * t))

/-- The residual `∂²F/∂x² + ∂²F/∂y² + ∂²F/∂z² − (1/c²) ∂²F/∂t²` of the wave equation. -/
noncomputable def waveResidual (c : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℂ) (x y z t : ℝ) : ℂ :=
  deriv (deriv fun s => F s y z t) x + deriv (deriv fun s => F x s z t) y +
    deriv (deriv fun s => F x y s t) z - (1 / (c : ℂ) ^ 2) * deriv (deriv fun s => F x y z s) t

/-! ### One-variable second derivatives -/

/-- `X` solves `X'' = −α X` with an explicit first derivative. -/
private def SecondOrder (X : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ X' : ℝ → ℝ, ∀ s, HasDerivAt X (X' s) s ∧ HasDerivAt X' (-α * X s) s

private lemma hasDerivAt_mul_left (k s : ℝ) : HasDerivAt (fun s : ℝ => k * s) k s := by
  simpa using (hasDerivAt_id s).const_mul k

private lemma hasDerivAt_cos_mul (k s : ℝ) :
    HasDerivAt (fun s => Real.cos (k * s)) (-(k * Real.sin (k * s))) s :=
  (hasDerivAt_mul_left k s).cos.congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (k s : ℝ) :
    HasDerivAt (fun s => Real.sin (k * s)) (k * Real.cos (k * s)) s :=
  (hasDerivAt_mul_left k s).sin.congr_deriv (by ring)

private lemma secondOrder_cos (k : ℝ) : SecondOrder (fun s => Real.cos (k * s)) (k ^ 2) :=
  ⟨fun s => -(k * Real.sin (k * s)), fun s => ⟨hasDerivAt_cos_mul k s,
    ((hasDerivAt_sin_mul k s).const_mul k).neg.congr_deriv (by ring)⟩⟩

private lemma secondOrder_sin (k : ℝ) : SecondOrder (fun s => Real.sin (k * s)) (k ^ 2) :=
  ⟨fun s => k * Real.cos (k * s), fun s => ⟨hasDerivAt_sin_mul k s,
    ((hasDerivAt_cos_mul k s).const_mul k).congr_deriv (by ring)⟩⟩

private lemma SecondOrder.deriv_deriv {X : ℝ → ℝ} {α : ℝ} (h : SecondOrder X α) (C : ℝ) (s : ℝ) :
    deriv (deriv fun s => X s * C) s = -α * (X s * C) := by
  obtain ⟨X', hX⟩ := h
  have h1 : deriv (fun s => X s * C) = fun s => X' s * C :=
    funext fun s => ((hX s).1.mul_const C).deriv
  rw [h1, ((hX s).2.mul_const C).deriv]; ring

private lemma SecondOrder.deriv_deriv_left {X : ℝ → ℝ} {α : ℝ} (h : SecondOrder X α) (C : ℝ)
    (s : ℝ) : deriv (deriv fun s => C * X s) s = -α * (C * X s) := by
  simpa [mul_comm] using h.deriv_deriv C s

private lemma SecondOrder.complex {X : ℝ → ℝ} {α : ℝ} (h : SecondOrder X α) (C : ℂ) (s : ℝ) :
    deriv (deriv fun s => (X s : ℂ) * C) s = -(α : ℂ) * ((X s : ℂ) * C) := by
  obtain ⟨X', hX⟩ := h
  have h1 : deriv (fun s => (X s : ℂ) * C) = fun s => (X' s : ℂ) * C :=
    funext fun s => ((hX s).1.ofReal_comp.mul_const C).deriv
  rw [h1, ((hX s).2.ofReal_comp.mul_const C).deriv]; push_cast; ring

private lemma deriv_deriv_cexp (A B : ℂ) (s : ℝ) :
    deriv (deriv fun s : ℝ => B * Complex.exp (A * s)) s = A ^ 2 * (B * Complex.exp (A * s)) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => A * (s : ℂ)) A s := fun s => by
    simpa using ((hasDerivAt_id s).ofReal_comp.const_mul A)
  have h1 : deriv (fun s : ℝ => B * Complex.exp (A * s)) =
      fun s : ℝ => B * (Complex.exp (A * (s : ℂ)) * A) :=
    funext fun s => (((hd s).cexp).const_mul B).deriv
  rw [h1]
  have h2 := ((((hd s).cexp).mul_const A).const_mul B).deriv
  rw [h2]; ring

/-! ### Explicit modes -/

private lemma teMode_eq (a b : ℝ) (m n : ℕ) :
    teMode a b m n = fun x y => Real.cos (m * π / a * x) * Real.cos (n * π / b * y) := rfl

/-- **EL-25.1.** The TE_mn profile solves the 2D Helmholtz equation with eigenvalue `k_c²`. -/
theorem teMode_helmholtz {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) (m n : ℕ) (x y : ℝ) :
    deriv (deriv fun s => teMode a b m n s y) x + deriv (deriv fun s => teMode a b m n x s) y +
      cutoffWavenumberSq a b m n * teMode a b m n x y = 0 := by
  simp only [teMode_eq]
  rw [(secondOrder_cos _).deriv_deriv, (secondOrder_cos _).deriv_deriv_left, cutoffWavenumberSq]
  ring

/-- **EL-25.2.** The TE_mn profile satisfies the Neumann condition `∂ψ/∂n = 0` on the four walls. -/
theorem teMode_neumann {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n : ℕ) (x y : ℝ) :
    deriv (fun s => teMode a b m n s y) 0 = 0 ∧ deriv (fun s => teMode a b m n s y) a = 0 ∧
      deriv (fun s => teMode a b m n x s) 0 = 0 ∧ deriv (fun s => teMode a b m n x s) b = 0 := by
  simp only [teMode_eq]
  rw [((hasDerivAt_cos_mul _ 0).mul_const _).deriv, ((hasDerivAt_cos_mul _ a).mul_const _).deriv,
    ((hasDerivAt_cos_mul _ 0).const_mul _).deriv, ((hasDerivAt_cos_mul _ b).const_mul _).deriv]
  have hma : (m : ℝ) * π / a * a = m * π := by field_simp
  have hnb : (n : ℝ) * π / b * b = n * π := by field_simp
  simp [hma, hnb, Real.sin_nat_mul_pi]

/-- **EL-25.3.** The TM_mn profile solves the 2D Helmholtz equation with eigenvalue `k_c²`. -/
theorem tmMode_helmholtz {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) (m n : ℕ) (x y : ℝ) :
    deriv (deriv fun s => tmMode a b m n s y) x + deriv (deriv fun s => tmMode a b m n x s) y +
      cutoffWavenumberSq a b m n * tmMode a b m n x y = 0 := by
  simp only [tmMode]
  rw [(secondOrder_sin _).deriv_deriv, (secondOrder_sin _).deriv_deriv_left, cutoffWavenumberSq]
  ring

/-- **EL-25.4.** The TM_mn profile satisfies the Dirichlet condition `ψ = 0` on the four walls. -/
theorem tmMode_dirichlet {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n : ℕ) (x y : ℝ) :
    tmMode a b m n 0 y = 0 ∧ tmMode a b m n a y = 0 ∧ tmMode a b m n x 0 = 0 ∧
      tmMode a b m n x b = 0 := by
  have hma : (m : ℝ) * π / a * a = m * π := by field_simp
  have hnb : (n : ℝ) * π / b * b = n * π := by field_simp
  simp [tmMode, hma, hnb, Real.sin_nat_mul_pi]

/-- **EL-25.5.** A TM profile is not identically zero exactly when `m ≥ 1` and `n ≥ 1`. -/
theorem tmMode_ne_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n : ℕ) :
    (∃ x y, tmMode a b m n x y ≠ 0) ↔ m ≠ 0 ∧ n ≠ 0 := by
  constructor
  · rintro ⟨x, y, hxy⟩
    refine ⟨fun hm => hxy ?_, fun hn => hxy ?_⟩ <;> simp [tmMode, *]
  · rintro ⟨hm, hn⟩
    refine ⟨a / (2 * m), b / (2 * n), ?_⟩
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h1 : (m : ℝ) * π / a * (a / (2 * m)) = π / 2 := by field_simp
    have h2 : (n : ℝ) * π / b * (b / (2 * n)) = π / 2 := by field_simp
    simp [tmMode, h1, h2]

private lemma teMode_zero_zero (a b : ℝ) (m n : ℕ) : teMode a b m n 0 0 = 1 := by
  simp [teMode]

/-! ### Guided fields and the dispersion relation -/

private lemma waveResidual_separable {X Y : ℝ → ℝ} {α β : ℝ} (hX : SecondOrder X α)
    (hY : SecondOrder Y β) {c : ℝ} (hc : c ≠ 0) (kz : ℂ) (ω x y z t : ℝ) :
    waveResidual c (guidedField (fun x y => X x * Y y) kz ω) x y z t =
      ((ω : ℂ) ^ 2 / (c : ℂ) ^ 2 - kz ^ 2 - (α + β : ℝ)) *
        guidedField (fun x y => X x * Y y) kz ω x y z t := by
  unfold waveResidual guidedField
  have ex : deriv (deriv fun s => ((X s * Y y : ℝ) : ℂ) *
      Complex.exp (Complex.I * (kz * z - ω * t))) x =
      -(α : ℂ) * (((X x * Y y : ℝ) : ℂ) * Complex.exp (Complex.I * (kz * z - ω * t))) := by
    have := (hX.complex ((Y y : ℂ) * Complex.exp (Complex.I * (kz * z - ω * t))) x)
    simp only [Complex.ofReal_mul] at this ⊢
    simpa [mul_assoc] using this
  have ey : deriv (deriv fun s => ((X x * Y s : ℝ) : ℂ) *
      Complex.exp (Complex.I * (kz * z - ω * t))) y =
      -(β : ℂ) * (((X x * Y y : ℝ) : ℂ) * Complex.exp (Complex.I * (kz * z - ω * t))) := by
    have := (hY.complex ((X x : ℂ) * Complex.exp (Complex.I * (kz * z - ω * t))) y)
    simp only [Complex.ofReal_mul] at this ⊢
    have e : (fun s => (X x : ℂ) * (Y s : ℂ) * Complex.exp (Complex.I * (kz * z - ω * t))) =
        fun s => (Y s : ℂ) * ((X x : ℂ) * Complex.exp (Complex.I * (kz * z - ω * t))) := by
      funext s; ring
    rw [e, this]; ring
  have ez : deriv (deriv fun s : ℝ => ((X x * Y y : ℝ) : ℂ) *
      Complex.exp (Complex.I * (kz * s - ω * t))) z =
      -(kz ^ 2) * (((X x * Y y : ℝ) : ℂ) * Complex.exp (Complex.I * (kz * z - ω * t))) := by
    have e : (fun s : ℝ => ((X x * Y y : ℝ) : ℂ) * Complex.exp (Complex.I * (kz * s - ω * t))) =
        fun s : ℝ => (((X x * Y y : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * t))) *
          Complex.exp ((Complex.I * kz) * s) := by
      funext s; rw [mul_assoc, ← Complex.exp_add]; ring_nf
    rw [e, deriv_deriv_cexp, mul_assoc, ← Complex.exp_add]
    have : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf; rw [this]; ring_nf
  have et : deriv (deriv fun s : ℝ => ((X x * Y y : ℝ) : ℂ) *
      Complex.exp (Complex.I * (kz * z - ω * s))) t =
      -((ω : ℂ) ^ 2) * (((X x * Y y : ℝ) : ℂ) * Complex.exp (Complex.I * (kz * z - ω * t))) := by
    have e : (fun s : ℝ => ((X x * Y y : ℝ) : ℂ) * Complex.exp (Complex.I * (kz * z - ω * s))) =
        fun s : ℝ => (((X x * Y y : ℝ) : ℂ) * Complex.exp (Complex.I * kz * z)) *
          Complex.exp ((-(Complex.I * ω)) * s) := by
      funext s; rw [mul_assoc, ← Complex.exp_add]; ring_nf
    rw [e, deriv_deriv_cexp, mul_assoc, ← Complex.exp_add]
    have : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf; rw [this]; ring_nf
  rw [ex, ey, ez, et]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  push_cast
  field_simp
  ring

/-- **EL-25.6.** Wave residual of a guided TE_mn field: `(ω²/c² − k_z² − k_c²) F`. -/
theorem waveResidual_te {c a b : ℝ} (hc : 0 < c) (_ha : 0 < a) (_hb : 0 < b) (m n : ℕ)
    (kz : ℂ) (ω x y z t : ℝ) :
    waveResidual c (guidedField (teMode a b m n) kz ω) x y z t =
      ((ω : ℂ) ^ 2 / (c : ℂ) ^ 2 - kz ^ 2 - cutoffWavenumberSq a b m n) *
        guidedField (teMode a b m n) kz ω x y z t := by
  rw [teMode_eq, waveResidual_separable (secondOrder_cos _) (secondOrder_cos _) (ne_of_gt hc)]
  rfl

/-- **EL-25.7.** Wave residual of a guided TM_mn field: `(ω²/c² − k_z² − k_c²) F`. -/
theorem waveResidual_tm {c a b : ℝ} (hc : 0 < c) (_ha : 0 < a) (_hb : 0 < b) (m n : ℕ)
    (kz : ℂ) (ω x y z t : ℝ) :
    waveResidual c (guidedField (tmMode a b m n) kz ω) x y z t =
      ((ω : ℂ) ^ 2 / (c : ℂ) ^ 2 - kz ^ 2 - cutoffWavenumberSq a b m n) *
        guidedField (tmMode a b m n) kz ω x y z t := by
  rw [show tmMode a b m n = fun x y => Real.sin (m * π / a * x) * Real.sin (n * π / b * y) from rfl,
    waveResidual_separable (secondOrder_sin _) (secondOrder_sin _) (ne_of_gt hc)]
  rfl

private lemma dispersion_of_residual {ψ : ℝ → ℝ → ℝ} {c K : ℝ} {kz : ℂ} {ω : ℝ}
    (hres : ∀ x y z t, waveResidual c (guidedField ψ kz ω) x y z t =
      ((ω : ℂ) ^ 2 / (c : ℂ) ^ 2 - kz ^ 2 - K) * guidedField ψ kz ω x y z t)
    (hne : ∃ x y, ψ x y ≠ 0) :
    (∀ x y z t, waveResidual c (guidedField ψ kz ω) x y z t = 0) ↔
      kz ^ 2 = (ω : ℂ) ^ 2 / (c : ℂ) ^ 2 - K := by
  constructor
  · intro h
    obtain ⟨x, y, hxy⟩ := hne
    have h0 := h x y 0 0
    rw [hres] at h0
    have hF : guidedField ψ kz ω x y 0 0 ≠ 0 := by
      simp [guidedField, hxy]
    have := (mul_eq_zero.mp h0).resolve_right hF
    linear_combination -this
  · intro h x y z t
    rw [hres, h]; ring

/-- **EL-25.8.** Dispersion relation for a physical TE_mn mode (indices not both zero): the guided
field solves the wave equation everywhere iff `k_z² = ω²/c² − k_c²`. The scalar identity for the
constant TE₀₀ profile is not a physical Maxwell mode. -/
theorem te_waveEquation_iff {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (m n : ℕ)
    (_hmn : (m, n) ≠ (0, 0)) (kz : ℂ) (ω : ℝ) :
    (∀ x y z t, waveResidual c (guidedField (teMode a b m n) kz ω) x y z t = 0) ↔
      kz ^ 2 = (ω : ℂ) ^ 2 / (c : ℂ) ^ 2 - cutoffWavenumberSq a b m n :=
  dispersion_of_residual (fun x y z t => waveResidual_te hc ha hb m n kz ω x y z t)
    ⟨0, 0, by simp [teMode_zero_zero]⟩

/-- **EL-25.9.** Dispersion relation for TM_mn (`m, n ≥ 1`). -/
theorem tm_waveEquation_iff {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (kz : ℂ) (ω : ℝ) :
    (∀ x y z t, waveResidual c (guidedField (tmMode a b m n) kz ω) x y z t = 0) ↔
      kz ^ 2 = (ω : ℂ) ^ 2 / (c : ℂ) ^ 2 - cutoffWavenumberSq a b m n :=
  dispersion_of_residual (fun x y z t => waveResidual_tm hc ha hb m n kz ω x y z t)
    ((tmMode_ne_zero_iff ha hb m n).mpr ⟨hm, hn⟩)

/-! ### Propagation and cutoff -/

/-- **EL-25.10.** Propagation above cutoff: a real nonzero `k_z` solving the dispersion relation
exists iff `ω > c k_c` (for `c > 0`, `ω ≥ 0`, `k_c² ≥ 0`). -/
theorem propagates_iff {c ω K : ℝ} (hc : 0 < c) (hω : 0 ≤ ω) (hK : 0 ≤ K) :
    (∃ kz : ℝ, kz ≠ 0 ∧ kz ^ 2 = ω ^ 2 / c ^ 2 - K) ↔ c * √K < ω := by
  have hc2 : 0 < c ^ 2 := by positivity
  have key : c * √K < ω ↔ K < ω ^ 2 / c ^ 2 := by
    rw [lt_div_iff₀ hc2]
    constructor
    · intro h
      have h1 : (c * √K) ^ 2 < ω ^ 2 := by
        exact pow_lt_pow_left₀ h (by positivity) two_ne_zero
      rw [mul_pow, sq_sqrt hK] at h1; linarith
    · intro h
      have h1 : (c * √K) ^ 2 < ω ^ 2 := by rw [mul_pow, sq_sqrt hK]; linarith
      exact (pow_lt_pow_iff_left₀ (by positivity) hω two_ne_zero).mp h1
  rw [key]
  constructor
  · rintro ⟨kz, hkz, h⟩
    have := pow_pos (abs_pos.mpr hkz) 2
    rw [sq_abs] at this; linarith
  · intro h
    refine ⟨√(ω ^ 2 / c ^ 2 - K), (sqrt_pos.mpr (by linarith)).ne', ?_⟩
    rw [sq_sqrt (by linarith)]

/-- **EL-25.11.** Below cutoff (`ω < c k_c`) every solution of the dispersion relation is
evanescent: `k_z = ±iκ` with `κ = √(k_c² − ω²/c²) > 0`. -/
theorem evanescent_of_lt_cutoff {c ω K : ℝ} (hc : 0 < c) (hω : 0 ≤ ω) (hK : 0 ≤ K)
    (hlt : ω < c * √K) {kz : ℂ} (hdisp : kz ^ 2 = (ω : ℂ) ^ 2 / (c : ℂ) ^ 2 - K) :
    0 < √(K - ω ^ 2 / c ^ 2) ∧
      (kz = √(K - ω ^ 2 / c ^ 2) * Complex.I ∨ kz = -(√(K - ω ^ 2 / c ^ 2) * Complex.I)) := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hlt' : ω ^ 2 / c ^ 2 < K := by
    rw [div_lt_iff₀ hc2]
    have h1 : ω ^ 2 < (c * √K) ^ 2 := pow_lt_pow_left₀ hlt hω two_ne_zero
    rw [mul_pow, sq_sqrt hK] at h1; linarith
  set κ := √(K - ω ^ 2 / c ^ 2) with hκ
  have hκpos : 0 < κ := sqrt_pos.mpr (by linarith)
  refine ⟨hκpos, ?_⟩
  have hκ2 : κ ^ 2 = K - ω ^ 2 / c ^ 2 := sq_sqrt (by linarith)
  have hsq : kz ^ 2 = (κ * Complex.I) ^ 2 := by
    rw [hdisp, mul_pow, Complex.I_sq]
    have : ((κ ^ 2 : ℝ) : ℂ) = (K : ℂ) - (ω : ℂ) ^ 2 / (c : ℂ) ^ 2 := by
      rw [hκ2]; push_cast; ring
    push_cast at this
    rw [this]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- **EL-25.12.** The cutoff frequency `c k_c` of the TE₁₀ mode is `cπ/a`. -/
theorem te10_cutoffFrequency {a b c : ℝ} (ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c) :
    c * √(cutoffWavenumberSq a b 1 0) = c * π / a := by
  have : cutoffWavenumberSq a b 1 0 = (π / a) ^ 2 := by simp [cutoffWavenumberSq]
  rw [this, sqrt_sq (div_nonneg pi_pos.le ha.le), mul_div_assoc]

/-- **EL-25.13.** Dominant mode for `a ≥ b > 0`: among the TE modes `(m, n) ≠ (0, 0)` the cutoff
wavenumber is smallest for `(1, 0)`, every TM mode (`m, n ≥ 1`) has a strictly larger cutoff, and
the lowest TM mode is `(1, 1)`. -/
theorem te10_dominant {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    (∀ m n : ℕ, (m, n) ≠ (0, 0) →
      cutoffWavenumberSq a b 1 0 ≤ cutoffWavenumberSq a b m n) ∧
    (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → cutoffWavenumberSq a b 1 0 < cutoffWavenumberSq a b m n) ∧
    (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → cutoffWavenumberSq a b 1 1 ≤ cutoffWavenumberSq a b m n) := by
  have ha : 0 < a := lt_of_lt_of_le hb hab
  have hpa : (π / a) ^ 2 ≤ (π / b) ^ 2 := by
    have : π / a ≤ π / b := div_le_div_of_nonneg_left pi_pos.le hb hab
    exact pow_le_pow_left₀ (div_nonneg pi_pos.le ha.le) this 2
  have hpb : 0 < (π / b) ^ 2 := by positivity
  have hpa0 : 0 ≤ (π / a) ^ 2 := by positivity
  have e : ∀ m n : ℕ, cutoffWavenumberSq a b m n = (m : ℝ) ^ 2 * (π / a) ^ 2 + (n : ℝ) ^ 2 * (π / b) ^ 2 := by
    intro m n; simp only [cutoffWavenumberSq]; ring
  have one_le : ∀ k : ℕ, k ≠ 0 → (1 : ℝ) ≤ (k : ℝ) ^ 2 := fun k hk => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    nlinarith
  refine ⟨fun m n hmn => ?_, fun m n hm hn => ?_, fun m n hm hn => ?_⟩
  · rw [e, e]
    by_cases hm : m = 0
    · have hn : n ≠ 0 := by rintro rfl; exact hmn (by simp [hm])
      have := one_le n hn
      subst hm; simp; nlinarith
    · have := one_le m hm
      have : 0 ≤ (n : ℝ) ^ 2 * (π / b) ^ 2 := by positivity
      simp; nlinarith
  · rw [e, e]
    have := one_le m hm
    have := one_le n hn
    simp; nlinarith
  · rw [e, e]
    have := one_le m hm
    have := one_le n hn
    simp; nlinarith

/-! ### Weak maximum principle on a rectangle and absence of TEM modes -/

/-- One-variable second-order necessary condition, with explicit derivatives. -/
private lemma second_deriv_nonpos_of_isLocalMax {g g' : ℝ → ℝ} {x₀ L : ℝ}
    (hmax : IsLocalMax g x₀) (hg : ∀ᶠ s in 𝓝 x₀, HasDerivAt g (g' s) s)
    (hg' : HasDerivAt g' L x₀) : L ≤ 0 := by
  have hdg : deriv g =ᶠ[𝓝 x₀] g' := hg.mono fun s hs => hs.deriv
  have hd2 : deriv (deriv g) x₀ = L := by rw [hdg.deriv_eq]; exact hg'.deriv
  have hd1 : deriv g x₀ = 0 := hmax.deriv_eq_zero
  have hc : ContinuousAt g x₀ := hg.self_of_nhds.continuousAt
  by_contra hpos
  push Not at hpos
  have hmin : IsLocalMin g x₀ := isLocalMin_of_deriv_deriv_pos (by rw [hd2]; exact hpos) hd1 hc
  have hconst : g =ᶠ[𝓝 x₀] fun _ => g x₀ := by
    filter_upwards [hmin, hmax] with t h1 h2 using le_antisymm h2 h1
  have : deriv (deriv g) x₀ = 0 := by rw [hconst.deriv.deriv_eq]; simp
  linarith

private lemma hasDerivAt_pert (ε d s : ℝ) :
    HasDerivAt (fun s => ε * (s ^ 2 + d)) (ε * (2 * s)) s := by
  have h := ((hasDerivAt_pow 2 s).add_const d).const_mul ε
  exact h.congr_deriv (by simp)

private lemma hasDerivAt_pert_y (ε d s : ℝ) :
    HasDerivAt (fun s => ε * (d + s ^ 2)) (ε * (2 * s)) s := by
  have h := ((hasDerivAt_pow 2 s).const_add d).const_mul ε
  exact h.congr_deriv (by simp)

private lemma hasDerivAt_pert' (ε s : ℝ) : HasDerivAt (fun s => ε * (2 * s)) (2 * ε) s :=
  ((hasDerivAt_mul_left 2 s).const_mul ε).congr_deriv (by ring)

private lemma maxPrinciple_le {a b c : ℝ} {φ φx φy φxx φyy : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) (Icc 0 a ×ˢ Icc 0 b))
    (hφx : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b, HasDerivAt (fun s => φ s y) (φx x y) x)
    (hφxx : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b, HasDerivAt (fun s => φx s y) (φxx x y) x)
    (hφy : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b, HasDerivAt (fun t => φ x t) (φy x y) y)
    (hφyy : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b, HasDerivAt (fun t => φy x t) (φyy x y) y)
    (hlap : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b, φxx x y + φyy x y = 0)
    (hbdry : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 b, (x = 0 ∨ x = a ∨ y = 0 ∨ y = b) → φ x y = c) :
    ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 b, φ x y ≤ c := by
  intro x₀ hx₀ y₀ hy₀
  by_contra hgt
  push Not at hgt
  set R : ℝ := a ^ 2 + b ^ 2 + 1 with hR
  have hRpos : 0 < R := by positivity
  set ε : ℝ := (φ x₀ y₀ - c) / (2 * R) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  set ψ : ℝ × ℝ → ℝ := fun p => φ p.1 p.2 + ε * (p.1 ^ 2 + p.2 ^ 2) with hψ
  have hK : IsCompact (Icc 0 a ×ˢ Icc (0 : ℝ) b) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc 0 a ×ˢ Icc (0 : ℝ) b).Nonempty := ⟨(x₀, y₀), hx₀, hy₀⟩
  have hψc : ContinuousOn ψ (Icc 0 a ×ˢ Icc 0 b) :=
    hcont.add (continuousOn_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousOn)
  obtain ⟨q, hq, hqmax⟩ := hK.exists_isMaxOn hne hψc
  have hψq : φ x₀ y₀ ≤ ψ q := by
    have := hqmax (show (x₀, y₀) ∈ Icc 0 a ×ˢ Icc 0 b from ⟨hx₀, hy₀⟩)
    have h0 : 0 ≤ ε * (x₀ ^ 2 + y₀ ^ 2) := mul_nonneg hεpos.le (by positivity)
    simp only [hψ, mem_ofPred_eq] at this ⊢
    linarith
  -- bound of the perturbation on the rectangle
  have hsmall : ∀ p ∈ Icc 0 a ×ˢ Icc (0 : ℝ) b, ε * (p.1 ^ 2 + p.2 ^ 2) < φ x₀ y₀ - c := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hxa⟩, ⟨hy0, hyb⟩⟩
    have h1 : x ^ 2 + y ^ 2 < R := by simp only [hR]; nlinarith
    have h2 : ε * (x ^ 2 + y ^ 2) < ε * R := mul_lt_mul_of_pos_left h1 hεpos
    have h3 : ε * R = (φ x₀ y₀ - c) / 2 := by simp only [hε]; field_simp
    linarith
  obtain ⟨⟨hq1a, hq1b⟩, ⟨hq2a, hq2b⟩⟩ := hq
  -- the maximum is interior
  have hint : q.1 ∈ Ioo 0 a ∧ q.2 ∈ Ioo 0 b := by
    by_contra hb'
    have hbd : q.1 = 0 ∨ q.1 = a ∨ q.2 = 0 ∨ q.2 = b := by
      simp only [mem_Ioo, not_and_or, not_lt] at hb'
      rcases hb' with (h | h) | (h | h)
      · exact Or.inl (le_antisymm h hq1a)
      · exact Or.inr (Or.inl (le_antisymm hq1b h))
      · exact Or.inr (Or.inr (Or.inl (le_antisymm h hq2a)))
      · exact Or.inr (Or.inr (Or.inr (le_antisymm hq2b h)))
    have h1 := hbdry q.1 ⟨hq1a, hq1b⟩ q.2 ⟨hq2a, hq2b⟩ hbd
    have h2 := hsmall q ⟨⟨hq1a, hq1b⟩, ⟨hq2a, hq2b⟩⟩
    simp only [hψ] at hψq
    linarith
  obtain ⟨hqx, hqy⟩ := hint
  -- second-order conditions along the two coordinate lines
  have hx : φxx q.1 q.2 + 2 * ε ≤ 0 := by
    refine second_deriv_nonpos_of_isLocalMax (x₀ := q.1) (g := fun s => φ s q.2 + ε * (s ^ 2 + q.2 ^ 2))
      (g' := fun s => φx s q.2 + ε * (2 * s)) ?_ ?_ ?_
    · have hU : Ioo 0 a ∈ 𝓝 q.1 := Ioo_mem_nhds hqx.1 hqx.2
      filter_upwards [hU] with s hs
      exact hqmax (show (s, q.2) ∈ Icc 0 a ×ˢ Icc 0 b from
        ⟨Ioo_subset_Icc_self hs, hq2a, hq2b⟩)
    · have hU : Ioo 0 a ∈ 𝓝 q.1 := Ioo_mem_nhds hqx.1 hqx.2
      filter_upwards [hU] with s hs
      exact (hφx s hs q.2 hqy).add (hasDerivAt_pert ε (q.2 ^ 2) s)
    · exact ((hφxx q.1 hqx q.2 hqy).add (hasDerivAt_pert' ε q.1)).congr_deriv (by ring)
  have hy : φyy q.1 q.2 + 2 * ε ≤ 0 := by
    refine second_deriv_nonpos_of_isLocalMax (x₀ := q.2) (g := fun t => φ q.1 t + ε * (q.1 ^ 2 + t ^ 2))
      (g' := fun t => φy q.1 t + ε * (2 * t)) ?_ ?_ ?_
    · have hU : Ioo 0 b ∈ 𝓝 q.2 := Ioo_mem_nhds hqy.1 hqy.2
      filter_upwards [hU] with t ht
      exact hqmax (show (q.1, t) ∈ Icc 0 a ×ˢ Icc 0 b from
        ⟨⟨hq1a, hq1b⟩, Ioo_subset_Icc_self ht⟩)
    · have hU : Ioo 0 b ∈ 𝓝 q.2 := Ioo_mem_nhds hqy.1 hqy.2
      filter_upwards [hU] with t ht
      exact (hφy q.1 hqx t ht).add (hasDerivAt_pert_y ε (q.1 ^ 2) t)
    · exact ((hφyy q.1 hqx q.2 hqy).add (hasDerivAt_pert' ε q.2)).congr_deriv (by ring)
  have := hlap q.1 hqx q.2 hqy
  linarith

/-- **EL-25.14.** Weak maximum principle on a rectangle: a function continuous on `[0, a] × [0, b]`,
twice differentiable along each coordinate inside, with `∂²φ/∂x² + ∂²φ/∂y² = 0` inside and equal to
the constant `c` on the boundary, equals `c` on the whole closed rectangle. -/
theorem laplace_rect_eq_const {a b c : ℝ} {φ φx φy φxx φyy : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) (Icc 0 a ×ˢ Icc 0 b))
    (hφx : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b, HasDerivAt (fun s => φ s y) (φx x y) x)
    (hφxx : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b, HasDerivAt (fun s => φx s y) (φxx x y) x)
    (hφy : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b, HasDerivAt (fun t => φ x t) (φy x y) y)
    (hφyy : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b, HasDerivAt (fun t => φy x t) (φyy x y) y)
    (hlap : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b, φxx x y + φyy x y = 0)
    (hbdry : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 b, (x = 0 ∨ x = a ∨ y = 0 ∨ y = b) → φ x y = c) :
    ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 b, φ x y = c := by
  intro x hx y hy
  refine le_antisymm (maxPrinciple_le hcont hφx hφxx hφy hφyy hlap hbdry x hx y hy) ?_
  have := maxPrinciple_le (φ := fun x y => -φ x y) (φx := fun x y => -φx x y)
    (φy := fun x y => -φy x y) (φxx := fun x y => -φxx x y) (φyy := fun x y => -φyy x y)
    (c := -c) hcont.neg (fun x hx y hy => (hφx x hx y hy).neg) (fun x hx y hy => (hφxx x hx y hy).neg)
    (fun x hx y hy => (hφy x hx y hy).neg) (fun x hx y hy => (hφyy x hx y hy).neg)
    (fun x hx y hy => by have := hlap x hx y hy; linarith)
    (fun x hx y hy h => by simp [hbdry x hx y hy h]) x hx y hy
  linarith

/-- A continuous function vanishing on the open rectangle vanishes on the closed one. -/
private lemma eq_zero_on_Icc_of_Ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) (h0 : ∀ p ∈ Ioo 0 a ×ˢ Ioo 0 b, f p = 0) :
    ∀ p ∈ Icc 0 a ×ˢ Icc 0 b, f p = 0 := by
  intro p hp
  have hcl : closure (Ioo 0 a ×ˢ Ioo (0 : ℝ) b) = Icc 0 a ×ˢ Icc 0 b := by
    rw [closure_prod_eq, closure_Ioo ha.ne, closure_Ioo hb.ne]
  rw [← hcl] at hp
  have hclosed : IsClosed {p | f p = 0} := isClosed_eq hf continuous_const
  exact (closure_minimal (fun q hq => h0 q hq) hclosed) hp

/-- Partial derivatives of a `C¹` function on the plane, through its Fréchet derivative. -/
private lemma hasDerivAt_fst {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (x y : ℝ) :
    HasDerivAt (fun s => F (s, y)) (fderiv ℝ F (x, y) (1, 0)) x := by
  have hd : HasFDerivAt F (fderiv ℝ F (x, y)) (x, y) :=
    (hF.differentiable one_ne_zero (x, y)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hd.comp_hasDerivAt x hl

private lemma hasDerivAt_snd {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (x y : ℝ) :
    HasDerivAt (fun t => F (x, t)) (fderiv ℝ F (x, y) (0, 1)) y := by
  have hd : HasFDerivAt F (fderiv ℝ F (x, y)) (x, y) :=
    (hF.differentiable one_ne_zero (x, y)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hd.comp_hasDerivAt y hl

private lemma continuous_fderiv_apply {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F) (v : ℝ × ℝ) :
    Continuous fun p => fderiv ℝ F p v :=
  (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- An integral over `[0, y] ⊆ [0, b]` of a function vanishing on `[0, b]` is zero. -/
private lemma integral_zero_of_vanish {f : ℝ → ℝ} {y b : ℝ} (hy : y ∈ Icc 0 b)
    (h : ∀ t ∈ Icc 0 b, f t = 0) : ∫ t in (0 : ℝ)..y, f t = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  · intro t ht
    rw [uIcc_of_le hy.1] at ht
    exact h t ⟨ht.1, ht.2.trans hy.2⟩

/-- **EL-25.15.** No TEM mode in the rectangular guide. Let `E_x, E_y` be one real component (real
or imaginary part) of the transverse electric phasor of a field with `E_z = H_z = 0`, extending to
a `C¹` function of the plane. If inside the guide `∂E_y/∂x = ∂E_x/∂y` (Faraday, `H_z = 0`) and
`∂E_x/∂x + ∂E_y/∂y = 0` (Gauss, `E_z = 0`), and the tangential field vanishes on the perfectly
conducting walls (`E_y = 0` on `x = 0, a`; `E_x = 0` on `y = 0, b`), then `E_x = E_y = 0` on the
whole closed cross-section. -/
theorem no_TEM_mode {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {Ex Ey : ℝ → ℝ → ℝ}
    (hEx : ContDiff ℝ 1 fun p : ℝ × ℝ => Ex p.1 p.2) (hEy : ContDiff ℝ 1 fun p : ℝ × ℝ => Ey p.1 p.2)
    (hFaraday : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b,
      deriv (fun s => Ey s y) x = deriv (fun t => Ex x t) y)
    (hGauss : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b,
      deriv (fun s => Ex s y) x + deriv (fun t => Ey x t) y = 0)
    (hWallX : ∀ y ∈ Icc 0 b, Ey 0 y = 0 ∧ Ey a y = 0)
    (hWallY : ∀ x ∈ Icc 0 a, Ex x 0 = 0 ∧ Ex x b = 0) :
    ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 b, Ex x y = 0 ∧ Ey x y = 0 := by
  set FX : ℝ × ℝ → ℝ := fun p => Ex p.1 p.2 with hFX
  set FY : ℝ × ℝ → ℝ := fun p => Ey p.1 p.2 with hFY
  have dX := hasDerivAt_fst hEx
  have dY := hasDerivAt_snd hEy
  have dXy := hasDerivAt_snd hEx
  have dYx := hasDerivAt_fst hEy
  -- curl and divergence on the closed rectangle, by continuity
  have hcurl : ∀ p ∈ Icc 0 a ×ˢ Icc 0 b,
      fderiv ℝ FY p (1, 0) - fderiv ℝ FX p (0, 1) = 0 := by
    refine eq_zero_on_Icc_of_Ioo ha hb
      ((continuous_fderiv_apply hEy _).sub (continuous_fderiv_apply hEx _)) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have := hFaraday x hx y hy
    rw [(dYx x y).deriv, (dXy x y).deriv] at this
    simp [this]
  -- the potential
  set φ : ℝ → ℝ → ℝ := fun x y => ∫ t in (0 : ℝ)..y, Ey x t with hφ
  have hEyc : Continuous FY := hEy.continuous
  have hExc : Continuous FX := hEx.continuous
  -- path independence from the divergence theorem on `[0, x] × [0, y]`
  have hpath : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 b, φ x y = ∫ s in (0 : ℝ)..x, Ex s y := by
    intro x hx y hy
    have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_of_le FY (fun p => -FX p)
      (fun p => fderiv ℝ FY p) (fun p => -fderiv ℝ FX p) (0, 0) (x, y)
      (Prod.mk_le_mk.mpr ⟨hx.1, hy.1⟩) hEyc.continuousOn hExc.neg.continuousOn
      (fun p _ => (hEy.differentiable one_ne_zero p).hasFDerivAt)
      (fun p _ => (hEx.differentiable one_ne_zero p).hasFDerivAt.neg)
      (((continuous_fderiv_apply hEy _).add
        (continuous_fderiv_apply hEx _).neg).integrableOn_Icc)
    have hzero : ∫ p in Icc ((0 : ℝ), (0 : ℝ)) (x, y),
        (fderiv ℝ FY p (1, 0) + (-fderiv ℝ FX p) (0, 1)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
      have hp' : p ∈ Icc 0 a ×ˢ Icc 0 b := by
        rw [Icc_prod_eq] at hp
        exact ⟨⟨hp.1.1, hp.1.2.trans hx.2⟩, ⟨hp.2.1, hp.2.2.trans hy.2⟩⟩
      have := hcurl p hp'
      have e : (-fderiv ℝ FX p) (0, 1) = -(fderiv ℝ FX p (0, 1)) := rfl
      rw [e]
      linarith
    rw [hzero] at hdiv
    have h0y : ∫ t in (0 : ℝ)..y, FY (0, t) = 0 :=
      integral_zero_of_vanish hy fun t ht => (hWallX t ht).1
    have h0x : ∫ s in (0 : ℝ)..x, -FX (s, 0) = 0 :=
      integral_zero_of_vanish hx fun s hs => by simp [hFX, (hWallY s hs).1]
    rw [h0y, h0x, intervalIntegral.integral_neg] at hdiv
    simp only [hφ, hFX, hFY] at hdiv ⊢
    linarith
  have hφc : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) (Icc 0 a ×ˢ Icc 0 b) := by
    refine Continuous.continuousOn ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) (t : ℝ) => Ey p.1 t)
      (hEyc.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd
  have hφy : ∀ x y, HasDerivAt (fun t => φ x t) (Ey x y) y := fun x y => by
    have hc : Continuous fun t => Ey x t := hEyc.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hφx : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b, HasDerivAt (fun s => φ s y) (Ex x y) x := by
    intro x hx y hy
    have hc : Continuous fun s => Ex s y := hExc.comp (continuous_id.prodMk continuous_const)
    have hd : HasDerivAt (fun s => ∫ σ in (0 : ℝ)..s, Ex σ y) (Ex x y) x :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
    exact hpath s (Ioo_subset_Icc_self hs) y (Ioo_subset_Icc_self hy)
  have hφzero : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 b, φ x y = 0 := by
    refine laplace_rect_eq_const hφc hφx (fun x _ y _ => dX x y) (fun x _ y _ => hφy x y)
      (fun x _ y _ => dY x y) ?_ ?_
    · intro x hx y hy
      have := hGauss x hx y hy
      rwa [(dX x y).deriv, (dY x y).deriv] at this
    · intro x hx y hy hbd
      rcases hbd with rfl | rfl | rfl | rfl
      · exact integral_zero_of_vanish hy fun t ht => (hWallX t ht).1
      · exact integral_zero_of_vanish hy fun t ht => (hWallX t ht).2
      · simp [hφ]
      · rw [hpath x hx _ hy]
        exact integral_zero_of_vanish hx fun s hs => (hWallY s hs).2
  have hinner : ∀ p ∈ Ioo 0 a ×ˢ Ioo 0 b, FX p = 0 ∧ FY p = 0 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hz : ∀ᶠ s in 𝓝 x, φ s y = 0 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
      exact hφzero s (Ioo_subset_Icc_self hs) y (Ioo_subset_Icc_self hy)
    have hz' : ∀ᶠ t in 𝓝 y, φ x t = 0 := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
      exact hφzero x (Ioo_subset_Icc_self hx) t (Ioo_subset_Icc_self ht)
    have h1 := (hφx x hx y hy).congr_of_eventuallyEq (hz.mono fun s hs => hs.symm)
    have h2 := (hφy x y).congr_of_eventuallyEq (hz'.mono fun s hs => hs.symm)
    exact ⟨(hasDerivAt_const x (0 : ℝ)).unique h1 |>.symm,
      (hasDerivAt_const y (0 : ℝ)).unique h2 |>.symm⟩
  intro x hx y hy
  exact ⟨eq_zero_on_Icc_of_Ioo ha hb hExc (fun p hp => (hinner p hp).1) (x, y) ⟨hx, hy⟩,
    eq_zero_on_Icc_of_Ioo ha hb hEyc (fun p hp => (hinner p hp).2) (x, y) ⟨hx, hy⟩⟩

end Coelestis.Electromagnetism
