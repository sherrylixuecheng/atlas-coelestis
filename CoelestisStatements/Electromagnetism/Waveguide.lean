import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# EL-25 · Modes and cutoff frequencies of a hollow rectangular waveguide (statement)

**Theory.** An infinite straight hollow guide with perfectly conducting walls, homogeneous lossless
nondispersive filling of constant wave speed `c`, and rectangular cross-section `[0, a] × [0, b]`
carries time-harmonic fields `ψ(x, y) e^{i(k_z z − ω t)}`. For TE modes (`E_z = 0`) the profile
`ψ = H_z` obeys the 2D Helmholtz equation `∂²ψ/∂x² + ∂²ψ/∂y² + k_c² ψ = 0` with the Neumann
condition `∂ψ/∂n = 0` on the walls; for TM modes (`H_z = 0`) `ψ = E_z` obeys it with the Dirichlet
condition `ψ = 0`. Their separated scalar profiles are
`cos(mπx/a) cos(nπy/b)` and `sin(mπx/a) sin(nπy/b)`, respectively, with
`k_c² = (mπ/a)² + (nπ/b)²`; the guided field solves the wave equation iff
`k_z² = ω²/c² − (mπ/a)² − (nπ/b)²`; it propagates (real `k_z ≠ 0`) iff `ω > c k_c` and is
evanescent below; the dominant mode for `a ≥ b` is TE₁₀ with cutoff `ω = cπ/a`; there is no TEM mode.
The physical TE family has `m, n ∈ ℕ₀` excluding `(0, 0)`: the constant TE₀₀ scalar profile is a
Neumann eigenfunction, but does not produce a nonzero time-harmonic Maxwell TE mode. Physical TM
modes require `m, n ≥ 1`, since a zero index makes the separated profile identically zero.

**Setting.** Physically, `a, b > 0` are lengths, `c > 0` is a constant wave speed, `k_z` and `k_c`
have inverse-length units, and `ω` is angular frequency (inverse time); hence `c k_c` is an angular
cutoff frequency, with no `2π` factor. Coordinates are represented by real numbers; profiles are
functions `ℝ → ℝ → ℝ`, and partial derivatives are one-variable `deriv`s along coordinate lines.
The guided scalar ansatz is complex, `k_z ∈ ℂ` (so evanescent waves are included), `ω ∈ ℝ`, and
`waveResidual` is
`∂²F/∂x² + ∂²F/∂y² + ∂²F/∂z² − c⁻² ∂²F/∂t²`. The TEM statement is for one real component (the real
or the imaginary part) of the transverse electric phasor `(E_x, E_y)` of a field with
`E_z = H_z = 0`; the equations `∂E_y/∂x = ∂E_x/∂y` (z-component of Faraday's law with `H_z = 0`) and
`∂E_x/∂x + ∂E_y/∂y = 0` (Gauss's law with `E_z = 0`, no charge) hold inside the guide, and the
tangential field vanishes on the walls (`E_y = 0` on `x = 0, a`, `E_x = 0` on `y = 0, b`).
Assumptions, explicit as hypotheses where used: `a, b > 0`, `c > 0`, `ω ≥ 0` where the sign
matters, `a ≥ b` for dominance, and for TEM that the field components extend to `C¹` functions
on the plane (regular up to the walls). Simple connectivity of the cross-section enters through the
potential `φ(x, y) = ∫₀^y E_y(x, t) dt`, shown path independent on the rectangle.

**Not covered.** Completeness: that every solution of the Neumann or Dirichlet eigenproblem on the
rectangle (equivalently every guided mode) is a superposition of these `TE_mn`, `TM_mn`; hence
"dominant" is proved only among the listed modes, not as the lowest eigenvalue of the Neumann
Laplacian. The reduction of Maxwell's equations in the guide to `E_z`, `H_z` (transverse fields in
terms of `∇_t E_z`, `∇_t H_z`) and the derivation of the Neumann condition for `H_z` from the
vanishing of tangential `E`. Non-rectangular cross-sections, the coaxial (multiply connected) guide
and its TEM mode, wall losses and attenuation, group and phase velocity, power flow, sources and
mode excitation, dielectric loading.

The TE₀₀ scalar profile is retained in algebraic profile identities only; it is not counted as a
physical mode. This file formalizes scalar eigenprofiles and a scalar wave-equation ansatz, not the
complete vector Maxwell field reconstruction. This file is a statement only: the proofs are `sorry`
and it is never part of the default build.
The proofs live in `Coelestis/Electromagnetism/Waveguide.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id EL-25 (propositions
EL-25.1 – EL-25.15).
-/

namespace Coelestis.Electromagnetism

open Real Set Filter Topology MeasureTheory

/-- Squared cutoff wavenumber `k_c² = (mπ/a)² + (nπ/b)²` of the `(m, n)` mode of the `a × b` guide. -/
noncomputable def cutoffWavenumberSq (a b : ℝ) (m n : ℕ) : ℝ :=
  (m * π / a) ^ 2 + (n * π / b) ^ 2

/-- The TE_mn longitudinal magnetic field profile `H_z ∝ cos(mπx/a) cos(nπy/b)`. -/
noncomputable def teMode (a b : ℝ) (m n : ℕ) (x y : ℝ) : ℝ :=
  Real.cos (m * π / a * x) * Real.cos (n * π / b * y)

/-- The TM_mn longitudinal electric field profile `E_z ∝ sin(mπx/a) sin(nπy/b)`. -/
noncomputable def tmMode (a b : ℝ) (m n : ℕ) (x y : ℝ) : ℝ :=
  Real.sin (m * π / a * x) * Real.sin (n * π / b * y)

/-- The guided field `ψ(x, y) e^{i(k_z z − ω t)}` with complex propagation constant `k_z`. -/
noncomputable def guidedField (ψ : ℝ → ℝ → ℝ) (kz : ℂ) (ω : ℝ) (x y z t : ℝ) : ℂ :=
  (ψ x y : ℂ) * Complex.exp (Complex.I * (kz * z - ω * t))

/-- The residual `∂²F/∂x² + ∂²F/∂y² + ∂²F/∂z² − (1/c²) ∂²F/∂t²` of the wave equation. -/
noncomputable def waveResidual (c : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℂ) (x y z t : ℝ) : ℂ :=
  deriv (deriv fun s => F s y z t) x + deriv (deriv fun s => F x s z t) y +
    deriv (deriv fun s => F x y s t) z - (1 / (c : ℂ) ^ 2) * deriv (deriv fun s => F x y z s) t

/-- **EL-25.1.** The TE_mn profile solves the 2D Helmholtz equation with eigenvalue `k_c²`. -/
theorem teMode_helmholtz {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n : ℕ) (x y : ℝ) :
    deriv (deriv fun s => teMode a b m n s y) x + deriv (deriv fun s => teMode a b m n x s) y +
      cutoffWavenumberSq a b m n * teMode a b m n x y = 0 := by
  sorry

/-- **EL-25.2.** The TE_mn profile satisfies the Neumann condition `∂ψ/∂n = 0` on the four walls. -/
theorem teMode_neumann {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n : ℕ) (x y : ℝ) :
    deriv (fun s => teMode a b m n s y) 0 = 0 ∧ deriv (fun s => teMode a b m n s y) a = 0 ∧
      deriv (fun s => teMode a b m n x s) 0 = 0 ∧ deriv (fun s => teMode a b m n x s) b = 0 := by
  sorry

/-- **EL-25.3.** The TM_mn profile solves the 2D Helmholtz equation with eigenvalue `k_c²`. -/
theorem tmMode_helmholtz {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n : ℕ) (x y : ℝ) :
    deriv (deriv fun s => tmMode a b m n s y) x + deriv (deriv fun s => tmMode a b m n x s) y +
      cutoffWavenumberSq a b m n * tmMode a b m n x y = 0 := by
  sorry

/-- **EL-25.4.** The TM_mn profile satisfies the Dirichlet condition `ψ = 0` on the four walls. -/
theorem tmMode_dirichlet {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n : ℕ) (x y : ℝ) :
    tmMode a b m n 0 y = 0 ∧ tmMode a b m n a y = 0 ∧ tmMode a b m n x 0 = 0 ∧
      tmMode a b m n x b = 0 := by
  sorry

/-- **EL-25.5.** A TM profile is not identically zero exactly when `m ≥ 1` and `n ≥ 1`. -/
theorem tmMode_ne_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n : ℕ) :
    (∃ x y, tmMode a b m n x y ≠ 0) ↔ m ≠ 0 ∧ n ≠ 0 := by
  sorry

/-- **EL-25.6.** Wave residual of a guided TE_mn field: `(ω²/c² − k_z² − k_c²) F`. -/
theorem waveResidual_te {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (m n : ℕ)
    (kz : ℂ) (ω x y z t : ℝ) :
    waveResidual c (guidedField (teMode a b m n) kz ω) x y z t =
      ((ω : ℂ) ^ 2 / (c : ℂ) ^ 2 - kz ^ 2 - cutoffWavenumberSq a b m n) *
        guidedField (teMode a b m n) kz ω x y z t := by
  sorry

/-- **EL-25.7.** Wave residual of a guided TM_mn field: `(ω²/c² − k_z² − k_c²) F`. -/
theorem waveResidual_tm {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (m n : ℕ)
    (kz : ℂ) (ω x y z t : ℝ) :
    waveResidual c (guidedField (tmMode a b m n) kz ω) x y z t =
      ((ω : ℂ) ^ 2 / (c : ℂ) ^ 2 - kz ^ 2 - cutoffWavenumberSq a b m n) *
        guidedField (tmMode a b m n) kz ω x y z t := by
  sorry

/-- **EL-25.8.** Dispersion relation for a physical TE_mn mode (indices not both zero): the guided
field solves the wave equation everywhere iff `k_z² = ω²/c² − k_c²`. The scalar identity for the
constant TE₀₀ profile is not a physical Maxwell mode. -/
theorem te_waveEquation_iff {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (m n : ℕ)
    (_hmn : (m, n) ≠ (0, 0)) (kz : ℂ) (ω : ℝ) :
    (∀ x y z t, waveResidual c (guidedField (teMode a b m n) kz ω) x y z t = 0) ↔
      kz ^ 2 = (ω : ℂ) ^ 2 / (c : ℂ) ^ 2 - cutoffWavenumberSq a b m n := by
  sorry

/-- **EL-25.9.** Dispersion relation for TM_mn (`m, n ≥ 1`). -/
theorem tm_waveEquation_iff {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (kz : ℂ) (ω : ℝ) :
    (∀ x y z t, waveResidual c (guidedField (tmMode a b m n) kz ω) x y z t = 0) ↔
      kz ^ 2 = (ω : ℂ) ^ 2 / (c : ℂ) ^ 2 - cutoffWavenumberSq a b m n := by
  sorry

/-- **EL-25.10.** Propagation above cutoff: a real nonzero `k_z` solving the dispersion relation
exists iff `ω > c k_c` (for `c > 0`, `ω ≥ 0`, `k_c² ≥ 0`). -/
theorem propagates_iff {c ω K : ℝ} (hc : 0 < c) (hω : 0 ≤ ω) (hK : 0 ≤ K) :
    (∃ kz : ℝ, kz ≠ 0 ∧ kz ^ 2 = ω ^ 2 / c ^ 2 - K) ↔ c * √K < ω := by
  sorry

/-- **EL-25.11.** Below cutoff (`ω < c k_c`) every solution of the dispersion relation is
evanescent: `k_z = ±iκ` with `κ = √(k_c² − ω²/c²) > 0`. -/
theorem evanescent_of_lt_cutoff {c ω K : ℝ} (hc : 0 < c) (hω : 0 ≤ ω) (hK : 0 ≤ K)
    (hlt : ω < c * √K) {kz : ℂ} (hdisp : kz ^ 2 = (ω : ℂ) ^ 2 / (c : ℂ) ^ 2 - K) :
    0 < √(K - ω ^ 2 / c ^ 2) ∧
      (kz = √(K - ω ^ 2 / c ^ 2) * Complex.I ∨ kz = -(√(K - ω ^ 2 / c ^ 2) * Complex.I)) := by
  sorry

/-- **EL-25.12.** The cutoff frequency `c k_c` of the TE₁₀ mode is `cπ/a`. -/
theorem te10_cutoffFrequency {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    c * √(cutoffWavenumberSq a b 1 0) = c * π / a := by
  sorry

/-- **EL-25.13.** Dominant mode for `a ≥ b > 0`: among the TE modes `(m, n) ≠ (0, 0)` the cutoff
wavenumber is smallest for `(1, 0)`, every TM mode (`m, n ≥ 1`) has a strictly larger cutoff, and
the lowest TM mode is `(1, 1)`. -/
theorem te10_dominant {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    (∀ m n : ℕ, (m, n) ≠ (0, 0) →
      cutoffWavenumberSq a b 1 0 ≤ cutoffWavenumberSq a b m n) ∧
    (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → cutoffWavenumberSq a b 1 0 < cutoffWavenumberSq a b m n) ∧
    (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → cutoffWavenumberSq a b 1 1 ≤ cutoffWavenumberSq a b m n) := by
  sorry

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
  sorry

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
  sorry

end Coelestis.Electromagnetism
