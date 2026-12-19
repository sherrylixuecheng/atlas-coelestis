import Mathlib

/-!
# CP-18 · Fourier-space infrared bound on the periodic box

**Theory.** Fröhlich–Simon–Spencer infrared bound in momentum space for a nearest-neighbour
N-vector type model on a finite periodic box. For a nonzero momentum `p` and a spin
component `k₀`, the cosine and sine Fourier modes of `σ^{k₀}` have second moments bounded by
`(2/β)/λ_p` times the squared norm of the mode, and the complex Fourier amplitude obeys
`E |Σ_x e^{iθ_p(x)} σ_x^{k₀}|² ≤ (2/β)/λ_p · |V|`.

**Setting and assumptions.** Vertex set `V = (ZMod L)^d` with `L` even and nonzero; coupling
`fssFITorusCoupling β` (`β` on nearest-neighbour pairs `y - x = ±e_i`, `0` otherwise) with
`β > 0`; a single-spin space `S` with a finite nonzero a priori measure `μ₀`; a measurable
spin map `σ : S → ℝ^N` with bounded components. The Gibbs measure `fssFIGibbsMeasure` and the
coupling repeat, under new names and with identical bodies, the definitions of
`FSSGaussianDomination`.

**Conventions.** The phase of `x` at momentum `p` is `θ_p(x) = 2π ⟨p, x⟩.val / L` with
`⟨p, x⟩ = Σ_j p_j x_j ∈ ZMod L`, so it is well defined on the torus. Bonds are oriented pairs
`(x, y)` with `y - x = ±e_i`, as subtype elements; for `L > 2` each unordered pair is counted
twice, for `L = 2` (where `e_i = -e_i`) once. The eigenvalue `fssFIEigenvalue p` is the sum
of `2(1 - cos θ_p(z))` over the neighbour displacements `z`; for `L > 2` it equals
`4 Σ_j (1 - cos(2π p_j.val / L))`, so that `(2/β)/λ_p = 1/(β Σ_j 2(1 - cos(2π p_j/L)))`.

**Results.**
* `fssFICosMode_shift`, `fssFISinMode_shift`: `u(x+z) + u(x-z) = 2 cos θ_p(z) u(x)`.
* `fssFITorusBond_weakForm`: such translation eigenfunctions satisfy the weak eigen-equation
  of the oriented-bond Laplacian with eigenvalue `Σ_{z neighbour} 2(1 - c z)`.
* `fssFICosMode_weakForm`, `fssFISinMode_weakForm`: cosine and sine modes are weak
  eigenmodes with eigenvalue `fssFIEigenvalue p`.
* `fssFIEigenvalue_pos`: `λ_p > 0` for `p ≠ 0`.
* `fssFIEigenvalue_eq_of_two_lt`: the closed form of `λ_p` for `L > 2`.
* `fssTorusGibbs_cosModeSecondMoment_le`, `fssTorusGibbs_sinModeSecondMoment_le`: the real
  mode bounds `E[(Σ_x u_x σ_x^{k₀})²] ≤ (2/β)/λ_p Σ_x u_x²`.
* `fssTorusGibbs_fourierSecondMoment_le`: the complex form with right side
  `(2/β)/λ_p · |V|`.

**Proof sketch.** Additivity of `⟨p, ·⟩` and periodicity of `cos`, `sin` give
`cos θ(a + b) = cos(θ a + θ b)`, hence the shift identities. Writing the bond sum as
`Σ_z Σ_x` over neighbour displacements and summing by parts turns the weak form into
`Σ_x v_x (2u_x - u_{x+z} - u_{x-z})`. The second-moment bounds are the eigenmode bound of the
Gaussian-domination glue (`fssTorusGibbs_modeSecondMoment_le`). When a mode vanishes
identically (the sine mode when `2p = 0`) the bound holds with right side `0`.

**Not covered.** The two-point function `Ĝ(p)` as a function of the translation-invariant
correlation, odd `L`, the zero mode `p = 0`, unbounded spins, the thermodynamic limit,
the infrared sum rule and long-range order.

Catalogue: CP-18.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.CriticalPhenomena

variable {d L : ℕ}

/-- Inhomogeneous Gibbs integral, identical to `fssGDGibbsIntegral`. -/
noncomputable def fssFIGibbsIntegral {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) (h : V → Fin N → ℝ) : ℝ :=
  ∫ ω : V → S, Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y *
      ∑ k, ((σ (ω x) k - h x k) - (σ (ω y) k - h y k)) ^ 2) ∂(Measure.pi fun _ => μ₀)

open Classical in
/-- Nearest-neighbour coupling on `(ZMod L)^d`, identical to `fssGDTorusCoupling`. -/
noncomputable def fssFITorusCoupling {d L : ℕ} (β : ℝ) (x y : Fin d → ZMod L) : ℝ :=
  if ∃ i, y - x = Pi.single i 1 ∨ x - y = Pi.single i 1 then β else 0

/-- Normalised Gibbs measure, identical to `fssGDGibbsMeasure`. -/
noncomputable def fssFIGibbsMeasure {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) : Measure (V → S) :=
  (Measure.pi fun _ => μ₀).withDensity fun ω => ENNReal.ofReal
    (Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y * ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) /
      fssFIGibbsIntegral μ₀ σ J 0)

/-- Oriented nearest-neighbour bonds `(x, y)`, `y - x = ±e_i`, identical to `fssGDTorusBond`. -/
abbrev fssFITorusBond (d L : ℕ) : Type :=
  {p : (Fin d → ZMod L) × (Fin d → ZMod L) //
    ∃ i, p.2 - p.1 = Pi.single i 1 ∨ p.1 - p.2 = Pi.single i 1}

/-- The pairing `⟨p, x⟩ = Σ_j p_j x_j` in `ZMod L`. -/
def fssFIPairing (p x : Fin d → ZMod L) : ZMod L := ∑ j, p j * x j

/-- The angle `2π a.val / L` of a residue `a : ZMod L`. -/
noncomputable def fssFIAngle (a : ZMod L) : ℝ := 2 * Real.pi * (a.val : ℝ) / L

/-- Cosine Fourier mode `x ↦ cos(2π ⟨p, x⟩.val / L)`. -/
noncomputable def fssFICosMode (p : Fin d → ZMod L) (x : Fin d → ZMod L) : ℝ :=
  Real.cos (fssFIAngle (fssFIPairing p x))

/-- Sine Fourier mode `x ↦ sin(2π ⟨p, x⟩.val / L)`. -/
noncomputable def fssFISinMode (p : Fin d → ZMod L) (x : Fin d → ZMod L) : ℝ :=
  Real.sin (fssFIAngle (fssFIPairing p x))

open Classical in
/-- Eigenvalue of the oriented-bond Laplacian at momentum `p`: the sum of
`2(1 - cos θ_p(z))` over the neighbour displacements `z = ±e_i`. -/
noncomputable def fssFIEigenvalue [NeZero L] (p : Fin d → ZMod L) : ℝ :=
  ∑ z : Fin d → ZMod L, if ∃ i, z = Pi.single i 1 ∨ -z = Pi.single i 1 then
    2 * (1 - Real.cos (fssFIAngle (fssFIPairing p z))) else 0

/-- Shift identity of the cosine mode: `u(x+z) + u(x-z) = 2 cos θ_p(z) u(x)`. -/
theorem fssFICosMode_shift [NeZero L] (p x z : Fin d → ZMod L) :
    fssFICosMode p (x + z) + fssFICosMode p (x - z) =
      2 * Real.cos (fssFIAngle (fssFIPairing p z)) * fssFICosMode p x := by
  sorry

/-- Shift identity of the sine mode: `u(x+z) + u(x-z) = 2 cos θ_p(z) u(x)`. -/
theorem fssFISinMode_shift [NeZero L] (p x z : Fin d → ZMod L) :
    fssFISinMode p (x + z) + fssFISinMode p (x - z) =
      2 * Real.cos (fssFIAngle (fssFIPairing p z)) * fssFISinMode p x := by
  sorry

/-- A translation eigenfunction (`u(x+z) + u(x-z) = 2 c(z) u(x)`) satisfies the weak
eigen-equation of the oriented-bond Laplacian, with eigenvalue `Σ_{z = ±e_i} 2(1 - c z)`. -/
theorem fssFITorusBond_weakForm [NeZero L] (u : (Fin d → ZMod L) → ℝ)
    (c : (Fin d → ZMod L) → ℝ)
    (hShift : ∀ x z, u (x + z) + u (x - z) = 2 * c z * u x) (v : (Fin d → ZMod L) → ℝ) :
    (∑ e : fssFITorusBond d L, (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1)) =
      (∑ z : Fin d → ZMod L, if ∃ i, z = Pi.single i 1 ∨ -z = Pi.single i 1 then
        2 * (1 - c z) else 0) * ∑ x, u x * v x := by
  sorry


/-- The cosine mode is a weak eigenmode of the oriented-bond Laplacian with eigenvalue `λ_p`. -/
theorem fssFICosMode_weakForm [NeZero L] (p : Fin d → ZMod L) (v : (Fin d → ZMod L) → ℝ) :
    (∑ e : fssFITorusBond d L,
        (fssFICosMode p e.1.2 - fssFICosMode p e.1.1) * (v e.1.2 - v e.1.1)) =
      fssFIEigenvalue p * ∑ x, fssFICosMode p x * v x := by
  sorry

/-- The sine mode is a weak eigenmode of the oriented-bond Laplacian with eigenvalue `λ_p`. -/
theorem fssFISinMode_weakForm [NeZero L] (p : Fin d → ZMod L) (v : (Fin d → ZMod L) → ℝ) :
    (∑ e : fssFITorusBond d L,
        (fssFISinMode p e.1.2 - fssFISinMode p e.1.1) * (v e.1.2 - v e.1.1)) =
      fssFIEigenvalue p * ∑ x, fssFISinMode p x * v x := by
  sorry

/-- `λ_p > 0` for every nonzero momentum `p`. -/
theorem fssFIEigenvalue_pos [NeZero L] {p : Fin d → ZMod L} (hp : p ≠ 0) :
    0 < fssFIEigenvalue p := by
  sorry

/-- Closed form for `L > 2`: `λ_p = 4 Σ_j (1 - cos(2π p_j.val / L))`. -/
theorem fssFIEigenvalue_eq_of_two_lt [NeZero L] (hL : 2 < L) (p : Fin d → ZMod L) :
    fssFIEigenvalue p = 4 * ∑ j, (1 - Real.cos (2 * Real.pi * ((p j).val : ℝ) / L)) := by
  sorry


variable {N : ℕ}

/-- Infrared bound for the cosine mode:
`E[(Σ_x cos θ_p(x) σ_x^{k₀})²] ≤ (2/β)/λ_p Σ_x cos² θ_p(x)`. -/
theorem fssTorusGibbs_cosModeSecondMoment_le [NeZero L] (hEven : Even L)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 < β) (k₀ : Fin N) {p : Fin d → ZMod L} (hp : p ≠ 0) :
    (∫ ω, (∑ x, fssFICosMode p x * σ (ω x) k₀) ^ 2
        ∂(fssFIGibbsMeasure μ₀ σ (fssFITorusCoupling β))) ≤
      2 / β / fssFIEigenvalue p * ∑ x, fssFICosMode p x ^ 2 := by
  sorry

/-- Infrared bound for the sine mode:
`E[(Σ_x sin θ_p(x) σ_x^{k₀})²] ≤ (2/β)/λ_p Σ_x sin² θ_p(x)`. -/
theorem fssTorusGibbs_sinModeSecondMoment_le [NeZero L] (hEven : Even L)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 < β) (k₀ : Fin N) {p : Fin d → ZMod L} (hp : p ≠ 0) :
    (∫ ω, (∑ x, fssFISinMode p x * σ (ω x) k₀) ^ 2
        ∂(fssFIGibbsMeasure μ₀ σ (fssFITorusCoupling β))) ≤
      2 / β / fssFIEigenvalue p * ∑ x, fssFISinMode p x ^ 2 := by
  sorry

/-- Fourier-space infrared bound:
`E|Σ_x e^{iθ_p(x)} σ_x^{k₀}|² ≤ (2/β)/λ_p · |V|` for `p ≠ 0`. -/
theorem fssTorusGibbs_fourierSecondMoment_le [NeZero L] (hEven : Even L)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 < β) (k₀ : Fin N) {p : Fin d → ZMod L} (hp : p ≠ 0) :
    (∫ ω, ‖∑ x, Complex.exp (↑(fssFIAngle (fssFIPairing p x)) * Complex.I) *
        (σ (ω x) k₀ : ℂ)‖ ^ 2 ∂(fssFIGibbsMeasure μ₀ σ (fssFITorusCoupling β))) ≤
      2 / β / fssFIEigenvalue p * Fintype.card (Fin d → ZMod L) := by
  sorry

end Coelestis.CriticalPhenomena
