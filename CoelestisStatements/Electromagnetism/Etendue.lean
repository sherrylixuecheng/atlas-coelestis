import ClassicalMechanics.LiouvilleFlow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Dynamics.Flow.Variational

/-!
# EL-29 · Conservation of étendue in geometrical optics

**Theory.** In positive-index ray optics the state of a ray crossing a plane `z = const` is its transverse position
`(x, y)` and its optical direction cosines `(p, q) = (n cos α, n cos β)`. With `z` as evolution
parameter the rays obey Hamilton's equations for the optical Hamiltonian
`H(x, y, p, q; z) = −√(n(x, y, z)² − p² − q²)`, i.e. `d(x, y)/dz = (p, q)/c`,
`d(p, q)/dz = n ∇⊥n / c` with `c = √(n² − p² − q²) = n cos γ`. By Liouville's theorem the ray map
from one plane to another preserves the phase-space volume `dx dy dp dq` (the étendue). Since
`dp dq = n² du dv` for geometric direction cosines `(u, v) = (cos α, cos β)`, this is the invariance
of `∫ n² dx dy du dv`. On planes normal to `z`, this is the standard `n² cos γ dA dΩ` étendue:
for forward directions, `cos γ dΩ = du dv`, where `γ` is the angle to the plane normal. The
concentration result below applies to this smooth ray-flow model: for constant positive entrance
index `nᵢₙ`, a cone half-angle `θ ∈ [0, π/2]`, and a positive exit-index bound `nₒᵤₜ`, it gives
`|Aᵢₙ| (nᵢₙ sin θ)² ≤ |Aₒᵤₜ| nₒᵤₜ²`.

**Setting and assumptions.** Lossless isotropic positive-index medium with refractive index
`n z : (Fin 2 → ℝ) → ℝ` (index on the plane at `z`), each slice `C²` (`hn`). Phase space
`RayPhase = ℝ² × ℝ²`; rays travel forward in `z`, `p² + q² < n²` (`rayDomain`), where `H` is
smooth. The ray field `rayField n z` is the
Hamiltonian field `(∂H/∂p, −∂H/∂x)` of `opticalHamiltonian n z` (`ClassicalMechanics.hamField`, from the
vendored lean-mechanics library). A `RayFlow` is the ray map `Φ z` from plane `0` to plane `z` on an
open set `U` of initial rays: it is assumed jointly `C²` in `(z, w)` (Mathlib has no theorem on smooth
dependence of ODE solutions on initial data), each ray solves the ray equations, `Φ 0 = id` on `U`,
and the index remains positive along every ray. Volumes are Lebesgue measure on `ℝ² × ℝ²`; volume statements
assume `Φ z` injective on the bundle (automatic for genuine ODE flows, but taken as hypothesis).
The geometric-direction-cosine change-of-variables results have a stronger positivity assumption:
`volume_toOptical_image` assumes `ν x > 0` for every transverse position, and
`RayFlow.etendue_geometric` assumes `n z x > 0` for every plane and position. This global assumption
makes the coordinate map injective; the phase-space volume results need only the positive index along
the rays encoded by `RayFlow`.
Lean erases physical units: lengths for `x, y, z`, dimensionless `n, p, q, u, v`. The solid angle
`dΩ` is dimensionless in SI; both `dx dy dp dq` and `n² cos γ dA dΩ` therefore carry area units.

**Results.** (1) `rayField_apply`: the explicit ray equations above. (2) `divergence_rayField`: the
ray field is divergence-free at every forward ray. (3) `etendue_hasDerivAt_det`: Liouville's formula
`∂_z det DΦ = (div X_z)(Φ) det DΦ` for a `z`-dependent field on an open set, and
`etendue_det_fderiv_eq_one`: unit Jacobian when the field is divergence-free along the motions.
(4) `RayFlow.det_fderiv_eq_one`, `RayFlow.volume_image`: the ray map has Jacobian determinant `1`
and preserves `dx dy dp dq`. (5) `volume_toOptical_image`, `RayFlow.etendue_geometric`: the
`n² dx dy du dv` form, under global positivity of the index on the coordinate domain. (6)
`volume_dirDisk`, `RayFlow.concentration_limit`: `|Aᵢₙ| (nᵢₙ sin θ)² ≤
|Aₒᵤₜ| nₒᵤₜ²` for constant entrance index `nᵢₙ > 0` on `Aᵢₙ`, half-angle `θ ∈ [0, π/2]`, and
a bundle filling `Aᵢₙ` within the cone `p² + q² < (nᵢₙ sin θ)²` and leaving through `Aₒᵤₜ` where
`0 ≤ n ≤ nₒᵤₜ` with `nₒᵤₜ > 0`.

**Proof sketch.** The variational equation `∂_z DΦ = DX_z(Φ) ∘ DΦ` follows from the symmetry of the
second derivative of the `C²` map `(z, w) ↦ Φ z w` (the vendored autonomous argument, adapted to a
`z`-dependent field and an open domain); Jacobi's formula (vendored `fderiv_det_apply_comp`) gives
Liouville's formula. The Hamiltonian field of a Hamiltonian that is `C²` at a point has zero
divergence there (equality of mixed partials), and `H` is `C²` on `p² + q² < n²` since `√` is smooth
away from `0`. So `det DΦ` is constant in `z`, equal to `1` at `z = 0`; the change-of-variables
formula (`lintegral_abs_det_fderiv_eq_addHaar_image`) gives volume preservation. The map
`(x, u) ↦ (x, n(x) u)` has block-triangular derivative of determinant `n²`. For the concentration
limit, the exit bundle lies in `Aₒᵤₜ × {p² + q² < nₒᵤₜ²}` and the direction disc scales as
`|D(r)| = r² |D(1)|` with `0 < |D(1)| < ∞`.

**Not covered.** Existence, uniqueness and smoothness of the ray flow (assumed via `RayFlow`);
rays with `p² + q² ≥ n²` (grazing or backward rays, where the `z`-parametrisation fails) and
discontinuous index (refracting interfaces, mirrors: only smooth graded positive-index media are
treated); radiometry (radiance as a phase-space density and its
invariance `L/n²` along rays is not formalised; the radiance statement of the theory is only implicit
in volume conservation); the symplectic (not only volume-preserving) character of the ray map,
i.e. conservation of the 2-dimensional Lagrange étendue; wave-optical corrections.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.

Catalogue: EL-29.
-/

namespace Coelestis.Electromagnetism

open MeasureTheory Set Filter Topology Pointwise

noncomputable section

/-! ### Liouville's formula for a time-dependent flow on an open set -/

section TimeDependent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Formalization result · Derivative of the spatial flow derivative with respect to time. -/
theorem etendue_hasDerivAt_fderiv {F : ℝ × E → E} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F (univ ×ˢ U)) {X : ℝ → E → E}
    (hT : ∀ s w, w ∈ U → HasDerivAt (fun r => F (r, w)) (X s (F (s, w))) s) (t : ℝ) {z : E}
    (hz : z ∈ U) (hX : DifferentiableAt ℝ (X t) (F (t, z))) :
    HasDerivAt (fun s => fderiv ℝ (fun w => F (s, w)) z)
      ((fderiv ℝ (X t) (F (t, z))).comp (fderiv ℝ (fun w => F (t, w)) z)) t := by
  sorry

/-- **Liouville's formula for a time-dependent field**:
`∂ₜ det D_zF(t, z) = (div X t)(F(t, z)) · det D_zF(t, z)`. -/
theorem etendue_hasDerivAt_det {F : ℝ × E → E} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F (univ ×ˢ U)) {X : ℝ → E → E}
    (hT : ∀ s w, w ∈ U → HasDerivAt (fun r => F (r, w)) (X s (F (s, w))) s) (t : ℝ) {z : E}
    (hz : z ∈ U) (hX : DifferentiableAt ℝ (X t) (F (t, z))) :
    HasDerivAt (fun s => (fderiv ℝ (fun w => F (s, w)) z).det)
      (ClassicalMechanics.divergence (X t) (F (t, z)) *
        (fderiv ℝ (fun w => F (t, w)) z).det) t := by
  sorry

/-- For a time-dependent field that is **divergence-free along the motions**, the Jacobian
determinant of the time-`t` map is identically `1` on `U`. -/
theorem etendue_det_fderiv_eq_one {F : ℝ × E → E} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F (univ ×ˢ U)) {X : ℝ → E → E}
    (hT : ∀ s w, w ∈ U → HasDerivAt (fun r => F (r, w)) (X s (F (s, w))) s)
    (hF0 : ∀ w, w ∈ U → F (0, w) = w)
    (hX : ∀ s w, w ∈ U → DifferentiableAt ℝ (X s) (F (s, w)))
    (hdiv : ∀ s w, w ∈ U → ClassicalMechanics.divergence (X s) (F (s, w)) = 0)
    (t : ℝ) {z : E} (hz : z ∈ U) : (fderiv ℝ (fun w => F (t, w)) z).det = 1 := by
  sorry

end TimeDependent

/-! ### Ray optics -/

section LocalHamiltonian

open ClassicalMechanics

variable {m : ℕ} {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)}

/-- Proof auxiliary · Differentiability of the Hamiltonian vector field at a smooth point. -/
theorem etendue_differentiableAt_hamField (hH : ContDiffAt ℝ 2 H z) :
    DifferentiableAt ℝ (hamField H) z := by
  sorry

/-- Proof auxiliary · Cancellation in the trace of the Hamiltonian derivative. -/
theorem etendue_hamDiv_eq_zero (hH : ContDiffAt ℝ 2 H z) : hamDiv H z = 0 := by
  sorry

/-- A smooth local Hamiltonian field has zero divergence. -/
theorem etendue_divergence_hamField (hH : ContDiffAt ℝ 2 H z) :
    divergence (hamField H) z = 0 := by
  sorry

end LocalHamiltonian

/-- Ray phase space at a plane `z = const`: transverse position `(x, y)` and optical direction
cosines `(p, q) = (n cos α, n cos β)`. -/
abbrev RayPhase := (Fin 2 → ℝ) × (Fin 2 → ℝ)

/-- `p² + q²` for a pair of direction cosines. -/
def dirSq (u : Fin 2 → ℝ) : ℝ := u 0 ^ 2 + u 1 ^ 2

/-- The optical Hamiltonian `H(x, y, p, q; z) = −√(n(x, y, z)² − p² − q²)`, with the axial
coordinate `z` as evolution parameter; `n z x` is the refractive index at `(x, z)`. -/
def opticalHamiltonian (n : ℝ → (Fin 2 → ℝ) → ℝ) (z : ℝ) (w : RayPhase) : ℝ :=
  -Real.sqrt (n z w.1 ^ 2 - dirSq w.2)

/-- Rays travelling forward in `z`: `p² + q² < n²`. -/
def rayDomain (n : ℝ → (Fin 2 → ℝ) → ℝ) (z : ℝ) : Set RayPhase :=
  {w | dirSq w.2 < n z w.1 ^ 2}

/-- The ray equations `d(x, y)/dz = ∂H/∂(p, q)`, `d(p, q)/dz = −∂H/∂(x, y)` as a vector field. -/
def rayField (n : ℝ → (Fin 2 → ℝ) → ℝ) (z : ℝ) : RayPhase → RayPhase :=
  ClassicalMechanics.hamField (opticalHamiltonian n z)

/-- A positive-index ray flow: `Φ z w` is the phase-space point at plane `z` of the ray that is `w` at plane `0`,
for initial data in an open set `U` of forward rays. The flow is assumed `C²` jointly in `(z, w)`;
Mathlib does not provide the smooth dependence of ODE solutions on initial data. -/
structure RayFlow (n : ℝ → (Fin 2 → ℝ) → ℝ) where
  /-- The ray map from plane `0` to plane `z`. -/
  Φ : ℝ → RayPhase → RayPhase
  /-- The open set of initial rays. -/
  U : Set RayPhase
  isOpen_U : IsOpen U
  /-- Joint `C²` regularity in `z` and the initial ray. -/
  contDiffOn : ContDiffOn ℝ 2 (fun s : ℝ × RayPhase => Φ s.1 s.2) (univ ×ˢ U)
  /-- Each ray solves the ray equations. -/
  hasDerivAt : ∀ z w, w ∈ U → HasDerivAt (fun s => Φ s w) (rayField n z (Φ z w)) z
  /-- `Φ 0 = id` on `U`. -/
  zero : ∀ w, w ∈ U → Φ 0 w = w
  /-- Rays stay forward-travelling: `p² + q² < n²` along each ray. -/
  mapsTo : ∀ z w, w ∈ U → Φ z w ∈ rayDomain n z
  /-- The conventional refractive index stays positive along each ray. -/
  index_pos : ∀ z w, w ∈ U → 0 < n z (Φ z w).1

theorem continuous_dirSq : Continuous dirSq := by
  sorry

theorem contDiff_dirSq : ContDiff ℝ 2 dirSq := by
  sorry

/-- Proof auxiliary · Local smoothness of the optical Hamiltonian. -/
theorem contDiffAt_opticalHamiltonian {n : ℝ → (Fin 2 → ℝ) → ℝ} (hn : ∀ z, ContDiff ℝ 2 (n z))
    {z : ℝ} {w : RayPhase} (hw : w ∈ rayDomain n z) :
    ContDiffAt ℝ 2 (opticalHamiltonian n z) w := by
  sorry

/-- **Liouville for rays**: the ray field is divergence-free at every forward ray. -/
theorem divergence_rayField {n : ℝ → (Fin 2 → ℝ) → ℝ} (hn : ∀ z, ContDiff ℝ 2 (n z))
    {z : ℝ} {w : RayPhase} (hw : w ∈ rayDomain n z) :
    ClassicalMechanics.divergence (rayField n z) w = 0 := by
  sorry

namespace RayFlow

variable {n : ℝ → (Fin 2 → ℝ) → ℝ} (φ : RayFlow n)

theorem differentiableAt (z : ℝ) {w : RayPhase} (hw : w ∈ φ.U) :
    DifferentiableAt ℝ (φ.Φ z) w := by
  sorry

/-- **The ray map has unit Jacobian determinant**. -/
theorem det_fderiv_eq_one (hn : ∀ z, ContDiff ℝ 2 (n z)) (z : ℝ) {w : RayPhase} (hw : w ∈ φ.U) :
    (fderiv ℝ (φ.Φ z) w).det = 1 := by
  sorry

/-- **Conservation of étendue**: the ray map preserves the phase-space volume
`dx dy dp dq` of every measurable ray bundle on which it is injective. -/
theorem volume_image (hn : ∀ z, ContDiff ℝ 2 (n z)) (z : ℝ) {A : Set RayPhase}
    (hA : MeasurableSet A) (hAU : A ⊆ φ.U) (hinj : InjOn (φ.Φ z) A) :
    volume (φ.Φ z '' A) = volume A := by
  sorry

end RayFlow

/-! ### The ray equations in explicit form -/

/-- Formalization result · A line derivative agrees with the directional Fréchet derivative. -/
theorem etendue_fderiv_apply_of_line {f : RayPhase → ℝ} {w v : RayPhase}
    (hf : DifferentiableAt ℝ f w) {d : ℝ} (h : HasDerivAt (fun t : ℝ => f (w + t • v)) d 0) :
    fderiv ℝ f w v = d := by
  sorry

/-- **The ray equations.** At a forward ray, with `c = √(n² − p² − q²)` (`= n cos γ`, `γ` the angle
to the axis), the ray field is `d(x, y)/dz = (p, q)/c` and
`d(p, q)/dz = n (∂n/∂x, ∂n/∂y)/c`. -/
theorem rayField_apply {n : ℝ → (Fin 2 → ℝ) → ℝ} {z : ℝ} {w : RayPhase}
    (hn : ∀ z, ContDiff ℝ 2 (n z)) (hw : w ∈ rayDomain n z) :
    rayField n z w =
      (fun i => w.2 i / Real.sqrt (n z w.1 ^ 2 - dirSq w.2),
        fun i => n z w.1 * fderiv ℝ (n z) w.1 (Pi.single i 1) /
          Real.sqrt (n z w.1 ^ 2 - dirSq w.2)) := by
  sorry

/-! ### The concentration limit -/

/-- The open disc `p² + q² < r²` of direction cosines. -/
def dirDisk (r : ℝ) : Set (Fin 2 → ℝ) := {u | dirSq u < r ^ 2}

/-- Proof auxiliary · The direction disk is open. -/
theorem isOpen_dirDisk (r : ℝ) : IsOpen (dirDisk r) := by
  sorry

/-- Scaling of the direction-cosine disc: `|D(r)| = r² |D(1)|`. -/
theorem volume_dirDisk (r : ℝ) :
    volume (dirDisk r) = ENNReal.ofReal (r ^ 2) * volume (dirDisk 1) := by
  sorry

/-- Proof auxiliary · The unit direction disk has positive volume. -/
theorem volume_dirDisk_one_pos : 0 < volume (dirDisk 1) := by
  sorry

/-- Proof auxiliary · The unit direction disk has finite volume. -/
theorem volume_dirDisk_one_lt_top : volume (dirDisk 1) < ⊤ := by
  sorry

namespace RayFlow

variable {n : ℝ → (Fin 2 → ℝ) → ℝ} (φ : RayFlow n)

/-- **The concentration limit.** Let `nᵢₙ > 0` be constant on the entrance aperture at plane `0`,
`0 ≤ θ ≤ π/2` the cone half-angle, and `nₒᵤₜ > 0` an upper bound on the index over the exit
aperture. A bundle filling `Aᵢₙ` with all directions inside the cone
`p² + q² < (nᵢₙ sin θ)²` and leaving through `Aₒᵤₜ` satisfies
`|Aᵢₙ| (nᵢₙ sin θ)² ≤ |Aₒᵤₜ| nₒᵤₜ²`. -/
theorem concentration_limit (hn : ∀ z, ContDiff ℝ 2 (n z)) (z : ℝ) {Ain Aout : Set (Fin 2 → ℝ)}
    {nIn nOut θ : ℝ} (_hNIn : 0 < nIn) (_hIndexIn : ∀ x ∈ Ain, n 0 x = nIn)
    (_hThetaNonneg : 0 ≤ θ) (_hThetaLePiOverTwo : θ ≤ Real.pi / 2) (hNOut : 0 < nOut)
    (hAin : MeasurableSet Ain)
    (hAU : Ain ×ˢ dirDisk (nIn * Real.sin θ) ⊆ φ.U)
    (hinj : InjOn (φ.Φ z) (Ain ×ˢ dirDisk (nIn * Real.sin θ)))
    (hExit : ∀ w ∈ Ain ×ˢ dirDisk (nIn * Real.sin θ), (φ.Φ z w).1 ∈ Aout)
    (hIndexOut : ∀ x ∈ Aout, 0 ≤ n z x ∧ n z x ≤ nOut) :
    volume Ain * ENNReal.ofReal ((nIn * Real.sin θ) ^ 2) ≤
      volume Aout * ENNReal.ofReal (nOut ^ 2) := by
  sorry

end RayFlow

/-! ### The `n² dx dy dp dq` form -/

/-- Formalization result · Determinant of the product-coordinate derivative block. -/
theorem etendue_det_prod_fst {M M' : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    [AddCommGroup M'] [Module ℝ M'] [FiniteDimensional ℝ M'] (c : M →ₗ[ℝ] M') (s : ℝ) :
    (LinearMap.prod (LinearMap.fst ℝ M M')
      (c ∘ₗ LinearMap.fst ℝ M M' + s • LinearMap.snd ℝ M M')).det = s ^ Module.finrank ℝ M' := by
  sorry

/-- Passage from geometric direction cosines `(u, v) = (cos α, cos β)` to optical direction cosines
`(p, q) = ν(x, y) (u, v)` in a plane where the index is `ν`. -/
def toOptical (ν : (Fin 2 → ℝ) → ℝ) (w : RayPhase) : RayPhase := (w.1, ν w.1 • w.2)

/-- Proof auxiliary · The optical direction map is injective on the direction disk. -/
theorem injective_toOptical {ν : (Fin 2 → ℝ) → ℝ} (hpos : ∀ x, 0 < ν x) :
    Function.Injective (toOptical ν) := by
  sorry

/-- Proof auxiliary · Continuity of the optical direction map on the direction disk. -/
theorem continuous_toOptical {ν : (Fin 2 → ℝ) → ℝ} (hν : Continuous ν) :
    Continuous (toOptical ν) := by
  sorry

/-- **Étendue in geometric direction cosines.** The theorem assumes global positivity
`ν x > 0` for every transverse position. The canonical volume `dx dy dp dq` of the optical
image of a measurable set `S` of rays in geometric coordinates is `∫_S n² dx dy du dv`. -/
theorem volume_toOptical_image {ν : (Fin 2 → ℝ) → ℝ} (hν : Differentiable ℝ ν)
    (hpos : ∀ x, 0 < ν x) {S : Set RayPhase} (hS : MeasurableSet S) :
    volume (toOptical ν '' S) = ∫⁻ w in S, ENNReal.ofReal (ν w.1 ^ 2) := by
  sorry

namespace RayFlow

variable {n : ℝ → (Fin 2 → ℝ) → ℝ} (φ : RayFlow n)

/-- **Conservation of étendue, `n² dx dy du dv` form.** If a bundle of rays is described in
geometric direction cosines by `S₀` at plane `0` and by `S` at plane `z` (that is, the optical image
of `S` is the ray-map image of the optical image of `S₀`), then
`∫_S n(z)² dx dy du dv = ∫_{S₀} n(0)² dx dy du dv`. -/
theorem etendue_geometric (hn : ∀ z, ContDiff ℝ 2 (n z)) (hnpos : ∀ z x, 0 < n z x) (z : ℝ)
    {S₀ S : Set RayPhase} (hS₀ : MeasurableSet S₀) (hS : MeasurableSet S)
    (hU : toOptical (n 0) '' S₀ ⊆ φ.U) (hinj : InjOn (φ.Φ z) (toOptical (n 0) '' S₀))
    (hBundle : toOptical (n z) '' S = φ.Φ z '' (toOptical (n 0) '' S₀)) :
    ∫⁻ w in S, ENNReal.ofReal (n z w.1 ^ 2) = ∫⁻ w in S₀, ENNReal.ofReal (n 0 w.1 ^ 2) := by
  sorry

end RayFlow


-- ==== appended: R-LEDGER-C (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ### The ray flow from the ODE flow

The ray map is constructed instead of assumed. Let `v : ℝ → RayPhase → RayPhase` be a
`z`-dependent field that is jointly `C²` and whose suspension `(z, w) ↦ (1, v z w)` is globally
Lipschitz (for a ray field of a `C³` index this is the ray field cut off outside a neighbourhood of
the bundle). Its global evolution `TauCeti.timeDependentFlow v hv 0 z` from plane `0` to plane `z`
exists, is jointly `C²` and solves `w' = v z w` (vendored Tau Ceti, smooth dependence on initial
data). If `v` equals the ray field on a set `D` of forward rays with positive index, and the
rays starting in an open set `U` stay in `D`, then this evolution is a `RayFlow`; conversely
every `RayFlow` whose rays stay in `D` is this evolution, so it is injective on `U`, and
conservation of étendue holds with no injectivity hypothesis. Staying in `D` is the no-grazing
assumption: rays that turn back (`p² + q² → n²`) leave the `z`-parametrised description. -/

section OdeRayFlow

open scoped NNReal

variable {n : ℝ → (Fin 2 → ℝ) → ℝ} {v : ℝ → RayPhase → RayPhase} {K : ℝ≥0}
  (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))

include hv in
/-- The global evolution of a jointly `C²` field is jointly `C²` in `(z, w)`. -/
theorem contDiff_odeRayMap (hvs : ContDiff ℝ 2 fun p : ℝ × RayPhase => v p.1 p.2) :
    ContDiff ℝ 2 fun s : ℝ × RayPhase => TauCeti.timeDependentFlow v hv 0 s.1 s.2 := by
  sorry

include hv in
/-- **The ray flow from the ODE flow.** If the jointly `C²` field `v`, with globally Lipschitz
suspension, equals the ray field on a set `D` of forward rays with positive index, and every ray
of its evolution starting in the open set `U` stays in `D`, then the evolution from plane `0` is a
`RayFlow` on `U`. -/
theorem exists_rayFlow_of_odeFlow (hvs : ContDiff ℝ 2 fun p : ℝ × RayPhase => v p.1 p.2)
    {U : Set RayPhase} (hU : IsOpen U) {D : Set (ℝ × RayPhase)}
    (hagree : ∀ z w, (z, w) ∈ D → v z w = rayField n z w)
    (hfwd : ∀ z w, (z, w) ∈ D → w ∈ rayDomain n z ∧ 0 < n z w.1)
    (hstay : ∀ z w, w ∈ U → (z, TauCeti.timeDependentFlow v hv 0 z w) ∈ D) :
    ∃ φ : RayFlow n, φ.U = U ∧ ∀ z w, φ.Φ z w = TauCeti.timeDependentFlow v hv 0 z w := by
  sorry

include hv in
/-- **Uniqueness.** A ray flow whose rays stay in a set `D` on which `v` is the ray field is the
evolution of `v` from plane `0`. -/
theorem RayFlow.eq_odeFlow (φ : RayFlow n) {D : Set (ℝ × RayPhase)}
    (hagree : ∀ z w, (z, w) ∈ D → v z w = rayField n z w)
    (hin : ∀ z w, w ∈ φ.U → (z, φ.Φ z w) ∈ D) (z : ℝ) {w : RayPhase} (hw : w ∈ φ.U) :
    φ.Φ z w = TauCeti.timeDependentFlow v hv 0 z w := by
  sorry

include hv in
/-- A ray flow whose rays stay where `v` is the ray field is injective on its initial rays. -/
theorem RayFlow.injOn_of_odeFlow (φ : RayFlow n) {D : Set (ℝ × RayPhase)}
    (hagree : ∀ z w, (z, w) ∈ D → v z w = rayField n z w)
    (hin : ∀ z w, w ∈ φ.U → (z, φ.Φ z w) ∈ D) (z : ℝ) : InjOn (φ.Φ z) φ.U := by
  sorry

include hv in
/-- **Conservation of étendue for the ODE ray flow**: under the hypotheses of
`exists_rayFlow_of_odeFlow` and for a `C²` index, the evolution from plane `0` to plane `z`
preserves the phase-space volume `dx dy dp dq` of every measurable bundle of initial rays in `U`.
No injectivity hypothesis is needed. -/
theorem odeRayMap_volume_image (hn : ∀ z, ContDiff ℝ 2 (n z))
    (hvs : ContDiff ℝ 2 fun p : ℝ × RayPhase => v p.1 p.2)
    {U : Set RayPhase} (hU : IsOpen U) {D : Set (ℝ × RayPhase)}
    (hagree : ∀ z w, (z, w) ∈ D → v z w = rayField n z w)
    (hfwd : ∀ z w, (z, w) ∈ D → w ∈ rayDomain n z ∧ 0 < n z w.1)
    (hstay : ∀ z w, w ∈ U → (z, TauCeti.timeDependentFlow v hv 0 z w) ∈ D)
    (z : ℝ) {A : Set RayPhase} (hA : MeasurableSet A) (hAU : A ⊆ U) :
    volume (TauCeti.timeDependentFlow v hv 0 z '' A) = volume A := by
  sorry

include hv in
/-- Under the hypotheses of `exists_rayFlow_of_odeFlow`, the evolution from plane `0` to plane `z`
has Jacobian determinant `1` at every initial ray in `U`. -/
theorem odeRayMap_det_fderiv_eq_one (hn : ∀ z, ContDiff ℝ 2 (n z))
    (hvs : ContDiff ℝ 2 fun p : ℝ × RayPhase => v p.1 p.2)
    {U : Set RayPhase} (hU : IsOpen U) {D : Set (ℝ × RayPhase)}
    (hagree : ∀ z w, (z, w) ∈ D → v z w = rayField n z w)
    (hfwd : ∀ z w, (z, w) ∈ D → w ∈ rayDomain n z ∧ 0 < n z w.1)
    (hstay : ∀ z w, w ∈ U → (z, TauCeti.timeDependentFlow v hv 0 z w) ∈ D)
    (z : ℝ) {w : RayPhase} (hw : w ∈ U) :
    (fderiv ℝ (TauCeti.timeDependentFlow v hv 0 z) w).det = 1 := by
  sorry

end OdeRayFlow


-- ==== appended: R-EL29 (Claude Opus 5.5 medium, 2026-12-26) ====

/-! ### The ray flow of a `C³` index

The field `v` of `exists_rayFlow_of_odeFlow` is now built from the index. For an index `n(z, x)`
that is jointly `C³`, the ray field is jointly `C²` at every forward ray (`contDiffAt_rayField`).
Multiply it by a `C²` cut-off `χ` whose closed support lies in the forward region
`{p² + q² < n², n > 0}`: the product, extended by `0`, is jointly `C²` on all of `ℝ × RayPhase`.
Two hypotheses remain, because `RayFlow` describes rays for every `z ∈ ℝ`:

* **global Lipschitz bound** (`hlip`): the cut-off field `χ • rayField` is globally Lipschitz. A
  compactly supported `χ` gives this automatically, but then no ray can stay where `χ = 1` for
  every `z`; so the bound is a hypothesis;
* **global rays** (`hray`): every ray from `U` exists for every `z` and stays in a set `D` on
  which `χ = 1` (no grazing, no turning back, no escape from the controlled region).

Under these, the ray map is the ODE evolution of the cut-off field, it follows the given rays,
and it conserves étendue with no injectivity hypothesis. -/

section IndexRayFlow

open scoped NNReal

variable {n : ℝ → (Fin 2 → ℝ) → ℝ}

/-- For a jointly `C³` index the ray field is jointly `C²` in `(z, w)` at every forward ray. -/
theorem contDiffAt_rayField (hn3 : ContDiff ℝ 3 fun p : ℝ × (Fin 2 → ℝ) => n p.1 p.2)
    {p : ℝ × RayPhase} (hp : p.2 ∈ rayDomain n p.1) :
    ContDiffAt ℝ 2 (fun q : ℝ × RayPhase => rayField n q.1 q.2) p := by
  sorry

/-- The cut-off ray field `χ • rayField`, extended by `0` outside the closed support of `χ`, is
jointly `C²` when the index is jointly `C³` and `χ` is `C²` with closed support in the forward
region. -/
theorem contDiff_cutoffRayField (hn3 : ContDiff ℝ 3 fun p : ℝ × (Fin 2 → ℝ) => n p.1 p.2)
    {χ : ℝ × RayPhase → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hχsupp : ∀ p ∈ tsupport χ, p.2 ∈ rayDomain n p.1) :
    ContDiff ℝ 2 fun p : ℝ × RayPhase => χ p • rayField n p.1 p.2 := by
  sorry

/-- **The ray flow of a `C³` index.** Let the index be jointly `C³`, let `χ` be a `C²` cut-off
whose closed support consists of forward rays with positive index, let the cut-off field
`χ • rayField` be globally Lipschitz, and let every ray from the open set `U` exist for every `z`
and stay in a set `D` on which `χ = 1`. Then there is a `RayFlow` on `U`; its ray map follows
every such ray, and it preserves the phase-space volume `dx dy dp dq` of every measurable bundle
in `U` (étendue), with no injectivity hypothesis. -/
theorem exists_rayFlow_of_index (hn3 : ContDiff ℝ 3 fun p : ℝ × (Fin 2 → ℝ) => n p.1 p.2)
    {χ : ℝ × RayPhase → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hχsupp : ∀ p ∈ tsupport χ, p.2 ∈ rayDomain n p.1 ∧ 0 < n p.1 p.2.1)
    {K : ℝ≥0} (hlip : LipschitzWith K fun p : ℝ × RayPhase => χ p • rayField n p.1 p.2)
    {U : Set RayPhase} (hU : IsOpen U) {D : Set (ℝ × RayPhase)} (hD : ∀ p ∈ D, χ p = 1)
    (hray : ∀ w ∈ U, ∃ γ : ℝ → RayPhase, γ 0 = w ∧
      ∀ z, (z, γ z) ∈ D ∧ HasDerivAt γ (rayField n z (γ z)) z) :
    ∃ φ : RayFlow n, φ.U = U ∧
      (∀ w ∈ U, ∀ γ : ℝ → RayPhase, γ 0 = w →
        (∀ z, (z, γ z) ∈ D ∧ HasDerivAt γ (rayField n z (γ z)) z) → ∀ z, φ.Φ z w = γ z) ∧
      ∀ z (A : Set RayPhase), MeasurableSet A → A ⊆ U → volume (φ.Φ z '' A) = volume A := by
  sorry

end IndexRayFlow

end

end Coelestis.Electromagnetism
