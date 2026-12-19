import ClassicalMechanics.LiouvilleFlow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Polish.Basic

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

Catalogue: EL-29.
-/

namespace Coelestis.Electromagnetism

open MeasureTheory Set Filter Topology Pointwise

noncomputable section

/-! ### Liouville's formula for a time-dependent flow on an open set -/

section TimeDependent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Variational equation for a time-dependent field.** If `F(t, z)` is `C²` on `ℝ × U` with `U`
open and every motion `t ↦ F(t, w)`, `w ∈ U`, is an integral curve of the time-dependent field
`X t`, then `∂ₜ D_zF(t, z) = D(X t)(F(t, z)) ∘ D_zF(t, z)`. -/
theorem etendue_hasDerivAt_fderiv {F : ℝ × E → E} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F (univ ×ˢ U)) {X : ℝ → E → E}
    (hT : ∀ s w, w ∈ U → HasDerivAt (fun r => F (r, w)) (X s (F (s, w))) s) (t : ℝ) {z : E}
    (hz : z ∈ U) (hX : DifferentiableAt ℝ (X t) (F (t, z))) :
    HasDerivAt (fun s => fderiv ℝ (fun w => F (s, w)) z)
      ((fderiv ℝ (X t) (F (t, z))).comp (fderiv ℝ (fun w => F (t, w)) z)) t := by
  have hFat : ∀ s w, w ∈ U → ContDiffAt ℝ 2 F (s, w) := fun s w hw =>
    hF.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ s, hw⟩)
  have hF1 : ∀ s w, w ∈ U → DifferentiableAt ℝ F (s, w) := fun s w hw =>
    (hFat s w hw).differentiableAt (by norm_num)
  have hD : DifferentiableAt ℝ (fderiv ℝ F) (t, z) :=
    ((hFat t z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hG : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (t, z)) (t, z) := hD.hasFDerivAt
  have hs := (hFat t z hz).isSymmSndFDerivAt (by simp)
  have hJ : ∀ s w, w ∈ U → HasFDerivAt (fun w => F (s, w))
      ((fderiv ℝ F (s, w)).comp (ContinuousLinearMap.inr ℝ ℝ E)) w := fun s w hw =>
    (hF1 s w hw).hasFDerivAt.comp w (hasFDerivAt_prodMk_right s w)
  have hc : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have hTime : ∀ w, w ∈ U → fderiv ℝ F (t, w) (1, 0) = X t (F (t, w)) := fun w hw =>
    ((hF1 t w hw).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))).unique (hT t w hw)
  have h1 : HasDerivAt (fun s => (fderiv ℝ F (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      ((fderiv ℝ (fderiv ℝ F) (t, z) (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) t := by
    have hA : HasDerivAt (fun s => fderiv ℝ F (s, z)) (fderiv ℝ (fderiv ℝ F) (t, z) (1, 0)) t :=
      hG.comp_hasDerivAt t hc
    have h := hA.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ E))
    rw [ContinuousLinearMap.comp_zero, add_zero] at h
    exact h
  have e1 : (fun s => fderiv ℝ (fun w => F (s, w)) z) =
      fun s => (fderiv ℝ F (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    funext fun s => (hJ s z hz).fderiv
  rw [e1]
  convert h1 using 1
  have h3 : HasFDerivAt (fun w => fderiv ℝ F (t, w) (1, 0))
      (((fderiv ℝ (fderiv ℝ F) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)).flip (1, 0)) z := by
    have h := (hG.comp z (hasFDerivAt_prodMk_right t z)).clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : E)) z)
    rw [ContinuousLinearMap.comp_zero, zero_add] at h
    exact h
  have e3 : (fun w => fderiv ℝ F (t, w) (1, 0)) =ᶠ[𝓝 z] fun w => X t (F (t, w)) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) hTime
  have h3' := h3.congr_of_eventuallyEq e3.symm
  have h4 := hX.hasFDerivAt.comp z (hJ t z hz)
  rw [(hJ t z hz).fderiv, h4.unique h3']
  ext v
  simp [hs (1, 0) (0, v)]

/-- **Liouville's formula for a time-dependent field**:
`∂ₜ det D_zF(t, z) = (div X t)(F(t, z)) · det D_zF(t, z)`. -/
theorem etendue_hasDerivAt_det {F : ℝ × E → E} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F (univ ×ˢ U)) {X : ℝ → E → E}
    (hT : ∀ s w, w ∈ U → HasDerivAt (fun r => F (r, w)) (X s (F (s, w))) s) (t : ℝ) {z : E}
    (hz : z ∈ U) (hX : DifferentiableAt ℝ (X t) (F (t, z))) :
    HasDerivAt (fun s => (fderiv ℝ (fun w => F (s, w)) z).det)
      (ClassicalMechanics.divergence (X t) (F (t, z)) *
        (fderiv ℝ (fun w => F (t, w)) z).det) t := by
  have h := (ClassicalMechanics.hasFDerivAt_clm_det (fderiv ℝ (fun w => F (t, w)) z)).comp_hasDerivAt
    t (etendue_hasDerivAt_fderiv hU hF hT t hz hX)
  rw [ClassicalMechanics.fderiv_det_apply_comp] at h
  exact h

/-- For a time-dependent field that is **divergence-free along the motions**, the Jacobian
determinant of the time-`t` map is identically `1` on `U`. -/
theorem etendue_det_fderiv_eq_one {F : ℝ × E → E} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F (univ ×ˢ U)) {X : ℝ → E → E}
    (hT : ∀ s w, w ∈ U → HasDerivAt (fun r => F (r, w)) (X s (F (s, w))) s)
    (hF0 : ∀ w, w ∈ U → F (0, w) = w)
    (hX : ∀ s w, w ∈ U → DifferentiableAt ℝ (X s) (F (s, w)))
    (hdiv : ∀ s w, w ∈ U → ClassicalMechanics.divergence (X s) (F (s, w)) = 0)
    (t : ℝ) {z : E} (hz : z ∈ U) : (fderiv ℝ (fun w => F (t, w)) z).det = 1 := by
  have hd : ∀ s, HasDerivAt (fun s => (fderiv ℝ (fun w => F (s, w)) z).det) 0 s := fun s => by
    simpa [hdiv s z hz] using etendue_hasDerivAt_det hU hF hT s hz (hX s z hz)
  have h0 : (fun w => F (0, w)) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (hU.mem_nhds hz) hF0
  rw [is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0,
    h0.fderiv_eq, fderiv_id]
  simp [ContinuousLinearMap.det]

end TimeDependent

/-! ### Local divergence of a Hamiltonian field -/

section LocalHamiltonian

open ClassicalMechanics

variable {m : ℕ} {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)}

/-- The Hamiltonian field of a Hamiltonian that is `C²` near `z` is differentiable at `z`. -/
theorem etendue_differentiableAt_hamField (hH : ContDiffAt ℝ 2 H z) :
    DifferentiableAt ℝ (hamField H) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ H) z :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine DifferentiableAt.prodMk (differentiableAt_pi.2 fun i => ?_)
    (differentiableAt_pi.2 fun i => ?_)
  · exact hD.clm_apply (differentiableAt_const _)
  · exact (hD.clm_apply (differentiableAt_const _)).neg

/-- The infinitesimal Liouville identity at a point where `H` is `C²`. -/
theorem etendue_hamDiv_eq_zero (hH : ContDiffAt ℝ 2 H z) : hamDiv H z = 0 := by
  have hD : DifferentiableAt ℝ (fderiv ℝ H) z :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have key : ∀ u w, fderiv ℝ (fun y => fderiv ℝ H y w) z u = fderiv ℝ (fderiv ℝ H) z u w :=
    fun u w => by
      have h := hD.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
      rw [h.fderiv]
      simp
  have hs := hH.isSymmSndFDerivAt (by simp)
  refine Finset.sum_eq_zero fun i _ => ?_
  change fderiv ℝ (fun y => fderiv ℝ H y (0, Pi.single i 1)) z (Pi.single i 1, 0) -
    fderiv ℝ (fun y => fderiv ℝ H y (Pi.single i 1, 0)) z (0, Pi.single i 1) = 0
  rw [key, key, hs]
  ring

/-- A Hamiltonian field is divergence-free at every point where the Hamiltonian is `C²`. -/
theorem etendue_divergence_hamField (hH : ContDiffAt ℝ 2 H z) :
    divergence (hamField H) z = 0 := by
  have hX := (etendue_differentiableAt_hamField hH).hasFDerivAt
  have hp : ∀ i v, (fderiv ℝ (hamField H) z v).1 i = fderiv ℝ (dp H i) z v := fun i v => by
    have h := ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin m → ℝ))).hasFDerivAt.comp z hX
    have h2 : fderiv ℝ (dp H i) z = ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin m → ℝ))).comp (fderiv ℝ (hamField H) z) :=
      h.fderiv
    rw [h2]
    rfl
  have hq : ∀ i v, (fderiv ℝ (hamField H) z v).2 i = -fderiv ℝ (dq H i) z v := fun i v => by
    have h := ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → ℝ))).hasFDerivAt.comp z hX
    have h2 : fderiv ℝ (fun y => -dq H i y) z = ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → ℝ))).comp (fderiv ℝ (hamField H) z) :=
      h.fderiv
    rw [fderiv_fun_neg] at h2
    rw [show -fderiv ℝ (dq H i) z v = (-fderiv ℝ (dq H i) z) v from rfl, h2]
    rfl
  rw [divergence, trace_prod_pi, ← etendue_hamDiv_eq_zero hH, hamDiv, Finset.sum_sub_distrib]
  simp only [hp, hq, Finset.sum_neg_distrib]
  ring

end LocalHamiltonian

/-! ### Ray optics -/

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
  unfold dirSq; fun_prop

theorem contDiff_dirSq : ContDiff ℝ 2 dirSq := by
  unfold dirSq; fun_prop

/-- The optical Hamiltonian is `C²` at every forward ray, for a `C²` index. -/
theorem contDiffAt_opticalHamiltonian {n : ℝ → (Fin 2 → ℝ) → ℝ} (hn : ∀ z, ContDiff ℝ 2 (n z))
    {z : ℝ} {w : RayPhase} (hw : w ∈ rayDomain n z) :
    ContDiffAt ℝ 2 (opticalHamiltonian n z) w := by
  have hg : ContDiffAt ℝ 2 (fun w : RayPhase => n z w.1 ^ 2 - dirSq w.2) w :=
    ((((hn z).comp contDiff_fst).pow 2).sub (contDiff_dirSq.comp contDiff_snd)).contDiffAt
  have hpos : n z w.1 ^ 2 - dirSq w.2 ≠ 0 := by
    have : dirSq w.2 < n z w.1 ^ 2 := hw
    linarith
  exact (hg.sqrt hpos).neg

/-- **Liouville for rays**: the ray field is divergence-free at every forward ray. -/
theorem divergence_rayField {n : ℝ → (Fin 2 → ℝ) → ℝ} (hn : ∀ z, ContDiff ℝ 2 (n z))
    {z : ℝ} {w : RayPhase} (hw : w ∈ rayDomain n z) :
    ClassicalMechanics.divergence (rayField n z) w = 0 :=
  etendue_divergence_hamField (contDiffAt_opticalHamiltonian hn hw)

namespace RayFlow

variable {n : ℝ → (Fin 2 → ℝ) → ℝ} (φ : RayFlow n)

/-- **The ray map has unit Jacobian determinant**. -/
theorem det_fderiv_eq_one (hn : ∀ z, ContDiff ℝ 2 (n z)) (z : ℝ) {w : RayPhase} (hw : w ∈ φ.U) :
    (fderiv ℝ (φ.Φ z) w).det = 1 :=
  etendue_det_fderiv_eq_one (F := fun s : ℝ × RayPhase => φ.Φ s.1 s.2) φ.isOpen_U φ.contDiffOn
    φ.hasDerivAt φ.zero
    (fun s w hw => etendue_differentiableAt_hamField
      (contDiffAt_opticalHamiltonian hn (φ.mapsTo s w hw)))
    (fun s w hw => divergence_rayField hn (φ.mapsTo s w hw)) z hw

theorem differentiableAt (z : ℝ) {w : RayPhase} (hw : w ∈ φ.U) :
    DifferentiableAt ℝ (φ.Φ z) w :=
  ((φ.contDiffOn.contDiffAt ((isOpen_univ.prod φ.isOpen_U).mem_nhds ⟨mem_univ z, hw⟩)
    ).differentiableAt (by norm_num)).comp w (hasFDerivAt_prodMk_right z w).differentiableAt

/-- **Conservation of étendue**: the ray map preserves the phase-space volume
`dx dy dp dq` of every measurable ray bundle on which it is injective. -/
theorem volume_image (hn : ∀ z, ContDiff ℝ 2 (n z)) (z : ℝ) {A : Set RayPhase}
    (hA : MeasurableSet A) (hAU : A ⊆ φ.U) (hinj : InjOn (φ.Φ z) A) :
    volume (φ.Φ z '' A) = volume A := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin 2 → ℝ))
    (volume : Measure (Fin 2 → ℝ))
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hA
    (fun x hx => (φ.differentiableAt z (hAU hx)).hasFDerivAt.hasFDerivWithinAt) hinj,
    setLIntegral_congr_fun hA (g := fun _ => 1)
      (fun x hx => by simp [φ.det_fderiv_eq_one hn z (hAU hx)])]
  simp

end RayFlow

/-! ### The ray equations in explicit form -/

theorem etendue_fderiv_apply_of_line {f : RayPhase → ℝ} {w v : RayPhase}
    (hf : DifferentiableAt ℝ f w) {d : ℝ} (h : HasDerivAt (fun t : ℝ => f (w + t • v)) d 0) :
    fderiv ℝ f w v = d := by
  have hl : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique h

/-- **The ray equations.** At a forward ray, with `c = √(n² − p² − q²)` (`= n cos γ`, `γ` the angle
to the axis), the ray field is `d(x, y)/dz = (p, q)/c` and
`d(p, q)/dz = n (∂n/∂x, ∂n/∂y)/c`. -/
theorem rayField_apply {n : ℝ → (Fin 2 → ℝ) → ℝ} {z : ℝ} {w : RayPhase}
    (hn : ∀ z, ContDiff ℝ 2 (n z)) (hw : w ∈ rayDomain n z) :
    rayField n z w =
      (fun i => w.2 i / Real.sqrt (n z w.1 ^ 2 - dirSq w.2),
        fun i => n z w.1 * fderiv ℝ (n z) w.1 (Pi.single i 1) /
          Real.sqrt (n z w.1 ^ 2 - dirSq w.2)) := by
  have hpos : n z w.1 ^ 2 - dirSq w.2 ≠ 0 := by
    have : dirSq w.2 < n z w.1 ^ 2 := hw
    linarith
  have hsq : Real.sqrt (n z w.1 ^ 2 - dirSq w.2) ≠ 0 := by
    rw [Real.sqrt_ne_zero']
    exact lt_of_le_of_ne (by linarith [show dirSq w.2 < n z w.1 ^ 2 from hw]) (Ne.symm hpos)
  have hd : DifferentiableAt ℝ (opticalHamiltonian n z) w :=
    (contDiffAt_opticalHamiltonian hn hw).differentiableAt (by norm_num)
  have hnd : ∀ x, DifferentiableAt ℝ (n z) x := fun x =>
    ((hn z).differentiable (by norm_num)) x
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · -- `∂H/∂pᵢ`
    change fderiv ℝ (opticalHamiltonian n z) w (0, Pi.single i 1) = _
    apply etendue_fderiv_apply_of_line hd
    have hline : ∀ t : ℝ, opticalHamiltonian n z (w + t • ((0 : Fin 2 → ℝ), Pi.single i 1)) =
        -Real.sqrt (n z w.1 ^ 2 - dirSq (w.2 + t • Pi.single i 1)) := fun t => by
      simp [opticalHamiltonian]
    simp only [hline]
    have hg : HasDerivAt (fun t : ℝ => n z w.1 ^ 2 - dirSq (w.2 + t • Pi.single i 1))
        (-(2 * w.2 i)) 0 := by
      fin_cases i
      · have h := ((((hasDerivAt_id (0 : ℝ)).const_add (w.2 0)).pow 2).add_const
          (w.2 1 ^ 2)).const_sub (n z w.1 ^ 2)
        convert h using 1
        · funext t; simp [dirSq]
        · simp
      · have h := ((((hasDerivAt_id (0 : ℝ)).const_add (w.2 1)).pow 2).const_add
          (w.2 0 ^ 2)).const_sub (n z w.1 ^ 2)
        convert h using 1
        · funext t; simp [dirSq]
        · simp
    have h := (hg.sqrt (by simpa using hpos)).neg
    convert h using 1
    simp only [zero_smul, add_zero]
    field_simp
  · -- `-∂H/∂xᵢ`
    change -fderiv ℝ (opticalHamiltonian n z) w (Pi.single i 1, 0) = _
    rw [etendue_fderiv_apply_of_line hd (d := -(2 * n z w.1 * fderiv ℝ (n z) w.1 (Pi.single i 1) /
      (2 * Real.sqrt (n z w.1 ^ 2 - dirSq w.2))))]
    · field_simp
    have hline : ∀ t : ℝ, opticalHamiltonian n z (w + t • (Pi.single i 1, (0 : Fin 2 → ℝ))) =
        -Real.sqrt (n z (w.1 + t • Pi.single i 1) ^ 2 - dirSq w.2) := fun t => by
      simp [opticalHamiltonian]
    simp only [hline]
    have hl : HasDerivAt (fun t : ℝ => w.1 + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add w.1
    have hnl : HasDerivAt (fun t : ℝ => n z (w.1 + t • Pi.single i 1))
        (fderiv ℝ (n z) w.1 (Pi.single i 1)) 0 :=
      (hnd _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have hg := (hnl.pow 2).sub_const (dirSq w.2)
    have h := (hg.sqrt (by simpa using hpos)).neg
    convert h using 1
    simp only [zero_smul, add_zero, Pi.pow_apply]
    norm_num

/-! ### The concentration limit -/

/-- The open disc `p² + q² < r²` of direction cosines. -/
def dirDisk (r : ℝ) : Set (Fin 2 → ℝ) := {u | dirSq u < r ^ 2}

theorem isOpen_dirDisk (r : ℝ) : IsOpen (dirDisk r) :=
  isOpen_lt continuous_dirSq continuous_const

/-- Scaling of the direction-cosine disc: `|D(r)| = r² |D(1)|`. -/
theorem volume_dirDisk (r : ℝ) :
    volume (dirDisk r) = ENNReal.ofReal (r ^ 2) * volume (dirDisk 1) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have : dirDisk 0 = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      have hu' : u 0 ^ 2 + u 1 ^ 2 < 0 ^ 2 := hu
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    simp [this]
  · have hset : dirDisk r = r • dirDisk 1 := by
      ext u
      rw [mem_smul_set_iff_inv_smul_mem₀ hr]
      show u 0 ^ 2 + u 1 ^ 2 < r ^ 2 ↔ (r⁻¹ • u) 0 ^ 2 + (r⁻¹ • u) 1 ^ 2 < 1 ^ 2
      simp only [Pi.smul_apply, smul_eq_mul, one_pow]
      have hr2 : 0 < r ^ 2 := by positivity
      rw [show (r⁻¹ * u 0) ^ 2 + (r⁻¹ * u 1) ^ 2 = (u 0 ^ 2 + u 1 ^ 2) / r ^ 2 by
        field_simp]
      rw [div_lt_one hr2]
    rw [hset, Measure.addHaar_smul, Module.finrank_fin_fun, abs_pow, sq_abs]

theorem volume_dirDisk_one_pos : 0 < volume (dirDisk 1) :=
  (isOpen_dirDisk 1).measure_pos volume ⟨0, by simp [dirDisk, dirSq]⟩

theorem volume_dirDisk_one_lt_top : volume (dirDisk 1) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono ?_) (measure_closedBall_lt_top (x := (0 : Fin 2 → ℝ))
    (r := 1))
  intro u hu
  have hu' : u 0 ^ 2 + u 1 ^ 2 < 1 := by simpa [dirDisk, dirSq] using hu
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp <;> constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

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
  set A := Ain ×ˢ dirDisk (nIn * Real.sin θ)
  have hA : MeasurableSet A := hAin.prod (isOpen_dirDisk _).measurableSet
  have hsub : φ.Φ z '' A ⊆ Aout ×ˢ dirDisk nOut := by
    rintro _ ⟨w, hw, rfl⟩
    have hx := hExit w hw
    refine ⟨hx, ?_⟩
    have hd : dirSq (φ.Φ z w).2 < n z (φ.Φ z w).1 ^ 2 := φ.mapsTo z w (hAU hw)
    obtain ⟨h0, h1⟩ := hIndexOut _ hx
    show dirSq (φ.Φ z w).2 < nOut ^ 2
    nlinarith
  have hle : volume A ≤ volume (Aout ×ˢ dirDisk nOut) := by
    rw [← φ.volume_image hn z hA hAU hinj]
    exact measure_mono hsub
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
    volume_dirDisk (nIn * Real.sin θ), volume_dirDisk nOut] at hle
  have h0 := volume_dirDisk_one_pos.ne'
  have hT := volume_dirDisk_one_lt_top.ne
  rw [← mul_assoc, ← mul_assoc] at hle
  exact (ENNReal.mul_le_mul_iff_left h0 hT).1 hle

end RayFlow

/-! ### The `n² dx dy dp dq` form -/

/-- A block lower-triangular endomorphism `(a, b) ↦ (a, c a + s b)` of `M × M'` has determinant
`s ^ dim M'`. -/
theorem etendue_det_prod_fst {M M' : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    [AddCommGroup M'] [Module ℝ M'] [FiniteDimensional ℝ M'] (c : M →ₗ[ℝ] M') (s : ℝ) :
    (LinearMap.prod (LinearMap.fst ℝ M M')
      (c ∘ₗ LinearMap.fst ℝ M M' + s • LinearMap.snd ℝ M M')).det = s ^ Module.finrank ℝ M' := by
  classical
  let b := Module.finBasis ℝ M
  let b' := Module.finBasis ℝ M'
  rw [← LinearMap.det_toMatrix (b.prod b')]
  have : LinearMap.toMatrix (b.prod b') (b.prod b')
      (LinearMap.prod (LinearMap.fst ℝ M M')
        (c ∘ₗ LinearMap.fst ℝ M M' + s • LinearMap.snd ℝ M M'))
      = Matrix.fromBlocks 1 0 (LinearMap.toMatrix b b' c) (s • 1) := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [this, Matrix.det_fromBlocks_zero₁₂]
  simp

/-- Passage from geometric direction cosines `(u, v) = (cos α, cos β)` to optical direction cosines
`(p, q) = ν(x, y) (u, v)` in a plane where the index is `ν`. -/
def toOptical (ν : (Fin 2 → ℝ) → ℝ) (w : RayPhase) : RayPhase := (w.1, ν w.1 • w.2)

theorem injective_toOptical {ν : (Fin 2 → ℝ) → ℝ} (hpos : ∀ x, 0 < ν x) :
    Function.Injective (toOptical ν) := by
  rintro ⟨x, u⟩ ⟨x', u'⟩ h
  simp only [toOptical, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  rw [smul_right_injective _ (hpos x).ne' h2]

theorem continuous_toOptical {ν : (Fin 2 → ℝ) → ℝ} (hν : Continuous ν) :
    Continuous (toOptical ν) := by
  unfold toOptical; fun_prop

/-- **Étendue in geometric direction cosines.** The canonical volume `dx dy dp dq` of the optical
image of a measurable set `S` of rays in geometric coordinates is `∫_S n² dx dy du dv`. -/
theorem volume_toOptical_image {ν : (Fin 2 → ℝ) → ℝ} (hν : Differentiable ℝ ν)
    (hpos : ∀ x, 0 < ν x) {S : Set RayPhase} (hS : MeasurableSet S) :
    volume (toOptical ν '' S) = ∫⁻ w in S, ENNReal.ofReal (ν w.1 ^ 2) := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin 2 → ℝ))
    (volume : Measure (Fin 2 → ℝ))
  let f' : RayPhase → RayPhase →L[ℝ] RayPhase := fun w =>
    (ContinuousLinearMap.fst ℝ _ _).prod
      (((fderiv ℝ ν w.1).smulRight w.2).comp (ContinuousLinearMap.fst ℝ _ _) +
        ν w.1 • ContinuousLinearMap.snd ℝ _ _)
  have hf' : ∀ w, HasFDerivAt (toOptical ν) (f' w) w := fun w => by
    have h := hasFDerivAt_fst.prodMk
      (((hν w.1).hasFDerivAt.comp w hasFDerivAt_fst).smul hasFDerivAt_snd)
    exact h.congr_fderiv (by ext v <;> simp [f', add_comm])
  have hdet : ∀ w, (f' w).det = ν w.1 ^ 2 := fun w => by
    have e : ((f' w : RayPhase →L[ℝ] RayPhase) : RayPhase →ₗ[ℝ] RayPhase) =
        LinearMap.prod (LinearMap.fst ℝ _ _)
          ((((fderiv ℝ ν w.1).smulRight w.2 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
            (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ∘ₗ LinearMap.fst ℝ _ _ +
            ν w.1 • LinearMap.snd ℝ _ _) := by
      ext v <;> simp [f']
    rw [ContinuousLinearMap.det, e, etendue_det_prod_fst, Module.finrank_fin_fun]
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS
    (fun w _ => (hf' w).hasFDerivWithinAt) (injective_toOptical hpos).injOn]
  refine setLIntegral_congr_fun hS fun w _ => ?_
  rw [hdet, abs_of_nonneg (sq_nonneg _)]

namespace RayFlow

variable {n : ℝ → (Fin 2 → ℝ) → ℝ} (φ : RayFlow n)

/-- **Conservation of étendue, `n² dx dy du dv` form.** Under the global positivity assumption
`n z x > 0` for every plane `z` and transverse position `x`, if a bundle of rays is described in
geometric direction cosines by `S₀` at plane `0` and by `S` at plane `z` (that is, the optical image
of `S` is the ray-map image of the optical image of `S₀`), then
`∫_S n(z)² dx dy du dv = ∫_{S₀} n(0)² dx dy du dv`. -/
theorem etendue_geometric (hn : ∀ z, ContDiff ℝ 2 (n z)) (hnpos : ∀ z x, 0 < n z x) (z : ℝ)
    {S₀ S : Set RayPhase} (hS₀ : MeasurableSet S₀) (hS : MeasurableSet S)
    (hU : toOptical (n 0) '' S₀ ⊆ φ.U) (hinj : InjOn (φ.Φ z) (toOptical (n 0) '' S₀))
    (hBundle : toOptical (n z) '' S = φ.Φ z '' (toOptical (n 0) '' S₀)) :
    ∫⁻ w in S, ENNReal.ofReal (n z w.1 ^ 2) = ∫⁻ w in S₀, ENNReal.ofReal (n 0 w.1 ^ 2) := by
  have hd : ∀ z, Differentiable ℝ (n z) := fun z => (hn z).differentiable (by norm_num)
  have hm : MeasurableSet (toOptical (n 0) '' S₀) :=
    hS₀.image_of_continuousOn_injOn (continuous_toOptical (hd 0).continuous).continuousOn
      (injective_toOptical (hnpos 0)).injOn
  rw [← volume_toOptical_image (hd z) (hnpos z) hS, hBundle, φ.volume_image hn z hm hU hinj,
    volume_toOptical_image (hd 0) (hnpos 0) hS₀]

end RayFlow

end

end Coelestis.Electromagnetism
