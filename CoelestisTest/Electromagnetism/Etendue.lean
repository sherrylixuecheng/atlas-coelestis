import Coelestis.Electromagnetism.Etendue
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Tests for EL-29 · Conservation of étendue in geometrical optics

1. **The hypotheses can hold together** (the statements are not vacuous): in a homogeneous medium
   of index `c > 0` the free-propagation map `Φ z (x, p) = (x + z p/√(c² − |p|²), p)` on the open set
   `|p|² < c²` is a `RayFlow`: it is smooth, solves the ray equations, starts at the identity and keeps
   rays forward-travelling. It is injective, so `volume_image` applies to every measurable set of
   forward rays; at `z = 0`, with `nᵢₙ = nₒᵤₜ = c` and `θ = π/2`, all hypotheses of
   `concentration_limit` hold.
2. **Known answers**:
   - in a homogeneous medium the ray field is `(p/√(c² − |p|²), 0)`: straight rays;
   - in the linear gradient `n(x, y) = 2 + x` a ray at the origin along the axis has
     `d(x, y)/dz = 0` and `d(p, q)/dz = (1, 0)`: it bends towards higher index;
   - the direction disc of radius `2` has four times the volume of the unit disc;
   - in a homogeneous medium `dx dy dp dq = c² dx dy du dv`;
   - the identity system (`z = 0`, `θ = π/2`, `Aₒᵤₜ = Aᵢₙ`) attains the concentration limit with
     equality.
-/

namespace Coelestis.Electromagnetism.EtendueTest

open Coelestis.Electromagnetism MeasureTheory Set

noncomputable section

/-- Homogeneous medium of index `c`. -/
private def homog (c : ℝ) : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ => c

/-- Free propagation over distance `z` in the homogeneous medium. -/
private def freeRay (c z : ℝ) (w : RayPhase) : RayPhase :=
  (w.1 + (z / Real.sqrt (c ^ 2 - dirSq w.2)) • w.2, w.2)

private theorem homog_contDiff (c : ℝ) : ∀ z, ContDiff ℝ 2 (homog c z) := fun _ => contDiff_const

private theorem fderiv_homog (c z : ℝ) (x : Fin 2 → ℝ) : fderiv ℝ (homog c z) x = 0 :=
  fderiv_const_apply c

/-- Known answer: straight rays in a homogeneous medium. -/
private theorem rayField_homog {c z : ℝ} {w : RayPhase} (hw : dirSq w.2 < c ^ 2) :
    rayField (homog c) z w = (fun i => w.2 i / Real.sqrt (c ^ 2 - dirSq w.2), 0) := by
  rw [rayField_apply (homog_contDiff c) hw]
  ext i <;> simp [homog, fderiv_homog]

/-- The free-propagation flow is a ray flow (non-vacuity of `RayFlow`). -/
private def freeFlow (c : ℝ) (hc : 0 < c) : RayFlow (homog c) where
  Φ := freeRay c
  U := {w | dirSq w.2 < c ^ 2}
  isOpen_U := isOpen_lt (continuous_dirSq.comp continuous_snd) continuous_const
  contDiffOn := by
    intro s hs
    have hne : c ^ 2 - dirSq s.2.2 ≠ 0 := by
      have : dirSq s.2.2 < c ^ 2 := hs.2
      linarith
    have hsq : Real.sqrt (c ^ 2 - dirSq s.2.2) ≠ 0 := by
      rw [Real.sqrt_ne_zero']; have : dirSq s.2.2 < c ^ 2 := hs.2; linarith
    have hg : ContDiffAt ℝ 2 (fun s : ℝ × RayPhase => Real.sqrt (c ^ 2 - dirSq s.2.2)) s :=
      ((contDiff_const.sub (contDiff_dirSq.comp (contDiff_snd.comp contDiff_snd))).contDiffAt).sqrt
        hne
    have hk : ContDiffAt ℝ 2 (fun s : ℝ × RayPhase => s.1 / Real.sqrt (c ^ 2 - dirSq s.2.2)) s :=
      contDiffAt_fst.div hg hsq
    exact (((contDiffAt_fst.comp s contDiffAt_snd).add
      (hk.smul (contDiffAt_snd.comp s contDiffAt_snd))).prodMk
        (contDiffAt_snd.comp s contDiffAt_snd)).contDiffWithinAt
  hasDerivAt := by
    intro z w hw
    have hw' : dirSq w.2 < c ^ 2 := hw
    rw [show freeRay c z w = (w.1 + (z / Real.sqrt (c ^ 2 - dirSq w.2)) • w.2, w.2) from rfl,
      rayField_homog (by simpa using hw')]
    have h := (((hasDerivAt_id z).div_const (Real.sqrt (c ^ 2 - dirSq w.2))).smul_const
      w.2).const_add w.1
    refine (h.prodMk (hasDerivAt_const z w.2)).congr_deriv ?_
    ext i <;> simp [div_eq_inv_mul]
  zero := by
    intro w _
    simp [freeRay]
  mapsTo := by
    intro z w hw
    exact hw
  index_pos := by
    intro z w hw
    simpa [homog] using hc

private theorem freeRay_injective (c z : ℝ) : Function.Injective (freeRay c z) := by
  rintro ⟨x, p⟩ ⟨x', p'⟩ h
  simp only [freeRay, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  simp only [Prod.mk.injEq, and_true]
  simpa using h1

/-- Non-vacuity of `volume_image`: free propagation preserves the étendue of every measurable set
of forward rays. -/
example {c : ℝ} (hc : 0 < c) (z : ℝ) {A : Set RayPhase} (hA : MeasurableSet A)
    (hAU : A ⊆ {w | dirSq w.2 < c ^ 2}) :
    volume (freeRay c z '' A) = volume A :=
  (freeFlow c hc).volume_image (homog_contDiff c) z hA hAU (freeRay_injective c z).injOn

/-- Non-vacuity of `concentration_limit`, and its sharpness: the identity system at `z = 0` with
`θ = π/2` and `Aₒᵤₜ = Aᵢₙ` satisfies all hypotheses, and both sides are equal. -/
example {c : ℝ} (hc : 0 < c) {Ain : Set (Fin 2 → ℝ)} (hAin : MeasurableSet Ain) :
    volume Ain * ENNReal.ofReal ((c * Real.sin (Real.pi / 2)) ^ 2) ≤
      volume Ain * ENNReal.ofReal (c ^ 2) := by
  refine (freeFlow c hc).concentration_limit (nIn := c) (nOut := c) (θ := Real.pi / 2)
    (homog_contDiff c) 0 hc (by intro x _; rfl) (by positivity) le_rfl hc hAin ?_
    (freeRay_injective c 0).injOn ?_ ?_
  · rintro ⟨x, p⟩ ⟨_, hp⟩
    show dirSq p < c ^ 2
    simpa [dirDisk] using hp
  · rintro ⟨x, p⟩ ⟨hx, _⟩
    simpa [freeFlow, freeRay] using hx
  · intro x _
    exact ⟨hc.le, le_rfl⟩

example (c : ℝ) : (c * Real.sin (Real.pi / 2)) ^ 2 = c ^ 2 := by simp

/-- Known answer: the direction disc of radius `2` has four times the volume of the unit disc. -/
example : volume (dirDisk 2) = 4 * volume (dirDisk 1) := by
  rw [volume_dirDisk]; norm_num

/-- Known answer: in a homogeneous medium of index `c > 0`, `dx dy dp dq = c² dx dy du dv`. -/
example {c : ℝ} (hc : 0 < c) {S : Set RayPhase} (hS : MeasurableSet S) :
    volume (toOptical (fun _ => c) '' S) = ENNReal.ofReal (c ^ 2) * volume S := by
  rw [volume_toOptical_image (differentiable_const c) (fun _ => hc) hS, setLIntegral_const]

/-- Linear gradient index `n(x, y) = 2 + x`. -/
private def gradIndex : ℝ → (Fin 2 → ℝ) → ℝ := fun _ x => 2 + x 0

private theorem gradIndex_contDiff : ∀ z, ContDiff ℝ 2 (gradIndex z) := fun _ => by
  unfold gradIndex; fun_prop

/-- Known answer: an axial ray at the origin in the gradient `n = 2 + x` bends towards `+x`:
`d(x, y)/dz = 0`, `d(p, q)/dz = (∂n/∂x, ∂n/∂y) = (1, 0)`. -/
example (z : ℝ) : rayField gradIndex z (0, 0) = (0, Pi.single 0 1) := by
  have hw : ((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)) ∈ rayDomain gradIndex z := by
    simp [rayDomain, dirSq, gradIndex]
  rw [rayField_apply gradIndex_contDiff hw]
  have hd : fderiv ℝ (gradIndex z) 0 = ContinuousLinearMap.proj 0 := by
    have h : HasFDerivAt (gradIndex z) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
        0) 0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt.const_add 2
    exact h.fderiv
  ext i
  · simp
  · fin_cases i <;> simp [hd, gradIndex, dirSq]

end

end Coelestis.Electromagnetism.EtendueTest

-- ==== appended: R-LEDGER-C (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ### The ODE ray flow (EL-29 restore)

3. **The hypotheses of `exists_rayFlow_of_odeFlow` can hold together**: in the homogeneous medium
   `n = 1`, the field `(k(p), 0)` with `k(p) = b(p) p/√(1 − |p|²)`, `b` a smooth bump equal to `1`
   on `‖p‖ ≤ 1/2` and vanishing outside `‖p‖ ≤ 7/10`, is `C²` with globally Lipschitz suspension and
   equals the ray field on `D = {|p|² < 1/4}`; rays from `U = {|p|² < 1/4}` stay in `D`.
4. **Known answer**: its evolution is free propagation `(x, p) ↦ (x + z p/√(1 − |p|²), p)` on `U`.
-/

namespace CoelestisTest.Electromagnetism.OdeRayFlowTest

open Coelestis.Electromagnetism MeasureTheory Set Filter Topology
open scoped NNReal

private def n1 : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ => 1

private noncomputable def bump : ContDiffBump (0 : Fin 2 → ℝ) :=
  ⟨1 / 2, 7 / 10, by norm_num, by norm_num⟩

private noncomputable def gvel (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => p i / Real.sqrt (1 - dirSq p)

private noncomputable def kvel (p : Fin 2 → ℝ) : Fin 2 → ℝ := bump p • gvel p

private noncomputable def vfield (_z : ℝ) (w : RayPhase) : RayPhase := (kvel w.2, 0)

private def Ublk : Set RayPhase := {w | dirSq w.2 < 1 / 4}

private def Dblk : Set (ℝ × RayPhase) := {p | dirSq p.2.2 < 1 / 4}

private theorem sq_le_norm_sq (p : Fin 2 → ℝ) (i : Fin 2) : p i ^ 2 ≤ ‖p‖ ^ 2 := by
  have h := norm_le_pi_norm p i
  rw [Real.norm_eq_abs] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem dirSq_lt_one_of_tsupport {p : Fin 2 → ℝ} (hp : p ∈ tsupport bump) :
    dirSq p < 1 := by
  rw [bump.tsupport_eq, mem_closedBall_zero_iff] at hp
  have hr : bump.rOut = 7 / 10 := rfl
  rw [hr] at hp
  have h0 := sq_le_norm_sq p 0
  have h1 := sq_le_norm_sq p 1
  have hn : ‖p‖ ^ 2 ≤ (7 / 10) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
  unfold dirSq
  nlinarith

private theorem bump_eq_one {p : Fin 2 → ℝ} (hp : dirSq p < 1 / 4) : bump p = 1 := by
  apply bump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff]
  have hr : bump.rIn = 1 / 2 := rfl
  rw [hr]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have h0 : p 0 ^ 2 + p 1 ^ 2 < 1 / 4 := hp
  have hi : p i ^ 2 < 1 / 4 := by
    fin_cases i
    · simp only [Fin.zero_eta]; nlinarith [sq_nonneg (p 1)]
    · simp only [Fin.mk_one]; nlinarith [sq_nonneg (p 0)]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

private theorem kvel_contDiff : ContDiff ℝ 2 kvel := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : dirSq p < 1
  · have hs : ContDiffAt ℝ 2 (fun p : Fin 2 → ℝ => Real.sqrt (1 - dirSq p)) p :=
      (contDiff_const.sub contDiff_dirSq).contDiffAt.sqrt (by linarith)
    have hsq : Real.sqrt (1 - dirSq p) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hg : ContDiffAt ℝ 2 gvel p := by
      rw [contDiffAt_pi]
      intro i
      have hi : ContDiffAt ℝ 2 (fun x : Fin 2 → ℝ => x i) p := by fun_prop
      exact hi.div hs hsq
    exact (bump.contDiff (n := 2)).contDiffAt.smul hg
  · have hnot : p ∉ tsupport bump := fun h => hp (dirSq_lt_one_of_tsupport h)
    have h0 : kvel =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with q hq
      simp [kvel, hq]
    exact contDiffAt_const.congr_of_eventuallyEq h0

private theorem kvel_hasCompactSupport : HasCompactSupport kvel :=
  bump.hasCompactSupport.smul_right (f' := gvel)

private theorem vfield_contDiff : ContDiff ℝ 2 fun p : ℝ × RayPhase => vfield p.1 p.2 :=
  (kvel_contDiff.comp (contDiff_snd.comp contDiff_snd)).prodMk contDiff_const

private theorem susp_lip {C : ℝ≥0} (hC : LipschitzWith C kvel) :
    LipschitzWith C (TauCeti.timeDependentSuspension vfield) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have h1 : dist (TauCeti.timeDependentSuspension vfield a)
      (TauCeti.timeDependentSuspension vfield b) = dist (kvel a.2.2) (kvel b.2.2) := by
    simp [TauCeti.timeDependentSuspension, vfield, Prod.dist_eq]
  have h2 : dist a.2.2 b.2.2 ≤ dist a b :=
    (le_max_right _ _).trans (le_max_right (dist a.1 b.1) (dist a.2 b.2))
  rw [h1]
  exact (hC.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left h2 C.2)

private theorem flow_eq {C : ℝ≥0} (hv : LipschitzWith C (TauCeti.timeDependentSuspension vfield))
    (z : ℝ) (w : RayPhase) :
    TauCeti.timeDependentFlow vfield hv 0 z w = (w.1 + z • kvel w.2, w.2) := by
  have hy : ∀ t, HasDerivAt (fun s : ℝ => (w.1 + s • kvel w.2, w.2))
      (vfield t (w.1 + t • kvel w.2, w.2)) t := fun t => by
    have h := (((hasDerivAt_id t).smul_const (kvel w.2)).const_add w.1).prodMk
      (hasDerivAt_const t w.2)
    simpa [vfield] using h
  have h := TauCeti.eq_timeDependentFlow vfield hv hy 0 z
  simpa using h.symm

private theorem hagree (z : ℝ) (w : RayPhase) (hw : (z, w) ∈ Dblk) :
    vfield z w = rayField n1 z w := by
  have hw' : dirSq w.2 < 1 / 4 := hw
  have hdom : w ∈ rayDomain n1 z := by
    show dirSq w.2 < n1 z w.1 ^ 2
    simp only [n1]; linarith
  rw [rayField_apply (n := n1) (fun _ => contDiff_const) hdom]
  simp only [vfield, kvel, bump_eq_one hw', one_smul, n1, one_pow]
  refine Prod.ext rfl ?_
  funext i
  rw [show n1 z = fun _ => (1 : ℝ) from rfl]
  simp [fderiv_fun_const]

private theorem hfwd (z : ℝ) (w : RayPhase) (hw : (z, w) ∈ Dblk) :
    w ∈ rayDomain n1 z ∧ 0 < n1 z w.1 := by
  have hw' : dirSq w.2 < 1 / 4 := hw
  refine ⟨?_, by simp [n1]⟩
  show dirSq w.2 < n1 z w.1 ^ 2
  simp only [n1]; linarith

private theorem isOpen_Ublk : IsOpen Ublk :=
  isOpen_lt (continuous_dirSq.comp continuous_snd) continuous_const

-- Non-vacuity: the cut-off homogeneous-medium field gives a ray flow on `U`.
example : ∃ φ : RayFlow n1, φ.U = Ublk := by
  obtain ⟨C, hC⟩ := kvel_contDiff.lipschitzWith_of_hasCompactSupport kvel_hasCompactSupport
    (by norm_num)
  obtain ⟨φ, hφ, -⟩ := exists_rayFlow_of_odeFlow (susp_lip hC) vfield_contDiff isOpen_Ublk
    hagree hfwd (fun z w hw => by
      show dirSq (TauCeti.timeDependentFlow vfield (susp_lip hC) 0 z w).2 < 1 / 4
      rw [flow_eq]; exact hw)
  exact ⟨φ, hφ⟩

-- Known answer: straight rays `(x, p) ↦ (x + z p/√(1 − |p|²), p)` on `U`, and the bundle `U`
-- keeps its phase-space volume.
example : ∃ C : ℝ≥0, ∃ hv : LipschitzWith C (TauCeti.timeDependentSuspension vfield),
    (∀ z w, w ∈ Ublk → TauCeti.timeDependentFlow vfield hv 0 z w =
      (w.1 + z • fun i => w.2 i / Real.sqrt (1 - dirSq w.2), w.2)) ∧
    ∀ z, volume (TauCeti.timeDependentFlow vfield hv 0 z '' Ublk) = volume Ublk := by
  obtain ⟨C, hC⟩ := kvel_contDiff.lipschitzWith_of_hasCompactSupport kvel_hasCompactSupport
    (by norm_num)
  have hstay : ∀ z w, w ∈ Ublk →
      (z, TauCeti.timeDependentFlow vfield (susp_lip hC) 0 z w) ∈ Dblk := fun z w hw => by
    show dirSq (TauCeti.timeDependentFlow vfield (susp_lip hC) 0 z w).2 < 1 / 4
    rw [flow_eq]; exact hw
  refine ⟨C, susp_lip hC, fun z w hw => ?_, fun z => ?_⟩
  · rw [flow_eq]
    have hw' : dirSq w.2 < 1 / 4 := hw
    simp only [kvel, bump_eq_one hw', one_smul]
    rfl
  · exact odeRayMap_volume_image (susp_lip hC) (fun _ => contDiff_const) vfield_contDiff
      isOpen_Ublk hagree hfwd hstay z isOpen_Ublk.measurableSet subset_rfl

end CoelestisTest.Electromagnetism.OdeRayFlowTest

-- ==== appended: R-EL29 (Claude Opus 5.5 medium, 2026-12-26) ====

/-! ### The ray flow of a `C³` index (EL-29 restore, step 1)

5. **The hypotheses of `exists_rayFlow_of_index` can hold together**: the constant index `n = 1`
   (jointly `C³`), the cut-off `χ(z, x, p) = b(p)` with the bump `b` above (closed support in
   `|p| ≤ 7/10`, inside the forward region `|p|² < 1`), whose cut-off field `(b(p) p/√(1 − |p|²), 0)`
   is globally Lipschitz, `D = U = {|p|² < 1/4}` where `χ = 1`, and the straight rays from `U`.
6. **Known answer**: the resulting ray map is free propagation
   `(x, p) ↦ (x + z p/√(1 − |p|²), p)` on `U`, and it preserves the volume of `U`.
-/

namespace CoelestisTest.Electromagnetism.OdeRayFlowTest

open Coelestis.Electromagnetism MeasureTheory Set Filter Topology
open scoped NNReal

private noncomputable def chi (p : ℝ × RayPhase) : ℝ := bump p.2.2

private theorem rayField_n1 (z : ℝ) (w : RayPhase) (hw : dirSq w.2 < 1) :
    rayField n1 z w = (gvel w.2, 0) := by
  have hdom : w ∈ rayDomain n1 z := by
    show dirSq w.2 < n1 z w.1 ^ 2
    simp only [n1]; linarith
  rw [rayField_apply (n := n1) (fun _ => contDiff_const) hdom]
  simp only [n1, one_pow]
  refine Prod.ext rfl ?_
  funext i
  rw [show n1 z = fun _ => (1 : ℝ) from rfl]
  simp [fderiv_fun_const]

private theorem chi_contDiff : ContDiff ℝ 2 chi :=
  (bump.contDiff (n := 2)).comp (contDiff_snd.comp contDiff_snd)

private theorem chi_supp (p : ℝ × RayPhase) (hp : p ∈ tsupport chi) :
    p.2 ∈ rayDomain n1 p.1 ∧ 0 < n1 p.1 p.2.1 := by
  have hp' : p.2.2 ∈ tsupport bump :=
    tsupport_comp_subset_preimage bump (continuous_snd.comp continuous_snd) hp
  have h1 := dirSq_lt_one_of_tsupport hp'
  refine ⟨?_, by simp [n1]⟩
  show dirSq p.2.2 < n1 p.1 p.2.1 ^ 2
  simp only [n1]; linarith

private theorem cutoff_eq (p : ℝ × RayPhase) :
    chi p • rayField n1 p.1 p.2 = (kvel p.2.2, 0) := by
  by_cases hb : bump p.2.2 = 0
  · simp [chi, kvel, hb]
    rfl
  · have hs : p.2.2 ∈ tsupport bump := subset_tsupport _ (Function.mem_support.2 hb)
    rw [rayField_n1 p.1 p.2 (dirSq_lt_one_of_tsupport hs)]
    simp [chi, kvel]

private theorem cutoff_lip {C : ℝ≥0} (hC : LipschitzWith C kvel) :
    LipschitzWith C fun p : ℝ × RayPhase => chi p • rayField n1 p.1 p.2 := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [cutoff_eq a, cutoff_eq b]
  have h1 : dist ((kvel a.2.2, (0 : Fin 2 → ℝ)) : RayPhase) (kvel b.2.2, 0) =
      dist (kvel a.2.2) (kvel b.2.2) := by
    simp [Prod.dist_eq]
  have h2 : dist a.2.2 b.2.2 ≤ dist a b :=
    (le_max_right _ _).trans (le_max_right (dist a.1 b.1) (dist a.2 b.2))
  rw [h1]
  exact (hC.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left h2 C.2)

private theorem chi_one (p : ℝ × RayPhase) (hp : p ∈ Dblk) : chi p = 1 :=
  bump_eq_one hp

private theorem straight_ray (w : RayPhase) (hw : w ∈ Ublk) :
    ∀ z, (z, (w.1 + z • gvel w.2, w.2)) ∈ Dblk ∧
      HasDerivAt (fun s : ℝ => ((w.1 + s • gvel w.2, w.2) : RayPhase))
        (rayField n1 z (w.1 + z • gvel w.2, w.2)) z := by
  intro z
  have hw' : dirSq w.2 < 1 / 4 := hw
  refine ⟨hw', ?_⟩
  rw [rayField_n1 z _ (by show dirSq w.2 < 1; linarith)]
  have h := (((hasDerivAt_id z).smul_const (gvel w.2)).const_add w.1).prodMk
    (hasDerivAt_const z w.2)
  simpa using h

-- Non-vacuity and known answer: the constant index with the bump cut-off gives a ray flow on `U`
-- that is free propagation `(x, p) ↦ (x + z p/√(1 − |p|²), p)` and preserves the volume of `U`.
example : ∃ φ : RayFlow n1, φ.U = Ublk ∧
    (∀ z w, w ∈ Ublk → φ.Φ z w = (w.1 + z • fun i => w.2 i / Real.sqrt (1 - dirSq w.2), w.2)) ∧
    ∀ z, volume (φ.Φ z '' Ublk) = volume Ublk := by
  obtain ⟨C, hC⟩ := kvel_contDiff.lipschitzWith_of_hasCompactSupport kvel_hasCompactSupport
    (by norm_num)
  obtain ⟨φ, hφU, hfollow, hvol⟩ := exists_rayFlow_of_index (n := n1) contDiff_const chi_contDiff
    chi_supp (cutoff_lip hC) isOpen_Ublk chi_one
    (fun w hw => ⟨fun s => (w.1 + s • gvel w.2, w.2), by simp, straight_ray w hw⟩)
  refine ⟨φ, hφU, fun z w hw => ?_, fun z => hvol z Ublk isOpen_Ublk.measurableSet subset_rfl⟩
  exact hfollow w hw (fun s => (w.1 + s • gvel w.2, w.2)) (by simp) (straight_ray w hw) z

end CoelestisTest.Electromagnetism.OdeRayFlowTest
