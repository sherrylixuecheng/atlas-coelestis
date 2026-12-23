import Coelestis.Electromagnetism.Etendue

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
