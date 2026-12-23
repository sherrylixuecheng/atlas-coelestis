import CoelestisShared.Physlib.Relativity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Second-order distance–redshift expansion with the deceleration parameter (AC-07 gap)

Theory. Near the observation time `t₀` of an FLRW universe, expand distance in powers of the
redshift `z` of a source emitting at `τ`. With `H₀ = ȧ(t₀)/a(t₀)` and
`q₀ = -ä(t₀) a(t₀)/ȧ(t₀)²`:
* present-epoch proper distance `D = a(t₀) χ`, with `χ = c ∫_τ^{t₀} dt / a`:
  `H₀ D / c = z - (1 + q₀) z² / 2 + o(z²)`;
* luminosity distance `d_L = (1 + z) a(t₀) r(χ)`, with transverse comoving distance `r = S(χ)`
  of the spatial geometry (flat, spherical or hyperbolic):
  `H₀ d_L / c = z + (1 - q₀) z² / 2 + o(z²)`.
The `o(z²)` is taken as the emission time `τ → t₀`, measured against `z(τ)²`. Since
`z'(t₀) = -H₀ ≠ 0`, `z` is a local coordinate near `t₀`, so this is the expansion in `z → 0`.

Setting and assumptions (explicit hypotheses):
* generic form: `a` positive on an open interval `I ∋ t₀`, differentiable on `I` with derivative
  `a'`, and `a'` differentiable at `t₀` with derivative `a''`; `c > 0`; `ȧ(t₀) ≠ 0`;
* FLRW form: a Physlib `FLRW` model (scale factor positive and twice differentiable on its
  interval), `t₀` in the interval, `H₀ ≠ 0`. The redshift is Physlib's `1 + z = a(t₀)/a(τ)`, the
  distances are Physlib's `comovingDistance`, `properDistance` and `transverseComovingDistance`.
No sign of `H₀` is assumed: the expansion holds for an expanding or contracting universe, and
on both sides of `t₀`. The second-order terms are independent of spatial curvature.

Proof sketch. Put `E = H₀ D / c - z + (1 + q₀) z² / 2`. Then `E(t₀) = 0`, `E'(t₀) = 0`, and
`E'` has derivative `0` at `t₀` (this is where `q₀` enters), so the mean value theorem gives
`E = o((τ - t₀)²)`; `(τ - t₀) = O(z)` from `z'(t₀) ≠ 0`. For `d_L`, use `S(χ) - χ = o(χ²)`,
`χ = O(τ - t₀)` and `d_L H₀ / c = (1 + z)(H₀ D / c) + (1 + z) H₀ a₀ (S(χ) - χ)/c`.

Not covered: third and higher orders (jerk parameter), the angular-diameter distance, the
lookback-time expansion as a separate statement, and peculiar velocities.
Catalogue id: AC-07 (remaining gap; follows AC-21 and AC-30). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Filter Set Asymptotics Cosmology Cosmology.FLRW.FriedmannEquation
open scoped Topology Time

/-- If `f(x₀) = f'(x₀) = 0` and `f'` has derivative `0` at `x₀`, then `f = o((x - x₀)²)`. -/
private lemma isLittleO_sq_of_hasDerivAt {s : Set ℝ} (hs : IsOpen s) (hsc : Convex ℝ s)
    {f f' : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ s) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hf0 : f x₀ = 0) (hf'0 : f' x₀ = 0) (hf' : HasDerivAt f' 0 x₀) :
    f =o[𝓝 x₀] fun x => (x - x₀) ^ 2 := by
  have h1 : f' =o[𝓝[s] x₀] fun x => (x - x₀) ^ 1 := by
    have h := hf'.isLittleO
    simp only [hf'0, sub_zero, smul_zero] at h
    rw [hs.nhdsWithin_eq hx₀]
    simpa only [pow_one] using h
  have h2 := hsc.isLittleO_pow_succ_real hx₀ (fun x hx => (hf x hx).hasDerivWithinAt) h1
  rw [hs.nhdsWithin_eq hx₀] at h2
  simpa only [hf0, sub_zero] using h2

/-- A function with nonzero derivative at `x₀` controls `x - x₀`. -/
private lemma sub_isBigO_of_hasDerivAt {g : ℝ → ℝ} {g' x₀ : ℝ} (hg : HasDerivAt g g' x₀)
    (hg' : g' ≠ 0) : (fun x => x - x₀) =O[𝓝 x₀] fun x => g x - g x₀ := by
  have hlin : (fun x => x - x₀) =O[𝓝 x₀] fun x => (x - x₀) * g' :=
    (isBigO_self_const_mul hg' (fun x => x - x₀) _).congr_right fun x => mul_comm _ _
  have ho : (fun x => g x - g x₀ - (x - x₀) * g') =o[𝓝 x₀] fun x => (x - x₀) * g' := by
    have h := hg.isLittleO
    simp only [smul_eq_mul] at h
    exact h.trans_isBigO hlin
  exact hlin.trans (ho.right_isBigO_add.congr_right fun x => by ring)

/-- The redshift `a(t₀)/a(x) - 1` has derivative `-a(t₀) a'(x)/a(x)²`. -/
private lemma hasDerivAt_redshift_aux {a a' : ℝ → ℝ} {t₀ x : ℝ}
    (hda : HasDerivAt a (a' x) x) (hax : a x ≠ 0) :
    HasDerivAt (fun τ => a t₀ / a τ - 1) (-(a t₀ * a' x) / a x ^ 2) x :=
  (((hasDerivAt_const x (a t₀)).div hda hax).sub_const 1).congr_deriv (by ring)

/-- The look-back integral `∫_x^{t₀} dt / a` has derivative `-1/a(x)` at `x ∈ I`. -/
private lemma hasDerivAt_integral_aux {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {a a' : ℝ → ℝ} {t₀ x : ℝ} (hpos : ∀ y ∈ I, 0 < a y)
    (hda : ∀ y ∈ I, HasDerivAt a (a' y) y) (ht₀ : t₀ ∈ I) (hx : x ∈ I) :
    HasDerivAt (fun τ => ∫ y in τ..t₀, 1 / a y) (-(1 / a x)) x := by
  have hg : ContinuousOn (fun τ => 1 / a τ) I :=
    continuousOn_const.div (fun y hy => (hda y hy).continuousAt.continuousWithinAt)
      fun y hy => (hpos y hy).ne'
  exact intervalIntegral.integral_hasDerivAt_left
    ((hg.mono (hIc.uIcc_subset hx ht₀)).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter hI x hx) (hg.continuousAt (hI.mem_nhds hx))

/-- Second-order expansion of present-epoch proper distance in the redshift, for a scale factor
`a` on an open interval `I ∋ t₀` with `a > 0`, derivative `a'` on `I` and `a'(t₀)` differentiable
with derivative `a''`: with `H₀ = a'(t₀)/a(t₀)`, `q₀ = -a'' a(t₀)/a'(t₀)²`, `z = a(t₀)/a(τ) - 1`
and `D = a(t₀) c ∫_τ^{t₀} dt/a`, `H₀ D / c = z - (1 + q₀) z²/2 + o(z²)` as `τ → t₀`. -/
theorem distance_redshift_second_order {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {a a' : ℝ → ℝ} {a'' c t₀ : ℝ} (hpos : ∀ x ∈ I, 0 < a x)
    (hda : ∀ x ∈ I, HasDerivAt a (a' x) x) (hdda : HasDerivAt a' a'' t₀)
    (hc : 0 < c) (ht₀ : t₀ ∈ I) (hH : a' t₀ ≠ 0) :
    (fun τ => a' t₀ / a t₀ * (a t₀ * (c * ∫ x in τ..t₀, 1 / a x)) / c
        - ((a t₀ / a τ - 1) - (1 + -(a'' * a t₀) / a' t₀ ^ 2) / 2 * (a t₀ / a τ - 1) ^ 2))
      =o[𝓝 t₀] fun τ => (a t₀ / a τ - 1) ^ 2 := by
  have hA : a t₀ ≠ 0 := (hpos t₀ ht₀).ne'
  -- the error term and its derivative
  have hE : ∀ x ∈ I, HasDerivAt
      (fun τ => a' t₀ * (∫ y in τ..t₀, 1 / a y)
        - ((a t₀ / a τ - 1) - (1 + -(a'' * a t₀) / a' t₀ ^ 2) / 2 * (a t₀ / a τ - 1) ^ 2))
      (-(a' t₀ / a x) + a t₀ * a' x / a x ^ 2 *
        (1 - 2 * ((1 + -(a'' * a t₀) / a' t₀ ^ 2) / 2) * (a t₀ / a x - 1))) x := by
    intro x hx
    have hax : a x ≠ 0 := (hpos x hx).ne'
    have hz := hasDerivAt_redshift_aux (t₀ := t₀) (hda x hx) hax
    have hX := hasDerivAt_integral_aux hI hIc hpos hda ht₀ hx
    refine ((hX.const_mul (a' t₀)).sub (hz.sub ((hz.pow 2).const_mul
      ((1 + -(a'' * a t₀) / a' t₀ ^ 2) / 2)))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  have he : HasDerivAt (fun x => -(a' t₀ / a x) + a t₀ * a' x / a x ^ 2 *
        (1 - 2 * ((1 + -(a'' * a t₀) / a' t₀ ^ 2) / 2) * (a t₀ / a x - 1))) 0 t₀ := by
    have hda₀ := hda t₀ ht₀
    refine ((((hasDerivAt_const t₀ (a' t₀)).div hda₀ hA).neg).add
      (((hdda.const_mul (a t₀)).div (hda₀.pow 2) (pow_ne_zero 2 hA)).mul
        (HasDerivAt.const_sub 1 ((((hasDerivAt_const t₀ (a t₀)).div hda₀ hA).sub_const 1).const_mul
          (2 * ((1 + -(a'' * a t₀) / a' t₀ ^ 2) / 2)))))).congr_deriv ?_
    simp only [Pi.div_apply, Pi.pow_apply]
    field_simp
    ring
  have hlo := isLittleO_sq_of_hasDerivAt hI (convex_iff_ordConnected.mpr hIc) ht₀ hE
    (by simp [div_self hA]) (by field_simp; ring) he
  have hsz : (fun τ => τ - t₀) =O[𝓝 t₀] fun τ => a t₀ / a τ - 1 := by
    have h := sub_isBigO_of_hasDerivAt (hasDerivAt_redshift_aux (t₀ := t₀) (hda t₀ ht₀) hA)
      (by simp [hA, hH])
    simpa only [div_self hA, sub_self, sub_zero] using h
  refine (hlo.trans_isBigO (hsz.pow 2)).congr_left fun τ => ?_
  field_simp

/-- `S(r) - r = o(r²)` for the transverse-distance profile `S` of every spatial geometry. -/
private lemma geometry_S_sub_self_isLittleO (g : SpatialGeometry) :
    (fun r => g.S r - r) =o[𝓝 0] fun r => r ^ 2 := by
  have key : ∀ {f f' : ℝ → ℝ}, (∀ x, HasDerivAt f (f' x) x) → f 0 = 0 → f' 0 = 0 →
      HasDerivAt f' 0 0 → f =o[𝓝 0] fun r => r ^ 2 := by
    intro f f' hf hf0 hf'0 hf'
    simpa only [sub_zero] using isLittleO_sq_of_hasDerivAt isOpen_univ convex_univ
      (mem_univ 0) (fun x _ => hf x) hf0 hf'0 hf'
  cases g with
  | Spherical k hk =>
    have hk0 : k ≠ 0 := hk.ne
    refine key (f' := fun r => Real.cos (r / k) - 1) (fun x => ?_) (by simp [SpatialGeometry.S])
      (by simp) ?_
    · exact ((((hasDerivAt_id' x).div_const k).sin).const_mul k |>.sub (hasDerivAt_id' x))
        |>.congr_deriv (by field_simp)
    · exact ((((hasDerivAt_id' (0 : ℝ)).div_const k).cos).sub_const 1).congr_deriv (by simp)
  | Flat => simp [SpatialGeometry.S]
  | Saddle k hk =>
    have hk0 : k ≠ 0 := hk.ne'
    refine key (f' := fun r => Real.cosh (r / k) - 1) (fun x => ?_)
      (by simp [SpatialGeometry.S]) (by simp) ?_
    · exact ((((hasDerivAt_id' x).div_const k).sinh).const_mul k |>.sub (hasDerivAt_id' x))
        |>.congr_deriv (by field_simp)
    · exact ((((hasDerivAt_id' (0 : ℝ)).div_const k).cosh).sub_const 1).congr_deriv (by simp)

/-- Generic second-order luminosity-distance expansion with a transverse profile `S`,
`S(r) - r = o(r²)`. -/
private lemma luminosity_distance_redshift_second_order_aux {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) {a a' : ℝ → ℝ} {a'' c t₀ : ℝ} (hpos : ∀ x ∈ I, 0 < a x)
    (hda : ∀ x ∈ I, HasDerivAt a (a' x) x) (hdda : HasDerivAt a' a'' t₀)
    (hc : 0 < c) (ht₀ : t₀ ∈ I) (hH : a' t₀ ≠ 0) {S : ℝ → ℝ}
    (hS : (fun r => S r - r) =o[𝓝 0] fun r => r ^ 2) :
    (fun τ => a' t₀ / a t₀ * ((1 + (a t₀ / a τ - 1)) *
          (a t₀ * S (c * ∫ x in τ..t₀, 1 / a x))) / c
        - ((a t₀ / a τ - 1) + (1 - -(a'' * a t₀) / a' t₀ ^ 2) / 2 * (a t₀ / a τ - 1) ^ 2))
      =o[𝓝 t₀] fun τ => (a t₀ / a τ - 1) ^ 2 := by
  have hA : a t₀ ≠ 0 := (hpos t₀ ht₀).ne'
  have hE := distance_redshift_second_order hI hIc hpos hda hdda hc ht₀ hH
  have hz := hasDerivAt_redshift_aux (t₀ := t₀) (hda t₀ ht₀) hA
  have hz0 : Tendsto (fun τ => a t₀ / a τ - 1) (𝓝 t₀) (𝓝 0) := by
    have h := hz.continuousAt.tendsto
    simpa only [div_self hA, sub_self] using h
  have hsz : (fun τ => τ - t₀) =O[𝓝 t₀] fun τ => a t₀ / a τ - 1 := by
    have h := sub_isBigO_of_hasDerivAt hz (by simp [hA, hH])
    simpa only [div_self hA, sub_self, sub_zero] using h
  have hχ : HasDerivAt (fun τ => c * ∫ x in τ..t₀, 1 / a x) (c * -(1 / a t₀)) t₀ :=
    (hasDerivAt_integral_aux hI hIc hpos hda ht₀ ht₀).const_mul c
  have hχ0 : Tendsto (fun τ => c * ∫ x in τ..t₀, 1 / a x) (𝓝 t₀) (𝓝 0) := by
    have h := hχ.continuousAt.tendsto
    simpa only [intervalIntegral.integral_same, mul_zero] using h
  have hχs : (fun τ => c * ∫ x in τ..t₀, 1 / a x) =O[𝓝 t₀] fun τ => τ - t₀ := by
    have h := hχ.isBigO_sub
    simpa only [intervalIntegral.integral_same, mul_zero, sub_zero] using h
  have h1 : (fun τ => 1 + (a t₀ / a τ - 1)) =O[𝓝 t₀] fun _ => (1 : ℝ) := by
    have h : Tendsto (fun τ => 1 + (a t₀ / a τ - 1)) (𝓝 t₀) (𝓝 1) := by
      simpa only [add_zero] using hz0.const_add 1
    exact h.isBigO_one ℝ
  have hA' := h1.mul_isLittleO hE
  have hB0 : (fun τ => S (c * ∫ x in τ..t₀, 1 / a x) - c * ∫ x in τ..t₀, 1 / a x)
      =o[𝓝 t₀] fun τ => (a t₀ / a τ - 1) ^ 2 :=
    (hS.comp_tendsto hχ0).trans_isBigO ((hχs.pow 2).trans (hsz.pow 2))
  have hB := (h1.mul_isLittleO hB0).const_mul_left (a' t₀ / a t₀ * a t₀ / c)
  have hC := ((isLittleO_one_iff ℝ).mpr hz0).mul_isBigO
    (isBigO_refl (fun τ => (a t₀ / a τ - 1) ^ 2) (𝓝 t₀))
  have hC' := hC.const_mul_left ((1 + -(a'' * a t₀) / a' t₀ ^ 2) / 2)
  refine ((hA'.add hB).sub hC').congr' (Eventually.of_forall fun τ => ?_)
    (Eventually.of_forall fun τ => ?_)
  · ring
  · simp only [one_mul]

/-- Second-order expansion of the present-epoch proper distance `D = a(t₀) χ` in a Physlib FLRW
model: `H₀ D / c = z - (1 + q₀) z² / 2 + o(z²)` as the emission time tends to `t₀`, with `z`
Physlib's redshift, `H₀` its Hubble constant and `q₀` its deceleration parameter at `t₀`. -/
theorem flrw_present_distance_redshift_second_order (U : FLRW) (c : SpeedOfLight) {t₀ : Time}
    (ht₀ : t₀ ∈ U.I) (hH : hubbleConstant U.a t₀ ≠ 0) :
    (fun τ : ℝ => hubbleConstant U.a t₀ * U.properDistance (U.comovingDistance c ⟨τ⟩ t₀) t₀
          / (c : ℝ)
        - (U.redshift t₀ ⟨τ⟩
          - (1 + decelerationParameter U.a t₀) / 2 * U.redshift t₀ ⟨τ⟩ ^ 2))
      =o[𝓝 t₀.val] fun τ => U.redshift t₀ ⟨τ⟩ ^ 2 := by
  let S := {τ : ℝ | (⟨τ⟩ : Time) ∈ U.I}
  have hS : IsOpen S := U.isOpen_I.preimage Time.toRealCLE.symm.continuous
  have hSc : S.OrdConnected := ⟨fun _ hx _ hy _ hz => U.mk_mem_I_of_mem_Icc hx hy hz⟩
  have hd : ∂ₜ U.a t₀ ≠ 0 := fun h => hH (by simp [hubbleConstant, h])
  exact distance_redshift_second_order (I := S) (a := fun τ : ℝ => U.a ⟨τ⟩)
    (a' := fun τ : ℝ => ∂ₜ U.a ⟨τ⟩) (a'' := ∂ₜ (∂ₜ U.a) t₀) (c := (c : ℝ)) (t₀ := t₀.val)
    hS hSc (fun x hx => U.a_pos ⟨x⟩ hx)
    (fun x hx => Time.hasDerivAt_mk_of_differentiableAt (U.differentiableAt_a hx))
    (Time.hasDerivAt_mk_of_differentiableAt (U.differentiableAt_deriv_a ht₀)) c.val_pos ht₀ hd

/-- Second-order expansion of the luminosity distance `d_L = (1 + z) a(t₀) r(χ)` in a Physlib
FLRW model of any spatial geometry, with `r` the transverse comoving distance:
`H₀ d_L / c = z + (1 - q₀) z² / 2 + o(z²)` as the emission time tends to `t₀`. -/
theorem flrw_luminosity_distance_redshift_second_order (U : FLRW) (c : SpeedOfLight)
    {t₀ : Time} (ht₀ : t₀ ∈ U.I) (hH : hubbleConstant U.a t₀ ≠ 0) :
    (fun τ : ℝ => hubbleConstant U.a t₀ * ((1 + U.redshift t₀ ⟨τ⟩) *
          U.properDistance (U.transverseComovingDistance (U.comovingDistance c ⟨τ⟩ t₀)) t₀)
          / (c : ℝ)
        - (U.redshift t₀ ⟨τ⟩
          + (1 - decelerationParameter U.a t₀) / 2 * U.redshift t₀ ⟨τ⟩ ^ 2))
      =o[𝓝 t₀.val] fun τ => U.redshift t₀ ⟨τ⟩ ^ 2 := by
  let S := {τ : ℝ | (⟨τ⟩ : Time) ∈ U.I}
  have hS : IsOpen S := U.isOpen_I.preimage Time.toRealCLE.symm.continuous
  have hSc : S.OrdConnected := ⟨fun _ hx _ hy _ hz => U.mk_mem_I_of_mem_Icc hx hy hz⟩
  have hd : ∂ₜ U.a t₀ ≠ 0 := fun h => hH (by simp [hubbleConstant, h])
  have h := luminosity_distance_redshift_second_order_aux (I := S)
    (a := fun τ : ℝ => U.a ⟨τ⟩) (a' := fun τ : ℝ => ∂ₜ U.a ⟨τ⟩) (a'' := ∂ₜ (∂ₜ U.a) t₀)
    (c := (c : ℝ)) (t₀ := t₀.val) hS hSc (fun x hx => U.a_pos ⟨x⟩ hx)
    (fun x hx => Time.hasDerivAt_mk_of_differentiableAt (U.differentiableAt_a hx))
    (Time.hasDerivAt_mk_of_differentiableAt (U.differentiableAt_deriv_a ht₀)) c.val_pos ht₀ hd
    (geometry_S_sub_self_isLittleO U.geometry)
  exact h

end Coelestis.Astrophysics
