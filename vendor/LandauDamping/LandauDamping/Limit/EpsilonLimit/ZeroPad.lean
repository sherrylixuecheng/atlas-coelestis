import LandauDamping.Limit.EpsilonLimit.Nonvacuous
import LandauDamping.Limit.EpsilonLimit.InstanceUniform

/-!
# R10 — padding a window-only scale family outside its window

`Limit.EpsilonLimitSetup` asks for its analytic licences at **every** positive regularization
scale, while the construction that supplies them
(`Limit.exists_regClassFamily_uniform_of_classes`) produces them only on a window `(0, εmax]`:
the uniform constant is bought by the smallness threshold `eq:P13-eps0`, which is an upper bound
on the scale.  Nothing downstream of the bundle ever reads a scale outside the window — every
statement lives on the `ε → 0` filter — but the *type* of the bundle does.

This module closes that purely formal gap, by filling the out-of-window slots with the vanishing
profile at the family's own equilibrium.  Three facts make this cost nothing:

* the vanishing profile is a solution of `eq:reg-profile` at every scale
  (`Limit.regProfileSolution_of_zeroMode`), with any prescribed homogeneous equilibrium;
* it carries the analytic class at the *same* constant `M`, because every `M`-carrying field of
  `Limit.RegClass` is a bound on a quantity that vanishes, and the five equilibrium fields do not
  mention the profile at all and are transported from the in-window class
  (`Limit.regClass_zeroProfile`);
* its Gevrey window is trivial (`Limit.gevWindow_zero`), so the pair-level energy input of
  `Limit.regEnergyInput_of_gevWindowRhs` is available at **mixed** pairs, one in-window member and
  one padded one.

The one thing padding does **not** preserve is the initial datum: the padded slots start at `0`,
not at `f^in`.  That is why `Limit.tendsto_xlowNorm_initial_diff_of_common_datum_on` below asks
for the pinning only on the window — which is all `EpsilonLimitSetup.hdata` needs, its filter
being `𝓝[positiveScalePairs] (0,0)` — and why the overlap theorem's initial-pinning hypothesis is
stated on a window too (`Limit/EpsilonLimit/HkmClass/HorizonOverlap.lean`).

## Interval and regime

Every statement here is at a fixed horizon `T`, on the forward half-line, and at the retained
velocity-moment range `|α| ≤ ⌊m⌋`.  No estimate is proved; all content is bookkeeping at a
vanishing family.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-! ## The vanishing profile carries every licence -/

/-- **The Gevrey window of `eq:reg-profile` at a vanishing solution is trivial.**

Both conjuncts are `GevBound … 0` at the zero coefficient field: the profile vanishes by
hypothesis and its right-hand side vanishes with it
(`Limit.regProfileRhs_eq_zero_of_zero_solution`, which is derivative uniqueness against a constant
trajectory).  The radius is `λ(0) + 1`, any value strictly above `λ(0)` serving.

Interval and regime: `s ∈ [0, T]` for an arbitrary horizon `T`; the retained range `|α| ≤ ⌊m⌋`. -/
theorem gevWindow_zero (P : LDParameters d) {eps : ℝ} (W : LatticeVec d → ℂ)
    (Z : RegProfileSolution P eps W)
    (ha : ∀ (t : ℝ) (alpha : Fin d → ℕ),
      Z.a t alpha = fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
    (Twin : ℝ) :
    ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ s ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin (Z.a s alpha) ∧
          GevBound lwin P.s Gwin (regProfileRhs eps W Z.f0 s (Z.a s) alpha) := by
  refine ⟨lam P 0 + 1, 0, by linarith, ?_⟩
  intro s hs alpha halpha
  constructor
  · intro k eta
    rw [ha s alpha]
    simp
  · intro k eta
    rw [regProfileRhs_eq_zero_of_zero_solution P W Z ha hs.1 halpha k eta]
    simp

/-- **The analytic class at the vanishing profile, at a prescribed equilibrium.**

Every field of `Limit.RegClass` that mentions the profile is a size, regularity, measurability or
finiteness statement about a family that is identically zero, hence holds at the *given* constant
`M` (which is nonnegative, being an upper bound for `‖f⁰‖_{X_mid}`).  The eight scalar fields and
the five equilibrium fields do not mention the profile and are transported verbatim from the
template class `C0`, whose solution carries the same equilibrium.

This is what lets one and the same `M` serve at **every** positive scale once the out-of-window
slots are padded, which is exactly what `Limit.EpsilonLimitSetup.C` demands.

Interval and regime: as `Limit.RegClass` — the forward half-line, the horizon `[0,T]` for the
numerical fields, the retained range `|α| ≤ ⌊m⌋`.

Faithfulness: exact (inhabitation at a degenerate family; no source label). -/
theorem regClass_zeroProfile {P : LDParameters d} {eps eps0 q0 T M C_W gamma : ℝ} {N : ℕ}
    {W : LatticeVec d → ℂ} {S0 : RegProfileSolution P eps0 W}
    (C0 : RegClass P eps0 W q0 T M C_W gamma N S0)
    {Z : RegProfileSolution P eps W} (heps : 0 < eps)
    (ha : ∀ (t : ℝ) (alpha : Fin d → ℕ),
      Z.a t alpha = fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
    (hf0 : Z.f0 = S0.f0) :
    RegClass P eps W q0 T M C_W gamma N Z := by
  have hM : 0 ≤ M := le_trans (xmidNorm_nonneg P q0 _) C0.hf0bound
  have hfam : ∀ t : ℝ, (fun alpha : Fin d → ℕ => mixedCoeffUncurry (Z.a t alpha))
      = fun _ : Fin d → ℕ => (0 : CoeffIndex d d → ℂ) := by
    intro t
    funext alpha
    rw [ha t alpha, mixedCoeffUncurry_zero_fun]
  refine
    { heps := heps, hq := C0.hq, hq0 := C0.hq0, hN := C0.hN, hCW := C0.hCW,
      hgam := C0.hgam, hW := C0.hW, hWconj := C0.hWconj,
      hbconj := ?_, hvelTop := ?_, hareg := ?_, hS3 := ?_, hS3mid := ?_,
      hL2 := ?_, hL2Top := ?_, hfin := ?_, hfinTop := ?_, hboundMid := ?_,
      hmeasfib := ?_, hbound := ?_, hl1L2 := ?_, hf0 := ?_, hf0meas := ?_,
      hf0measFibre := ?_, hf0bound := ?_, hf0boundOne := ?_, hener := ?_,
      henerTop := ?_ }
  · intro t _ k eta
    simp [ha t 0]
  · intro t _
    have hz : Z.a t = fun _ : Fin d → ℕ =>
        (fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) := funext (ha t)
    rw [hz]
    exact isVelocityMomentFamilyOn_of_full _ isVelocityMomentFamily_zero
  · intro t _ m
    simp only [ha t 0]
    exact contDiff_const
  · intro t _ k
    simp only [ha t 0, mul_zero]
    exact S3RegX_zero_fun _
  · intro t _ k
    simp only [ha t 0, mul_zero]
    exact S3RegX_zero_fun _
  · intro t _ k alpha _
    simp [ha t alpha]
  · intro t _ k alpha _
    simp [ha t alpha]
  · intro t _ alpha _
    rw [ha t alpha, mixedCoeffUncurry_zero_fun, weightedCoeffSq_zero, weightedCoeffSq_zero]
    exact ⟨ENNReal.zero_ne_top, ENNReal.zero_ne_top⟩
  · intro t _ alpha _
    rw [ha t alpha, mixedCoeffUncurry_zero_fun, weightedCoeffSq_zero]
    exact ENNReal.zero_ne_top
  · intro t _
    rw [hfam t, xmidNorm_zero_fun]
    exact hM
  · intro t _ alpha k
    simp only [ha t alpha]
    exact aestronglyMeasurable_const
  · intro t _
    rw [hfam t, xlowNorm_zero_fun]
    exact hM
  · intro t _ alpha _
    rw [ha t alpha, l1L2Norm_zero_fun]
    exact ENNReal.zero_ne_top
  · simpa only [hf0] using C0.hf0
  · simpa only [hf0] using C0.hf0meas
  · simpa only [hf0] using C0.hf0measFibre
  · simpa only [hf0] using C0.hf0bound
  · simpa only [hf0] using C0.hf0boundOne
  · intro t _
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun alpha _ => ?_)) hM
    rw [ha t alpha, mixedCoeffUncurry_zero_fun, gevreyNormB_zero_fun]
  · intro t _
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun alpha _ => ?_)) hM
    rw [ha t alpha, mixedCoeffUncurry_zero_fun, gevreyNormB_zero_fun]

/-- **The regularized right-hand side is interval-integrable along a vanishing solution.**

It is the zero function on the forward half-line, by
`Limit.regProfileRhs_eq_zero_of_zero_solution`. -/
theorem intervalIntegrable_regProfileRhs_zero (P : LDParameters d) {eps : ℝ}
    (W : LatticeVec d → ℂ) (Z : RegProfileSolution P eps W)
    (ha : ∀ (t : ℝ) (alpha : Fin d → ℕ),
      Z.a t alpha = fun (_ : LatticeVec d) (_ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ))
    {t : ℝ} (ht : 0 ≤ t) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable
      (fun s => regProfileRhs eps W Z.f0 s (Z.a s) alpha k eta) volume 0 t := by
  have hbase : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume 0 t := intervalIntegrable_const
  refine hbase.congr ?_
  rw [Set.uIoc_of_le ht]
  intro s hs
  exact (regProfileRhs_eq_zero_of_zero_solution P W Z ha hs.1.le halpha k eta).symm

/-! ## The initial Cauchy datum only has to be pinned on a window -/

/-- **`Limit.EpsilonLimitSetup.hdata` from a datum pinned on a window only.**

The filter is `𝓝[positiveScalePairs] (0,0)`, so both scales are eventually below `εmax`, where the
two initial coefficient families coincide and the measured `X_low` distance is identically zero.
This is the windowed form of `Limit.tendsto_xlowNorm_initial_diff_of_common_datum`, and it is what
a padded family satisfies: padding changes the initial datum outside the window, and nothing on
this filter sees that.

Interval and regime: the punctured scale window `(0, εmax]`; no time binder.

Faithfulness: exact (hypothesis weakening of a landed helper; no source label). -/
theorem tendsto_xlowNorm_initial_diff_of_common_datum_on (P : LDParameters d) (q0 : ℝ)
    {W : LatticeVec d → ℂ} {f_in : (Fin d → ℕ) → MixedCoeffField d d} {epsMax : ℝ}
    (hepsMax : 0 < epsMax) (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (hinit : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, ∀ alpha : Fin d → ℕ,
      (S eps).a 0 alpha = f_in alpha) :
    Tendsto
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)))
      (𝓝[positiveScalePairs] (0, 0)) (𝓝 0) := by
  have hzero : ∀ p : ℝ × ℝ, p.1 ∈ Set.Ioc (0 : ℝ) epsMax → p.2 ∈ Set.Ioc (0 : ℝ) epsMax →
      xlowNorm P q0
          (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)) = 0 := by
    intro p hp1 hp2
    have hfield : ∀ alpha : Fin d → ℕ,
        mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)
          = (0 : CoeffIndex d d → ℂ) := by
      intro alpha
      rw [hinit p.1 hp1 alpha, hinit p.2 hp2 alpha, sub_self]
      rfl
    refine Finset.sum_eq_zero fun alpha _ => ?_
    simp only [hfield alpha, sobolevNormQ_zero_field]
  have hnbhd : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), p.1 < epsMax ∧ p.2 < epsMax := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), p.1 < epsMax :=
      (continuous_fst.tendsto ((0 : ℝ), (0 : ℝ))).eventually
        (eventually_lt_nhds hepsMax)
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), p.2 < epsMax :=
      (continuous_snd.tendsto ((0 : ℝ), (0 : ℝ))).eventually
        (eventually_lt_nhds hepsMax)
    exact h1.and h2
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hnbhd]
    with p hp hple
  exact (hzero p ⟨hp.1, hple.1.le⟩ ⟨hp.2, hple.2.le⟩).symm

end

end Limit

end LandauDamping
