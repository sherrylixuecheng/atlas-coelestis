import LandauDamping.Limit.RegCauchy.Lin
import LandauDamping.Limit.RegCauchy.EnergyForward

/-!
# P15 Layer D — the regularized energy-input interface

The source differentiates each squared Sobolev norm before applying the finite-moment Grönwall
argument.  The available field-level differentiation theorem requires a locally integrable,
pointwise-in-frequency dominator for the energy derivative.  `RegClass` supplies integrated
Sobolev and Gevrey bounds, but no pointwise envelope from which that dominator can be constructed.
Moreover, the landed `energyDomFun` applies to a single `regProfileRhsZero` trajectory at Sobolev
order zero; it does not apply to the two-scale moment difference at order `q0`.

The local Gevrey domination and positive-time difference derivative are now implemented in
`EnergyGevrey.lean`, using the existing `gevWindowRhs_of_solution` outputs. Their scale-dependent
constants suffice for differentiation; an epsilon-uniform pointwise bound is unnecessary.
Rewriting to the split RHS and forward-endpoint assembly remain to be connected and validated.

This module retains the explicit fallback authorized by blueprint item 23 until that connection
is complete. The precise
per-moment derivative needed by the downstream squared-`xlowNorm` argument is packaged as
`RegEnergyInput`; `reg_energy_input` is its typed projection.  No equation, derivative, or
right-hand side is added to `RegClass`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-- The raw difference equation is the linear-plus-remainder equation used by the energy
estimate. All summability premises follow from the existing positive-scale classes. -/
theorem regProfileRhs_sub_eq_diff {P : LDParameters d} {eps eps' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P eps W} {S' : RegProfileSolution P eps' W}
    (C : RegClass P eps W q0 T M C_W gamma N S)
    (C' : RegClass P eps' W q0 T M C_W gamma N S')
    (hf0 : S.f0 = S'.f0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    regProfileRhs eps W S.f0 t (S.a t) alpha -
        regProfileRhs eps' W S'.f0 t (S'.a t) alpha =
      diffLinMoment eps W t (S.a t) (S'.a t) (gradVCoeff S.f0 alpha) alpha +
        diffRemMoment eps eps' W t (S'.a t) (gradVCoeff S.f0 alpha) alpha := by
  have ht0 : t ∈ Set.Ici (0 : ℝ) := ht.1
  have hz : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2)) := by
    simp [mem_multiIndexLeDeg]
  have hb := mixedCoeffL2_of_gevrey_ne_top P t (S.a t 0) (C.hfinTop t ht0 0 hz)
  have hb' := mixedCoeffL2_of_gevrey_ne_top P t (S'.a t 0) (C'.hfinTop t ht0 0 hz)
  have L := regDiffLicense_of_class C C'
  funext k eta
  have hd := diff_hasDerivAt_moment S S' hf0 C.heps ht.1 halpha
    (C.hmeasfib t ht0 0) hb (C'.hmeasfib t ht0 0) hb' k eta
    (fun beta => (L.hmomSS t ht beta).summable_shearTerm k eta)
    (fun beta => (L.hmomSS' t ht beta).summable_shearTerm k eta)
    (fun beta => (L.hmomS'S' t ht beta).summable_shearTerm k eta)
    (fun beta => (L.hmomS'S'eps' t ht beta).summable_shearTerm k eta)
    (fun beta => (L.hmomS'eps'S' t ht beta).summable_shearTerm k eta)
    ((L.hgradS t ht alpha halpha).summable_shearTerm k eta)
    ((L.hgradS' t ht alpha halpha).summable_shearTerm k eta)
    ((L.hgradS'eps' t ht alpha halpha).summable_shearTerm k eta)
  have hdRaw := (S.heqn t ht.1 alpha halpha k eta).sub
    (S'.heqn t ht.1 alpha halpha k eta)
  simpa only [regProfileRhs_apply, Pi.sub_apply, Pi.add_apply] using hdRaw.unique hd

/-- The residual energy-differentiation input for the regularized Cauchy argument.

This is exactly the per-time, per-retained-moment `HasDerivAt` hypothesis consumed by
`sq_xlowNorm_hasDerivAt`.  Its derivative is the full landed difference vector field
`diffLinMoment + diffRemMoment`; no estimate or equation is hidden in the predicate. -/
def RegEnergyInput (P : LDParameters d) {eps eps' : ℝ} (W : LatticeVec d → ℂ)
    (q0 T : ℝ) (S : RegProfileSolution P eps W) (S' : RegProfileSolution P eps' W) : Prop :=
  ContinuousOn (fun t => sqXlow P q0 (S.a t - S'.a t)) (Set.Icc (0 : ℝ) T) ∧
  ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    HasDerivAt
      (fun s => sobolevNormQ q0
        (mixedCoeffUncurry ((S.a s - S'.a s) alpha)) ^ 2)
      (2 * (coeffPairing
        (sobolevMulCoeff q0 ((S.a t - S'.a t) alpha))
        (sobolevMulCoeff q0
          (diffLinMoment eps W t (S.a t) (S'.a t) (gradVCoeff S.f0 alpha) alpha
            + diffRemMoment eps eps' W t (S'.a t) (gradVCoeff S.f0 alpha) alpha))).re) t

/-- Blueprint item 23, in its authorized fallback form: extract the exact squared-energy
derivative at one time and retained velocity moment from `RegEnergyInput`. -/
theorem reg_energy_input {P : LDParameters d} {eps eps' : ℝ} {W : LatticeVec d → ℂ}
    {q0 T : ℝ} {S : RegProfileSolution P eps W} {S' : RegProfileSolution P eps' W}
    (henergy : RegEnergyInput P W q0 T S S') {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    HasDerivAt
      (fun s => sobolevNormQ q0
        (mixedCoeffUncurry ((S.a s - S'.a s) alpha)) ^ 2)
      (2 * (coeffPairing
        (sobolevMulCoeff q0 ((S.a t - S'.a t) alpha))
        (sobolevMulCoeff q0
          (diffLinMoment eps W t (S.a t) (S'.a t) (gradVCoeff S.f0 alpha) alpha
            + diffRemMoment eps eps' W t (S'.a t) (gradVCoeff S.f0 alpha) alpha))).re) t :=
  henergy.2 t ht alpha halpha

/-- The forward energy input is derived from the existing fixed-scale Gevrey windows of
the constructed solutions. No derivative at zero and no uniform pointwise constant is needed. -/
theorem regEnergyInput_of_gevWindowRhs {P : LDParameters d} {eps eps' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P eps W} {S' : RegProfileSolution P eps' W}
    (C : RegClass P eps W q0 T M C_W gamma N S)
    (C' : RegClass P eps' W q0 T M C_W gamma N S')
    (hf0 : S.f0 = S'.f0)
    (hgev : ∀ T : ℝ, ∃ l G : ℝ, lam P 0 < l ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound l P.s G (S.a s alpha) ∧
          GevBound l P.s G (regProfileRhs eps W S.f0 s (S.a s) alpha))
    (hgev' : ∀ T : ℝ, ∃ l G : ℝ, lam P 0 < l ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound l P.s G (S'.a s alpha) ∧
          GevBound l P.s G (regProfileRhs eps' W S'.f0 s (S'.a s) alpha)) :
    RegEnergyInput P W q0 T S S' := by
  constructor
  · apply continuousOn_sqXlow
    intro alpha halpha
    exact regProfileDifference_energy_continuousOn P q0 S S' hgev hgev' halpha
  · intro t ht alpha halpha
    have hd := regProfileDifference_energy_hasDerivAt P q0 S S' hgev hgev' ht.1 halpha
    rw [regProfileRhs_sub_eq_diff C C' hf0 ⟨ht.1.le, ht.2.le⟩ halpha] at hd
    exact hd

end

end Limit

end LandauDamping
