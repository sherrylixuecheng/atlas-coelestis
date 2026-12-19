import LandauDamping.Limit.BareCancel.Majorant

/-!
# R9 Stage 2b — the toolkit for a lattice family dominated by `Λ(ℓ)·c·⟨k,η⟩^{−2ρ}`

`Limit/BareCancel/Majorant.lean` proves that both integrands of `eq:P15a-exact-cancel` obey the
*same* pointwise majorant,

    ‖F_ℓ(η)‖  ≤  Λ(ℓ) · c · ⟨k, η⟩^{−2ρ} ,

with `Λ` summable on the lattice and `d < ρ`.  Every one of the seven measure-theoretic slots of
`Limit.CancelLicense` is one integration or one summation of that inequality, and **none of them
looks at what `F` is**.  So the whole of the analysis is collected here once, for an abstract
family `F`, and `Limit/BareCancel/License.lean` spends it twice — at the top-order integrand and at
the commutator's.

The four outputs, in the order the licence consumes them:

* `Limit.summable_of_latticeDominated` / `Limit.norm_tsum_le_latticeDominated` — the lattice series
  converges absolutely at each frequency, with a `k`-uniform majorant.
* `Limit.integrable_of_latticeDominated` — each row is Bochner integrable in `η`.
* `Limit.tsum_lintegral_enorm_ne_top_of_latticeDominated` — the row masses are jointly finite,
  which is `hint` verbatim.
* `Limit.integrable_tsum_of_latticeDominated` — the summed family is integrable, which is `hIA`
  and `hIC`.  Mathlib has no `integrable_tsum` at this version, so the tsum's measurability is
  built here from the partial sums, exactly as `Limit.aestronglyMeasurable_shearDot` does.

## Why `d < ρ` and nothing else

`Limit.integrable_mixedBracket_rpow_neg` and `Limit.summable_integral_mixedBracket_rpow_neg` are
the two facts about `⟨k,η⟩^{−2ρ}` that are used, and both hold exactly for `d < ρ`.  That single
threshold is therefore the whole arithmetic content of the unregularized derivation, and it is
what the class-order enlargement in the caller has to buy.

## Interval and regime

No time, no solution, no field: every statement here is about an arbitrary summable nonnegative
lattice profile `Λ`, an arbitrary nonnegative constant `c`, an arbitrary frozen lattice mode `k`
and every velocity frequency.  `ρ` is above the threshold `d` wherever an integral is taken and
unconstrained where only a sum is.

## Source

No source label: this is measure-theoretic infrastructure for the licences of
`eq:P15a-exact-cancel`.  Register entry `MATH-P15a-uniqueness-assembly` (residual (a)).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier Geometry MeasureTheory PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

section Dominated

variable {Λ : LatticeVec d → ℝ} {c rho : ℝ} {k : LatticeVec d}
  {F : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ}

/-! ## The lattice series at one frequency -/

/-- The dominated family is absolutely summable on the lattice, at every velocity frequency. -/
theorem summable_of_latticeDominated (hΛ : Summable Λ)
    (hF : ∀ (l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖F l η‖ ≤ Λ l * (c * mixedBracket k η ^ (-(2 * rho))))
    (η : EuclideanSpace ℝ (Fin d)) : Summable fun l : LatticeVec d => ‖F l η‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => hF l η)
    (hΛ.mul_right (c * mixedBracket k η ^ (-(2 * rho))))

/-- The lattice sum inherits the majorant, with the total mass `∑_ℓ Λ(ℓ)` in place of `Λ(ℓ)`. -/
theorem norm_tsum_le_latticeDominated (hΛ : Summable Λ)
    (hF : ∀ (l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖F l η‖ ≤ Λ l * (c * mixedBracket k η ^ (-(2 * rho))))
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖∑' l : LatticeVec d, F l η‖
      ≤ (∑' l : LatticeVec d, Λ l) * c * mixedBracket k η ^ (-(2 * rho)) := by
  have hs := summable_of_latticeDominated (F := F) hΛ hF η
  calc ‖∑' l : LatticeVec d, F l η‖ ≤ ∑' l : LatticeVec d, ‖F l η‖ :=
        norm_tsum_le_tsum_norm hs
    _ ≤ ∑' l : LatticeVec d, Λ l * (c * mixedBracket k η ^ (-(2 * rho))) :=
        Summable.tsum_le_tsum (fun l => hF l η) hs (hΛ.mul_right _)
    _ = (∑' l : LatticeVec d, Λ l) * c * mixedBracket k η ^ (-(2 * rho)) := by
        rw [tsum_mul_right]; ring

/-! ## Integrability in the velocity frequency -/

/-- Each row of a dominated family is Bochner integrable, by comparison with the bracket power. -/
theorem integrable_of_latticeDominated (hrho : (d : ℝ) < rho)
    (hFm : ∀ l : LatticeVec d,
      AEStronglyMeasurable (F l) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hF : ∀ (l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖F l η‖ ≤ Λ l * (c * mixedBracket k η ^ (-(2 * rho))))
    (l : LatticeVec d) :
    Integrable (F l) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine Integrable.mono' ((integrable_mixedBracket_rpow_neg hrho k).const_mul (Λ l * c))
    (hFm l) (Filter.Eventually.of_forall fun η => ?_)
  calc ‖F l η‖ ≤ Λ l * (c * mixedBracket k η ^ (-(2 * rho))) := hF l η
    _ = Λ l * c * mixedBracket k η ^ (-(2 * rho)) := by ring

/-- **`hint` in the abstract**: the row masses of a dominated family are jointly finite.

Each row's mass is `ENNReal.ofReal` of its `L¹` norm, which the majorant bounds by
`Λ(ℓ)·c·J(k)` with `J(k) = ∫⟨k,η⟩^{−2ρ}dη`; summing over the lattice replaces `Λ(ℓ)` by its total
mass, which is finite by hypothesis. -/
theorem tsum_lintegral_enorm_ne_top_of_latticeDominated (hrho : (d : ℝ) < rho)
    (hΛ : Summable Λ) (hΛ0 : ∀ l : LatticeVec d, 0 ≤ Λ l) (hc : 0 ≤ c)
    (hFm : ∀ l : LatticeVec d,
      AEStronglyMeasurable (F l) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hF : ∀ (l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖F l η‖ ≤ Λ l * (c * mixedBracket k η ^ (-(2 * rho)))) :
    (∑' l : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖F l η‖ₑ) ≠ ⊤ := by
  set J : ℝ := ∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * rho)) with hJ
  have hJ0 : (0 : ℝ) ≤ J := integral_mixedBracket_rpow_neg_nonneg rho k
  have hFint := integrable_of_latticeDominated (Λ := Λ) (c := c) (k := k) (F := F) hrho hFm hF
  have hrow : ∀ l : LatticeVec d,
      (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖F l η‖ₑ) ≤ ENNReal.ofReal (Λ l * c * J) := by
    intro l
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hFint l)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmono : (∫ η : EuclideanSpace ℝ (Fin d), ‖F l η‖)
        ≤ ∫ η : EuclideanSpace ℝ (Fin d), Λ l * c * mixedBracket k η ^ (-(2 * rho)) := by
      refine integral_mono (hFint l).norm
        ((integrable_mixedBracket_rpow_neg hrho k).const_mul (Λ l * c)) fun η => ?_
      calc ‖F l η‖ ≤ Λ l * (c * mixedBracket k η ^ (-(2 * rho))) := hF l η
        _ = Λ l * c * mixedBracket k η ^ (-(2 * rho)) := by ring
    calc (∫ η : EuclideanSpace ℝ (Fin d), ‖F l η‖)
        ≤ ∫ η : EuclideanSpace ℝ (Fin d), Λ l * c * mixedBracket k η ^ (-(2 * rho)) := hmono
      _ = Λ l * c * J := by rw [integral_const_mul, hJ]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hrow)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun l => mul_nonneg (mul_nonneg (hΛ0 l) hc) hJ0) ((hΛ.mul_right c).mul_right J)]
  exact ENNReal.ofReal_ne_top

/-! ## The summed family -/

/-- **`hIA`/`hIC` in the abstract**: the lattice sum of a dominated family is integrable.

Mathlib carries no `integrable_tsum` at this version, so the `tsum`'s measurability is built from
its partial sums — `MeasureTheory.aestronglyMeasurable_of_tendsto_ae` along
`Filter.atTop` on `Finset (LatticeVec d)`, exactly the route
`Limit.aestronglyMeasurable_shearDot` takes.  The finite-integral half is the majorant again, with
the total mass in place of the row mass. -/
theorem integrable_tsum_of_latticeDominated (hrho : (d : ℝ) < rho) (hΛ : Summable Λ)
    (hFm : ∀ l : LatticeVec d,
      AEStronglyMeasurable (F l) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hF : ∀ (l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖F l η‖ ≤ Λ l * (c * mixedBracket k η ^ (-(2 * rho)))) :
    Integrable (fun η : EuclideanSpace ℝ (Fin d) => ∑' l : LatticeVec d, F l η)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  have hpart : ∀ s : Finset (LatticeVec d),
      AEStronglyMeasurable (fun η : EuclideanSpace ℝ (Fin d) => ∑ l ∈ s, F l η)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro s
    have hfun : (fun η : EuclideanSpace ℝ (Fin d) => ∑ l ∈ s, F l η) = ∑ l ∈ s, F l := by
      funext η
      rw [Finset.sum_apply]
    rw [hfun]
    exact Finset.aestronglyMeasurable_sum s fun l _ => hFm l
  have hmeas : AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ∑' l : LatticeVec d, F l η)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine aestronglyMeasurable_of_tendsto_ae
      (Filter.atTop : Filter (Finset (LatticeVec d))) hpart ?_
    filter_upwards with η
    exact ((summable_of_latticeDominated (F := F) hΛ hF η).of_norm).hasSum
  refine Integrable.mono'
    ((integrable_mixedBracket_rpow_neg hrho k).const_mul ((∑' l : LatticeVec d, Λ l) * c))
    hmeas (Filter.Eventually.of_forall fun η => ?_)
  exact norm_tsum_le_latticeDominated (F := F) hΛ hF η

end Dominated

end

end Limit

end LandauDamping
