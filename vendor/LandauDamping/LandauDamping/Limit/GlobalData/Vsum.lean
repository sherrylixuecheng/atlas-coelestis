import LandauDamping.Limit.GlobalData.TimeReg
import LandauDamping.Gevrey.Density.Easy

/-!
# P23 Layer I item I7 — `GlobalData13.hV`, measurability of the `V`-sum

Blueprint item I7 of `_formalization/p23_globaldata_assembly.blueprint.md` §4. One idea: the
`ℝ≥0∞`-valued lattice sum of `lem:P11-lsum`,

    V(τ,k) = ∑_{ℓ≠0} ⟨ℓ, τℓ⟩^{1−σ} · ϱ(τ,ℓ) · Φ^♯(τ, k−ℓ) ,

is measurable in `τ` because each of its three factors is, and the index set is countable
(`Measurable.ennreal_tsum`).

## ⚠ `Density.Phisharp` is an **uncountable** supremum

`Φ^♯(τ,n) = ⨆_{η ∈ ℝ^d} 𝖡(τ;n,η)·|â(τ,n,η)|` is a supremum over a continuum, and a pointwise
supremum over an uncountable index set is **not** measurable in general — `Measurable.iSup` asks
for `[Countable ι]` and there is no way around that hypothesis. What rescues the statement is joint
continuity of the fibre in `(τ, η)` (P23 item H1): a continuous function attains the same supremum
over a dense sequence as over the whole space, because `{η | f η ≤ S}` is closed and contains a
dense set. `EuclideanSpace ℝ (Fin d)` is separable, so `TopologicalSpace.denseSeq` supplies the
sequence and the supremum becomes countable.

This is the only place in Layer I where H1's *joint* statement is used for something other than
feeding a landed engine — and it is exactly the step that separate continuity in `τ` and in `η`
would not support.

## The other two factors

`Density.varrho` is `⟨τ⟩^b·𝒜(τ;ℓ,ℓτ)·|ρ̂_ε(τ,ℓ)|` pushed into `ℝ≥0∞`, and all three of its real
factors are continuous in `τ` — the last by P23 item H2
(`Limit.continuous_densityTrace_of_envBound`). The weight `⟨ℓ, τℓ⟩^{1−σ}` is continuous by
`CylinderFourier.continuous_mixedBracket` at a positive base.

## Interval and regime

Every real `τ`, every mode `k`; `0 < ε`, `q₀ > d`, a coefficient family with the pointwise envelope
`Limit.EnvBound q₀ (Sb s) (b s)`, a window-bounded budget and jointly continuous fibres. No
positivity of `τ` is used, where `GlobalData13.hV` (P13 H38) asks for measurability on all of `ℝ`.

## Source

`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, `thm:P13-main` H38; the summed object
is `def:P11-profiles`/`lem:P11-lsum` of
`IntakeTex/P11_density_source_easy_terms_pedantic.tex`, landed as `Density.Vsum`.

## Main theorems

* `measurable_Phisharp_of_cont` — the uncountable fibre supremum is measurable in time.
* `measurable_varrho_of_solution` — the weighted density coefficient is measurable in time.
* `measurable_Vsum_of_solution` — **I7**, `GlobalData13.hV`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The fibre supremum -/

/-- **`Density.Phisharp` is measurable in time**, at every mode, as soon as the fibre is jointly
continuous in `(τ, η)`.

The supremum over the continuum `ℝ^d` is replaced by a supremum over `TopologicalSpace.denseSeq`,
which is legitimate because `{η | f(τ,η) ≤ S}` is closed for the continuous `f` and contains a
dense set; `Measurable.iSup` then applies to the countable family. See the module docstring for why
the joint hypothesis is not avoidable.

Faithfulness: exact (no source label). -/
theorem measurable_Phisharp_of_cont (P : LDParameters d) {a : ℝ → MixedCoeffField d d}
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => a p.1 m p.2)
    (n : LatticeVec d) :
    Measurable fun tau : ℝ => Density.Phisharp P a tau n := by
  classical
  have hlam : Continuous (lam P) := (differentiable_lam P).continuous
  have hmb : Continuous fun η : EuclideanSpace ℝ (Fin d) => mixedBracket n η :=
    continuous_mixedBracket n
  have hmbne : ∀ η : EuclideanSpace ℝ (Fin d), mixedBracket n η ≠ 0 :=
    fun η => (mixedBracket_pos n η).ne'
  -- ⚠ the two legs are proved separately at the *fibre* level: restricting a joint statement by
  -- `Continuous.comp` against an ascribed type does not terminate on this integrand.
  have hBfib : ∀ tau : ℝ, Continuous fun η : EuclideanSpace ℝ (Fin d) => symbolB P tau n η := by
    intro tau
    have hrw : (fun η : EuclideanSpace ℝ (Fin d) => symbolB P tau n η)
        = fun η : EuclideanSpace ℝ (Fin d) =>
          Real.exp (lam P tau * mixedBracket n η ^ P.s)
            * mixedBracket n η ^ (P.sigma + 1) := funext fun η => symbolB_eq P tau n η
    rw [hrw]
    exact (Real.continuous_exp.comp
        (continuous_const.mul (hmb.rpow_const fun η => Or.inl (hmbne η)))).mul
      (hmb.rpow_const fun η => Or.inl (hmbne η))
  have hBtime : ∀ η : EuclideanSpace ℝ (Fin d),
      Continuous fun tau : ℝ => symbolB P tau n η := by
    intro η
    have hrw : (fun tau : ℝ => symbolB P tau n η)
        = fun tau : ℝ => Real.exp (lam P tau * mixedBracket n η ^ P.s)
            * mixedBracket n η ^ (P.sigma + 1) := funext fun tau => symbolB_eq P tau n η
    rw [hrw]
    exact (Real.continuous_exp.comp (hlam.mul continuous_const)).mul continuous_const
  have hafib : ∀ tau : ℝ, Continuous fun η : EuclideanSpace ℝ (Fin d) => a tau n η :=
    fun tau => (hcont n).comp (continuous_const.prodMk continuous_id)
  have hatime : ∀ η : EuclideanSpace ℝ (Fin d), Continuous fun tau : ℝ => a tau n η :=
    fun η => (hcont n).comp (continuous_id.prodMk continuous_const)
  -- the dense sequence of the velocity-frequency space, kept opaque
  obtain ⟨u, hdense⟩ : ∃ u : ℕ → EuclideanSpace ℝ (Fin d), Dense (Set.range u) :=
    ⟨TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)),
      TopologicalSpace.denseRange_denseSeq _⟩
  have hcount : ∀ tau : ℝ, Density.Phisharp P a tau n
      = ⨆ m : ℕ, ENNReal.ofReal (symbolB P tau n (u m) * ‖a tau n (u m)‖) := by
    intro tau
    have hfib : Continuous fun η : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (symbolB P tau n η * ‖a tau n η‖) :=
      ENNReal.continuous_ofReal.comp ((hBfib tau).mul (hafib tau).norm)
    refine le_antisymm ?_ (iSup_le fun m => Density.le_Phisharp P a tau n (u m))
    rw [Density.Phisharp]
    refine iSup_le fun η => ?_
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin d) |
        ENNReal.ofReal (symbolB P tau n y * ‖a tau n y‖)
          ≤ ⨆ m : ℕ, ENNReal.ofReal (symbolB P tau n (u m) * ‖a tau n (u m)‖)} :=
      isClosed_le hfib continuous_const
    have hsub : Set.range u ⊆ {y : EuclideanSpace ℝ (Fin d) |
        ENNReal.ofReal (symbolB P tau n y * ‖a tau n y‖)
          ≤ ⨆ m : ℕ, ENNReal.ofReal (symbolB P tau n (u m) * ‖a tau n (u m)‖)} := by
      rintro _ ⟨m, rfl⟩
      exact le_iSup
        (fun m : ℕ => ENNReal.ofReal (symbolB P tau n (u m) * ‖a tau n (u m)‖)) m
    have hall := hclosed.closure_subset_iff.2 hsub
    rw [hdense.closure_eq] at hall
    exact hall (Set.mem_univ η)
  have hmeas : ∀ m : ℕ, Measurable fun tau : ℝ =>
      ENNReal.ofReal (symbolB P tau n (u m) * ‖a tau n (u m)‖) := fun m =>
    (ENNReal.continuous_ofReal.comp
      ((hBtime (u m)).mul (hatime (u m)).norm)).measurable
  rw [funext hcount]
  exact Measurable.iSup hmeas

/-! ## The weighted density coefficient -/

/-- **`Density.varrho` is continuous in time at the regularized density**, hence measurable.

Three continuous real factors: the Japanese bracket at a real exponent, the streaming symbol
(`Volterra.Resolvent.continuous_streamSymbolA`) and the density trace (P23 item H2).

Faithfulness: exact. -/
theorem measurable_varrho_of_solution (P : LDParameters d) {ε q0 : ℝ} (hε : 0 < ε)
    (hd : (d : ℝ) < q0) {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    (l : LatticeVec d) :
    Measurable fun tau : ℝ =>
      Density.varrho P (fun t k' => densityTrace ε (b t) t k') tau l := by
  have hjbr : Continuous fun tau : ℝ => jbr tau ^ P.b :=
    continuous_jbr.rpow_const fun tau => Or.inl (jbr_pos tau).ne'
  have hA : Continuous fun tau : ℝ => streamSymbolA P tau l :=
    Volterra.Resolvent.continuous_streamSymbolA P l
  have hrho : Continuous fun tau : ℝ => densityTrace ε (b tau) tau l :=
    continuous_densityTrace_of_envBound hε hd henv hSloc hcont l
  have hprod : Continuous fun tau : ℝ =>
      jbr tau ^ P.b * streamSymbolA P tau l * ‖densityTrace ε (b tau) tau l‖ :=
    (hjbr.mul hA).mul hrho.norm
  simp only [Density.varrho]
  exact ENNReal.measurable_ofReal.comp hprod.measurable

/-! ## I7 -/

/-- **P23 item I7 — `GlobalData13.hV` (P13 H38)**: the `V`-sum is measurable in time, at every
mode, at the regularized density of a solution-shaped coefficient family.

`Measurable.ennreal_tsum` over the countable punctured lattice, at the three measurable factors:
the mixed-bracket weight (continuous), `Density.varrho` (continuous) and `Density.Phisharp` (the
dense-sequence argument above).

Interval and regime: every real `τ`, every mode.

Faithfulness: exact — the statement is the `GlobalData13` field verbatim at the §3 pinnings
`A := b`, `rho := fun t k => densityTrace ε (b t) t k`. -/
theorem measurable_Vsum_of_solution (P : LDParameters d) {ε q0 : ℝ} (hε : 0 < ε)
    (hd : (d : ℝ) < q0) {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    (k : LatticeVec d) :
    Measurable fun tau : ℝ =>
      Density.Vsum P b (fun t k' => densityTrace ε (b t) t k') tau k := by
  classical
  simp only [Density.Vsum]
  refine Measurable.tsum fun l => ?_
  have hw : Continuous fun tau : ℝ =>
      mixedBracket l.1 (tau • latticeToEuclidean l.1) ^ (1 - P.sigma) := by
    refine Continuous.rpow_const ?_ ?_
    · exact (continuous_mixedBracket l.1).comp (continuous_id.smul continuous_const)
    · exact fun tau => Or.inl (mixedBracket_pos l.1 _).ne'
  have hwm : Measurable fun tau : ℝ =>
      ENNReal.ofReal (mixedBracket l.1 (tau • latticeToEuclidean l.1) ^ (1 - P.sigma)) :=
    ENNReal.measurable_ofReal.comp hw.measurable
  have hvar := measurable_varrho_of_solution P hε hd henv hSloc hcont l.1
  have hphi := measurable_Phisharp_of_cont P hcont (k - l.1)
  exact (hwm.mul hvar).mul hphi

end

end Limit

end LandauDamping
