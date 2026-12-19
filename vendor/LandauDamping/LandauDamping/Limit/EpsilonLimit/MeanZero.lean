import LandauDamping.Limit.EpsilonLimit.Main
import Mathlib.Analysis.Calculus.MeanValue

/-!
# R5 — conservation of the total perturbation mass, at the coefficient level

`cleanLD.tex`'s `thm:MV` hypothesizes `∫_{𝕋^d×ℝ^d} h_in = 0` on the initial perturbation.  In
mixed Fourier coordinates that integral is the *single* coefficient `ĥ_in(k, η)` at
`(k, η) = (0, 0)` — the **total mass mode**.  This module proves that the `ε`-limit's canonical
pointwise representative `EpsilonLimitSetup.limitCoeffRep` is constant in time at that mode, and
hence that a datum whose total mass mode vanishes keeps it vanishing for all time.

## Two statements, deliberately separated

The risk this module is written against (`_formalization/r5_mean_zero.blueprint.md`, risk ledger
item 1) is conflating two different facts.

* **Constancy** — `limitCoeffRep t 0 0` does not depend on `t`.  This is *unconditional*: no
  hypothesis on the initial datum enters.  It is the coefficient form of conservation of total
  mass, and it is what items 1–7 of the blueprint prove.
* **Vanishing** — `limitCoeffRep t 0 0 = 0`.  This is conditional on the mean-zero hypothesis, at
  the single mode `(0,0)` only, and is item 8.

Nothing here asserts, or could assert, that `limitCoeffRep t 0 η = 0` for `η ≠ 0`; that is the
false statement the ledger warns about, and the module docstring's next section says exactly why
even *constancy* fails at `η ≠ 0`.

## Correction to the blueprint's math-check: the mode is `(0,0)`, not `k = 0` at every `η`

The blueprint's math-check claims that at `k = 0` the whole right-hand side of `eq:unreg-profile`
vanishes "for every `η`, not just `η = 0`", on the strength of the multiplier `k_j` in
`bareFieldCoeff W b t k j = −i k_j Ŵ(k) b(k, tk)`.  **That is true of one summand and false of the
other**, and the difference is exactly the difference between total mass and a general zero-mode
frequency.

`shearDot t E u k η = ∑_l ∑_j E(l)_j u_j(k − l, η − t·l)` evaluates the field at the *internal*
mode `l`, not at the outer mode `k`.  So `bareFieldCoeff W b t 0 = 0` alone kills nothing; what
kills each summand is:

* **background summand** — `u = (∇_v f̂⁰)_α`, and `f̂⁰` is spatially homogeneous
  (`EpsilonLimitSetup.f0_eq_zero_of_ne`), so `u_j(0 − l, ·) = 0` unless `l = 0`, and the single
  surviving term `l = 0` carries the factor `E(0)_j = 0`.  This works at **every** `η`
  (`shearDot_bareFieldCoeff_gradVCoeff_zeroMode`).
* **quadratic summand** — `u = 𝒟ₜ a₀`, whose symbol at the shifted frequency is
  `i(η − t·k)_j` by the shear invariance `Nonlinear.dtSymbol_shift` (`lem:P15a-divfree`).  At
  `(k, η) = (0, 0)` that symbol is `0`, so every summand vanishes with no summability and no
  homogeneity input (`shearDot_dtMul_totalMass`).  At `k = 0` and `η ≠ 0` the symbol is `i η_j`,
  which is **not** zero, and no cancellation is available: `∂_t â₀(t, 0, η)` genuinely need not
  vanish there.

So the conserved quantity is the total mass `â₀(t, 0, 0)`, which is also precisely the quantity
`thm:MV`'s `∫ h_in = 0` constrains.  Every statement below is at that single mode.

## Scope: the coefficient level only

`thm:MV`'s hypothesis is an integral of a physical-space function, and **no physical-space `h_in`
object exists in this tree**: the initial-datum class `Limit.InitialClass` carries the Fourier-side
family `f_in : (Fin d → ℕ) → MixedCoeffField d d` directly.  The physical-to-coefficient half of R5
therefore cannot be built before the public-datum compiler and the physical reconstruction exist,
and this module does not attempt it: the mean-zero hypothesis is taken *as* a coefficient identity
on the initial datum.  Register entry `MATH-MAIN-mean-zero` stays open, narrowed to that half.

## Interval and regime

Every `d`, every kernel `W`, every equilibrium that is spatially homogeneous.  The constancy
statements run over the closed horizon `[0, T]` — the derivative is available on the open interval
`(0, T)` only (`EpsilonLimitSetup.hasDerivAt_limitCoeffRep`, whose interval restriction is the
already-recorded `MATH-P15E-pointwise-equation-endpoints`), and the boundary time `t = 0` is
reached by continuity of the representative (`EpsilonLimitSetup.continuousOn_limitCoeffRep`),
**not** by a derivative at `0`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MultiIndex PeriodicBox Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-! ## Items 1–2 — the two vanishing mechanisms of the right-hand side -/

/-- **Item 1, componentwise.**  The bare field has no zero spatial mode: the symbol carries the
factor `k_j`, which is `0` at `k = 0`.  This is the landed `bareFieldCoeff_zero` read at one
component, with no hypothesis on the coefficient field `b`. -/
theorem bareFieldCoeff_zero_apply (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ)
    (j : Fin d) : bareFieldCoeff W b t 0 j = 0 := by
  rw [bareFieldCoeff_zero W b t]
  rfl

/-- **Item 2, background summand.**  The background shear of a *bare* field against the velocity
gradient of a spatially homogeneous equilibrium vanishes at the zero spatial mode, at **every**
velocity frequency `η`.

Two facts compose: homogeneity of `f̂⁰` collapses the internal mode sum to the single term `l = k`
(`shearDot_gradVCoeff_of_homogeneous`), and at `k = 0` that term carries the vanishing field
`bareFieldCoeff W b t 0 = 0`.

faithfulness: exact helper. -/
theorem shearDot_bareFieldCoeff_gradVCoeff_zeroMode
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 → ∀ eta, f0 alpha m eta = 0)
    (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ) (alpha : Fin d → ℕ)
    (eta : EuclideanSpace ℝ (Fin d)) :
    shearDot t (bareFieldCoeff W b t) (gradVCoeff f0 alpha) 0 eta = 0 := by
  rw [shearDot_gradVCoeff_of_homogeneous hf0hom t (bareFieldCoeff W b t) alpha 0 eta]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [bareFieldCoeff_zero_apply W b t j, zero_mul]

/-- **Item 2, quadratic summand.**  The shear of an **arbitrary** field against the streaming
bracket `𝒟ₜ g` vanishes at the total mass mode `(k, η) = (0, 0)`.

The mechanism is the shear invariance of the streaming symbol, `Nonlinear.dtSymbol_shift`
(`lem:P15a-divfree` in Fourier variables): the bracket's symbol at the shifted frequency
`(0 − l, 0 − t·l)` is the symbol at `(0, 0)`, namely `i(0 − t·0)_j = 0`, independently of `l`.
Every summand is therefore zero, so no summability hypothesis is needed and nothing is assumed of
`E` or `g`.

This is the summand whose vanishing needs `η = 0`: at `k = 0` and `η ≠ 0` the symbol is `i η_j`,
which does not vanish.  See the module docstring.

faithfulness: exact helper. -/
theorem shearDot_dtMul_totalMass (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (g : MixedCoeffField d d) :
    shearDot t E (dtMul t g) (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  have hsym : ∀ j : Fin d,
      Nonlinear.dtSymbol t (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) j = 0 := by
    intro j
    rw [Nonlinear.dtSymbol_apply]
    simp
  have hterm : ∀ l : LatticeVec d,
      (∑ j : Fin d, E l j * dtMul t g j ((0 : LatticeVec d) - l)
          ((0 : EuclideanSpace ℝ (Fin d)) - t • latticeToEuclidean l)) = 0 := by
    intro l
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [dtMul_apply, Nonlinear.dtSymbol_shift, hsym j, zero_mul, mul_zero]
  rw [shearDot_apply]
  rw [tsum_congr hterm]
  exact tsum_zero

/-! ## Item 3 — the right-hand side of `eq:unreg-profile` at the total mass mode -/

/-- **Item 3.**  The whole right-hand side of `eq:unreg-profile` at the zeroth velocity moment
vanishes at the total mass mode `(k, η) = (0, 0)`, for every kernel `W`, every time `t` and every
coefficient family `a`, provided only that the equilibrium is spatially homogeneous.

Stated in the expanded form the landed equation statements use, so that it rewrites both
`EpsilonLimitSetup.hasDerivAt_limitCoeffRep`'s derivative and the record field
`FiniteMomentGevreyLimitOn.zeroMomentPointwiseEqn`'s.

faithfulness: exact helper. -/
theorem unregProfileRhs_totalMass {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 → ∀ eta, f0 alpha m eta = 0)
    (W : LatticeVec d → ℂ) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d) :
    -(shearDot t (bareFieldCoeff W (a 0) t) (gradVCoeff f0 0)) (0 : LatticeVec d)
          (0 : EuclideanSpace ℝ (Fin d))
        - unregQuad W t a 0 (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp only [unregQuad_zero]
  rw [shearDot_bareFieldCoeff_gradVCoeff_zeroMode hf0hom W (a 0) t 0
      (0 : EuclideanSpace ℝ (Fin d)), shearDot_dtMul_totalMass t
      (bareFieldCoeff W (a 0) t) (a 0)]
  ring

/-- Item 3 in `unregProfileRhs` spelling — the same statement, since `unregProfileRhs_apply` is
`rfl`. -/
theorem unregProfileRhs_apply_totalMass {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 → ∀ eta, f0 alpha m eta = 0)
    (W : LatticeVec d → ℂ) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d) :
    unregProfileRhs W f0 t a 0 (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) = 0 :=
  unregProfileRhs_totalMass hf0hom W t a

/-! ## Item 4 — the total mass mode has zero time derivative -/

/-- **Item 4.**  At the total mass mode the canonical representative has derivative `0` at every
interior horizon time.

This is `EpsilonLimitSetup.hasDerivAt_limitCoeffRep` (Stage D′ of the P15E pointwise packet) with
its right-hand side computed by item 3.  It is *unconditional* on the initial datum: nothing about
mean-zero enters here. -/
theorem EpsilonLimitSetup.hasDerivAt_limitCoeffRep_totalMass {P : LDParameters d}
    (D : EpsilonLimitSetup P) {Kf0 : ℝ}
    (hf0sup : ∀ xi : EuclideanSpace ℝ (Fin d), ‖D.f0 0 0 xi‖ ≤ Kf0)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) D.T) :
    HasDerivAt (fun s => D.limitCoeffRep s (0 : LatticeVec d)
      (0 : EuclideanSpace ℝ (Fin d))) 0 t := by
  have hhom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 → ∀ eta,
      D.f0 alpha m eta = 0 := fun alpha m hm eta => D.f0_eq_zero_of_ne alpha hm eta
  have h := D.hasDerivAt_limitCoeffRep hf0sup ht (0 : LatticeVec d)
    (0 : EuclideanSpace ℝ (Fin d))
  rwa [unregProfileRhs_apply_totalMass hhom D.W t (fun _ => D.limitCoeffRep t)] at h

/-- **Item 4, with the equilibrium hypothesis discharged.**  `EpsilonLimitEquationSetup` carries
the equilibrium admissibility class, so no sup bound is assumed. -/
theorem EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep_totalMass {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) :
    HasDerivAt (fun s => D.toEpsilonLimitSetup.limitCoeffRep s (0 : LatticeVec d)
      (0 : EuclideanSpace ℝ (Fin d))) 0 t :=
  D.toEpsilonLimitSetup.hasDerivAt_limitCoeffRep_totalMass D.norm_f0_zeroMode_le ht

/-! ## Items 5–6 — constancy on the open interval, and the `t = 0` boundary bridge -/

/-- **Items 5 and 6, in one step.**  A coefficient of the canonical representative that has
derivative `0` at every **interior** horizon time is constant on the **closed** horizon, boundary
time included.

Mathlib's `constant_of_has_deriv_right_zero` needs the one-sided derivative on `Ico a b`, which at
`a = 0` is not available (`MATH-P15E-pointwise-equation-endpoints`), so it is applied on `[c, T]`
for every `c > 0`; the initial time is then reached by continuity of the representative
(`EpsilonLimitSetup.continuousOn_limitCoeffRep`) along `𝓝[Ioi 0] 0`.  That is the whole content of
the boundary bridge: no derivative at `t = 0` is used or claimed.

The degenerate horizon `T = 0` is handled without hypothesis — there `[0, T] = {0}`.

faithfulness: exact helper (stated at an arbitrary `(k, η)`; the mode enters only through the
hypothesis). -/
theorem EpsilonLimitSetup.limitCoeffRep_eq_initial_of_hasDerivAt_zero {P : LDParameters d}
    (D : EpsilonLimitSetup P) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d))
    (hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) D.T,
      HasDerivAt (fun s' => D.limitCoeffRep s' k eta) 0 s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) :
    D.limitCoeffRep t k eta = D.limitCoeffRep 0 k eta := by
  set g : ℝ → ℂ := fun s => D.limitCoeffRep s k eta with hgdef
  change g t = g 0
  rcases eq_or_lt_of_le D.hT0 with hT | hT
  · -- The degenerate horizon `[0, T] = {0}`: nothing to prove.
    have ht0 : t = 0 := le_antisymm (hT ▸ ht.2) ht.1
    rw [ht0]
  · have hcont : ContinuousOn g (Set.Icc (0 : ℝ) D.T) :=
      D.continuousOn_limitCoeffRep k eta
    -- Constancy on `[c, T]` for every `c > 0`: the derivative is available on all of `Ico c T`.
    have hconst : ∀ c : ℝ, 0 < c → c ≤ D.T → ∀ x ∈ Set.Icc c D.T, g x = g c := by
      intro c hc hcT
      refine constant_of_has_deriv_right_zero
        (hcont.mono (Set.Icc_subset_Icc hc.le le_rfl)) ?_
      intro x hx
      exact (hderiv x ⟨lt_of_lt_of_le hc hx.1, hx.2⟩).hasDerivWithinAt
    have hval : ∀ s : ℝ, s ∈ Set.Ioc (0 : ℝ) D.T → g s = g D.T := fun s hs =>
      (hconst s hs.1 hs.2 D.T ⟨hs.2, le_rfl⟩).symm
    -- The punctured horizon is a neighbourhood of `0` from the right.
    have hmemIoc : Set.Ioc (0 : ℝ) D.T ∈ 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) := by
      have hIic : Set.Iic D.T ∈ 𝓝 (0 : ℝ) := Iic_mem_nhds hT
      have h := inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) hIic
      simpa only [Set.Ioi_inter_Iic] using h
    have hnw : 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) = 𝓝[Set.Ioc (0 : ℝ) D.T] (0 : ℝ) := by
      rw [nhdsWithin_restrict'' (Set.Ioi (0 : ℝ)) hmemIoc]
      congr 1
      exact Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self
    -- The boundary bridge: continuity at `0`, against the constant value on the interior.
    have h1 : Tendsto g (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 (g 0)) := by
      rw [hnw]
      exact (hcont 0 (Set.left_mem_Icc.2 hT.le)).mono_left
        (nhdsWithin_mono _ Set.Ioc_subset_Icc_self)
    have h2 : Tendsto g (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 (g D.T)) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hmemIoc] with s hs
      exact (hval s hs).symm
    have h0 : g 0 = g D.T := tendsto_nhds_unique h1 h2
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]
    · rw [hval t ⟨h, ht.2⟩, ← h0]

/-- **Item 6 — conservation of the total mass mode on a fixed horizon.**

The value of the canonical representative at the total mass mode is the same at every time of the
horizon as at the initial time.  *Unconditional* on the datum: this is constancy, not vanishing. -/
theorem EpsilonLimitSetup.limitCoeffRep_totalMass_eq_initial {P : LDParameters d}
    (D : EpsilonLimitSetup P) {Kf0 : ℝ}
    (hf0sup : ∀ xi : EuclideanSpace ℝ (Fin d), ‖D.f0 0 0 xi‖ ≤ Kf0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) :
    D.limitCoeffRep t (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d))
      = D.limitCoeffRep 0 (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) :=
  D.limitCoeffRep_eq_initial_of_hasDerivAt_zero 0 0
    (fun _s hs => D.hasDerivAt_limitCoeffRep_totalMass hf0sup hs) ht

/-- **Item 6, with the equilibrium hypothesis discharged.** -/
theorem EpsilonLimitEquationSetup.limitCoeffRep_totalMass_eq_initial {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T) :
    D.toEpsilonLimitSetup.limitCoeffRep t (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d))
      = D.toEpsilonLimitSetup.limitCoeffRep 0 (0 : LatticeVec d)
          (0 : EuclideanSpace ℝ (Fin d)) :=
  D.toEpsilonLimitSetup.limitCoeffRep_totalMass_eq_initial D.norm_f0_zeroMode_le ht

/-! ## Item 6b — the initial value of the representative, and the datum it comes from -/

/-- **The initial-datum bridge, in the form the landed bundle can support.**

`EpsilonLimitSetup` does **not** pin the regularized family's datum: its only initial-time field is
`hdata`, the statement that the `t = 0` carrier distances are Cauchy along the positive-scale
filter.  So the value `limitCoeffRep 0 k η` is identified with a datum exactly when the regularized
data agree at that mode, which is what this theorem hypothesizes; it is then the limit of a family
that is eventually constant.

This is the one place the blueprint was underspecified (its risk ledger item 2), and this is the
finding: the connection is not landed as a theorem about `InitialClass`, because
`EpsilonLimitSetup` carries no initial-datum field to connect it to.  A construction that builds
the scale family from an `InitialClass` supplies `hinit` by definitional unfolding. -/
theorem EpsilonLimitSetup.limitCoeffRep_zero_eq_of_regInit {P : LDParameters d}
    (D : EpsilonLimitSetup P) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) {c : ℂ}
    (hinit : ∀ eps : ℝ, 0 < eps → (D.S eps).a 0 0 k eta = c) :
    D.limitCoeffRep 0 k eta = c := by
  refine tendsto_nhds_unique
    (D.regZeroMoment_tendsto_limitCoeffRep ⟨le_rfl, D.hT0⟩ k eta) ?_
  refine Tendsto.congr' ?_ (tendsto_const_nhds (x := c)
    (f := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)))
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (hinit eps heps).symm

/-! ## Item 8 — conservation of a vanishing total mass, on a fixed horizon -/

/-- **Item 8 — the packet's deliverable, on a fixed horizon.**

Given the mean-zero hypothesis **at the single mode `(k, η) = (0, 0)`** — the coefficient-level
reading of `thm:MV`'s `∫ h_in = 0`, imposed on the regularized data — the canonical representative
of the `ε`-limit vanishes at that mode at every time of the horizon.

The mean-zero hypothesis is used *only* through `limitCoeffRep_zero_eq_of_regInit`, i.e. only to
evaluate the conserved constant.  The conservation itself
(`limitCoeffRep_totalMass_eq_initial`) is independent of it.

faithfulness: **weaker** than `thm:MV`'s mean-zero clause — the hypothesis is the coefficient
identity at `(0,0)` on the regularized initial data, not the physical integral
`∫_{𝕋^d×ℝ^d} h_in = 0`, because no physical-space datum object exists in this tree to integrate
(register `MATH-MAIN-mean-zero`, narrowed to that translation). -/
theorem EpsilonLimitSetup.limitCoeffRep_totalMass_eq_zero {P : LDParameters d}
    (D : EpsilonLimitSetup P) {Kf0 : ℝ}
    (hf0sup : ∀ xi : EuclideanSpace ℝ (Fin d), ‖D.f0 0 0 xi‖ ≤ Kf0)
    (hmean : ∀ eps : ℝ, 0 < eps →
      (D.S eps).a 0 0 (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) :
    D.limitCoeffRep t (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  rw [D.limitCoeffRep_totalMass_eq_initial hf0sup ht]
  exact D.limitCoeffRep_zero_eq_of_regInit 0 0 hmean

/-- **Item 8, with the equilibrium hypothesis discharged.** -/
theorem EpsilonLimitEquationSetup.limitCoeffRep_totalMass_eq_zero {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P)
    (hmean : ∀ eps : ℝ, 0 < eps →
      (D.toEpsilonLimitSetup.S eps).a 0 0 (0 : LatticeVec d)
        (0 : EuclideanSpace ℝ (Fin d)) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T) :
    D.toEpsilonLimitSetup.limitCoeffRep t (0 : LatticeVec d)
      (0 : EuclideanSpace ℝ (Fin d)) = 0 :=
  D.toEpsilonLimitSetup.limitCoeffRep_totalMass_eq_zero D.norm_f0_zeroMode_le hmean ht

/-- **Item 8, with the hypothesis carried by an initial-datum family.**

The shape an `InitialClass`-based construction produces: the scale family is pinned to a datum
`f_in` at `t = 0` (`hpin`, the regularized counterpart of `GlobalData13`'s
`∀ β, S.a 0 β = f_in β`), and the datum has zero total mass (`hmean`, the coefficient reading of
`∫ h_in = 0`). -/
theorem EpsilonLimitEquationSetup.limitCoeffRep_totalMass_eq_zero_of_datum {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (hpin : ∀ eps : ℝ, 0 < eps → (D.toEpsilonLimitSetup.S eps).a 0 0 = f_in 0)
    (hmean : f_in 0 (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T) :
    D.toEpsilonLimitSetup.limitCoeffRep t (0 : LatticeVec d)
      (0 : EuclideanSpace ℝ (Fin d)) = 0 :=
  D.limitCoeffRep_totalMass_eq_zero
    (fun eps heps => by rw [hpin eps heps]; exact hmean) ht

/-! ## Item 7 — the global horizon family -/

/-- **Item 7 — conservation of the total mass mode at every nonnegative time.**

The statement is at the representative belonging to the horizon `⌈t⌉ + 1`, exactly as the landed
`GlobalFiniteMomentGevreyLimit.hasDerivAt_limitCoeffRep_horizonCeil` is, and for the same reason:
`GlobalEpsilonLimitSetup.compatible` is an equality in the `L²` carrier and gives no pointwise
agreement of representatives across horizons (register
`MATH-P15E-global-pointwise-representative`).  Since `t` is *interior* to that horizon
(`GlobalEpsilonLimitSetup.lt_horizonCeil`), no equilibrium sup bound is needed: the derivative is
read off the record field.

*Unconditional* on the datum. -/
theorem GlobalFiniteMomentGevreyLimit.limitCoeffRep_totalMass_eq_initial_horizonCeil
    {P : LDParameters d} {BR BE BD : ℝ} (H : GlobalFiniteMomentGevreyLimit P BR BE BD)
    {t : ℝ} (ht : 0 ≤ t) :
    (H.setup.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitCoeffRep t
        (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d))
      = (H.setup.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitCoeffRep 0
          (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) := by
  set D : EpsilonLimitSetup P := (H.setup.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup with hD
  have hhom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 → ∀ eta,
      D.f0 alpha m eta = 0 := fun alpha m hm eta => D.f0_eq_zero_of_ne alpha hm eta
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) D.T,
      HasDerivAt (fun s' => D.limitCoeffRep s' (0 : LatticeVec d)
        (0 : EuclideanSpace ℝ (Fin d))) 0 s := by
    intro s hs
    have h := H.hasDerivAt_limitCoeffRep (Nat.ceil t + 1) hs (0 : LatticeVec d)
      (0 : EuclideanSpace ℝ (Fin d))
    rwa [unregProfileRhs_totalMass hhom D.W s (fun _ => D.limitCoeffRep s)] at h
  exact D.limitCoeffRep_eq_initial_of_hasDerivAt_zero 0 0 hderiv
    ⟨ht, (H.setup.lt_horizonCeil t).le⟩

/-- **Item 8 on the global horizon family.**  A datum with vanishing total mass mode at every
horizon keeps it vanishing at every nonnegative time.

The hypothesis is per-horizon because the horizon family's scale families are independent objects
in the landed bundle; a family built from one datum satisfies it uniformly. -/
theorem GlobalFiniteMomentGevreyLimit.limitCoeffRep_totalMass_eq_zero_horizonCeil
    {P : LDParameters d} {BR BE BD : ℝ} (H : GlobalFiniteMomentGevreyLimit P BR BE BD)
    (hmean : ∀ (n : ℕ) (eps : ℝ), 0 < eps →
      ((H.setup.horizon n).toEpsilonLimitSetup.S eps).a 0 0 (0 : LatticeVec d)
        (0 : EuclideanSpace ℝ (Fin d)) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (H.setup.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitCoeffRep t
      (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  rw [H.limitCoeffRep_totalMass_eq_initial_horizonCeil ht]
  exact (H.setup.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitCoeffRep_zero_eq_of_regInit
    0 0 (hmean (Nat.ceil t + 1))

/-! ## Item 9 — transfer to a scattering profile, as far as the tree allows -/

/-- **Item 9, in the only form available today.**  Any `t → ∞` limit of the conserved total mass
mode is zero.

The blueprint asks for the value `finf 0 (0,0)` of `Limit.scattering`'s profile.  That is **not
reachable**, for two independent reasons recorded in the module page and in the register:

* `Limit.scattering`'s `finf α` is a `coeFn` representative of a limit in
  `Lp ℂ 2 (coeffMeasure d d)`, and `coeffMeasure d d` is counting-measure ⊗ Lebesgue, so the single
  index `(0, 0)` is a **null set**: no pointwise value at that index is determined by the `L²`
  class, and a different representative of the same limit takes a different value there.  The
  conserved quantity lives at exactly one point of the frequency space, which is precisely what an
  `L²` carrier cannot see — the same obstruction that made the pointwise representative
  `limitCoeffRep` necessary for the `ε`-limit in the first place.
* `Limit.ScatteringData.f` is an independent hypothesis bundle; nothing in the tree yet identifies
  it with the `ε`-limit's `limitCoeffRep`, so there is no route from this module's conservation to
  that theorem's family even before the measure-theoretic obstruction.

What *is* provable, and is the whole content of the transfer, is the statement below: conservation
holds at every finite time, so whatever pointwise scattering profile is eventually constructed, its
total mass mode is `0`.  It is a one-line consequence, and it is stated so that the eventual
pointwise scattering profile inherits the conclusion by instantiation rather than by a re-proof. -/
theorem GlobalFiniteMomentGevreyLimit.scatteringTotalMass_eq_zero
    {P : LDParameters d} {BR BE BD : ℝ} (H : GlobalFiniteMomentGevreyLimit P BR BE BD)
    (hmean : ∀ (n : ℕ) (eps : ℝ), 0 < eps →
      ((H.setup.horizon n).toEpsilonLimitSetup.S eps).a 0 0 (0 : LatticeVec d)
        (0 : EuclideanSpace ℝ (Fin d)) = 0)
    {c : ℂ}
    (hc : Tendsto (fun t : ℝ =>
        (H.setup.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitCoeffRep t
          (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d))) atTop (𝓝 c)) :
    c = 0 := by
  refine tendsto_nhds_unique hc ?_
  refine Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℂ)) (f := (atTop : Filter ℝ)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  exact (H.limitCoeffRep_totalMass_eq_zero_horizonCeil hmean hs).symm

end

end Limit

end LandauDamping
