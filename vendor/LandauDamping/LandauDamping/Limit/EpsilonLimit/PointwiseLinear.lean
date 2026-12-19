import LandauDamping.Limit.EpsilonLimit.PointwiseRep

/-!
# P15 Layer E — pointwise convergence of the linear (background) term at `α = 0`

`eq:reg-profile`'s right-hand side has two summands.  This module passes the **linear** one to the
limit, pointwise in the frequency `(k, η)`:

    regBg ε W t (a_ε(t)_0) (∇_v f̂⁰)_0  ⟶  𝓕[â_0^∞(t)] · (∇_v f̂⁰)_0 ,

where the limiting field is the *bare* one attached to the canonical continuous representative
`EpsilonLimitSetup.limitCoeffRep` of `PointwiseRep.lean`.

**Why this costs nothing analytically.**  The shear sum defining both sides is a `tsum` over
internal lattice modes, but the second factor `gradVCoeff f0 0` is the coefficient field of
`∇_v f⁰`, and `f⁰` is spatially homogeneous — so it lives on the single mode `k = 0` and
`shearDot_of_homogeneous` collapses the whole `tsum` to a **finite** sum over `Fin d`, with no
summability hypothesis at all.  What is left is `d` products of a convergent field mode
(`EpsilonLimitSetup.regFieldCoeff_tendsto`, identified with the bare field by
`EpsilonLimitSetup.limitFieldCoeff_eq_bare`) against a fixed, scale-independent datum.  The genuine
tail estimate the quadratic term needs is `PointwiseShear.lean`'s business, not this module's.

**Scope: `α = 0` only**, the locked scope of
`_formalization/p15e_nonlinear_graph_pointwise_replan.md`.  The homogeneous collapse itself is
`α`-free, and is stated at every `α`; only the convergence statement is specialized, because it
consumes `limitCoeffRep`, which exists at `α = 0` only.

Interval and regime: every horizon time `t ∈ [0, T]`, every mode `k`, every velocity frequency `η`,
along the full positive-scale filter `𝓝[Ioi 0] 0`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-! ## The scale-independent equilibrium -/

/-- The equilibrium velocity-moment family shared by every scale of an `EpsilonLimitSetup`.

`EpsilonLimitSetup.hf0` says all the regularized solutions carry the *same* `f̂⁰`; this names it,
so that the limiting equation can be written without mentioning a scale. -/
noncomputable def EpsilonLimitSetup.f0 {P : LDParameters d} (D : EpsilonLimitSetup P) :
    (Fin d → ℕ) → MixedCoeffField d d :=
  (D.S 0).f0

/-- Every scale's equilibrium is the named one. -/
theorem EpsilonLimitSetup.S_f0_eq {P : LDParameters d} (D : EpsilonLimitSetup P) (eps : ℝ) :
    (D.S eps).f0 = D.f0 :=
  D.hf0 eps 0

/-- The named equilibrium is spatially homogeneous, hence supported on the zero mode. -/
theorem EpsilonLimitSetup.f0_eq_zero_of_ne {P : LDParameters d} (D : EpsilonLimitSetup P)
    (alpha : Fin d → ℕ) {k : LatticeVec d} (hk : k ≠ 0)
    (eta : EuclideanSpace ℝ (Fin d)) :
    D.f0 alpha k eta = 0 :=
  (D.S 0).hf0hom alpha k hk eta

/-! ## The homogeneous collapse of the background shear sum -/

/-- **A homogeneous equilibrium's velocity gradient lives on the zero mode.**

Both summands of `gradVCoeff` carry a factor `f̂⁰_β(k, η)` — at `β = α` and at `β = α − e_j` — so
the zero-mode support of `f̂⁰` passes to the gradient with no computation. -/
theorem gradVCoeff_eq_zero_of_homogeneous {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (alpha : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 → ∀ eta, f0 alpha k eta = 0)
    (alpha : Fin d → ℕ) (j : Fin d) {k : LatticeVec d} (hk : k ≠ 0)
    (eta : EuclideanSpace ℝ (Fin d)) :
    gradVCoeff f0 alpha j k eta = 0 := by
  rw [gradVCoeff_apply, hf0hom alpha k hk eta, hf0hom (alpha - Pi.single j 1) k hk eta,
    mul_zero, mul_zero, add_zero]

/-- **The background shear sum is a finite sum.**  `shearDot_of_homogeneous` at the velocity
gradient of a zero-mode-supported equilibrium: the `tsum` over internal modes has exactly one
surviving term, at `ℓ = k`. -/
theorem shearDot_gradVCoeff_of_homogeneous {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (alpha : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 → ∀ eta, f0 alpha k eta = 0)
    (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (alpha : Fin d → ℕ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    shearDot t E (gradVCoeff f0 alpha) k eta
      = ∑ j : Fin d, E k j *
          gradVCoeff f0 alpha j 0 (eta - t • latticeToEuclidean k) :=
  shearDot_of_homogeneous t E (gradVCoeff f0 alpha)
    (fun j _m hm eta' => gradVCoeff_eq_zero_of_homogeneous hf0hom alpha j hm eta') k eta

/-! ## Item 6 — pointwise convergence of the linear term -/

/-- **Stage B′, item 6.**  The linear (background) summand of `eq:reg-profile` converges, pointwise
at every frequency, to the corresponding summand of `eq:unreg-profile` evaluated at the canonical
continuous representative.

The `ε`-dependence sits entirely in the field factor, which converges by
`EpsilonLimitSetup.regFieldCoeff_tendsto`; `EpsilonLimitSetup.limitFieldCoeff_eq_bare` identifies
its limit with the bare field of `limitCoeffRep`.  The remaining factor is scale-independent
data. -/
theorem EpsilonLimitSetup.regBg_zero_tendsto {P : LDParameters d} (D : EpsilonLimitSetup P)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun eps => regBg eps D.W t ((D.S eps).a t 0) (gradVCoeff D.f0 0) k eta)
      (𝓝[Set.Ioi 0] 0)
      (𝓝 (shearDot t (bareFieldCoeff D.W (D.limitCoeffRep t) t) (gradVCoeff D.f0 0) k eta)) := by
  have hhom : ∀ (alpha : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 → ∀ eta',
      D.f0 alpha m eta' = 0 := fun alpha m hm eta' => D.f0_eq_zero_of_ne alpha hm eta'
  have hleft : ∀ eps : ℝ,
      regBg eps D.W t ((D.S eps).a t 0) (gradVCoeff D.f0 0) k eta
        = ∑ j : Fin d, fieldCoeff eps D.W ((D.S eps).a t 0) t k j *
            gradVCoeff D.f0 0 j 0 (eta - t • latticeToEuclidean k) := by
    intro eps
    rw [regBg]
    exact shearDot_gradVCoeff_of_homogeneous hhom t _ 0 k eta
  have hright : shearDot t (bareFieldCoeff D.W (D.limitCoeffRep t) t) (gradVCoeff D.f0 0) k eta
      = ∑ j : Fin d, bareFieldCoeff D.W (D.limitCoeffRep t) t k j *
          gradVCoeff D.f0 0 j 0 (eta - t • latticeToEuclidean k) :=
    shearDot_gradVCoeff_of_homogeneous hhom t _ 0 k eta
  rw [hright]
  simp only [hleft]
  refine tendsto_finsetSum _ fun j _ => ?_
  refine Tendsto.mul_const _ ?_
  have hfield := D.regFieldCoeff_tendsto ⟨t, ht⟩ k j
  rw [D.limitFieldCoeff_eq_bare ⟨t, ht⟩ k j, ← D.limitCoeffRep_of_mem ht] at hfield
  exact hfield

end

end Limit

end LandauDamping
