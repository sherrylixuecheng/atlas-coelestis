import LandauDamping.Limit.EpsilonLimit.Main
import LandauDamping.Limit.EpsilonLimit.UniformField.Family

/-!
# One regularized scale family across every finite horizon

This is the common carrier used by the final forward-time assembly.  In addition to the
low-norm overlap stored by `GlobalEpsilonLimitSetup`, it records that every horizon was built from
the same positive-scale solution family.  Pointwise agreement of retained representatives is a
theorem about that common family, rather than an extra field of this structure.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-- A coherent family of finite-horizon limits constructed from one regularized scale family. -/
structure CommonScaleLimitFamily (P : LDParameters d) (W : LatticeVec d → ℂ)
    (S : ∀ eps : ℝ, RegProfileSolution P eps W) where
  horizon : ℕ → EpsilonLimitEquationSetup P
  cover : ∀ n : ℕ, (n : ℝ) ≤ (horizon n).toEpsilonLimitSetup.T
  hW : ∀ n : ℕ, (horizon n).toEpsilonLimitSetup.W = W
  hf0 : ∀ (n : ℕ) (eps : ℝ), (horizon n).toEpsilonLimitSetup.f0 = (S eps).f0
  hS : ∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
    ((horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha
  compatible : ∀ m n : ℕ, ∀ t : ℝ,
    (hm : t ∈ Set.Icc (0 : ℝ) (horizon m).toEpsilonLimitSetup.T) →
    (hn : t ∈ Set.Icc (0 : ℝ) (horizon n).toEpsilonLimitSetup.T) →
    (horizon m).toEpsilonLimitSetup.limitCurve ⟨t, hm⟩ =
      (horizon n).toEpsilonLimitSetup.limitCurve ⟨t, hn⟩

/-- Forget the common positive-scale family while retaining low-norm horizon coherence. -/
def CommonScaleLimitFamily.toGlobalEpsilonLimitSetup {P : LDParameters d}
    {W : LatticeVec d → ℂ} {S : ∀ eps : ℝ, RegProfileSolution P eps W}
    (G : CommonScaleLimitFamily P W S) : GlobalEpsilonLimitSetup P where
  horizon := G.horizon
  cover := G.cover
  compatible := G.compatible

/-- Compatibility of fixed-horizon setups whose positive-scale profiles are the supplied common
family.  The `RegClass` witnesses used to embed those profiles may differ by horizon, but at every
positive scale both embeddings represent the same measurable coefficient family.

The two setups must also share the Sobolev order `q0`: the carrier embedding `xlowLpOf` weights
the coefficients by `sobolevWeight q0`, so distinct orders give distinct points of `XlowLp P` even
for one and the same coefficient family. -/
theorem limitCurve_eq_of_common_regFamily {P : LDParameters d}
    {W : LatticeVec d → ℂ} {S : ∀ eps : ℝ, RegProfileSolution P eps W}
    (D E : EpsilonLimitEquationSetup P)
    (hq0 : D.toEpsilonLimitSetup.q0 = E.toEpsilonLimitSetup.q0)
    (hDS : ∀ (eps t : ℝ) (alpha : Fin d → ℕ),
      (D.toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
    (hES : ∀ (eps t : ℝ) (alpha : Fin d → ℕ),
      (E.toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
    {t : ℝ} (htD : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T)
    (htE : t ∈ Set.Icc (0 : ℝ) E.toEpsilonLimitSetup.T) :
    D.toEpsilonLimitSetup.limitCurve ⟨t, htD⟩ =
      E.toEpsilonLimitSetup.limitCurve ⟨t, htE⟩ := by
  apply EpsilonLimitSetup.limitCurve_eq_of_regXlowPoint_eq
  intro eps heps
  rw [regXlowPoint_of_pos (heps := heps), regXlowPoint_of_pos (heps := heps)]
  have hfun : (D.toEpsilonLimitSetup.S eps).a t = (E.toEpsilonLimitSetup.S eps).a t := by
    funext alpha
    exact (hDS eps t alpha).trans (hES eps t alpha).symm
  congr 1 <;> first
    | exact hq0
    | exact hfun
    | exact heps
    | rfl

end

end Limit

end LandauDamping
