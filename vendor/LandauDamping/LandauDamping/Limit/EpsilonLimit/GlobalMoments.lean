import LandauDamping.Limit.EpsilonLimit.GlobalCommonScale
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentRep

/-! # Common-family moment representatives across horizons
These are overlap helpers. Constructing the common regularized family is a separate obligation.
-/
namespace LandauDamping.Limit
open CylinderFourier FieldTrace Filter Geometry MultiIndex PeriodicBox
open scoped Topology
variable {d : ℕ}

/-- The proof-free representative agrees for identical positive-scale families. -/
theorem EpsilonLimitSetup.limitMomentRep_eq_of_same_regFamily
    {P : LDParameters d} (D E : EpsilonLimitSetup P)
    (hS : ∀ eps : ℝ, 0 < eps → (D.S eps).a = (E.S eps).a)
    (alpha : Fin d → ℕ) (t : ℝ) : D.limitMomentRep alpha t = E.limitMomentRep alpha t := by
  funext k eta
  unfold EpsilonLimitSetup.limitMomentRep Filter.limUnder
  congr 1
  apply Filter.map_congr
  filter_upwards [self_mem_nhdsWithin] with eps heps
  rw [hS eps heps]

/-- Forward representative at a covering integer horizon, with zero extension for negative time. -/
noncomputable def GlobalEpsilonLimitSetup.globalMomentRep {P : LDParameters d}
    (G : GlobalEpsilonLimitSetup P) (t : ℝ) (alpha : Fin d → ℕ) : MixedCoeffField d d :=
  if 0 ≤ t then (G.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitMomentRep alpha t else 0

/-- The global representative restricts to each member of a common scale family. -/
theorem GlobalEpsilonLimitSetup.globalMomentRep_eq
    {P : LDParameters d} (G : GlobalEpsilonLimitSetup P)
    (hS : ∀ n r : ℕ, ∀ eps : ℝ, 0 < eps →
      ((G.horizon n).toEpsilonLimitSetup.S eps).a =
      ((G.horizon r).toEpsilonLimitSetup.S eps).a)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (alpha : Fin d → ℕ) :
    G.globalMomentRep t alpha = (G.horizon n).toEpsilonLimitSetup.limitMomentRep alpha t := by
  rw [globalMomentRep, if_pos ht]
  exact EpsilonLimitSetup.limitMomentRep_eq_of_same_regFamily _ _ (hS _ n) alpha t

/-! ## The retained representative of a common scale family -/

/-- Two horizon representatives made from the common positive-scale family agree.  The proof is
pointwise in the regularization scale and therefore identifies the selected continuous
representatives, rather than only their `L²` classes. -/
theorem CommonScaleLimitFamily.limitMomentRep_eq_on_overlap
    {P : LDParameters d} {W : LatticeVec d → ℂ}
    {S : ∀ eps : ℝ, RegProfileSolution P eps W} (G : CommonScaleLimitFamily P W S)
    {m n : ℕ} {t : ℝ}
    (_hm : t ∈ Set.Icc (0 : ℝ) (G.horizon m).toEpsilonLimitSetup.T)
    (_hn : t ∈ Set.Icc (0 : ℝ) (G.horizon n).toEpsilonLimitSetup.T)
    {alpha : Fin d → ℕ} (_halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    (G.horizon m).toEpsilonLimitSetup.limitMomentRep alpha t =
      (G.horizon n).toEpsilonLimitSetup.limitMomentRep alpha t := by
  apply EpsilonLimitSetup.limitMomentRep_eq_of_same_regFamily
  intro eps _heps
  funext r beta
  rw [G.hS m eps r beta, G.hS n eps r beta]

/-- The total representative used by the public scattering interface.  Mathematical claims about
it are restricted to nonnegative time; `max t 0` merely chooses a horizon for negative inputs. -/
noncomputable def CommonScaleLimitFamily.globalMoment
    {P : LDParameters d} {W : LatticeVec d → ℂ}
    {S : ∀ eps : ℝ, RegProfileSolution P eps W} (G : CommonScaleLimitFamily P W S)
    (t : ℝ) (alpha : Fin d → ℕ) : MixedCoeffField d d :=
  (G.horizon (Nat.ceil (max t 0) + 1)).toEpsilonLimitSetup.limitMomentRep alpha t

/-- On the retained range, the global representative restricts to every horizon covering `t`. -/
theorem CommonScaleLimitFamily.globalMoment_eq_horizon
    {P : LDParameters d} {W : LatticeVec d → ℂ}
    {S : ∀ eps : ℝ, RegProfileSolution P eps W} (G : CommonScaleLimitFamily P W S)
    {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (G.horizon n).toEpsilonLimitSetup.T)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    G.globalMoment t alpha = (G.horizon n).toEpsilonLimitSetup.limitMomentRep alpha t := by
  let r := Nat.ceil (max t 0) + 1
  have htr : t ∈ Set.Icc (0 : ℝ) (G.horizon r).toEpsilonLimitSetup.T := by
    refine ⟨ht.1, ?_⟩
    have htmax : t ≤ max t 0 := le_max_left t 0
    have hceil : max t 0 ≤ (Nat.ceil (max t 0) : ℝ) := Nat.le_ceil _
    have hcover : (r : ℝ) ≤ (G.horizon r).toEpsilonLimitSetup.T := G.cover r
    dsimp [r] at hcover
    norm_num at hcover ⊢
    linarith
  exact G.limitMomentRep_eq_on_overlap htr ht halpha

end LandauDamping.Limit
