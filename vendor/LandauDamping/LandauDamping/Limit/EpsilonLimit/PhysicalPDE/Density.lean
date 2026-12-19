import LandauDamping.Limit.EpsilonLimit.JointRegularity.TimeContinuity
import LandauDamping.Limit.EpsilonLimit.MeanZero
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Inversion

/-!
# R8 Stage 3 — the physical density and field, and the two conventions they pin

`Limit/BareField.lean` carries the density trace and the field on the *Fourier* side
(`bareTrace`, `bareFieldCoeff`) and synthesizes the field against `PeriodicSynthesis.fourierMode`,
the `(2π)^{-d/2}`-normalized character.  `cleanLD.tex`'s classical-solution definition is about the
unnormalized objects

    ρ(t,x) = ∑_k ρ̂(t,k) e^{i k·x},        E_f(t,x) = ∑_k Ê(t,k) e^{i k·x} ,

which is also `IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`'s own spelling
(`E_ε(t,x)=∑_{k≠0} Ê_ε(t,k)e^{ik·x}`, `eq:P00-field-fourier`).  This module names those, and states
the two conversion facts as **theorems**, because both are exactly the kind of silent constant the
blueprint's risk 2 warns about.

## Convention 1 — the `(2π)^{d/2}`

`bareField` is `inverseFourierSeries` of `bareFieldCoeff`, and `inverseFourierSeries` carries the
normalized character while `bareFieldCoeff` is an unnormalized coefficient.  So

    physicalField W b t x j = (2π)^{d/2} · bareField W b t x j                (`bareField_eq`)

and the same for the density.  The factor is *not* cosmetic: the shear inversion of
`PhysicalPDE/ShearInversion.lean` produces exactly `∑_l Ê(l)_j e^{i l·(z+tv)}`, the unnormalized
series, so writing the PDE against `bareField` instead would be off by `(2π)^{d/2}` in the
nonlinear term alone.

## Convention 2 — the sign of the kernel

`cleanLD.tex` writes `E_f := ∇W ∗ (ρ − n₀)`, whose Fourier coefficient is `+i k_j Ŵ(k) ρ̂(k)`;
P00 and this repository write `Ê = −i k Ŵ ρ̂`, i.e. `E = −∇(W∗ρ)`, the physically standard force
`−∇φ`.  The two agree at opposite kernels, and `texFieldCoeff_neg` says so as an identity:

    texFieldCoeff (fun k => −W k) b t = bareFieldCoeff W b t .

Since the admissible class `‖Ŵ(k)‖ ≤ C_W|k|^{-(1+γ)}` is invariant under `W ↦ −W`, the two
readings of `thm:MV` are equivalent; but a *per-kernel* statement is not sign-free, and this is
where that is recorded rather than assumed.  `PhysicalPDE/Equation.lean` states the PDE at the
repository's own sign and names this theorem in its docstring.

## Interval and regime

The definitions and the two conversions: every `d`, `t`, `x`, `W`, `b` — no hypotheses, both series
being `tsum`s.  The summability and continuity statements: the horizon `[0,T]` (continuity: the
open horizon `(0,T)`, inherited from `continuousOn_bareTrace_time`), at the Gevrey data of the
coefficient field.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis

noncomputable section

variable {d : ℕ}

/-! ## The unnormalized physical objects -/

/-- **The physical density** `ρ(t,x) = ∑_k ρ̂(t,k)e^{i k·x}`, with `ρ̂ = Limit.bareTrace`, the
free-transport trace `b(k, tk)`.

Regime: every `d`, `b`, `t`, `x`.  A `tsum`, hence junk (`0`) off summability. -/
def physicalDensity (b : MixedCoeffField d d) (t : ℝ) (x : X d) : ℂ :=
  ∑' k : LatticeVec d, bareTrace b t k * latticeChar k x

/-- **The physical field** `E(t,x)_j = ∑_k Ê(t,k)_j e^{i k·x}`, with `Ê = Limit.bareFieldCoeff`. -/
def physicalField (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ) (x : X d) :
    Fin d → ℂ :=
  fun j => ∑' k : LatticeVec d, bareFieldCoeff W b t k j * latticeChar k x

/-- **The physical field's free-transport pullback**, `Φ(t,z,v) = E(t, z + t·v)` — the object the
sheared convolution inverts to. -/
def physicalPullbackField (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ) (z : X d)
    (v : EuclideanSpace ℝ (Fin d)) : Fin d → ℂ :=
  physicalField W b t (z + t • euclideanToX v)

theorem physicalPullbackField_apply (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ)
    (z : X d) (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    physicalPullbackField W b t z v j
      = ∑' k : LatticeVec d,
          bareFieldCoeff W b t k j * latticeChar k (z + t • euclideanToX v) := rfl

/-! ## Convention 1 — the normalization, pinned -/

/-- **The physical field is `(2π)^{d/2}` times `Limit.bareField`.**

`bareField` synthesizes the unnormalized coefficients against the *normalized* character
`fourierMode = (2π)^{-d/2}e^{ik·x}`; the physical field of `cleanLD.tex`'s and P00's displays uses
`e^{ik·x}` itself.  Unconditional: at a non-summable coefficient family both sides are `0`. -/
theorem physicalField_eq (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ) (x : X d)
    (j : Fin d) :
    physicalField W b t x j
      = (fourierModeNormalization d : ℂ)⁻¹ * bareField W b t x j := by
  have hne : (fourierModeNormalization d : ℂ) ≠ 0 := by
    have hpos : 0 < fourierModeNormalization d := by
      rw [fourierModeNormalization]
      positivity
    exact_mod_cast hpos.ne'
  rw [bareField, inverseFourierSeries_def, ← tsum_mul_left, physicalField]
  refine tsum_congr fun k => ?_
  rw [fourierMode_eq_latticeChar]
  field_simp

/-- The same conversion for the density. -/
theorem physicalDensity_eq (b : MixedCoeffField d d) (t : ℝ) (x : X d) :
    physicalDensity b t x
      = (fourierModeNormalization d : ℂ)⁻¹ * inverseFourierSeries (bareTrace b t) x := by
  have hne : (fourierModeNormalization d : ℂ) ≠ 0 := by
    have hpos : 0 < fourierModeNormalization d := by
      rw [fourierModeNormalization]
      positivity
    exact_mod_cast hpos.ne'
  rw [inverseFourierSeries_def, ← tsum_mul_left, physicalDensity]
  refine tsum_congr fun k => ?_
  rw [fourierMode_eq_latticeChar]
  field_simp

/-- **The normalization that makes `physicalField` the solution's own field, pinned.**

    ∫_{ℝ^d} (2π)^{d/2}·h(t,x,v) dv = physicalDensity(t,x) ,

i.e. the density of the **rescaled** reconstruction is exactly the density whose field is
`physicalField`.  This is `PhysicalPDE/Inversion.lean`'s conditional identification composed with
`physicalDensity_eq`, and it is the identity that forces the `(2π)^{d/2}` in
`EpsilonLimitEquationSetup.classicalSolution`: the Vlasov equation is not invariant under
`f ↦ λ f`, so the scaling at which the field appearing in the equation is the solution's own field
is unique.

⚠ Inherits the velocity-integrability hypotheses; see `MATH-R8-velocity-integrability`. -/
theorem HasMixedGevreyDecay.integral_normalized_pullbackReconstruction
    {a : MixedCoeffField d d} {C lam s : ℝ} (h : HasMixedGevreyDecay a C lam s)
    (hsyn : ∀ k : LatticeVec d, Integrable (velocitySynthesis (a k)) volume)
    (hmass : Summable (fun k : LatticeVec d =>
      ∫ v : EuclideanSpace ℝ (Fin d), ‖velocitySynthesis (a k) v‖))
    (t : ℝ) (x : X d) :
    (∫ v : EuclideanSpace ℝ (Fin d),
        (fourierModeNormalization d : ℂ)⁻¹ * pullbackReconstruction a t x v)
      = physicalDensity a t x := by
  have hne : (fourierModeNormalization d : ℂ) ≠ 0 := by
    have hpos : 0 < fourierModeNormalization d := by
      rw [fourierModeNormalization]
      positivity
    exact_mod_cast hpos.ne'
  have hpull : (∫ v : EuclideanSpace ℝ (Fin d),
        (fourierModeNormalization d : ℂ)⁻¹ * pullbackReconstruction a t x v)
      = (fourierModeNormalization d : ℂ)⁻¹ *
          ∫ v : EuclideanSpace ℝ (Fin d), pullbackReconstruction a t x v :=
    integral_const_mul _ _
  rw [hpull, h.integral_pullbackReconstruction hsyn hmass t x, physicalDensity_eq]

/-! ## Convention 2 — the sign of the kernel, pinned -/

/-- **`cleanLD.tex`'s field coefficient**, `(∇W ∗ (ρ − n₀))^(k)_j = i k_j Ŵ(k) ρ̂(t,k)`, for a
kernel with symbol `Wsym`.  (The mean `n₀` contributes only at `k = 0`, where the factor `k_j`
kills the coefficient anyway.) -/
def texFieldCoeff (Wsym : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ)
    (k : LatticeVec d) : Fin d → ℂ :=
  fun j => Complex.I * (k j : ℂ) * Wsym k * bareTrace b t k

/-- **The sign convention, as a theorem.**  This repository's field is `cleanLD.tex`'s `E_f` at the
*opposite* kernel:

    texFieldCoeff (fun k => −Ŵ(k)) b t = bareFieldCoeff W b t .

Equivalently `bareField W b t = −∇(W ∗ ρ)`, which is P00's `eq:P00-field-fourier` and the
physically standard force `−∇φ`.  The admissible class `‖Ŵ(k)‖ ≤ C_W|k|^{-(1+γ)}` is invariant
under `W ↦ −W`, so the two readings of `thm:MV` are equivalent; the identity is recorded because a
statement about one fixed kernel is not. -/
theorem texFieldCoeff_neg (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) (t : ℝ)
    (k : LatticeVec d) :
    texFieldCoeff (fun m => -(W m)) b t k = bareFieldCoeff W b t k := by
  funext j
  rw [texFieldCoeff, bareFieldCoeff]
  ring

/-! ## Absolute convergence of the field series -/

/-- **The field coefficients are `ℓ¹`**, from the joint Gevrey decay of the coefficient field and
the kernel bound.

The trace `b(k, tk)` is evaluated on the characteristic line, where
`latticeBracket k ≤ mixedBracket k (t·k)` (`latticeBracket_le_mixedBracket_onLine`), so the joint
Gevrey factor survives as a pure lattice factor and the `|k|` from the field symbol is absorbed by
`summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow`.

This is the `ℓ¹` hypothesis `PhysicalPDE/ShearInversion.lean` consumes; the landed `ℓ¹` bounds of
`Limit/CauchyRepair/FieldXlow.lean` are stated through the `X_low` Sobolev norm instead and do not
apply to the pointwise Gevrey representative. -/
theorem summable_norm_bareFieldCoeff {W : LatticeVec d → ℂ} {C_W gamma : ℝ}
    (hgam : 1 ≤ gamma) (hCW0 : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {b : MixedCoeffField d d} {Ca lam s : ℝ} (hCa : 0 ≤ Ca) (hlam : 0 < lam) (hs : 0 < s)
    (hb : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ‖b k eta‖ ≤ Ca * Real.exp (-(lam * mixedBracket k eta ^ s)))
    (t : ℝ) (j : Fin d) :
    Summable (fun l : LatticeVec d => ‖bareFieldCoeff W b t l j‖) := by
  have hmaj : Summable (fun l : LatticeVec d =>
      C_W * Ca * (latticeNorm l * Real.exp (-(lam * latticeBracket l ^ s)))) :=
    (summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow (d := d) hlam hs).mul_left _
  refine Summable.of_nonneg_of_le (fun l => norm_nonneg _) (fun l => ?_) hmaj
  refine (norm_bareFieldCoeff_le_of_gevrey hgam hCW0 hW hCa hb t l j).trans ?_
  have hline : latticeBracket l
      ≤ mixedBracket l (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) :=
    latticeBracket_le_mixedBracket_onLine t l
  have hbr0 : (0 : ℝ) ≤ latticeBracket l := le_trans zero_le_one (one_le_latticeBracket l)
  have hrpow : latticeBracket l ^ s
      ≤ mixedBracket l (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) ^ s :=
    Real.rpow_le_rpow hbr0 hline hs.le
  have hexp : Real.exp (-(lam * mixedBracket l
        (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) ^ s))
      ≤ Real.exp (-(lam * latticeBracket l ^ s)) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hcoef : (0 : ℝ) ≤ C_W * Ca := mul_nonneg hCW0 hCa
  have hnn : (0 : ℝ) ≤ latticeNorm l := latticeNorm_nonneg l
  calc C_W * Ca * (latticeNorm l * Real.exp (-(lam * mixedBracket l
          (t • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) ^ s)))
      ≤ C_W * Ca * (latticeNorm l * Real.exp (-(lam * latticeBracket l ^ s))) := by
        refine mul_le_mul_of_nonneg_left ?_ hcoef
        exact mul_le_mul_of_nonneg_left hexp hnn
    _ = C_W * Ca * (latticeNorm l * Real.exp (-(lam * latticeBracket l ^ s))) := rfl

/-! ## The instance at the landed `ε`-limit -/

/-- **The `ℓ¹` field bound at the `ε`-limit, unconditionally.**  Every hypothesis of
`summable_norm_bareFieldCoeff` is a field of the setup: the kernel data are `RegClass`'s
(scale-independent, read at `ε = 1` exactly as `JointRegularity/RhsLimit.lean` does) and the Gevrey
bound is the horizon-uniform one. -/
theorem EpsilonLimitSetup.summable_norm_bareFieldCoeff_limit {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (j : Fin d) :
    Summable (fun l : LatticeVec d =>
      ‖bareFieldCoeff D.W (D.limitCoeffRep t) t l j‖) := by
  have hC := D.C 1 one_pos
  exact summable_norm_bareFieldCoeff hC.hgam hC.hCW.le hC.hW
    (gevreySupConst_nonneg d P hC.hq 0 D.M_nonneg) (lam_pos P D.T) (s_pos P)
    (fun m xi => D.norm_limitCoeffRep_gevrey_le_horizon ht m xi) t j

/-! ## Total mass -/

/-- The density's zero mode is the coefficient field at `(k, η) = (0, 0)`: the characteristic line
`η = t·k` passes through the origin at `k = 0`, for every `t`. -/
theorem bareTrace_zero_mode (b : MixedCoeffField d d) (t : ℝ) :
    bareTrace b t (0 : LatticeVec d) = b 0 (0 : EuclideanSpace ℝ (Fin d)) := by
  rw [bareTrace]
  congr 1
  have hzero : (latticeToEuclidean (0 : LatticeVec d) : EuclideanSpace ℝ (Fin d)) = 0 := by
    ext i
    rw [latticeToEuclidean_apply]
    simp
  rw [hzero, smul_zero]

/-- **Blueprint Stage 4, item 8, at the density.**  The total-mass Fourier coefficient of the
physical density — its zero mode, `ρ̂(t, 0)` — is constant in time on the horizon.

This is R5's coefficient-level conservation
(`EpsilonLimitEquationSetup.limitCoeffRep_totalMass_eq_initial`,
`Limit/EpsilonLimit/MeanZero.lean`) read through Stage 3's density identification: the mode `k = 0`
of `physicalDensity` is `bareTrace (â₀ t) t 0`, which `bareTrace_zero_mode` collapses to
`â₀(t, 0, 0)`, and that is exactly the coefficient R5 proves constant.

⚠ **This is the total mass in Fourier form, not `∫_{𝕋^d×ℝ^d} F dx dv`.**  The physical double
integral is not statable in this tree: there is no torus integration anywhere in it (the position
variable is `Geometry.X d = ℝ^d` with a `2π`-periodicity *predicate*, not a quotient with a
measure), which is the same reason `MeanZero.lean` records for keeping R5 at the coefficient level.
`MATH-MAIN-mean-zero` is narrowed to exactly that translation. -/
theorem EpsilonLimitEquationSetup.bareTrace_totalMass_eq_initial {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T) :
    bareTrace (D.toEpsilonLimitSetup.limitCoeffRep t) t (0 : LatticeVec d)
      = bareTrace (D.toEpsilonLimitSetup.limitCoeffRep 0) 0 (0 : LatticeVec d) := by
  rw [bareTrace_zero_mode, bareTrace_zero_mode]
  exact D.limitCoeffRep_totalMass_eq_initial ht

/-! ## Continuity of the density -/

/-- **Blueprint Stage 3, item 7.**  The physical density is continuous in the time and the position
simultaneously, on the open horizon.

The lattice series converges uniformly in `(t, x)` because the horizon-uniform Gevrey bound
evaluated on the characteristic line `η = t k` is a `t`-free, `x`-free summable majorant
(`latticeBracket_le_mixedBracket_onLine` again), and each term is continuous by
`EpsilonLimitEquationSetup.continuousOn_bareTrace_time`. -/
theorem EpsilonLimitEquationSetup.continuousOn_physicalDensity {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) :
    ContinuousOn (fun q : ℝ × X d =>
        physicalDensity (D.toEpsilonLimitSetup.limitCoeffRep q.1) q.1 q.2)
      (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ (Set.univ : Set (X d))) := by
  have hC := D.toEpsilonLimitSetup.C 1 one_pos
  set Ca : ℝ := gevreySupConst d P 0 D.toEpsilonLimitSetup.M with hCa
  have hCa0 : 0 ≤ Ca := gevreySupConst_nonneg d P hC.hq 0 D.toEpsilonLimitSetup.M_nonneg
  have hlam : 0 < lam P D.toEpsilonLimitSetup.T := lam_pos P D.toEpsilonLimitSetup.T
  have hs : 0 < P.s := s_pos P
  have hmaj : Summable (fun k : LatticeVec d =>
      Ca * Real.exp (-(lam P D.toEpsilonLimitSetup.T * latticeBracket k ^ P.s))) :=
    (summable_exp_neg_mul_latticeBracket_rpow (d := d) hlam hs).mul_left _
  refine continuousOn_tsum (u := fun k : LatticeVec d =>
      Ca * Real.exp (-(lam P D.toEpsilonLimitSetup.T * latticeBracket k ^ P.s)))
    (fun k => ?_) hmaj (fun k q hq => ?_)
  · have hterm : ContinuousOn (fun q : ℝ × X d =>
        D.toEpsilonLimitSetup.limitCoeffRep q.1 k
            (q.1 • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)))
          * latticeChar k q.2)
        (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ (Set.univ : Set (X d))) := by
      have h1 : ContinuousOn (fun q : ℝ × X d =>
          D.toEpsilonLimitSetup.limitCoeffRep q.1 k
            (q.1 • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))))
          (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ (Set.univ : Set (X d))) := by
        have hfst : ContinuousOn (fun q : ℝ × X d => q.1)
            (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ (Set.univ : Set (X d))) :=
          continuous_fst.continuousOn
        have hmaps : Set.MapsTo (fun q : ℝ × X d => q.1)
            (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ (Set.univ : Set (X d)))
            (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) := fun q hq => hq.1
        exact (D.continuousOn_bareTrace_time k).comp hfst hmaps
      have h2 : ContinuousOn (fun q : ℝ × X d => latticeChar k q.2)
          (Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ (Set.univ : Set (X d))) := by
        exact ((continuous_latticeChar k).comp continuous_snd).continuousOn
      exact h1.mul h2
    exact hterm
  · rw [norm_mul, norm_latticeChar, mul_one]
    have hbound := D.toEpsilonLimitSetup.norm_limitCoeffRep_gevrey_le_horizon
      (Set.Ioo_subset_Icc_self hq.1) k
      (q.1 • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)))
    refine hbound.trans ?_
    have hline : latticeBracket k
        ≤ mixedBracket k (q.1 • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) :=
      latticeBracket_le_mixedBracket_onLine q.1 k
    have hbr0 : (0 : ℝ) ≤ latticeBracket k := le_trans zero_le_one (one_le_latticeBracket k)
    have hrpow : latticeBracket k ^ P.s
        ≤ mixedBracket k (q.1 • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) ^ P.s :=
      Real.rpow_le_rpow hbr0 hline hs.le
    refine mul_le_mul_of_nonneg_left ?_ hCa0
    rw [Real.exp_le_exp]
    nlinarith

end

end Limit

end LandauDamping
