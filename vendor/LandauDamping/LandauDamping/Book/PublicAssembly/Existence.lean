import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Equation
import LandauDamping.Limit.EpsilonLimit.MeanZero
import LandauDamping.Limit.EpsilonLimit.Instance
import LandauDamping.Limit.RegCauchy.Nonvacuous
import LandauDamping.Parameters.PublicBridge

/-!
# R10 Stage 1a — the public existence clause of `thm:MV`

`cleanLD.tex`'s `thm:MV` (`:105-154`) opens with *"there exists a unique function `F` on
`[0,∞)×𝕋^d×ℝ^d` whose restriction to `[0,T)` is a classical solution of the Vlasov equation
associated to `W` … and whose initial datum is `F(0,x,v) = f⁰(v) + h_{in}(x,v)`"*. This module
proves the **existence** half of that sentence at `thm:MV`'s own binders: dimension `d`, Gevrey
exponent `s`, radii `λ₀ > λ₁ > λ₂ > 0`, moment orders `M₀`, `m`, and the Coulomb/Newton potential
`|Ŵ(k)| ≤ C_W|k|^{-2}`. No `LDParameters` witness (`s_∗, b, σ, λ_∞, a, δ`) appears among them:
they are supplied by R1's `Limit.publicLDParameters`, pinned here by the single hypothesis `hP`.

## What is proved, and what is carried

Proved, from the public binders:

* `Limit.publicLDParameters_s3Admissible` — `s3Admissible P (d+1)` holds at the public parameters
  in **every** dimension. This is not a restatement of `Limit.s3Admissible_dPlusOne`, which needs
  `d ≤ 7`: the dimensional restriction there is an artefact of a *constant* `σ`, and
  `publicSigma d = 4d + 20` was chosen to grow with `d` precisely so that
  `publicSigma_three_d_add_two_le` clears the structural floor `σ ≥ 3d + 2` unconditionally.
* `Limit.classicalSolution_zero_of_regInit` — **the initial trace.** Nothing in this repository
  previously evaluated `classicalSolution` (or `classicalReconstruction`) at `t = 0`; the datum
  pinning existed only at the regularized scales. At `t = 0` the free-transport shear is the
  identity, so the reconstruction splits into the equilibrium's velocity profile and the datum's
  own inverse transform:

      F(0,x,v) = (2π)^{d/2}·𝒮[f⁰₀](0,v) + (2π)^{d/2}·𝒮[f^{in}₀](x,v) ,

  which is `f⁰(v) + h_{in}(x,v)` with each summand the physical function its coefficient datum
  represents.
* `Limit.exists_publicVlasovSolution` — the two together with `vlasov_everywhere`: a classical
  solution of the physical Vlasov equation at every interior horizon time, with that initial
  trace, built from `thm:MV`'s data alone.

Carried as explicit, named hypotheses — each an already-open, separately-owned register item, and
**none of them discharged here**:

* `MD : MomentData` and `GD : GevData` at the datum (`f^{in}` side). The *equilibrium* side is
  **not** carried: `Limit.publicEquilibriumClass` builds `EquilibriumClass` from a Schwartz `f⁰`
  and `thm:MV`'s own displayed analytic moment bound, so `EC` is constructed here rather than
  assumed. There is no analogue for the datum — `Limit.InitialClass` and the two data bundles are
  inhabited in this tree only at the all-zero datum (`Limit.initialClass_zero`,
  `Limit/AdmissibleWitness.lean`), which is exactly why they stay hypotheses.
* `hres` (`RegClassResidual` at every positive scale) —
  `_formalization/deferrals.yaml#MATH-R8-epsilonlimitsetup-uniform-regclass`.
* `hf0conj`, `hinconj` — the two conjugate-reflection pins of `MATH-P08-Wreal`.

`hres` is asked at the returned family, inside the existential. The energy input and retained
RHS interval integrability are derived from that family's construction envelopes.

## Interval and regime

Every `d ≥ 1`; `1/3 < s < 1` (locked decision 11 — the endpoint `s = 1` is out of scope and
unreachable, see `Parameters/PublicBridge.lean`); `0 < λ₂ < λ₁ < λ₀`; `M₀ > d/2 + 1` as the source
states it; `m > d + 4` (locked decision 13, strictly stronger than the source's printed
`m > d/2 + 1`); `C_W > 0` at the Coulomb/Newton decay `γ = 1`. The horizon `T ≥ 0` is the setup's
own, and the PDE holds on the **open** interval `(0,T)` — `Limit.vlasov_everywhere`'s own regime.

## Faithfulness

**weaker** than `thm:MV`, disclosed: `thm:MV` asks for a classical solution on `[0,T)` for *every*
`T > 0`, and this theorem produces one at a single horizon `T` supplied with the licences; and the
exponent range is narrowed to the open `s ∈ (1/3,1)` and the moment order strengthened to
`m > d + 4`, both by recorded human decision. The uniqueness half of the sentence is **not** here:
see `Book/PublicAssembly.lean`.

## Source

`cleanLD.tex` `thm:MV` (`:105-154`), existence and initial-datum clauses.
`_formalization/r10_public_assembly.blueprint.md` Stage 1.

## Main declarations

* `Limit.publicLDParameters_s3Admissible`
* `Limit.classicalSolution_zero_of_regInit`
* `Limit.exists_publicVlasovSolution`
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ComplexConjugate

noncomputable section

variable {d : ℕ}

/-! ## The intermediate Sobolev order is admissible in every dimension -/

/-- **`s3Admissible P (d+1)` at the public parameters, in every dimension.**

`Limit.s3Admissible_dPlusOne` proves this for a general `LDParameters` only under `d ≤ 7`, because
`LDParameters.hsigma` alone gives `σ > b + d + 10` and the structural floor the `S3` bundle needs
is `σ ≥ 3d + 2`. R1's witness `publicSigma d = 4d + 20` grows with the dimension for exactly this
reason (`Parameters/PublicBridge.lean`'s docstring), so at the public parameters the restriction
disappears. -/
theorem publicLDParameters_s3Admissible {s lam1 lam2 : ℝ} {m : ℕ}
    {hd : 1 ≤ d} {hs_lo : 1 / 3 < s} {hs_hi : s < 1}
    {hlam2pos : 0 < lam2} {hlam21 : lam2 < lam1} {hm : (d : ℝ) + 4 < (m : ℝ)} :
    s3Admissible (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm)
      ((d : ℝ) + 1) := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hsig : 3 * (d : ℝ) + 2 ≤ publicSigma d := publicSigma_three_d_add_two_le d
  refine ⟨⟨by linarith, ?_⟩, ?_⟩
  · simp only [publicLDParameters_sigma]
    linarith
  · simp only [publicLDParameters_sigma, pmidOf]
    linarith

/-! ## The initial trace -/

/-- **`F(0,x,v) = f⁰(v) + h_{in}(x,v)`.**

At `t = 0` the free-transport shear `x ↦ x − t·v` is the identity, so
`Limit.EpsilonLimitEquationSetup.classicalSolution` at time `0` is the sum of the equilibrium's
velocity profile — the reconstruction of `f⁰₀` at the spatial origin, which is where a
`v`-only function lives in this representation — and the reconstruction of the limiting
coefficient at time `0`. The hypothesis `hinit` pins the latter to the datum `b_in`: it is the
regularized initial pinning `(S ε).a 0 0 = b_in` at every positive scale, which is exactly what
`Limit.exists_epsilonLimitEquationSetup_of_classes` returns, and
`Limit.EpsilonLimitSetup.limitCoeffRep_zero_eq_of_regInit` carries it to the limit.

Both summands are normalized by `(2π)^{d/2}` — `classicalSolution`'s own normalization, fixed by
the requirement that `Limit.physicalField` be the solution's own field (`PhysicalPDE/Equation.lean`
module docstring). The same factor multiplies both, so the reading `F(0) = f⁰ + h_{in}` is exact
and not merely proportional.

Faithfulness: exact (the initial-datum clause of `thm:MV`, at the coefficient data's own physical
representatives). -/
theorem classicalSolution_zero_of_regInit {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {b_in : MixedCoeffField d d}
    (hinit : ∀ eps : ℝ, 0 < eps → (D.toEpsilonLimitSetup.S eps).a 0 0 = b_in)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    D.classicalSolution 0 x v
      = (fourierModeNormalization d : ℂ)⁻¹
          * profileReconstruction (D.toEpsilonLimitSetup.f0 0) (0 : X d) v
        + (fourierModeNormalization d : ℂ)⁻¹ * profileReconstruction b_in x v := by
  have hrep : D.toEpsilonLimitSetup.limitCoeffRep 0 = b_in := by
    funext k eta
    refine D.toEpsilonLimitSetup.limitCoeffRep_zero_eq_of_regInit k eta ?_
    intro eps heps
    rw [hinit eps heps]
  have hshift : (x - (0 : ℝ) • euclideanToX v) = x := by
    simp
  rw [EpsilonLimitEquationSetup.classicalSolution, hshift, hrep]
  ring

/-! ## The public existence theorem -/

/-- **R10 Stage 1a — `thm:MV`'s existence clause, at `thm:MV`'s own binders.**

From the dimension `d ≥ 1`, the Gevrey exponent `s ∈ (1/3,1)`, the radii `λ₀ > λ₁ > λ₂ > 0`, the
moment orders `M₀ > d/2 + 1` and `m > d + 4`, a Coulomb/Newton potential
`|Ŵ(k)| ≤ C_W|k|^{-2}` with `Ŵ(−k) = conj Ŵ(k)`, and a Schwartz equilibrium `f⁰` meeting
`thm:MV`'s displayed analytic moment bound below R3's threshold — together with the datum bundles
and the three construction licences listed in the module docstring — there is a coefficient family
`F` on `𝕋^d × ℝ^d` which

* has the initial datum `F(0,x,v) = f⁰(v) + h_{in}(x,v)`, both summands being the physical
  functions the coefficient data represent, and
* solves the physical Vlasov equation `∂_tF + v·∇_xF + E_F·∇_vF = 0` at **every** point of
  `(0,T) × 𝕋^d × ℝ^d`, with `E_F` the field of `F`'s own density.

The residual licence `hres` is asked at the returned scale family `S`, inside the existential.
The local analytic energy and RHS-integrability inputs are discharged by the constructor.

Faithfulness: **weaker** — a single horizon `T` rather than `thm:MV`'s "for every `T > 0`", the
narrowed exponent range `s ∈ (1/3,1)` and the strengthened moment order `m > d + 4` (locked
decisions 11 and 13), and the three construction licences carried as hypotheses. -/
theorem exists_publicVlasovSolution {s lam0 lam1 lam2 : ℝ} {M0 m : ℕ}
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ)) (hm : (d : ℝ) + 4 < (m : ℝ))
    {P : LDParameters d}
    (hP : P = publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm)
    {C_W delta0 T Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hCW : 0 < C_W) (hT0 : 0 ≤ T)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hfinL2 : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    (hmom : physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) ≤ delta0)
    (hdelta0 : delta0 ≤ bridgeDelta0 d (publicQ M0) (publicLamEq lam0 lam1) C_W)
    {f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (MD : MomentData d ((d : ℝ) + 1) Sf0 Sin (analyticMomentFamilyOfSchwartz f0) f_in)
    (GD : GevData d P Gf0 Gin (analyticMomentFamilyOfSchwartz f0) f_in)
    (hf0conj : conjRefl (analyticMomentFamilyOfSchwartz f0 0)
      = analyticMomentFamilyOfSchwartz f0 0)
    (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ S : ∀ eps : ℝ, RegProfileSolution P eps W,
      ∀ M : ℝ,
        (∀ eps : ℝ, 0 < eps → RegClassResidual P eps W ((d : ℝ) + 1) T M (S eps)) →
        ∃ D : EpsilonLimitEquationSetup P,
          D.toEpsilonLimitSetup.W = W
            ∧ D.toEpsilonLimitSetup.T = T
            ∧ (∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                D.classicalSolution 0 x v
                  = (fourierModeNormalization d : ℂ)⁻¹
                      * profileReconstruction (analyticMomentFamilyOfSchwartz f0 0) (0 : X d) v
                    + (fourierModeNormalization d : ℂ)⁻¹ * profileReconstruction (f_in 0) x v)
            ∧ (∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                ∃ L : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
                  HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
                      D.classicalSolution q.1 q.2.1 q.2.2) L (t, x, v)
                    ∧ L ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))
                      + ∑ j : Fin d,
                          physicalField W (D.toEpsilonLimitSetup.limitCoeffRep t) t x j
                            * L ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)) = 0)
            ∧ D.toEpsilonLimitSetup.f0 = analyticMomentFamilyOfSchwartz f0
            ∧ (∀ (eps t : ℝ) (alpha : Fin d → ℕ),
                (D.toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
            ∧ (∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
                (eta : EuclideanSpace ℝ (Fin d)),
                (D.toEpsilonLimitSetup.S eps).a t 0 (-k) (-eta) =
                  conj ((D.toEpsilonLimitSetup.S eps).a t 0 k eta)) := by
  subst hP
  -- the four parameter-side asks of the construction, all from R1's witnesses
  have hq : d < 2 * Nat.floor
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).m :=
    publicLDParameters_d_lt_two_floor_m
  have hq0 : s3Admissible
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm) ((d : ℝ) + 1) :=
    publicLDParameters_s3Admissible
  have hN : ((d + 2 : ℕ) : ℝ) = ((d : ℝ) + 1) + 1 := by push_cast; ring
  -- `γ = 1`: the Coulomb/Newton decay, in the form the construction reads it
  have hW' : ∀ k : LatticeVec d, k ≠ 0 →
      ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + (1 : ℝ))) := by
    intro k hk
    have h := hW k hk
    norm_num at h ⊢
    exact h
  -- R3's equilibrium bridge: `EquilibriumClass` is constructed, not assumed
  have EC := publicEquilibriumClass d s lam0 lam1 lam2 M0 m hd hs_lo hs_hi hlam2pos hlam21
    hlam10 hM0 hm W C_W delta0 f0 hfinL2 hmom hdelta0
  obtain ⟨S, -, -, -, -, -, hSfamconj, hmain⟩ :=
    exists_epsilonLimitEquationSetup_of_classes
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm) hq
      (N := d + 2) hq0 hN hCW le_rfl W hW' hWconj EC MD GD hf0conj hinconj hNin
  refine ⟨S, fun M hres => ?_⟩
  obtain ⟨D, hDW, hDT, -, -, -, -, -, hDf0, hDinit, hDS, -⟩ := hmain T hT0 M hres
  have hf0eq : D.toEpsilonLimitSetup.f0 = analyticMomentFamilyOfSchwartz f0 := hDf0 0
  refine ⟨D, hDW, hDT, fun x v => ?_, fun t ht x v => ?_, hf0eq, hDS, ?_⟩
  · have hinit : ∀ eps : ℝ, 0 < eps → (D.toEpsilonLimitSetup.S eps).a 0 0 = f_in 0 :=
      fun eps heps => hDinit eps heps 0
    rw [classicalSolution_zero_of_regInit D hinit x v, hf0eq]
  · have htD : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T := by rw [hDT]; exact ht
    refine ⟨D.classicalSolutionFDeriv (t, x, v),
      D.hasFDerivAt_classicalSolution (p := (t, x, v)) htD, ?_⟩
    have hv := D.vlasov_everywhere htD x v
      (D.hasFDerivAt_classicalSolution (p := (t, x, v)) htD)
    rw [← hDW]
    exact hv
  · intro eps heps t k eta
    rw [hDS eps t 0]
    exact hSfamconj eps heps t k eta

end

end Limit

end LandauDamping
