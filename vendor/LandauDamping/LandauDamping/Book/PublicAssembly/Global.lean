import LandauDamping.Limit.EpsilonLimit.GlobalContinuity
import LandauDamping.Book.PublicAssembly.Existence

/-!
# R10 — the public global existence/PDE theorem, at one solution on `[0,∞)`

`Limit.exists_publicVlasovSolution` (`Book/PublicAssembly/Existence.lean`) produces, at
`thm:MV`'s own binders, a classical solution on a **single** horizon `T`: the everywhere physical
Vlasov equation holds on `Set.Ioo 0 T`, where `thm:MV` asks for one `F` on `[0,∞)` whose
restriction to `[0,T)` is classical for *every* `T > 0`.  That is the register entry
`MATH-R10-single-horizon`.

This module closes that horizon gap **at no cost in hypotheses**.
`Limit.exists_globalEquationFamily_of_residual` builds one coherent horizon family from one
regularized scale family, and `Limit.GlobalEquationFamily.globalClassicalSolution` is a single
function of `(t,x,v)` whose restriction to every horizon is that horizon's reconstruction.  Its
initial trace is `thm:MV`'s, and it solves the physical Vlasov equation at **every** `t > 0` with
no horizon binder.

## The hypothesis list is `Limit.exists_publicVlasovSolution`'s, minus the horizon

Binder for binder this theorem asks exactly what the landed headline asks, except that `T` and
`hT0` are **gone** — there is no horizon to fix.  In particular it does **not** carry
`Limit.InitialClass`: the class residual is an antecedent *inside* the existential, at the
returned scale family, exactly as the landed headline states it.

An earlier draft of this module reached the analytic class through
`Limit.exists_regClassFamily_uniform_of_classes` instead, which buys an `ε`-uniform constant and
used to pay for it with `Limit.InitialClass` at the datum.  That constructor is still available as
`Limit.exists_globalEquationFamily_of_classes`; it is the right one when the uniform constant
matters.  **Since R11 Part A the datum class is no longer an extra restriction**: it is derivable
from the `MomentData`/`GevData` this theorem already carries, at any radius strictly below `λ₁`
(`Limit.initialClass_of_momentGev`), so `DEC-R10-fielddamping-sibling-not-headline` is closed and
the uniform route costs no hypothesis either.

## What this theorem is **not**

It is *not* the blueprint's item 16 `exists_publicGlobalVlasovScatteringSolution`, which
additionally conjoins the scattering display of `prop:P15-scattering`.  That clause needs a
`Limit.ScatteringData` at this carrier, whose remaining obstruction is
`Limit.ScatteringData.hstream` (`MATH-R10-global-scatteringdata`).  The field-damping display is
likewise absent here; it is available at the sibling
`Limit.exists_publicVlasovSolution_fieldDamping`, which since 2026-09-11 needs **no** hypothesis
this theorem does not have — R11 Part A discharges its `Limit.InitialClass` binder
(`Limit.initialClassAt_datumRadius_of_classes`).

## Disclosed narrowings, all inherited

The narrowed Gevrey range `s ∈ (1/3,1)` and the strengthened moment order `m > d + 4` (locked
decisions 11 and 13); the coefficient-datum boundary (`f^in` is a coefficient family, not a
physical `h_in`); and the class residual, asked at the returned family inside the existential so
that it cannot be met by choosing a convenient one.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis Set

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-! ## The public arithmetic the global constructor asks for -/

/-- `d / 2 + 2 ≤ ⌊m⌋` at the public parameters, from `m > d + 4`. -/
theorem publicLDParameters_trace_le {s lam1 lam2 : ℝ} {m : ℕ}
    {hd : 1 ≤ d} {hs_lo : 1 / 3 < s} {hs_hi : s < 1}
    {hlam2pos : 0 < lam2} {hlam21 : lam2 < lam1} (hm : (d : ℝ) + 4 < (m : ℝ)) :
    d / 2 + 2 ≤ Nat.floor
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).m := by
  have hfloor : Nat.floor
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).m = m := by
    simp only [publicLDParameters_m, Nat.floor_natCast]
  rw [hfloor]
  have hnat : d + 4 < m := by exact_mod_cast hm
  omega

/-! ## The public global existence theorem -/

/-- **R10 — `thm:MV`'s existence clause, of one `F` on `[0,∞)`.**

From `thm:MV`'s own binders — the dimension `d ≥ 1`, the Gevrey exponent `s ∈ (1/3,1)`, the radii
`λ₀ > λ₁ > λ₂ > 0`, the moment orders `M₀ > d/2 + 1` and `m > d + 4`, a Coulomb/Newton potential
`|Ŵ(k)| ≤ C_W|k|^{-2}` with `Ŵ(−k) = conj Ŵ(k)`, and a Schwartz equilibrium meeting `thm:MV`'s
displayed analytic moment bound below R3's threshold — there is a single coefficient carrier `H`
whose classical solution `F = H.globalClassicalSolution`

* has the initial datum `F(0,x,v) = f⁰(v) + h_in(x,v)`, both summands being the physical
  functions the coefficient data represent, and
* solves the physical Vlasov equation `∂_tF + v·∇_xF + E_F·∇_vF = 0` at **every** point of
  `(0,∞) × 𝕋^d × ℝ^d` — no horizon binder — with `E_F` the field of `F`'s own density.

Interval and regime: `t = 0` for the trace, every `t > 0` for the equation; every point of
`𝕋^d × ℝ^d`.

label: `thm:MV`

Faithfulness: **weaker** — one of `thm:MV`'s four clauses, its existence clause; the other three
(uniqueness, the field-damping display and the scattering display) are absent here, at the
repository's already disclosed coefficient-datum boundary and parameter narrowing, and with the
class residual carried inside the existential.  The horizon restriction of
`Limit.exists_publicVlasovSolution` is **removed**, and no hypothesis is added to remove it. -/
theorem exists_publicGlobalVlasovSolution {s lam0 lam1 lam2 : ℝ} {M0 m : ℕ}
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ)) (hm : (d : ℝ) + 4 < (m : ℝ))
    {P : LDParameters d}
    (hP : P = publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm)
    {C_W delta0 Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hCW : 0 < C_W)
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
        (∀ T : ℝ, 0 ≤ T → ∀ eps : ℝ, 0 < eps →
          RegClassResidual P eps W ((d : ℝ) + 1) T M (S eps)) →
        ∃ H : GlobalEquationFamily P,
          H.kernel = W
            ∧ H.equilibrium = analyticMomentFamilyOfSchwartz f0
            ∧ (∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                H.globalClassicalSolution 0 x v
                  = (fourierModeNormalization d : ℂ)⁻¹
                      * profileReconstruction (analyticMomentFamilyOfSchwartz f0 0) (0 : X d) v
                    + (fourierModeNormalization d : ℂ)⁻¹ * profileReconstruction (f_in 0) x v)
            ∧ (∀ t : ℝ, 0 < t → ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
                ∃ L : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
                  HasFDerivAt (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
                      H.globalClassicalSolution p.1 p.2.1 p.2.2) L (t, x, v)
                    ∧ L ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))
                      + ∑ j : Fin d,
                          physicalField W (H.globalCoeff t) t x j
                            * L ((0 : ℝ), (0 : X d),
                                EuclideanSpace.single j (1 : ℝ)) = 0) := by
  classical
  subst hP
  have hq : d < 2 * Nat.floor
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).m :=
    publicLDParameters_d_lt_two_floor_m
  have hq0 : s3Admissible
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm) ((d : ℝ) + 1) :=
    publicLDParameters_s3Admissible
  have hN : ((d + 2 : ℕ) : ℝ) = ((d : ℝ) + 1) + 1 := by push_cast; ring
  have hW' : ∀ k : LatticeVec d, k ≠ 0 →
      ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + (1 : ℝ))) := by
    intro k hk
    have h := hW k hk
    norm_num at h ⊢
    exact h
  obtain ⟨S, -, -, -, hmain⟩ :=
    exists_globalEquationFamily_of_residual
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm)
      hq (N := d + 2) hq0 hN hCW le_rfl W hW' hWconj
      (publicEquilibriumClass d s lam0 lam1 lam2 M0 m hd hs_lo hs_hi hlam2pos hlam21 hlam10
        hM0 hm W C_W delta0 f0 hfinL2 hmom hdelta0)
      MD GD hf0conj hinconj hNin
  refine ⟨S, fun M hres => ?_⟩
  obtain ⟨H, hHW, hHq0, -, -, hHf0, hHinit, -⟩ := hmain M hres
  have hker : H.kernel = W := by rw [← H.kernel_eq 0]; exact hHW 0
  have heq0 : H.equilibrium = analyticMomentFamilyOfSchwartz f0 := by
    rw [← H.equilibrium_eq 0]; exact hHf0 0
  refine ⟨H, hker, heq0, ?_, ?_⟩
  · intro x v
    have hinit : ∀ eps ∈ Set.Ioc (0 : ℝ) 1,
        ((H.horizon 1).toEpsilonLimitSetup.S eps).a 0 0 = f_in 0 :=
      fun eps heps => hHinit 1 eps heps.1 0
    rw [H.globalClassicalSolution_zero zero_lt_one hinit x v, heq0]
  · intro t ht x v
    obtain ⟨L, hL, hvl⟩ := H.globalClassicalSolution_vlasov hq le_rfl ht x v
    exact ⟨L, hL, by rwa [hker] at hvl⟩

end

end Limit

end LandauDamping
