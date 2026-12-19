import LandauDamping.Limit.RegCauchy.Energy
import LandauDamping.Limit.RegCauchy.RemAssembly

/-!
# P15 Layer D — regularized Cauchy stability

This is the regularized counterpart of `unreg_cauchy_stability`.  The proof uses the exact
regularized linear pairing estimate and the explicit `RegEnergyInput` fallback, then runs the
landed squared-`xlowNorm` Grönwall engine.

Item 22 supplies the full `Lin + Rem` pairing bound from `RegClass`.  The proof splits the total
`coeffPairing` only after establishing the required `L²` licences for both summands.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-- **`prop:P15-cauchy`, `eq:P15-cauchy-concl` (blueprint item 24).**

The regularized profile difference is controlled by the landed squared-energy Grönwall bound.
The forcing rate is the honest full-range modulus `regRemModulus`, which contains the low-moment
`J` rate, the top-moment heat-regularizer rate, and the cross-scale streaming reserve.

  Item 22 derives the remainder pairing bridge from `RegClass`.  `henergy` is the sole disclosed
  GATE-H1 fallback, packaged by `RegEnergyInput`. -/
theorem reg_cauchy_stability (P : LDParameters d)
    {q0 T M C_W gamma CRem : ℝ} {N : ℕ} {eps eps' : ℝ}
    {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P eps W) (S' : RegProfileSolution P eps' W)
    (C : RegClass P eps W q0 T M C_W gamma N S)
    (C' : RegClass P eps' W q0 T M C_W gamma N S')
    (L : RegDiffLicense P W q0 T S S')
    (_hf0 : S.f0 = S'.f0) (hT0 : 0 ≤ T) (hmax : max eps eps' ≤ 1)
    (hconst : regRemConst d P q0 M C_W gamma N ≤ CRem)
    (henergy : RegEnergyInput P W q0 T S S') :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      xlowNorm P q0
          (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha))
        ≤ Real.sqrt ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ)
          * Real.sqrt
            (gronwallBound (sqXlow P q0 (S.a 0 - S'.a 0))
              (cauchyGronRate P
                (regLinConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2)))
              (((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ)
                * (CRem * (1 + T) ^ (q0 + 2)
                  * regRemModulus d P q0 eps eps' * M) ^ 2) t) := by
  classical
  let K := regLinConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2)
  let R := CRem * (1 + T) ^ (q0 + 2) * regRemModulus d P q0 eps eps' * M
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT0⟩
  have hM0 : 0 ≤ M :=
    (xlowNorm_nonneg P (q0 + 1)
      (fun alpha => mixedCoeffUncurry (S.a 0 alpha))).trans (C.hbound 0 hzero)
  have hCRem : 0 ≤ CRem :=
    (regRemConst_nonneg P N C.hq C.hq0 C.hCW C.hgam).trans hconst
  have hrem : RegRemainderInput P W q0 T M CRem S S' :=
    regRemainderInput_of_class P C C' hmax hconst
  have hpow0 : 0 ≤ (1 + T) ^ (q0 + 2) := Real.rpow_nonneg (by linarith) _
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg
      (regLinConst_nonneg d P C.hq C.hq0 C.hN C.hCW C.hgam hM0) hpow0
  have hmod0 : 0 ≤ regRemModulus d P q0 eps eps' :=
    (regRemModulus_pos d C.hq0 C.heps C'.heps).le
  have hR0 : 0 ≤ R := by
    dsimp [R]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCRem hpow0) hmod0) hM0
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun s => sqXlow P q0 (S.a s - S'.a s))
        ((fun tau : ℝ => ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          2 * (coeffPairing
            (sobolevMulCoeff q0 ((S.a tau - S'.a tau) alpha))
            (sobolevMulCoeff q0
              (diffLinMoment eps W tau (S.a tau) (S'.a tau)
                  (gradVCoeff S.f0 alpha) alpha
                + diffRemMoment eps eps' W tau (S'.a tau)
                  (gradVCoeff S.f0 alpha) alpha))).re) t) t := by
    intro t ht
    exact sq_xlowNorm_hasDerivAt P q0 (fun s => S.a s - S'.a s)
      (fun alpha =>
        diffLinMoment eps W t (S.a t) (S'.a t) (gradVCoeff S.f0 alpha) alpha
          + diffRemMoment eps eps' W t (S'.a t) (gradVCoeff S.f0 alpha) alpha)
      (fun alpha halpha => reg_energy_input henergy ht halpha)
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (fun tau : ℝ => ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        2 * (coeffPairing
          (sobolevMulCoeff q0 ((S.a tau - S'.a tau) alpha))
          (sobolevMulCoeff q0
            (diffLinMoment eps W tau (S.a tau) (S'.a tau)
                (gradVCoeff S.f0 alpha) alpha
              + diffRemMoment eps eps' W tau (S'.a tau)
                (gradVCoeff S.f0 alpha) alpha))).re) t
        ≤ 2 * xlowNorm P q0
            (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha))
          * (K * xlowNorm P q0
              (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha)) + R) := by
    intro t ht
    have hX0 : 0 ≤ xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha)) :=
      xlowNorm_nonneg P q0 _
    have hPT : (1 + t) ^ (q0 + 2) ≤ (1 + T) ^ (q0 + 2) :=
      Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2])
        (by linarith [C.hq0.pos])
    have hlinConst0 : 0 ≤ regLinConst d P q0 M C_W gamma N :=
      regLinConst_nonneg d P C.hq C.hq0 C.hN C.hCW C.hgam hM0
    have hstep : regLinConst d P q0 M C_W gamma N * (1 + t) ^ (q0 + 2) ≤ K := by
      dsimp [K]
      exact mul_le_mul_of_nonneg_left hPT hlinConst0
    have hlin := reg_lin_pairing_le P S S' C C' L ht
    have hlinT :
        (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          2 * (coeffPairing
            (sobolevMulCoeff q0 ((S.a t - S'.a t) alpha))
            (sobolevMulCoeff q0
              (diffLinMoment eps W t (S.a t) (S'.a t)
                (gradVCoeff S.f0 alpha) alpha))).re)
          ≤ 2 * xlowNorm P q0
              (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha))
            * (K * xlowNorm P q0
              (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha))) := by
      have hinner :
          regLinConst d P q0 M C_W gamma N * (1 + t) ^ (q0 + 2)
              * xlowNorm P q0
                (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha))
            ≤ K * xlowNorm P q0
                (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha)) :=
        mul_le_mul_of_nonneg_right hstep hX0
      exact hlin.trans (mul_le_mul_of_nonneg_left hinner (mul_nonneg (by norm_num) hX0))
    calc
      (fun tau : ℝ => ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          2 * (coeffPairing
            (sobolevMulCoeff q0 ((S.a tau - S'.a tau) alpha))
            (sobolevMulCoeff q0
              (diffLinMoment eps W tau (S.a tau) (S'.a tau)
                  (gradVCoeff S.f0 alpha) alpha
                + diffRemMoment eps eps' W tau (S'.a tau)
                  (gradVCoeff S.f0 alpha) alpha))).re) t
        ≤ (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
            2 * (coeffPairing
              (sobolevMulCoeff q0 ((S.a t - S'.a t) alpha))
              (sobolevMulCoeff q0
                (diffLinMoment eps W t (S.a t) (S'.a t)
                  (gradVCoeff S.f0 alpha) alpha))).re)
          + 2 * xlowNorm P q0
              (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha)) * R := by
            simpa only [R] using hrem t ht
      _ ≤ 2 * xlowNorm P q0
              (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha))
            * (K * xlowNorm P q0
              (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha)))
          + 2 * xlowNorm P q0
              (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha)) * R :=
            add_le_add hlinT (le_refl _)
      _ = 2 * xlowNorm P q0
              (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha))
            * (K * xlowNorm P q0
              (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha)) + R) := by ring
  have hgron := sqXlow_le_gronwallBound_forward P hK0 hR0
    (fun s => S.a s - S'.a s)
    (fun tau : ℝ => ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      2 * (coeffPairing
        (sobolevMulCoeff q0 ((S.a tau - S'.a tau) alpha))
        (sobolevMulCoeff q0
          (diffLinMoment eps W tau (S.a tau) (S'.a tau)
              (gradVCoeff S.f0 alpha) alpha
            + diffRemMoment eps eps' W tau (S'.a tau)
              (gradVCoeff S.f0 alpha) alpha))).re)
    henergy.1 hderiv (fun t ht => hbd t ⟨ht.1.le, ht.2.le⟩)
  intro t ht
  refine le_trans (xlowNorm_le_card_mul_sqXlow P q0 (S.a t - S'.a t)) ?_
  simpa only [K, R] using
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hgron t ht)) (Real.sqrt_nonneg _)

end

end Limit

end LandauDamping
