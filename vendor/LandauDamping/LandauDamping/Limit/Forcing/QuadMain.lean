import LandauDamping.Limit.Forcing.QuadMismatch
import LandauDamping.Limit.Forcing.QuadRhs

/-!
# P22 moment-cancellation Layer D, part 5 — `eq:P08-main` at the true nonlinearity

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §6, items D3, D4 and D7.)

    Σ_{|α| ≤ ⌊m⌋₊} |Re ⟪𝖡 a_α , 𝖡 (v^α S_ε(𝓕·𝒟ₜ S_ε a))⟫|
      ≤ C_♯^Q·⟨t⟩²·𝖱(t)·𝖰(t) + C_♭^Q·λ(t)·⟨t⟩^{2−κ}·𝖱(t)·𝖣(t) ,

i.e. `thm:P08-main` read at `eq:reg-profile`'s **own** quadratic term rather than at the commutator
spelling P21 bounded. This is what `GlobalData09.forcingPre` needs, and
`forcingPreQ_of_solution` assembles it with P07's background half into that field's exact shape.

## The five steps, and where each comes from

Step 1 is `Limit.re_coeffPairing_regQuadMoment_decomp` (`eq:P08-decomp`, Layer C). Steps 2–4 are
the three error bounds (`eq:P08-V`, `eq:P08-Sin`, `eq:P08-Sout`) plus the landed commutator
estimate `Limit.sum_comm_pairing_symbolB_le` **instantiated at the arbitrary family
`A := sepsMoment ε a`** — that theorem is stated at a free moment family, which is exactly why no
new commutator work is needed. Step 5 is the summation over the `N_m` multi-indices together with
`𝖤(t)² ≤ N_m𝖰(t)` and items A8/A9, which convert the smoothed family's functionals back to the
data family's at `N_m²Γ_m²`.

`abs_re_pairing_error_le` is `eq:P08-step3err`: the three error weights add to
`|α| + Σ_{0≠γ}C(α,γ)Σ^{(|γ|)}(2 + |α| + |α−γ|)`, which is `eq:P08-Omega`'s bracket and is therefore
below `Ω_m` at every admissible `α`.

## Interval and regime

Every `d`, `P`, `ε > 0`, potential with `ass:P08-W` at `γ_W ≥ 1`, real `t`. The two licence bundles
`Limit.RegQuadLicence` (the identity's) and `Limit.QuadEstLicence` (the estimates') are the
standing analytic assumptions of the layer.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-step3err`, `eq:P08-main` and
`thm:P08-main`; `IntakeTex/P09_energy_bootstrap_improvement_pedantic.tex`, `eq:P09-pointwise`.
-/

namespace LandauDamping

namespace Limit

open Background CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## `eq:P08-Omega` in the shape the three weights present -/

/-- **`eq:P08-Omega` at the sum of the three error weights.** `Limit.le_omegaConst` with the casts
pushed and the two mismatch sums merged — `(1 + |α|) + (1 + |α−γ|) = 2 + |α| + |α−γ|`, which is
`Nonlinear.OmegaConst`'s own bracket. -/
theorem le_omegaConst' {m : ℕ} {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d m) :
    (∑ j : Fin d, (α j : ℝ))
        + (∑ γ ∈ (Finset.Iic α).erase 0,
            ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ i, γ i)
              * (1 + ∑ j : Fin d, (α j : ℝ)))
        + ∑ γ ∈ (Finset.Iic α).erase 0,
            ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ i, γ i)
              * (1 + ∑ j : Fin d, ((α - γ) j : ℝ))
      ≤ Nonlinear.OmegaConst d m := by
  classical
  refine le_trans (le_of_eq ?_) (le_omegaConst α (mem_multiIndexLeDeg.mp hα))
  have hE : (Finset.Iic α).erase (0 : Fin d → ℕ)
      = (Finset.Iic α).erase (fun _ => 0 : Fin d → ℕ) := rfl
  rw [add_assoc, ← Finset.sum_add_distrib, hE]
  congr 1
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hγle : γ ≤ α := Finset.mem_Iic.mp (Finset.mem_of_mem_erase hγ)
  have hsub : ∀ j : Fin d, ((α - γ) j : ℝ) = (α j : ℝ) - (γ j : ℝ) := by
    intro j
    have hj : (α - γ) j = α j - γ j := rfl
    rw [hj, Nat.cast_sub (hγle j)]
  simp only [hsub]
  ring

/-! ## Item D3 — `eq:P08-step3err` -/

/-- **`eq:P08-step3err`: the three error families together.**

    |Re Σ_j 𝒱| + |Re Σ_γ 𝒮^{in}| + |Re Σ_γ 𝒮^{out}|
      ≤ P_reg·L_W·S_q·Ω_m·Γ_m²·⟨t⟩²·𝖱(t)·𝖤(t)² .

The three weights add to `eq:P08-Omega`'s bracket, which `le_omegaConst'` dominates by `Ω_m`.

Faithfulness: exact relative to the three rows — this **is** `eq:P08-step3err`, with `eq:P08-M`'s
`P` spelled as `P_reg·L_W·S_q`. -/
theorem abs_re_pairing_error_le (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hLic : QuadEstLicence P ε W t a) (hRLic : RegQuadLicence P ε W t a)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    |∑ j : Fin d, (coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMoment ε a α))
          (gevreyMul P t (P.sigma + 1)
            (momentDropTerm t (fieldCoeff ε W (a 0) t) (sepsMoment ε a) α j))).re|
        + |∑ γ ∈ (Finset.Iic α).erase 0,
            (coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ (a (α - γ))))
              (gevreyMul P t (P.sigma + 1)
                (shearDot t (fieldCoeff ε W (a 0) t)
                  (dtMoment t (sepsMoment ε a) α)))).re|
        + |∑ γ ∈ (Finset.Iic α).erase 0,
            (coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
              (gevreyMul P t (P.sigma + 1) (sepsMomentTerm ε α γ
                (shearDot t (fieldCoeff ε W (a 0) t)
                  (dtMoment t (sepsMoment ε a) (α - γ)))))).re|
      ≤ shearPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d
          * Nonlinear.OmegaConst d (Nat.floor P.m)
          * Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
          * jbr t ^ (2 : ℝ) * traceRof P (fun _ => Jeps ε (a 0)) t
          * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t ^ 2 := by
  classical
  set Cb : ℝ := shearPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d
    * jbr t ^ (2 : ℝ) * traceRof P (fun _ => Jeps ε (a 0)) t with hCbdef
  set G : ℝ := Nonlinear.GammaConst d (Nat.floor P.m)
    * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t with hGdef
  have hGnn : (0 : ℝ) ≤ G := by
    rw [hGdef]
    exact mul_nonneg (Nonlinear.GammaConst_pos d _).le
      (EnergyBootstrap.enerFun_nonneg P _ t)
  have hCbnn : (0 : ℝ) ≤ Cb := by
    have h1 := shearPieceConst_nonneg P
    have h2 := latticeFieldConst_nonneg d (gamma := gamma) hCW
    have h3 := (Nonlinear.Sq_pos d).le
    have h4 := traceRof_nonneg P (fun _ => Jeps ε (a 0)) t
    have h5 : (0 : ℝ) ≤ jbr t ^ (2 : ℝ) := Real.rpow_nonneg (jbr_pos t).le _
    rw [hCbdef]
    positivity
  have hV := abs_re_pairing_V_le P hCW hgam W hW hε t a hLic hα
  have hI := abs_re_pairing_Sin_le P hCW hgam W hW hε t a hLic hRLic hα
  have hO := abs_re_pairing_Sout_le P hCW hgam W hW hε t a hLic hRLic hα
  have hbr := le_omegaConst' hα
  have hsum : (∑ j : Fin d, (α j : ℝ)) * Cb * G * G
      + (∑ γ ∈ (Finset.Iic α).erase 0,
          ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ i, γ i)
            * (1 + ∑ j : Fin d, (α j : ℝ))) * Cb * G * G
      + (∑ γ ∈ (Finset.Iic α).erase 0,
          ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ i, γ i)
            * (1 + ∑ j : Fin d, ((α - γ) j : ℝ))) * Cb * G * G
      ≤ Nonlinear.OmegaConst d (Nat.floor P.m) * Cb * G * G := by
    have hCG : (0 : ℝ) ≤ Cb * G * G := by positivity
    nlinarith [hbr, hCG]
  refine le_trans (add_le_add (add_le_add ?_ ?_) ?_) (le_trans hsum (le_of_eq ?_))
  · exact le_trans hV (le_of_eq (by rw [hCbdef]; ring))
  · exact le_trans hI (le_of_eq (by rw [hCbdef]; ring))
  · exact le_trans hO (le_of_eq (by rw [hCbdef]; ring))
  · rw [hCbdef, hGdef]; ring


private theorem abs_add_sub_add_le_of_bound {x y z w bound : ℝ}
    (h : |y| + |z| + |w| ≤ bound) : |x + y - z + w| ≤ |x| + bound := by
  linarith [abs_add_le (x + y - z) w, abs_sub (x + y) z, abs_add_le x y]

/-! ## Item D4 — `eq:P08-main` at the true nonlinearity -/

/-- **`thm:P08-main` at `eq:reg-profile`'s own quadratic term.**

    Σ_{|α| ≤ ⌊m⌋₊} |Re ⟪𝖡 a_α , 𝖡 (regQuadMoment ε W t a α)⟫|
      ≤ C_♯^Q·⟨t⟩²·𝖱(t)·𝖰(t) + C_♭^Q·λ(t)·⟨t⟩^{2−κ}·𝖱(t)·𝖣(t) .

Steps 2–5 of the source's proof of `thm:P08-main`, in order:
`Limit.re_coeffPairing_regQuadMoment_decomp` per `α`, the triangle inequality, the landed
`Limit.sum_comm_pairing_symbolB_le` **at the arbitrary family `A := sepsMoment ε a`** for the
cancellation term, `abs_re_pairing_error_le` for the three
error families, and finally the summation over the `N_m` multi-indices together with
`𝖤(t)² ≤ N_m𝖰(t)` and items A8/A9.

**Faithfulness: weaker — exactly and only as `Limit.CsharpQ`/`Limit.CflatQ` are.** The statement,
the exponents, the `⟨t⟩²` / `λ⟨t⟩^{2−κ}` split and `κ = σ − q` are `eq:P08-main`'s own, at the
coefficient carrier's density `𝖱` (Sobolev order `σ`, punctured lattice, `J_ε`-regularized field —
GATE P22-A/P22-B, already decided) and under the layer's two licence bundles. -/
theorem sum_abs_re_pairing_regQuadMoment_le (P : LDParameters d) {C_W gamma : ℝ}
    (hCW : 0 ≤ C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hLic : QuadEstLicence P ε W t a) (hRLic : RegQuadLicence P ε W t a) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        |(coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
          (gevreyMul P t (P.sigma + 1) (regQuadMoment ε W t a α))).re|
      ≤ CsharpQ P C_W gamma * jbr t ^ (2 : ℝ) * traceRof P (fun _ => Jeps ε (a 0)) t
          * EnergyBootstrap.enerSqFun P (fun _ β => mixedCoeffUncurry (a β)) t
        + CflatQ P C_W gamma * lam P t * jbr t ^ (2 - kapOf P)
          * traceRof P (fun _ => Jeps ε (a 0)) t
          * dissD P (fun _ β => mixedCoeffUncurry (a β)) t := by
  classical
  set R : ℝ := traceRof P (fun _ => Jeps ε (a 0)) t with hRdef
  set Q : ℝ := EnergyBootstrap.enerSqFun P (fun _ β => mixedCoeffUncurry (a β)) t with hQdef
  set Dd : ℝ := dissD P (fun _ β => mixedCoeffUncurry (a β)) t with hDdef
  set E : ℝ := EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (a β)) t with hEdef
  set Nm : ℝ := (Nonlinear.Nm d (Nat.floor P.m) : ℝ) with hNmdef
  set Gam : ℝ := Nonlinear.GammaConst d (Nat.floor P.m) with hGamdef
  set X : ℝ := shearPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d
    * Nonlinear.OmegaConst d (Nat.floor P.m) * Gam ^ 2 * jbr t ^ (2 : ℝ) * R with hXdef
  have hRnn : (0 : ℝ) ≤ R := traceRof_nonneg P _ t
  have hXnn : (0 : ℝ) ≤ X := by
    have h1 := shearPieceConst_nonneg P
    have h2 := latticeFieldConst_nonneg d (gamma := gamma) hCW
    have h3 := (Nonlinear.Sq_pos d).le
    have h4 := Nonlinear.OmegaConst_nonneg d (Nat.floor P.m)
    have h5 : (0 : ℝ) ≤ jbr t ^ (2 : ℝ) := Real.rpow_nonneg (jbr_pos t).le _
    rw [hXdef]
    positivity
  have hNmnn : (0 : ℝ) ≤ Nm := by rw [hNmdef]; exact Nat.cast_nonneg _
  -- the per-index decomposition, bounded
  have hterm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      |(coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
          (gevreyMul P t (P.sigma + 1) (regQuadMoment ε W t a α))).re|
        ≤ |(coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMoment ε a α))
              (commCoeffW (symbolB P t) t (fieldCoeff ε W (a 0) t) (sepsMoment ε a α))).re|
            + X * E ^ 2 := by
    intro α hα
    rw [re_coeffPairing_regQuadMoment_decomp P ε W t a hRLic hα]
    have herr := abs_re_pairing_error_le P hCW hgam W hW hε t a hLic hRLic hα
    have hXE : X * E ^ 2
        = shearPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d
            * Nonlinear.OmegaConst d (Nat.floor P.m) * Gam ^ 2
            * jbr t ^ (2 : ℝ) * R * E ^ 2 := by
      rw [hXdef]
    rw [hXE]
    exact abs_add_sub_add_le_of_bound herr
  -- sum over the `N_m` multi-indices
  have hsum1 : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        |(coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
          (gevreyMul P t (P.sigma + 1) (regQuadMoment ε W t a α))).re|
      ≤ (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          |(coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMoment ε a α))
            (commCoeffW (symbolB P t) t (fieldCoeff ε W (a 0) t) (sepsMoment ε a α))).re|)
        + Nm * (X * E ^ 2) := by
    have hstep := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hstep
    rw [hNmdef, Nonlinear.Nm]
    exact hstep
  -- the commutator half, at the smoothed family
  have hcomm := sum_comm_pairing_symbolB_le P hCW hgam W hW t (Jeps ε (a 0))
    (sepsMoment ε a) hLic.hrho
    (fun α k => aestronglyMeasurable_sepsMoment_of_licence P W t a hLic α k)
    hLic.habsC
    (fun α hα => weightedCoeffSq_gevreyMul_sepsMoment_ne_top P hε t (P.sigma + 1) hα a
      hLic.hmeas hLic.hfin)
    (fun α hα => weightedCoeffSq_gevreyMul_sepsMoment_ne_top P hε t
      (P.sigma + P.s / 2 + 1) hα a hLic.hmeas hLic.hfinD)
  have hA8 := enerSqFun_sepsMoment_le P hε t a hLic.hmeas hLic.hfin
  have hA9 := dissD_sepsMoment_le P hε t a hLic.hmeas hLic.hfinD
  have hEQ : E ^ 2 ≤ Nm * Q := by
    rw [hEdef, hQdef, hNmdef]
    exact EnergyBootstrap.sq_sum_gevreyNormB_le P t fun β => mixedCoeffUncurry (a β)
  -- the three coefficient comparisons
  set c1 : ℝ := Csharp' P C_W gamma * jbr t ^ (2 : ℝ) * R with hc1def
  set c2 : ℝ := Cflat' P C_W gamma * lam P t * jbr t ^ (2 - kapOf P) * R with hc2def
  have hc1nn : (0 : ℝ) ≤ c1 := by
    rw [hc1def]
    exact mul_nonneg (mul_nonneg (Csharp'_nonneg P hCW)
      (Real.rpow_nonneg (jbr_pos t).le _)) hRnn
  have hc2nn : (0 : ℝ) ≤ c2 := by
    rw [hc2def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Cflat'_nonneg P hCW) (lam_pos P t).le)
      (Real.rpow_nonneg (jbr_pos t).le _)) hRnn
  have hQw : c1 * EnergyBootstrap.enerSqFun P
        (fun _ α => mixedCoeffUncurry (sepsMoment ε a α)) t
      ≤ c1 * (Nm ^ 2 * Gam ^ 2 * Q) := by
    refine mul_le_mul_of_nonneg_left ?_ hc1nn
    rw [hNmdef, hGamdef, hQdef]
    exact hA8
  have hDw : c2 * dissD P (fun _ α => mixedCoeffUncurry (sepsMoment ε a α)) t
      ≤ c2 * (Nm ^ 2 * Gam ^ 2 * Dd) := by
    refine mul_le_mul_of_nonneg_left ?_ hc2nn
    rw [hNmdef, hGamdef, hDdef]
    exact hA9
  have hErr : Nm * (X * E ^ 2) ≤ Nm * (X * (Nm * Q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEQ hXnn) hNmnn
  have hfinal : c1 * (Nm ^ 2 * Gam ^ 2 * Q) + c2 * (Nm ^ 2 * Gam ^ 2 * Dd)
        + Nm * (X * (Nm * Q))
      = CsharpQ P C_W gamma * jbr t ^ (2 : ℝ) * R * Q
        + CflatQ P C_W gamma * lam P t * jbr t ^ (2 - kapOf P) * R * Dd := by
    rw [CsharpQ, CflatQ, hc1def, hc2def, hXdef, hNmdef, hGamdef]
    ring
  have hcomm' : (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        |(coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMoment ε a α))
          (commCoeffW (symbolB P t) t (fieldCoeff ε W (a 0) t) (sepsMoment ε a α))).re|)
      ≤ c1 * EnergyBootstrap.enerSqFun P
            (fun _ α => mixedCoeffUncurry (sepsMoment ε a α)) t
        + c2 * dissD P (fun _ α => mixedCoeffUncurry (sepsMoment ε a α)) t := by
    rw [fieldCoeff_eq_bareFieldCoeff]
    refine le_trans hcomm (le_of_eq ?_)
    rw [hc1def, hc2def, hRdef]
  calc ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        |(coeffPairing (gevreyMul P t (P.sigma + 1) (a α))
          (gevreyMul P t (P.sigma + 1) (regQuadMoment ε W t a α))).re|
      ≤ (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          |(coeffPairing (gevreyMul P t (P.sigma + 1) (sepsMoment ε a α))
            (commCoeffW (symbolB P t) t (fieldCoeff ε W (a 0) t) (sepsMoment ε a α))).re|)
        + Nm * (X * E ^ 2) := hsum1
    _ ≤ (c1 * EnergyBootstrap.enerSqFun P
            (fun _ α => mixedCoeffUncurry (sepsMoment ε a α)) t
          + c2 * dissD P (fun _ α => mixedCoeffUncurry (sepsMoment ε a α)) t)
        + Nm * (X * (Nm * Q)) := add_le_add hcomm' hErr
    _ ≤ (c1 * (Nm ^ 2 * Gam ^ 2 * Q) + c2 * (Nm ^ 2 * Gam ^ 2 * Dd))
        + Nm * (X * (Nm * Q)) := add_le_add (add_le_add hQw hDw) le_rfl
    _ = _ := hfinal


/-! ## Item D7 — `eq:P09-pointwise`, i.e. `GlobalData09.forcingPre`, at the true nonlinearity -/

private theorem two_mul_add_le_of_bounds {x y a b c : ℝ}
    (hx : x ≤ a) (hy : y ≤ b + c) : 2 * (x + y) ≤ 2 * a + 2 * b + 2 * c := by
  linarith

private theorem abs_re_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    |(∑ i ∈ s, f i).re| ≤ ∑ i ∈ s, |(f i).re| := by
  rw [Complex.re_sum]
  exact Finset.abs_sum_le_sum_abs _ _

/-- **`GlobalData09.forcingPre` at `G := Limit.forcingGQ`, `Csharp := Limit.CsharpQ`,
`Cflat := Limit.CflatQ`.**

    2G^Q(t) ≤ 2C_⋆⟨t⟩𝖱𝖤 + 2C_♯^Q⟨t⟩²𝖱𝖰 + 2(C_♭^Qλ⟨t⟩^{2−κ}𝖱)𝖣 .

`forcingGQ` unfolds to `|Λ| + |𝒩'|`; `Limit.abs_re_background_pairing_sum_le` bounds the first
(GATE P22-C branch (C-i), the block shared with P21's `Limit.forcingPre_of_solution`) and
`sum_abs_re_pairing_regQuadMoment_le` the second, after one triangle inequality moves the absolute
value inside the moment sum.

The dissipation term is carried **pre-absorption**, on the right, which is what keeps
`LandauDamping.forcing_of_absorption` a theorem rather than an assumption.

Regime: every `t ≥ 0` (P07's own), every `d`, `P`, `ε > 0`, potential with `ass:P08-W` at
`γ_W ≥ 1` and `C_W > 0`.

**Faithfulness: weaker — inherited from `sum_abs_re_pairing_regQuadMoment_le` (the constants) and
from nothing else.** The shape is `GlobalData09.forcingPre`'s, character for character. -/
theorem forcingPreQ_of_solution (P : LDParameters d) {C_W gamma Theta0 : ℝ} (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) (hTheta0 : 0 ≤ Theta0) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {ε : ℝ} (hε : 0 < ε) (Bg A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hrho : ∀ t ∈ Set.Ici (0 : ℝ),
      Summable fun l : {l : LatticeVec d // l ≠ 0} =>
        densityWeighted P (Jeps ε (A t 0)) t l.1 ^ 2)
    (hbg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∃ Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d),
        thetaAlphaSq P.sigma (lam P t) P.s Φ
            ≤ ENNReal.ofReal (((Real.sqrt d + (Nat.floor P.m : ℝ)) * Theta0) ^ 2)
          ∧ AEStronglyMeasurable (mixedCoeffUncurry (Bg t α)) (coeffMeasure d d)
          ∧ (∀ᵐ p ∂(coeffMeasure d d), ‖mixedCoeffUncurry (Bg t α) p‖
              ≤ ‖fieldSymbol W (bareTrace (Jeps ε (A t 0)) t) p.1‖
                * ‖Φ (p.2 - t • latticeToEuclidean p.1)‖)
          ∧ AEStronglyMeasurable (mixedCoeffUncurry (A t α)) (coeffMeasure d d)
          ∧ MemLp (weightedField P.sigma (lam P t) P.s (mixedCoeffUncurry (A t α))) 2
              (coeffMeasure d d))
    (hLic : ∀ t ∈ Set.Ici (0 : ℝ), QuadEstLicence P ε W t (A t))
    (hRLic : ∀ t ∈ Set.Ici (0 : ℝ), RegQuadLicence P ε W t (A t)) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      2 * forcingGQ P ε W Bg A t
        ≤ 2 * Background.Cstar P.sigma C_W d (Nat.floor P.m) Theta0 * jbr t
              * traceRof P (fun τ => Jeps ε (A τ 0)) t
              * EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (A τ α)) t
          + 2 * CsharpQ P C_W gamma * jbr t ^ (2 : ℝ)
              * traceRof P (fun τ => Jeps ε (A τ 0)) t
              * EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (A τ α)) t
          + 2 * (CflatQ P C_W gamma * lam P t * jbr t ^ (2 - kapOf P)
              * traceRof P (fun τ => Jeps ε (A τ 0)) t)
              * dissD P (fun τ α => mixedCoeffUncurry (A τ α)) t := by
  classical
  intro t ht
  have hLam := abs_re_background_pairing_sum_le P hCW hgam hTheta0 W hW
    (fun τ => Jeps ε (A τ 0)) Bg A hrho hbg t ht
  have hNL := sum_abs_re_pairing_regQuadMoment_le P hCW.le hgam W hW hε t (A t)
    (hLic t ht) (hRLic t ht)
  have hR : traceRof P (fun _ => Jeps ε (A t 0)) t =
      traceRof P (fun τ => Jeps ε (A τ 0)) t := by
    unfold traceRof
    rfl
  have hQ : EnergyBootstrap.enerSqFun P (fun _ α => mixedCoeffUncurry (A t α)) t =
      EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (A τ α)) t := by
    unfold EnergyBootstrap.enerSqFun
    rfl
  have hD : dissD P (fun _ α => mixedCoeffUncurry (A t α)) t =
      dissD P (fun τ α => mixedCoeffUncurry (A τ α)) t := by
    unfold dissD
    rfl
  rw [hR, hQ, hD] at hNL
  have hNLsum : |(∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
          (gevreyMul P t (P.sigma + 1) (regQuadMoment ε W t (A t) α))).re|
      ≤ CsharpQ P C_W gamma * jbr t ^ (2 : ℝ)
            * traceRof P (fun τ => Jeps ε (A τ 0)) t
            * EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (A τ α)) t
        + CflatQ P C_W gamma * lam P t * jbr t ^ (2 - kapOf P)
            * traceRof P (fun τ => Jeps ε (A τ 0)) t
            * dissD P (fun τ α => mixedCoeffUncurry (A τ α)) t := by
    exact (abs_re_sum_le _ (fun α =>
      coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
        (gevreyMul P t (P.sigma + 1) (regQuadMoment ε W t (A t) α)))).trans hNL
  rw [forcingGQ]
  simpa only [← mul_assoc] using two_mul_add_le_of_bounds hLam hNLsum

end

end Limit

end LandauDamping
