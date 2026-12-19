/-
# `thm:P11-easy` — the density source's easy terms (P11 item 23)

The packet's headline deliverable:

    N_b[T_{LH}+T_{HH}](T) ≤ C_nl · N_b[ρ](T) · Ener_ε(T),

with `C_nl` depending **only** on `(d, q, m, s, σ, b, a, δ, λ_∞, C_W)` — not on `T`, not on `ε`, not
on `f_ε` and not on the datum. That independence is the whole point of the packet, and it can be
read off `Density.Cnl` below: every factor is a parameter-only constant.

## The route, and where each landed piece enters

1. **Item 22** (`majorant_le`) bounds the weighted modulus of `T_{LH}+T_{HH}` at a single `(t,k)` by
   `C_*·∫⁻_w Φ(w)∫⁻_τ μ_w(t,τ)V(τ,k)`.
2. **The `w`-integral is discharged first** (`EasyHeat.lean`), because `μ_w` separates: what is left
   is `Γ_*(σ)·∫⁻_τ N₁ V + Γ_*(σ+sα)·∫⁻_τ Ñ₂ V`. **No Minkowski inequality in `w` is needed.**
3. **The two `τ`-integrals are two Schur applications**, at the `k`-diagonal kernels `N₁` and `Ñ₂`
   (`SchurTestENN.lean` + `SchurBridge.lean`), against the density `G = 1_{(0,T]}⟨τ⟩^{ν}V`. They are
   genuinely *two*: `√(A₁B₁) = 5^{b/2}√(2c_ν)` and `√(A₂B₂) = C_gap√(πc_ν/2)` are the two summands
   of `eq:P11-Cnl`, and one Minkowski (`ENNReal.lintegral_Lp_add_le` at `p = 2`) adds them.
4. **Item 20 and item 19** turn `‖G‖_{L²(ν)}` into `latticeBracketConst·C_sup·Ener_ε·N_b[ρ]`
   (`EasyDensity.lean`).

## Disclosed hypotheses

`hV` (measurability of `τ ↦ V(τ,k)`) is item 22's, already disclosed there: `Vsum` is a `tsum` over
`k*` whose summand contains an **uncountable** supremum. `hrho` (measurability of `τ ↦ ρ̂(τ,ℓ)`) is
new here and is what makes `∫⁻_{(0,T]}g² = N_b[ρ]²` an identity rather than a one-sided bound.
Both are on the module page as `divergence:` rows.
-/
import Mathlib
import LandauDamping.Gevrey.Density.EasyDensity
import LandauDamping.Gevrey.Density.EasyHeat
import LandauDamping.Gevrey.Density.Profiles

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open MultiIndex
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## `ℝ≥0∞` root bookkeeping -/

/-- `(x²)^{1/2} = x` in `ℝ≥0∞`. -/
theorem rpow_half_sq (x : ℝ≥0∞) : (x ^ 2) ^ ((1 : ℝ) / 2) = x := by
  rw [← FieldTrace.enn_rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- `ofReal x ^ {1/2} = ofReal √x`. -/
theorem ofReal_rpow_half {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal x ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt x) := by
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]

/-- `(c·f)`'s `L²` norm is `c` times `f`'s, for a finite constant. -/
theorem rpow_half_lintegral_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : α → ℝ≥0∞) :
    (∫⁻ x, (c * f x) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) = c * (∫⁻ x, (f x) ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
  have hpt : ∀ x : α, (c * f x) ^ 2 = c ^ 2 * (f x) ^ 2 := fun x => mul_pow c (f x) 2
  rw [lintegral_congr hpt, lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2), rpow_half_sq]

/-! ## `(H_W)` forces `C_W ≥ 0` -/

/-- `C_W` is automatically nonnegative: `d ≥ 1`, so a nonzero mode exists and `(H_W)` bounds a
nonnegative quantity by `C_W`. Carrying `0 ≤ C_W` as a hypothesis would be an unnecessary
divergence from the source. -/
theorem zero_le_C_W (P : LDParameters d) {C_W : ℝ} (W : LatticeVec d → ℂ)
    (hW : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W) : 0 ≤ C_W := by
  have hd : 0 < d := lt_of_lt_of_le Nat.zero_lt_one P.hd
  refine le_trans (mul_nonneg (latticeNorm_nonneg (fun _ => (1 : ℤ))) (norm_nonneg _))
    (hW (fun _ => (1 : ℤ)) ?_)
  intro h
  have := congrFun h ⟨0, hd⟩
  simp at this

/-! ## `eq:P11-Cnl` -/

/-- **`eq:P11-Cnl`.** `C_nl = C_*·latticeBracketConst·C_sup·(5^{b/2}√(2c_ν)Γ_*(σ) +
C_gap√(πc_ν/2)Γ_*(σ+sα))`.

The two summands are the two `√(A·B)` of the two Schur applications, each paired with the heat
integral it is multiplied by. **Every factor depends only on `(d,q,m,s,σ,b,a,δ,λ_∞,C_W)`**: not on
`T` (item 21's four suprema are taken over `(0,∞)`), not on `ε` (item 8's `Γ_*` is `ε`-uniform), not
on `f_ε` and not on the datum. -/
noncomputable def Cnl (d q : ℕ) (P : LDParameters d) (C_W : ℝ) : ℝ :=
  Cstar P C_W * latticeBracketConst d (((d : ℝ) + 1) / 2) * Csup d q (lam P 0) P.s (P.sigma + 1)
    * (5 ^ (P.b / 2) * Real.sqrt (2 * cnu P) * GammaStar d P.sigma (lam P 0) P.s
        + Cgap P * Real.sqrt (Real.pi * cnu P / 2)
            * GammaStar d (P.sigma + P.s * alphaP11 P) (lam P 0) P.s)

theorem Cnl_pos (d q : ℕ) (P : LDParameters d) (hq : d < 2 * q) (has : P.a < P.s) {C_W : ℝ}
    (hCW : 0 < C_W) : 0 < Cnl d q P C_W := by
  have hCstar : 0 < Cstar P C_W := by
    rw [Cstar]
    have h1 : (0 : ℝ) < (2 : ℝ) ^ (P.sigma / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : (0 : ℝ) < (3 : ℝ) ^ P.sigma := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hCL : 0 < latticeBracketConst d (((d : ℝ) + 1) / 2) :=
    latticeBracketConst_pos (d_div_two_lt_qP d)
  have hCS : 0 < Csup d q (lam P 0) P.s (P.sigma + 1) := Csup_pos d q hq _ _ _
  have hcnu : 0 < cnu P := cnu_pos P
  have h5 : (0 : ℝ) < (5 : ℝ) ^ (P.b / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hs1 : 0 < Real.sqrt (2 * cnu P) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt (Real.pi * cnu P / 2) := by
    refine Real.sqrt_pos.mpr ?_
    have := Real.pi_pos
    positivity
  have hCgap : 0 < Cgap P := Cgap_pos P has
  have hG1 : 0 < GammaStar d P.sigma (lam P 0) P.s :=
    lt_of_lt_of_le zero_lt_one (one_le_GammaStar (sigma_nonneg P) (lam_zero_nonneg P)
      (s_pos P) (s_lt_two P))
  have hG2 : 0 < GammaStar d (P.sigma + P.s * alphaP11 P) (lam P 0) P.s :=
    lt_of_lt_of_le zero_lt_one (one_le_GammaStar (zero_le_sigma_add P has) (lam_zero_nonneg P)
      (s_pos P) (s_lt_two P))
  rw [Cnl]
  positivity

/-! ## The two Schur constants -/

/-- `√(5^{b/2}c_ν · 2·5^{b/2}) = 5^{b/2}√(2c_ν)` — the near branch's Schur constant. -/
theorem sqrt_schur_one (P : LDParameters d) :
    Real.sqrt (5 ^ (P.b / 2) * cnu P * (2 * 5 ^ (P.b / 2)))
      = 5 ^ (P.b / 2) * Real.sqrt (2 * cnu P) := by
  have h5 : (0 : ℝ) ≤ (5 : ℝ) ^ (P.b / 2) := Real.rpow_nonneg (by norm_num) _
  have hfac : 5 ^ (P.b / 2) * cnu P * (2 * 5 ^ (P.b / 2))
      = (5 ^ (P.b / 2)) ^ 2 * (2 * cnu P) := by ring
  rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq h5]

/-- `√(C_gap c_ν · (π/2)C_gap) = C_gap√(πc_ν/2)` — the far branch's Schur constant. -/
theorem sqrt_schur_two (P : LDParameters d) (has : P.a < P.s) :
    Real.sqrt (Cgap P * cnu P * (Real.pi / 2 * Cgap P))
      = Cgap P * Real.sqrt (Real.pi * cnu P / 2) := by
  have hCgap : (0 : ℝ) ≤ Cgap P := (Cgap_pos P has).le
  have hfac : Cgap P * cnu P * (Real.pi / 2 * Cgap P)
      = (Cgap P) ^ 2 * (Real.pi * cnu P / 2) := by ring
  rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_sq hCgap]

/-! ## Step 1 — the pointwise bound, with the `w`-integral already discharged -/

/-- **Item 22, with `μ_w` separated and the `τ`-domain widened to `[0,∞)`.**

The two remaining `τ`-integrals are the `k`-diagonal Schur operators at `N₁` and `Ñ₂` applied to the
density `G` of `EasyDensity.lean`; widening `(0,t]` to `[0,∞)` costs nothing because the integrand
is nonnegative, and it is what puts the bound in `SchurTest`'s own domain. -/
theorem ofReal_wAbs_Tnl_le (P : LDParameters d) (has : P.a < P.s) {C_W eps : ℝ} (heps : 0 < eps)
    (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (hW : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W)
    (a : ℝ → MixedCoeffField d d)
    (m : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (hm : ∀ k' xi, |m k' xi| ≤ 1)
    (Tnl : ℝ → LatticeVec d → ℂ)
    (hsplit : ∀ (t' : ℝ) (k' : LatticeVec d), Tnl t' k'
      = -∫ tau in Set.Ioc (0 : ℝ) t', ∫ xi : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat eps (t' • latticeToEuclidean k' - xi) : ℂ)
            * ((m k' xi : ℝ) : ℂ)
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k' l.1 tau p}
                    (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                  * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k'))
                      (fieldSymbol W (rho tau) l.1)
                  * ((sepsSymbol eps (k' - l.1)
                      (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                  * a tau (k' - l.1) (xi - tau • latticeToEuclidean l.1))
    (hV : ∀ k : LatticeVec d, Measurable fun tau : ℝ => Vsum P a rho tau k)
    {T t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (k : SchurTest.Lat d) :
    ENNReal.ofReal (Volterra.Resolvent.wAbs P Tnl k.1 t)
      ≤ ENNReal.ofReal (Cstar P C_W)
          * ((∫⁻ w : EuclideanSpace ℝ (Fin d), wblock P eps w)
                * (∫⁻ tau in Set.Ici (0 : ℝ),
                    ENNReal.ofReal (timeKernel1 P t tau) * easyDensity P a rho T (tau, k))
              + (∫⁻ w : EuclideanSpace ℝ (Fin d),
                    wblock P eps w * ENNReal.ofReal (jbr w ^ (P.s * alphaP11 P)))
                  * (∫⁻ tau in Set.Ici (0 : ℝ),
                      ENNReal.ofReal (tk2base P t tau) * easyDensity P a rho T (tau, k))) := by
  have hlhs : ENNReal.ofReal (Volterra.Resolvent.wAbs P Tnl k.1 t)
      = ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k.1) * ‖Tnl t k.1‖ₑ := by
    rw [Volterra.Resolvent.wAbs_def,
      ENNReal.ofReal_mul (Volterra.Resolvent.jbr_rpow_mul_streamSymbolA_pos P t k.1).le,
      ofReal_norm_eq_enorm]
  -- widening `(0,t] → [0,∞)` after rewriting the kernel against the density
  have hwiden : ∀ (N : ℝ → ℝ → ℝ) (M : ℝ → ℝ → ℝ),
      (∀ tau : ℝ, M t tau = jbr tau ^ nuP P * N t tau) →
      (∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (M t tau) * Vsum P a rho tau k.1)
        ≤ ∫⁻ tau in Set.Ici (0 : ℝ),
            ENNReal.ofReal (N t tau) * easyDensity P a rho T (tau, k) := by
    intro N M hM
    have hstep : (∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (M t tau) * Vsum P a rho tau k.1)
        ≤ ∫⁻ tau in Set.Ioc (0 : ℝ) t,
            ENNReal.ofReal (N t tau) * easyDensity P a rho T (tau, k) := by
      refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun tau htau => ?_))
      have hmem : tau ∈ Set.Ioc (0 : ℝ) T := ⟨htau.1, le_trans htau.2 ht.2⟩
      rw [easyDensity_apply P a rho hmem k, hM tau,
        ENNReal.ofReal_mul (Real.rpow_nonneg (jbr_pos tau).le _)]
      exact le_of_eq (by ring)
    refine le_trans hstep (lintegral_mono' ?_ le_rfl)
    exact Measure.restrict_mono (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self) le_rfl
  have hA := hwiden (timeKernel1 P) (Amu P) (fun tau => rfl)
  have hB := hwiden (tk2base P) (Bmu P) (fun tau => rfl)
  rw [hlhs]
  refine le_trans (majorant_le P has heps W rho hW a m hm Tnl hsplit t k.2 (hV k.1)) ?_
  rw [lintegral_wblock_muw_eq P has eps t (fun tau => Vsum P a rho tau k.1) (hV k.1)]
  exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB))

/-! ## `thm:P11-easy` -/

/-- **`thm:P11-easy` (`eq:P11-easy`, `eq:P11-Cnl`) — P11 item 23**, and with it
`cor:P11-easy-verbatim` / `prop:P11-easy-verbatim`.

`N_b[T_{LH}+T_{HH}](T) ≤ C_nl(d,⌊m⌋₊,P,C_W)·N_b[ρ](T)·Ener_ε(T)`.

`C_nl` is `Density.Cnl`: **independent of `T`, of `ε`, of `f_ε` and of the datum**, and depending
only on the parameters and `C_W`. That is the packet's whole point, and it is visible on the
statement — neither `T` nor `eps` nor `Tnl` nor `A` occurs in `Cnl d (Nat.floor P.m) P C_W`.

Hypotheses beyond the source's own: `hsplit` is item 22's naming hypothesis for `T_{LH}+T_{HH}`
(the same pattern as item 14's `hHin`); `hvel`/`hreg`/`hL2`/`hfin`/`hbddE` are item 19's, quantified
over the time window; `hV` and `hrho` are the two measurability hypotheses discussed in the module
docstring. `hW` is `(H_W)` in its weak form `C3`.

The blueprint's `hT : 0 < T` turned out unnecessary and is absent — a strengthening, exactly as in
item 22. -/
theorem Nb_easy_le (P : LDParameters d) (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1) {T : ℝ}
    {C_W : ℝ} (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (hW : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : ∀ tau ∈ Set.Icc (0 : ℝ) T, IsVelocityMomentFamily (A tau))
    (hreg : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ k : LatticeVec d,
      S3RegX (Nat.floor P.m) (fun ζ : Geometry.X d =>
        ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
          * A tau 0 k (xToEuclidean ζ)))
    (hL2 : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ (k : LatticeVec d),
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
        (fun ξ : EuclideanSpace ℝ (Fin d) =>
          (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k ξ * ‖A tau α k ξ‖) ^ 2))
    (hfin : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
        (mixedCoeffUncurry (A tau α)) ≠ ⊤)
    (hbddE : BddAbove ((fun t => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (A t α))) '' Set.Icc 0 T))
    (hrho : ∀ l : LatticeVec d, Measurable fun tau : ℝ => rho tau l)
    (hV : ∀ k : LatticeVec d, Measurable fun tau : ℝ => Vsum P (fun t => A t 0) rho tau k)
    (m : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (hm : ∀ k' xi, |m k' xi| ≤ 1)
    (Tnl : ℝ → LatticeVec d → ℂ)
    (hsplit : ∀ (t' : ℝ) (k' : LatticeVec d), Tnl t' k'
      = -∫ tau in Set.Ioc (0 : ℝ) t', ∫ xi : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat eps (t' • latticeToEuclidean k' - xi) : ℂ)
            * ((m k' xi : ℝ) : ℂ)
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k' l.1 tau p}
                    (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                  * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k'))
                      (fieldSymbol W (rho tau) l.1)
                  * ((sepsSymbol eps (k' - l.1)
                      (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                  * (fun t => A t 0) tau (k' - l.1) (xi - tau • latticeToEuclidean l.1)) :
    Volterra.Resolvent.Nb P T Tnl
      ≤ ENNReal.ofReal (Cnl d (Nat.floor P.m) P C_W) * Volterra.Resolvent.Nb P T rho
          * ENNReal.ofReal (Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T) := by
  classical
  set q : ℕ := Nat.floor P.m with hqdef
  set a : ℝ → MixedCoeffField d d := fun t => A t 0 with hadef
  set Ener : ℝ := Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T with hEner
  set E : ℝ := Csup d q (lam P 0) P.s (P.sigma + 1) * Ener with hEdef
  set Gd : SchurTest.X d → ℝ≥0∞ := easyDensity P a rho T with hGd
  have hGdmeas : Measurable Gd := measurable_easyDensity P a rho T hV
  set XA : SchurTest.X d → ℝ≥0∞ := fun p =>
    ∫⁻ tau in Set.Ici (0 : ℝ), ENNReal.ofReal (timeKernel1 P p.1 tau) * Gd (tau, p.2) with hXA
  set XB : SchurTest.X d → ℝ≥0∞ := fun p =>
    ∫⁻ tau in Set.Ici (0 : ℝ), ENNReal.ofReal (tk2base P p.1 tau) * Gd (tau, p.2) with hXB
  have hXAmeas : Measurable XA :=
    SchurTest.measurable_diagOp (measurable_uncurry_timeKernel1 P) hGdmeas
  have hXBmeas : Measurable XB :=
    SchurTest.measurable_diagOp (measurable_uncurry_tk2base P) hGdmeas
  set G1 : ℝ≥0∞ := ∫⁻ w : EuclideanSpace ℝ (Fin d), wblock P eps w with hG1
  set G2 : ℝ≥0∞ := ∫⁻ w : EuclideanSpace ℝ (Fin d),
    wblock P eps w * ENNReal.ofReal (jbr w ^ (P.s * alphaP11 P)) with hG2
  have hG1le : G1 ≤ ENNReal.ofReal (GammaStar d P.sigma (lam P 0) P.s) :=
    lintegral_wblock_le P heps0 heps1
  have hG2le : G2 ≤ ENNReal.ofReal (GammaStar d (P.sigma + P.s * alphaP11 P) (lam P 0) P.s) :=
    lintegral_wblock_mul_jbr_le P has heps0 heps1
  have hG1top : G1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG1le
  have hG2top : G2 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG2le
  set c : ℝ≥0∞ := ENNReal.ofReal (Cstar P C_W) with hc
  -- Step 1 -> Step 2: `N_b[T_nl]` against the `ν`-integral of the two Schur operators
  have hstep2 : Volterra.Resolvent.Nb P T Tnl
      ≤ (∫⁻ p, (c * (G1 * XA p + G2 * XB p)) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) := by
    have hmodemeas : Measurable fun p : SchurTest.X d => (c * (G1 * XA p + G2 * XB p)) ^ 2 :=
      ((measurable_const.mul ((measurable_const.mul hXAmeas).add
        (measurable_const.mul hXBmeas)))).pow_const 2
    have hmode : ∀ k : SchurTest.Lat d, Volterra.Resolvent.NbSqMode P T Tnl k.1
        ≤ ∫⁻ t in Set.Ici (0 : ℝ), (c * (G1 * XA (t, k) + G2 * XB (t, k))) ^ 2 := by
      intro k
      rw [Volterra.Resolvent.NbSqMode_eq_lintegral_sq]
      have hptw : ∀ t ∈ Set.Ioc (0 : ℝ) T,
          ENNReal.ofReal (Volterra.Resolvent.wAbs P Tnl k.1 t ^ 2)
            ≤ (c * (G1 * XA (t, k) + G2 * XB (t, k))) ^ 2 := by
        intro t ht
        rw [ENNReal.ofReal_pow (Volterra.Resolvent.wAbs_nonneg P Tnl k.1 t)]
        exact pow_le_pow_left'
          (ofReal_wAbs_Tnl_le P has heps0 W rho hW a m hm Tnl hsplit hV ht k) 2
      refine le_trans (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall hptw))) (lintegral_mono' ?_ le_rfl)
      exact Measure.restrict_mono (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self) le_rfl
    refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    refine le_trans (ENNReal.tsum_le_tsum hmode) (le_of_eq ?_)
    exact SchurTest.tsum_setLIntegral_eq_lintegral_nu (d := d)
      (G := fun p : SchurTest.X d => (c * (G1 * XA p + G2 * XB p)) ^ 2) hmodemeas
  -- Step 3: pull out `C_*`, then Minkowski, then the two Schur applications
  have hpull : (∫⁻ p, (c * (G1 * XA p + G2 * XB p)) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      = c * (∫⁻ p, (G1 * XA p + G2 * XB p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) :=
    rpow_half_lintegral_const_mul c ENNReal.ofReal_ne_top _
  have hmink : (∫⁻ p, (G1 * XA p + G2 * XB p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      ≤ (∫⁻ p, (G1 * XA p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
        + (∫⁻ p, (G2 * XB p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) := by
    have h := ENNReal.lintegral_Lp_add_le (μ := SchurTest.ν d) (p := (2 : ℝ))
      (f := fun p : SchurTest.X d => G1 * XA p) (g := fun p : SchurTest.X d => G2 * XB p)
      (measurable_const.mul hXAmeas).aemeasurable (measurable_const.mul hXBmeas).aemeasurable
      (by norm_num)
    simpa only [Pi.add_apply, FieldTrace.enn_rpow_two] using h
  -- the two Schur bounds
  set D : ℝ≥0∞ := (∫⁻ p, (Gd p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) with hD
  have hschurA : (∫⁻ p, (XA p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal (5 ^ (P.b / 2) * Real.sqrt (2 * cnu P)) * D := by
    have hA0 : (0 : ℝ) ≤ 5 ^ (P.b / 2) * cnu P :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (cnu_nonneg P)
    have hcore := SchurTest.lintegral_diagKernel_sq_le (d := d)
      (measurable_uncurry_timeKernel1 P) hA0 (rowBoundE_timeKernel1 P)
      (colBoundE_timeKernel1 P) hGdmeas
    refine le_trans (ENNReal.rpow_le_rpow hcore (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2))
      (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2),
      ofReal_rpow_half (mul_nonneg hA0 (by positivity)), sqrt_schur_one P]
  have hschurB : (∫⁻ p, (XB p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal (Cgap P * Real.sqrt (Real.pi * cnu P / 2)) * D := by
    have hA0 : (0 : ℝ) ≤ Cgap P * cnu P := mul_nonneg (Cgap_pos P has).le (cnu_nonneg P)
    have hpi : (0 : ℝ) ≤ Real.pi / 2 * Cgap P := by
      have := Real.pi_pos
      have := (Cgap_pos P has).le
      positivity
    have hcore := SchurTest.lintegral_diagKernel_sq_le (d := d)
      (measurable_uncurry_tk2base P) hA0 (rowBoundE_tk2base P has)
      (colBoundE_tk2base P has) hGdmeas
    refine le_trans (ENNReal.rpow_le_rpow hcore (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2))
      (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2),
      ofReal_rpow_half (mul_nonneg hA0 hpi), sqrt_schur_two P has]
  -- the density bound (item 20 + item 19)
  have hDle : D ≤ ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2)) * ENNReal.ofReal E
      * Volterra.Resolvent.Nb P T rho := by
    refine rpow_lintegral_easyDensity_le P a rho T E hrho hV fun tau htau => ?_
    have hmem : tau ∈ Set.Icc (0 : ℝ) T := ⟨htau.1.le, htau.2⟩
    exact Phiflat_le_Ener P hq hmem.1 hmem.2 A (hvel tau hmem) (hreg tau hmem) (hL2 tau hmem)
      (hfin tau hmem) hbddE
  -- assemble
  have hfinal : Volterra.Resolvent.Nb P T Tnl
      ≤ c * (ENNReal.ofReal (GammaStar d P.sigma (lam P 0) P.s)
              * ENNReal.ofReal (5 ^ (P.b / 2) * Real.sqrt (2 * cnu P))
            + ENNReal.ofReal (GammaStar d (P.sigma + P.s * alphaP11 P) (lam P 0) P.s)
              * ENNReal.ofReal (Cgap P * Real.sqrt (Real.pi * cnu P / 2)))
          * (ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2)) * ENNReal.ofReal E
              * Volterra.Resolvent.Nb P T rho) := by
    refine le_trans hstep2 ?_
    rw [hpull]
    have hA1 : (∫⁻ p, (G1 * XA p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
        ≤ ENNReal.ofReal (GammaStar d P.sigma (lam P 0) P.s)
            * ENNReal.ofReal (5 ^ (P.b / 2) * Real.sqrt (2 * cnu P))
            * (ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2)) * ENNReal.ofReal E
                * Volterra.Resolvent.Nb P T rho) := by
      rw [rpow_half_lintegral_const_mul G1 hG1top]
      calc G1 * (∫⁻ p, (XA p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
          ≤ ENNReal.ofReal (GammaStar d P.sigma (lam P 0) P.s)
              * (ENNReal.ofReal (5 ^ (P.b / 2) * Real.sqrt (2 * cnu P)) * D) :=
            mul_le_mul' hG1le hschurA
        _ ≤ ENNReal.ofReal (GammaStar d P.sigma (lam P 0) P.s)
              * (ENNReal.ofReal (5 ^ (P.b / 2) * Real.sqrt (2 * cnu P))
                * (ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2)) * ENNReal.ofReal E
                    * Volterra.Resolvent.Nb P T rho)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl hDle)
        _ = _ := by ring
    have hA2 : (∫⁻ p, (G2 * XB p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
        ≤ ENNReal.ofReal (GammaStar d (P.sigma + P.s * alphaP11 P) (lam P 0) P.s)
            * ENNReal.ofReal (Cgap P * Real.sqrt (Real.pi * cnu P / 2))
            * (ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2)) * ENNReal.ofReal E
                * Volterra.Resolvent.Nb P T rho) := by
      rw [rpow_half_lintegral_const_mul G2 hG2top]
      calc G2 * (∫⁻ p, (XB p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
          ≤ ENNReal.ofReal (GammaStar d (P.sigma + P.s * alphaP11 P) (lam P 0) P.s)
              * (ENNReal.ofReal (Cgap P * Real.sqrt (Real.pi * cnu P / 2)) * D) :=
            mul_le_mul' hG2le hschurB
        _ ≤ ENNReal.ofReal (GammaStar d (P.sigma + P.s * alphaP11 P) (lam P 0) P.s)
              * (ENNReal.ofReal (Cgap P * Real.sqrt (Real.pi * cnu P / 2))
                * (ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2)) * ENNReal.ofReal E
                    * Volterra.Resolvent.Nb P T rho)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl hDle)
        _ = _ := by ring
    calc c * (∫⁻ p, (G1 * XA p + G2 * XB p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
        ≤ c * ((∫⁻ p, (G1 * XA p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
            + (∫⁻ p, (G2 * XB p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul' le_rfl hmink
      _ ≤ c * ((ENNReal.ofReal (GammaStar d P.sigma (lam P 0) P.s)
              * ENNReal.ofReal (5 ^ (P.b / 2) * Real.sqrt (2 * cnu P))
              + ENNReal.ofReal (GammaStar d (P.sigma + P.s * alphaP11 P) (lam P 0) P.s)
                * ENNReal.ofReal (Cgap P * Real.sqrt (Real.pi * cnu P / 2)))
            * (ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2)) * ENNReal.ofReal E
                * Volterra.Resolvent.Nb P T rho)) := by
          refine mul_le_mul' le_rfl ?_
          rw [add_mul]
          exact add_le_add hA1 hA2
      _ = _ := by ring
  -- the constant is `C_nl`
  refine le_trans hfinal (le_of_eq ?_)
  have hCW : 0 ≤ C_W := zero_le_C_W P W hW
  have hCstar : 0 ≤ Cstar P C_W := Cstar_nonneg P hCW
  have hCL : 0 ≤ latticeBracketConst d (((d : ℝ) + 1) / 2) :=
    (latticeBracketConst_pos (d_div_two_lt_qP d)).le
  have hCS : 0 ≤ Csup d q (lam P 0) P.s (P.sigma + 1) := (Csup_pos d q hq _ _ _).le
  have hG1n : 0 ≤ GammaStar d P.sigma (lam P 0) P.s :=
    le_trans zero_le_one (one_le_GammaStar (sigma_nonneg P) (lam_zero_nonneg P) (s_pos P)
      (s_lt_two P))
  have hG2n : 0 ≤ GammaStar d (P.sigma + P.s * alphaP11 P) (lam P 0) P.s :=
    le_trans zero_le_one (one_le_GammaStar (zero_le_sigma_add P has) (lam_zero_nonneg P) (s_pos P)
      (s_lt_two P))
  have hs1 : 0 ≤ 5 ^ (P.b / 2) * Real.sqrt (2 * cnu P) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  have hs2 : 0 ≤ Cgap P * Real.sqrt (Real.pi * cnu P / 2) :=
    mul_nonneg (Cgap_pos P has).le (Real.sqrt_nonneg _)
  have hEsplit : ENNReal.ofReal E
      = ENNReal.ofReal (Csup d q (lam P 0) P.s (P.sigma + 1)) * ENNReal.ofReal Ener := by
    rw [hEdef, ENNReal.ofReal_mul hCS]
  have e1 : ENNReal.ofReal (GammaStar d P.sigma (lam P 0) P.s)
        * ENNReal.ofReal (5 ^ (P.b / 2) * Real.sqrt (2 * cnu P))
      = ENNReal.ofReal (5 ^ (P.b / 2) * Real.sqrt (2 * cnu P)
          * GammaStar d P.sigma (lam P 0) P.s) := by
    rw [← ENNReal.ofReal_mul hG1n, mul_comm]
  have e2 : ENNReal.ofReal (GammaStar d (P.sigma + P.s * alphaP11 P) (lam P 0) P.s)
        * ENNReal.ofReal (Cgap P * Real.sqrt (Real.pi * cnu P / 2))
      = ENNReal.ofReal (Cgap P * Real.sqrt (Real.pi * cnu P / 2)
          * GammaStar d (P.sigma + P.s * alphaP11 P) (lam P 0) P.s) := by
    rw [← ENNReal.ofReal_mul hG2n, mul_comm]
  have hsum0 : (0 : ℝ) ≤ 5 ^ (P.b / 2) * Real.sqrt (2 * cnu P)
        * GammaStar d P.sigma (lam P 0) P.s
      + Cgap P * Real.sqrt (Real.pi * cnu P / 2)
        * GammaStar d (P.sigma + P.s * alphaP11 P) (lam P 0) P.s :=
    add_nonneg (mul_nonneg hs1 hG1n) (mul_nonneg hs2 hG2n)
  have hCnlEq : ENNReal.ofReal (Cnl d q P C_W)
      = ENNReal.ofReal (Cstar P C_W)
        * (ENNReal.ofReal (GammaStar d P.sigma (lam P 0) P.s)
            * ENNReal.ofReal (5 ^ (P.b / 2) * Real.sqrt (2 * cnu P))
          + ENNReal.ofReal (GammaStar d (P.sigma + P.s * alphaP11 P) (lam P 0) P.s)
            * ENNReal.ofReal (Cgap P * Real.sqrt (Real.pi * cnu P / 2)))
        * ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2))
        * ENNReal.ofReal (Csup d q (lam P 0) P.s (P.sigma + 1)) := by
    rw [e1, e2, ← ENNReal.ofReal_add (mul_nonneg hs1 hG1n) (mul_nonneg hs2 hG2n),
      ← ENNReal.ofReal_mul hCstar, ← ENNReal.ofReal_mul (mul_nonneg hCstar hsum0),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCstar hsum0) hCL), Cnl]
    congr 1
    ring
  rw [hc, hEsplit, hCnlEq]
  ring

end LandauDamping.Density
