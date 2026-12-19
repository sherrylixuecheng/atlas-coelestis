/-
# `lem:P11-lsum` — the `ℓ`-sum of the density source (P11 item 20's estimate)

`Vsum` is a discrete convolution in the mode: `V(τ,k) = Σ_{ℓ≠0} ⟨L⟩^{1−σ} ϱ(τ,ℓ) Φ^♯(τ,k−ℓ)`. Its
`ℓ²(k)` norm is bounded by the `ℓ¹` norm of the weighted density profile times the `ℓ²` norm of
`Φ^♯`, i.e.

    ‖V(τ,·)‖_{ℓ²} ≤ latticeBracketConst · ⟨τ⟩^{−ν} · g(τ) · Φ^♭(τ),      ν = σ − 1 − (d+1)/2.

Two estimates, in this order:

* **discrete Young** `ℓ¹ ∗ ℓ² → ℓ²` moves the convolution onto the two factors;
* **Cauchy–Schwarz** turns the weighted `ℓ¹` norm into `latticeBracketConst · ‖ϱ‖_{ℓ²}`, after the
  weight is split as `⟨L⟩^{1−σ} ≤ ⟨τ⟩^{−ν}·⟨ℓ⟩^{−(d+1)/2}` — which is where `ℓ ≠ 0` is spent.

Both are used in their **`ℝ≥0∞` forms** (`Base/DiscreteYoungENN.lean`), not the `ℝ`-valued
`DiscreteConvolution.discrete_young_l1_l2` / `weighted_l1_le_latticeBracketConst_mul_l2`: every object
here is `ℝ≥0∞`-valued and total, and the `ℝ` versions carry `Summable` hypotheses that would force a
case split on `gfun = ⊤` / `Phiflat = ⊤` with four degenerate branches. In `ℝ≥0∞` the statement is
hypothesis-free apart from `0 ≤ τ`.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Easy
import LandauDamping.Base.DiscreteYoungENN

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## The two zero-extended profiles

`Vsum` and `gfun` sum over the punctured lattice `kstar`; discrete Young and Cauchy–Schwarz are
stated over the whole group. Extending by zero is the crossing, and it is exact in both directions:
the extended functions vanish at `0` by construction. -/

/-- The `ℓ¹` weight of `lem:P11-lsum`, extended by zero off `kstar`. -/
noncomputable def lweight (P : LDParameters d) (rho : ℝ → LatticeVec d → ℂ) (tau : ℝ)
    (l : LatticeVec d) : ℝ≥0∞ :=
  if l = 0 then 0
  else ENNReal.ofReal (mixedBracket l (tau • latticeToEuclidean l) ^ (1 - P.sigma))
    * varrho P rho tau l

/-- `varrho`, extended by zero off `kstar`. -/
noncomputable def varrho0 (P : LDParameters d) (rho : ℝ → LatticeVec d → ℂ) (tau : ℝ)
    (l : LatticeVec d) : ℝ≥0∞ :=
  if l = 0 then 0 else varrho P rho tau l

/-! ## The lattice exponent `(d+1)/2` -/

/-- The Cauchy–Schwarz exponent is above the critical one, unconditionally in `d`. -/
theorem d_div_two_lt_qP (d : ℕ) : (d : ℝ) / 2 < ((d : ℝ) + 1) / 2 := by linarith

theorem zero_le_qP (d : ℕ) : (0 : ℝ) ≤ ((d : ℝ) + 1) / 2 := by
  have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  linarith

theorem latticeBracket_pos' (l : LatticeVec d) : 0 < latticeBracket l := mixedBracket_pos l 0

/-- `x ↦ x^{-c}` is antitone on the positives for `c ≥ 0`. -/
theorem rpow_neg_le_rpow_neg {x y c : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hc : 0 ≤ c) :
    y ^ (-c) ≤ x ^ (-c) := by
  rw [Real.rpow_neg hx.le, Real.rpow_neg (lt_of_lt_of_le hx hxy).le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx c) (Real.rpow_le_rpow hx.le hxy hc)

/-! ## Step 1 — the weight splits -/

/-- **The weight split of `lem:P11-lsum`**, and the only place `ℓ ≠ 0` is spent:

`⟨ℓ, τℓ⟩^{1−σ} ≤ ⟨τ⟩^{−ν} · ⟨ℓ⟩^{−(d+1)/2}`,   `ν = σ − 1 − (d+1)/2`.

`1 − σ = −(ν + (d+1)/2)`, so the single power factors as `⟨L⟩^{−ν}·⟨L⟩^{−(d+1)/2}`; then
`⟨L⟩ ≥ ⟨τ⟩` (which needs `ℓ ≠ 0`) and `⟨L⟩ ≥ ⟨ℓ⟩` (unconditional) are applied to the two factors
separately, both exponents being `≤ 0`. `ν > 1 > 0` is `one_lt_nuP`. -/
theorem mixedBracket_onLine_rpow_le (P : LDParameters d) (tau : ℝ) {l : LatticeVec d}
    (hl : l ≠ 0) :
    mixedBracket l (tau • latticeToEuclidean l) ^ (1 - P.sigma)
      ≤ jbr tau ^ (-(nuP P)) * latticeBracket l ^ (-(((d : ℝ) + 1) / 2)) := by
  set M : ℝ := mixedBracket l (tau • latticeToEuclidean l) with hM
  have hM0 : 0 < M := mixedBracket_pos _ _
  have hnu : (0 : ℝ) ≤ nuP P := le_trans zero_le_one (one_lt_nuP P).le
  have hq : (0 : ℝ) ≤ ((d : ℝ) + 1) / 2 := zero_le_qP d
  have hexp : 1 - P.sigma = -(nuP P) + -(((d : ℝ) + 1) / 2) := by
    rw [nuP]; ring
  have hsplit : M ^ (1 - P.sigma) = M ^ (-(nuP P)) * M ^ (-(((d : ℝ) + 1) / 2)) := by
    rw [hexp, Real.rpow_add hM0]
  have h1 : M ^ (-(nuP P)) ≤ jbr tau ^ (-(nuP P)) :=
    rpow_neg_le_rpow_neg (jbr_pos tau) (jbr_le_mixedBracket_onLine tau hl) hnu
  have h2 : M ^ (-(((d : ℝ) + 1) / 2)) ≤ latticeBracket l ^ (-(((d : ℝ) + 1) / 2)) :=
    rpow_neg_le_rpow_neg (latticeBracket_pos' l) (latticeBracket_le_mixedBracket_onLine tau l) hq
  rw [hsplit]
  exact mul_le_mul h1 h2 (Real.rpow_nonneg hM0.le _) (Real.rpow_nonneg (jbr_pos tau).le _)

/-! ## Step 2 — the Cauchy–Schwarz constant is `latticeBracketConst` -/

/-- `(∑_ℓ ⟨ℓ⟩^{−(d+1)})^{1/2} = latticeBracketConst d ((d+1)/2)`, in `ℝ≥0∞`.

This is what makes the packet's constant literally P05's: `latticeBracketConst d q` **is**
`√(∑ ⟨k⟩^{−2q})`, i.e. the `ℓ²` norm of the Cauchy–Schwarz weight. -/
theorem rpow_tsum_ofReal_latticeBracket_sq_eq (d : ℕ) :
    (∑' l : LatticeVec d,
        ENNReal.ofReal (latticeBracket l ^ (-(((d : ℝ) + 1) / 2))) ^ 2) ^ ((1 : ℝ) / 2)
      = ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2)) := by
  set q : ℝ := ((d : ℝ) + 1) / 2 with hqdef
  have hqcrit : (d : ℝ) / 2 < q := by rw [hqdef]; exact d_div_two_lt_qP d
  have hsum : Summable fun l : Fin d → ℤ => latticeBracket l ^ (-(2 * q)) :=
    summable_latticeBracket_rpow_neg hqcrit
  have hnn : ∀ l : LatticeVec d, (0 : ℝ) ≤ latticeBracket l ^ (-(2 * q)) :=
    fun l => Real.rpow_nonneg (latticeBracket_pos' l).le _
  have hpt : ∀ l : LatticeVec d,
      ENNReal.ofReal (latticeBracket l ^ (-q)) ^ 2
        = ENNReal.ofReal (latticeBracket l ^ (-(2 * q))) := by
    intro l
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (latticeBracket_pos' l).le _)]
    congr 1
    rw [← Real.rpow_natCast (latticeBracket l ^ (-q)) 2,
      ← Real.rpow_mul (latticeBracket_pos' l).le]
    norm_num
    ring_nf
  rw [tsum_congr hpt, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum,
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hnn) (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2),
    latticeBracketConst, Real.sqrt_eq_rpow]

/-! ## Step 3 — the weighted `ℓ¹` bound -/

/-- The zero-extended `ℓ²` mass of `ϱ` is exactly `g(τ)`. -/
theorem rpow_tsum_varrho0_sq_eq (P : LDParameters d) (rho : ℝ → LatticeVec d → ℂ) (tau : ℝ) :
    (∑' l : LatticeVec d, varrho0 P rho tau l ^ 2) ^ ((1 : ℝ) / 2) = gfun P rho tau := by
  have hsupp : Function.support (fun l : LatticeVec d => varrho0 P rho tau l ^ 2)
      ⊆ {l : LatticeVec d | l ≠ 0} := by
    intro l hl h0
    rw [Function.mem_support] at hl
    exact hl (by rw [varrho0, if_pos h0, zero_pow (by norm_num)])
  rw [gfun, ← tsum_subtype_eq_of_support_subset hsupp]
  refine congrArg (fun t : ℝ≥0∞ => t ^ ((1 : ℝ) / 2)) (tsum_congr fun l => ?_)
  rw [varrho0, if_neg l.2]

/-- **The weighted `ℓ¹` bound of `lem:P11-lsum`.** -/
theorem tsum_lweight_le (P : LDParameters d) (rho : ℝ → LatticeVec d → ℂ) (tau : ℝ) :
    ∑' l : LatticeVec d, lweight P rho tau l
      ≤ ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2))
          * ENNReal.ofReal (jbr tau ^ (-(nuP P))) * gfun P rho tau := by
  -- pointwise: the weight split, valid at `l = 0` too because the left side is `0` there
  have hpt : ∀ l : LatticeVec d, lweight P rho tau l
      ≤ ENNReal.ofReal (jbr tau ^ (-(nuP P)))
          * (ENNReal.ofReal (latticeBracket l ^ (-(((d : ℝ) + 1) / 2))) * varrho0 P rho tau l) := by
    intro l
    by_cases h0 : l = 0
    · rw [lweight, if_pos h0]; exact zero_le
    · rw [lweight, if_neg h0, varrho0, if_neg h0]
      refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mixedBracket_onLine_rpow_le P tau h0)) le_rfl) (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (jbr_pos tau).le _)]
      ring
  calc ∑' l : LatticeVec d, lweight P rho tau l
      ≤ ∑' l : LatticeVec d, ENNReal.ofReal (jbr tau ^ (-(nuP P)))
          * (ENNReal.ofReal (latticeBracket l ^ (-(((d : ℝ) + 1) / 2))) * varrho0 P rho tau l) :=
        ENNReal.tsum_le_tsum hpt
    _ = ENNReal.ofReal (jbr tau ^ (-(nuP P)))
          * ∑' l : LatticeVec d,
              ENNReal.ofReal (latticeBracket l ^ (-(((d : ℝ) + 1) / 2))) * varrho0 P rho tau l :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (jbr tau ^ (-(nuP P)))
          * ((∑' l : LatticeVec d,
                ENNReal.ofReal (latticeBracket l ^ (-(((d : ℝ) + 1) / 2))) ^ 2) ^ ((1 : ℝ) / 2)
              * (∑' l : LatticeVec d, varrho0 P rho tau l ^ 2) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul' le_rfl (tsum_mul_le_rpow_mul_rpow _ _)
    _ = ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2))
          * ENNReal.ofReal (jbr tau ^ (-(nuP P))) * gfun P rho tau := by
        rw [rpow_tsum_ofReal_latticeBracket_sq_eq d, rpow_tsum_varrho0_sq_eq]
        ring

/-! ## `lem:P11-lsum` -/

/-- **`lem:P11-lsum` — P11 item 20's estimate.**

`‖V(τ,·)‖_{ℓ²(ℤ^d)} ≤ latticeBracketConst d ((d+1)/2) · ⟨τ⟩^{−ν} · g(τ) · Φ^♭(τ)`,
`ν = σ − 1 − (d+1)/2`.

**Hypothesis-free.** Not even `0 ≤ τ` is needed: the weight split holds at every real `τ` because
`⟨τ⟩ = ⟨|τ|⟩` enters only through `jbr`, and everything else is `ℝ≥0∞`-valued and total. The
blueprint's `h0 : 0 ≤ tau` is therefore absent — a strengthening.

Discrete Young (`rpow_tsum_sq_tsum_le`) after extending the `ℓ`-sum by zero to the full lattice,
then `tsum_lweight_le`. -/
theorem eLpNorm_Vsum_le (P : LDParameters d) (a : ℝ → FieldTrace.MixedCoeffField d d)
    (rho : ℝ → LatticeVec d → ℂ) (tau : ℝ) :
    (∑' k : LatticeVec d, Vsum P a rho tau k ^ 2) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2))
          * ENNReal.ofReal (jbr tau ^ (-(nuP P))) * gfun P rho tau * Phiflat P a tau := by
  -- extend the `ℓ`-sum to the full lattice; only `≤` is needed
  have hV : ∀ k : LatticeVec d, Vsum P a rho tau k
      ≤ ∑' l : LatticeVec d, lweight P rho tau l * Phisharp P a tau (k - l) := by
    intro k
    rw [Vsum]
    refine le_trans (le_of_eq (tsum_congr fun l => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.coe_injective
        (fun l : LatticeVec d => lweight P rho tau l * Phisharp P a tau (k - l)))
    rw [lweight, if_neg l.2]
  calc (∑' k : LatticeVec d, Vsum P a rho tau k ^ 2) ^ ((1 : ℝ) / 2)
      ≤ (∑' k : LatticeVec d,
          (∑' l : LatticeVec d, lweight P rho tau l * Phisharp P a tau (k - l)) ^ 2)
            ^ ((1 : ℝ) / 2) := by
        refine ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun k => ?_)
          (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
        exact pow_le_pow_left' (hV k) 2
    _ ≤ (∑' l : LatticeVec d, lweight P rho tau l)
          * (∑' k : LatticeVec d, Phisharp P a tau k ^ 2) ^ ((1 : ℝ) / 2) :=
        rpow_tsum_sq_tsum_le _ _
    _ = (∑' l : LatticeVec d, lweight P rho tau l) * Phiflat P a tau := by rw [Phiflat]
    _ ≤ ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2))
          * ENNReal.ofReal (jbr tau ^ (-(nuP P))) * gfun P rho tau * Phiflat P a tau :=
        mul_le_mul' (tsum_lweight_le P rho tau) le_rfl

end LandauDamping.Density
