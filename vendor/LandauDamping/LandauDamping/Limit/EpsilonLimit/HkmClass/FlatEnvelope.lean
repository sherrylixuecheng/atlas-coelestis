import LandauDamping.Limit.EpsilonLimit.HkmClass.PairCancel

/-!
# R9 — the **flat** pointwise envelope of the difference equation's right-hand side

`MATH-P15a-uniqueness-assembly` residual (b) asks for an integrable dominating function for the
frequency-wise energy derivative

    ∂_s ( ⟨k,η⟩^{2q₀}·|ĥ_α(s,k,η)|² )  =  energyDeriv q₀ h F s k η ,
    |energyDeriv q₀ h F s k η|  ≤  2·⟨k,η⟩^{2q₀}·‖ĥ_α(s,k,η)‖·‖F_α(s,k,η)‖ ,

with `F = Limit.unregDiffRhs` the right-hand side of the difference equation.  The register entry
prices this as needing "an envelope of the RHS via a **weighted** `ℓ¹` mode sum (a Peetre step)".

**That is no longer the cheapest route, and this module is the measurement.**  After the class-order
enlargement (`Limit.uniqSigma`, `DEBT-R9-class-order-enlargement`) the *difference* carries the
envelope

    ⟨k,η⟩^{σ_𝒰}·‖ĥ_α(s,k,η)‖ ≤ S ,        σ_𝒰 = 2q₀ + 2d + 3 ,

so the product already has `⟨k,η⟩^{2q₀ − σ_𝒰} = ⟨k,η⟩^{−(2d+3)}` of decay to spend, and
`2d + 3 > d` with room.  **The right-hand side therefore needs no decay at all — only a *flat*
bound, uniform in `(k,η)` and on the horizon.**  No Peetre split, no weighted mode sum, and no
relation between `k` and the summation variable `ℓ` appears anywhere below.

## Where the flatness comes from, term by term

A shear `Σ_ℓ Σ_j Ê(ℓ)_j·û_j(k−ℓ, η−tℓ)` is bounded by the field's `ℓ¹` lattice mass times a
uniform bound on `û`, and each of the three data families of `Limit.unregDiffRhs` has one:

* `𝒟ₜĉ_α` carries the streaming symbol, whose bound `(1+|t|)⟨k′,η′⟩` is at the **shifted**
  frequency — exactly where the envelope at order `1` cancels it.  `σ_𝒰 ≥ 1`, so that envelope is
  free;
* the lower-moment remainder of `𝒟ₜ` carries no symbol and is the envelope at order `0`;
* `(∇_v f̂⁰)_α` carries the linear factor `η′_j`, cancelled the same way by the **equilibrium's**
  envelope at order `q₀ + 1 ≥ 1` — which is what `UnregClass.hf0areg`/`hf0L2` were added for.

## Interval and regime

Every `t ∈ [0,T]`, every reduced multi-index inside the trace budget `|α| + q ≤ ⌊P.m⌋` with
`d < 2q`, every lattice mode and every velocity frequency.  Every constant is bound outside every
quantifier over `t`, `α`, `k`, `η`, `ℓ`, `j`.

## Source

No source label: these are the pointwise majorants behind `GATE-H1`'s energy identity.  Register
entries `MATH-P15a-uniqueness-assembly` (residual (b)), `DEBT-R9-class-order-enlargement`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Reading a decaying envelope flatly -/

section Descent

variable {p S : ℝ} {g : MixedCoeffField d d}

/-- An envelope at any nonnegative order is a **flat** bound. -/
theorem norm_le_of_envelope (hp : 0 ≤ p)
    (henv : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket k η ^ p * ‖g k η‖ ≤ S)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) : ‖g k η‖ ≤ S := by
  have h := envelope_descent (g := g) (sigma := 0) (tau := 0) henv (by linarith) k η
  simpa using h

/-- An envelope at an order `≥ 1` absorbs **one** power of the bracket — the power the streaming
symbol and the velocity gradient each cost. -/
theorem bracket_mul_norm_le_of_envelope (hp : 1 ≤ p)
    (henv : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket k η ^ p * ‖g k η‖ ≤ S)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η * ‖g k η‖ ≤ S := by
  have h := envelope_descent (g := g) (sigma := 1) (tau := 0) henv (by linarith) k η
  rw [Real.rpow_one] at h
  simpa using h

end Descent

/-! ## A shear against a uniformly bounded datum -/

/-- **The flat shear bound.**  If every component of the datum is bounded by `B`, the shear is
bounded by the field's total `ℓ¹` lattice mass times `B`, at **every** frequency:

    ‖Σ_ℓ Σ_j Ê(ℓ)_j·û_j(k−ℓ, η−tℓ)‖  ≤  (Σ_ℓ Λ(ℓ))·B .

`Limit.shearDot` is a `tsum`, so the summability the majorant supplies is what makes this an
inequality about the sum rather than about Mathlib's junk value.

Faithfulness: exact (helper; no source label). -/
theorem norm_shearDot_le_of_flat {t B : ℝ} {E : LatticeVec d → Fin d → ℂ}
    {u : Fin d → MixedCoeffField d d} (hB : 0 ≤ B) (hE : Summable (shearRowMass E))
    (hu : ∀ (j : Fin d) (k' : LatticeVec d) (η' : EuclideanSpace ℝ (Fin d)),
      ‖u j k' η'‖ ≤ B)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖shearDot t E u k η‖ ≤ (∑' l : LatticeVec d, shearRowMass E l) * B := by
  classical
  set F : LatticeVec d → ℂ := fun l => ∑ j : Fin d,
    E l j * u j (k - l) (η - t • latticeToEuclidean l) with hF
  have hFle : ∀ l : LatticeVec d, ‖F l‖ ≤ shearRowMass E l * B := by
    intro l
    calc ‖F l‖
        ≤ ∑ j : Fin d, ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖E l j‖ * B := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hu j _ _) (norm_nonneg _)
      _ = shearRowMass E l * B := by rw [← Finset.sum_mul, shearRowMass]
  have hsummable : Summable fun l : LatticeVec d => ‖F l‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hFle (hE.mul_right B)
  calc ‖shearDot t E u k η‖ = ‖∑' l : LatticeVec d, F l‖ := rfl
    _ ≤ ∑' l : LatticeVec d, ‖F l‖ := norm_tsum_le_tsum_norm hsummable
    _ ≤ ∑' l : LatticeVec d, shearRowMass E l * B :=
        Summable.tsum_le_tsum hFle hsummable (hE.mul_right B)
    _ = (∑' l : LatticeVec d, shearRowMass E l) * B := tsum_mul_right

/-- The total `ℓ¹` lattice mass of a field, from its `d` component masses. -/
theorem tsum_shearRowMass_le {E : LatticeVec d → Fin d → ℂ} {C : ℝ}
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hC : ∀ j : Fin d, (∑' l : LatticeVec d, ‖E l j‖) ≤ C) :
    (∑' l : LatticeVec d, shearRowMass E l) ≤ (d : ℝ) * C := by
  classical
  have hswap : (∑' l : LatticeVec d, shearRowMass E l)
      = ∑ j : Fin d, ∑' l : LatticeVec d, ‖E l j‖ :=
    (hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => (hE j).hasSum).tsum_eq
  rw [hswap]
  calc ∑ j : Fin d, ∑' l : LatticeVec d, ‖E l j‖ ≤ ∑ _j : Fin d, C :=
        Finset.sum_le_sum fun j _ => hC j
    _ = (d : ℝ) * C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The two bracket-costing data families -/

/-- **The streaming bracket against an envelope at order `1`.**

`𝒟ₜĉ_α` carries the streaming symbol, whose bound `(1+|t|)⟨k,η⟩` (`Limit.norm_dtSymbol_le`) is at
the frequency the datum is read at — so an envelope of `ĉ` at order `1` cancels it outright and the
result is **flat**.  The lower-moment remainder carries no symbol and needs the envelope at order
`0`.

Faithfulness: exact (helper; no source label). -/
theorem norm_dtMoment_le_of_envelope {t S : ℝ} {c : (Fin d → ℕ) → MixedCoeffField d d}
    {mm : ℕ} {alpha : Fin d → ℕ} {j : Fin d} (hS : 0 ≤ S)
    (halphaj : (alpha j : ℝ) ≤ (mm : ℝ))
    (hA : ∀ (k' : LatticeVec d) (eta' : EuclideanSpace ℝ (Fin d)),
      mixedBracket k' eta' * ‖c alpha k' eta'‖ ≤ S)
    (hB : ∀ (k' : LatticeVec d) (eta' : EuclideanSpace ℝ (Fin d)),
      ‖c (alpha - Pi.single j 1) k' eta'‖ ≤ S)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖dtMoment t c alpha j k eta‖ ≤ (1 + |t| + (mm : ℝ)) * S := by
  have hb0 : (0 : ℝ) ≤ mixedBracket k eta := mixedBracket_nonneg k eta
  have ht0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  have haj0 : (0 : ℝ) ≤ (alpha j : ℝ) := Nat.cast_nonneg _
  have h1 : ‖Nonlinear.dtSymbol t k eta j * c alpha k eta‖ ≤ (1 + |t|) * S := by
    rw [norm_mul]
    calc ‖Nonlinear.dtSymbol t k eta j‖ * ‖c alpha k eta‖
        ≤ ((1 + |t|) * mixedBracket k eta) * ‖c alpha k eta‖ :=
          mul_le_mul_of_nonneg_right (norm_dtSymbol_le t k eta j) (norm_nonneg _)
      _ = (1 + |t|) * (mixedBracket k eta * ‖c alpha k eta‖) := by ring
      _ ≤ (1 + |t|) * S := mul_le_mul_of_nonneg_left (hA k eta) ht0
  have h2 : ‖(alpha j : ℂ) * c (alpha - Pi.single j 1) k eta‖ ≤ (mm : ℝ) * S := by
    rw [norm_mul]
    have hcast : ‖((alpha j : ℕ) : ℂ)‖ = (alpha j : ℝ) := by simp
    rw [hcast]
    calc (alpha j : ℝ) * ‖c (alpha - Pi.single j 1) k eta‖
        ≤ (alpha j : ℝ) * S := mul_le_mul_of_nonneg_left (hB k eta) haj0
      _ ≤ (mm : ℝ) * S := mul_le_mul_of_nonneg_right halphaj hS
  calc ‖dtMoment t c alpha j k eta‖
      = ‖Nonlinear.dtSymbol t k eta j * c alpha k eta
          + (alpha j : ℂ) * c (alpha - Pi.single j 1) k eta‖ := by rw [dtMoment_apply]
    _ ≤ ‖Nonlinear.dtSymbol t k eta j * c alpha k eta‖
          + ‖(alpha j : ℂ) * c (alpha - Pi.single j 1) k eta‖ := norm_add_le _ _
    _ ≤ (1 + |t|) * S + (mm : ℝ) * S := by linarith
    _ = (1 + |t| + (mm : ℝ)) * S := by ring

/-- **The velocity gradient of the equilibrium against an envelope at order `1`.**

`(∇_v f̂⁰)_α^j = i·η_j·f̂⁰_α + α_j·f̂⁰_{α−e_j}` carries the linear factor `η_j`, bounded by
`⟨k,η⟩` (`Limit.abs_coord_le_norm` then `CylinderFourier.norm_le_mixedBracket`), and the same
cancellation applies.

Faithfulness: exact (helper; no source label). -/
theorem norm_gradVCoeff_le_of_envelope {S : ℝ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    {mm : ℕ} {alpha : Fin d → ℕ} {j : Fin d} (hS : 0 ≤ S)
    (halphaj : (alpha j : ℝ) ≤ (mm : ℝ))
    (hA : ∀ (k' : LatticeVec d) (eta' : EuclideanSpace ℝ (Fin d)),
      mixedBracket k' eta' * ‖f0 alpha k' eta'‖ ≤ S)
    (hB : ∀ (k' : LatticeVec d) (eta' : EuclideanSpace ℝ (Fin d)),
      ‖f0 (alpha - Pi.single j 1) k' eta'‖ ≤ S)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖gradVCoeff f0 alpha j k eta‖ ≤ (1 + (mm : ℝ)) * S := by
  have haj0 : (0 : ℝ) ≤ (alpha j : ℝ) := Nat.cast_nonneg _
  have hcoord : |(eta j : ℝ)| ≤ mixedBracket k eta :=
    le_trans (abs_coord_le_norm eta j) (CylinderFourier.norm_le_mixedBracket k eta)
  have h1 : ‖Complex.I * ((eta j : ℝ) : ℂ) * f0 alpha k eta‖ ≤ S := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |(eta j : ℝ)| * ‖f0 alpha k eta‖
        ≤ mixedBracket k eta * ‖f0 alpha k eta‖ :=
          mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)
      _ ≤ S := hA k eta
  have h2 : ‖(alpha j : ℂ) * f0 (alpha - Pi.single j 1) k eta‖ ≤ (mm : ℝ) * S := by
    rw [norm_mul]
    have hcast : ‖((alpha j : ℕ) : ℂ)‖ = (alpha j : ℝ) := by simp
    rw [hcast]
    calc (alpha j : ℝ) * ‖f0 (alpha - Pi.single j 1) k eta‖
        ≤ (alpha j : ℝ) * S := mul_le_mul_of_nonneg_left (hB k eta) haj0
      _ ≤ (mm : ℝ) * S := mul_le_mul_of_nonneg_right halphaj hS
  calc ‖gradVCoeff f0 alpha j k eta‖
      = ‖Complex.I * ((eta j : ℝ) : ℂ) * f0 alpha k eta
          + (alpha j : ℂ) * f0 (alpha - Pi.single j 1) k eta‖ := by rw [gradVCoeff_apply]
    _ ≤ ‖Complex.I * ((eta j : ℝ) : ℂ) * f0 alpha k eta‖
          + ‖(alpha j : ℂ) * f0 (alpha - Pi.single j 1) k eta‖ := norm_add_le _ _
    _ ≤ S + (mm : ℝ) * S := by linarith
    _ = (1 + (mm : ℝ)) * S := by ring

/-! ## The two class-level inputs: the equilibrium envelope and the field's lattice mass -/

section Class

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
  {U U' : UnregProfileSolution P W}

/-- **The equilibrium datum's retained moments carry a pointwise envelope at order `q₀ + 1`.**

    ⟨k,η⟩^{q₀+1}·‖f̂⁰_β(k,η)‖  ≤  C_sup(d, q, 0, 0, q₀+1)·M ,     |β| + q ≤ ⌊P.m⌋ ,  d < 2q .

The solution-side twin is `Limit.UnregClass.envBound_moment`; this is the same Sobolev sup trace at
the *equilibrium*, and it is what `UnregClass.hf0areg` and `UnregClass.hf0L2` were added for. The
order is `q₀ + 1` rather than `q₀` because the only consumer — the velocity gradient `∇_v f̂⁰` —
spends exactly one power of the bracket, and `q₀ + 1 ≥ 1` holds at every admissible `q₀` while
`q₀ ≥ 1` does not.

Faithfulness: exact (`lem:P11-sup` read at the equilibrium datum; no source label). -/
theorem UnregClass.envBound_f0_moment (CU : UnregClass P W q0 T M C_W gamma N U)
    {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k eta ^ (q0 + 1) * ‖U.f0 beta k eta‖ ≤ Csup d q 0 0 (q0 + 1) * M := by
  have htrace := sobolevWeight_mul_norm_moment_le_xlowNorm_of_le P (q0 := q0 + 1) (q := q)
    (N := Nat.floor P.m + 2) hq U.f0
    (isVelocityMomentFamilyOn_of_full _ U.hf0vel) CU.hf0areg
    (fun α _ => CU.hf0measFibre α)
    (fun α hα k' => CU.hf0L2 k' α hα) CU.hf0fin1 hbeta (by omega) k eta
  rw [sobolevWeight_apply] at htrace
  exact htrace.trans
    (mul_le_mul_of_nonneg_left CU.hf0bound1 (Csup_pos d q hq 0 0 (q0 + 1)).le)

/-- The envelope constant is nonnegative — read off the envelope itself at one frequency, so no
horizon hypothesis is needed. -/
theorem UnregClass.envBound_f0_const_nonneg (CU : UnregClass P W q0 T M C_W gamma N U)
    {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m) :
    0 ≤ Csup d q 0 0 (q0 + 1) * M :=
  le_trans (mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg (0 : LatticeVec d) 0) _)
    (norm_nonneg _)) (CU.envBound_f0_moment hq hbeta 0 0)

/-- `d/2 < q₀ + γ_W`: the finiteness side condition of the **unweighted** (`N = 0`) mode sum, at
the estimates' data order. It is a theorem at every admissible `q₀`, since `q₀ > d ≥ d/2` and
`γ_W ≥ 1`. -/
theorem UnregClass.hside_zero (CU : UnregClass P W q0 T M C_W gamma N U) :
    (d : ℝ) / 2 < q0 + gamma - ((0 : ℕ) : ℝ) := by
  have h1 : (d : ℝ) < q0 := CU.hq0.lt_of_dim
  have h2 : (1 : ℝ) ≤ gamma := CU.hgam
  have h3 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  push_cast
  linarith

/-- The nonnegativity of the mode-sum constant a class member supplies. -/
theorem UnregClass.fieldSumConst_nonneg' (CU : UnregClass P W q0 T M C_W gamma N U) :
    0 ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma :=
  (fieldSumConst_pos CU.hq CU.hCW CU.hside_zero).le

/-- **The total `ℓ¹` lattice mass of a class member's bare field, uniformly on the horizon.**

`Limit.bareField_modeSums` per component, summed over the `d` components. This is the one factor of
the flat shear bound that depends on the *field* rather than on the datum, and it is bounded by
class data alone. -/
theorem UnregClass.tsum_shearRowMass_le (CU : UnregClass P W q0 T M C_W gamma N U)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∑' l : LatticeVec d, shearRowMass (bareFieldCoeff W (U.a t 0) t) l)
      ≤ (d : ℝ) * (fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * M) := by
  have hmode := fun (j : Fin d) => bareField_modeSums P CU.hq CU.hq0 CU.hCW CU.hgam W CU.hW
    (U.a t) (isVelocityMomentFamilyOn_of_full _ (U.hvel t)) (CU.hS3 t) (CU.hL2low t)
    (CU.hfin0 t) t j
  refine Limit.tsum_shearRowMass_le (fun j => (hmode j).1) fun j => ?_
  exact le_trans (hmode j).2.1
    (mul_le_mul_of_nonneg_left (CU.hbound0 t ht) CU.fieldSumConst_nonneg')

/-- **The difference field's total `ℓ¹` lattice mass**, by the triangle inequality on the two
members' masses — the field of a difference is the difference of the fields
(`Limit.bareFieldCoeff_sub_fun`), so nothing is re-estimated. -/
theorem tsum_shearRowMass_diff_le (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∑' l : LatticeVec d, shearRowMass (bareFieldCoeff W ((U.a t - U'.a t) 0) t) l)
      ≤ 2 * ((d : ℝ) * (fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * M)) := by
  classical
  have hsub : bareFieldCoeff W ((U.a t - U'.a t) 0) t
      = bareFieldCoeff W (U.a t 0) t - bareFieldCoeff W (U'.a t 0) t :=
    bareFieldCoeff_sub_fun W (U.a t 0) (U'.a t 0) t
  have hSD : Summable (shearRowMass (bareFieldCoeff W ((U.a t - U'.a t) 0) t)) :=
    summable_shearRowMass fun j => summable_bareFieldCoeff_diff CU CU' t j
  have hSU : Summable (shearRowMass (bareFieldCoeff W (U.a t 0) t)) :=
    summable_shearRowMass fun j => CU.summable_bareFieldCoeff t j
  have hSU' : Summable (shearRowMass (bareFieldCoeff W (U'.a t 0) t)) :=
    summable_shearRowMass fun j => CU'.summable_bareFieldCoeff t j
  have hpt : ∀ l : LatticeVec d,
      shearRowMass (bareFieldCoeff W ((U.a t - U'.a t) 0) t) l
        ≤ shearRowMass (bareFieldCoeff W (U.a t 0) t) l
          + shearRowMass (bareFieldCoeff W (U'.a t 0) t) l := by
    intro l
    rw [shearRowMass, shearRowMass, shearRowMass, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have : bareFieldCoeff W ((U.a t - U'.a t) 0) t l j
        = bareFieldCoeff W (U.a t 0) t l j - bareFieldCoeff W (U'.a t 0) t l j := by
      rw [hsub]; rfl
    rw [this]
    exact norm_sub_le _ _
  calc (∑' l : LatticeVec d, shearRowMass (bareFieldCoeff W ((U.a t - U'.a t) 0) t) l)
      ≤ ∑' l : LatticeVec d, (shearRowMass (bareFieldCoeff W (U.a t 0) t) l
          + shearRowMass (bareFieldCoeff W (U'.a t 0) t) l) :=
        Summable.tsum_le_tsum hpt hSD (hSU.add hSU')
    _ = (∑' l : LatticeVec d, shearRowMass (bareFieldCoeff W (U.a t 0) t) l)
          + ∑' l : LatticeVec d, shearRowMass (bareFieldCoeff W (U'.a t 0) t) l :=
        Summable.tsum_add hSU hSU'
    _ ≤ 2 * ((d : ℝ) * (fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * M)) := by
        have h1 := CU.tsum_shearRowMass_le ht
        have h2 := CU'.tsum_shearRowMass_le ht
        linarith

end Class

end

end Limit

end LandauDamping
