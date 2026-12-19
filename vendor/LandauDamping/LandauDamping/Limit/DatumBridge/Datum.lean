import LandauDamping.Limit.DatumBridge.SupEmbedding
import LandauDamping.Limit.DatumBridge.PhysicalClass

/-!
# The datum bridge, Layer C — `thm:MV`'s datum hypothesis, and the two envelopes it produces

`cleanLD.tex`'s `thm:MV` (`:124-126`) measures the initial perturbation by

    ε := ∑_{|α| ≤ m} ‖e^{λ₁⟨∇_{x,v}⟩^{s}}(v^α h_in)‖_{L²_{x,v}} ,

and by Parseval on `𝕋^d × ℝ^d` that is the weighted `ℓ²L²` norm of the mixed Fourier coefficients
of `v^α h_in`. `Limit.physicalDatumGevreySum` is exactly that quantity, written on the coefficient
carrier at the family `Limit.physCompetitorFamily h_in` — the *same* "hypothesis stated through the
transform of the literal physical function" convention the landed equilibrium bridge uses for `f⁰`
(`Limit.physicalMomentSum`, `Limit/EquilibriumBridge/Embedding.lean`).

**The identification leaves no constant, and that is a property of this repository's
normalizations rather than a convenience.** `physCompetitorFamily u α k η` is `(−1)^{|α|}` times
the **mass-one** torus coefficient (`(2π)^{-d}∫_{Q_d}·e^{-i⟪k,x⟫}`) of the **unnormalized**
velocity transform (`∫·e^{-i⟪η,v⟫}`) of `v^α u`, and those are exactly the two conventions whose
Parseval constants — `(2π)^{-d}` on the torus and `(2π)^{d}` in velocity — cancel. So at `r = 0`,
`∑_k ∫_η ‖physCompetitorFamily u α k η‖² dη = ‖v^α u‖²_{L²(Q_d × ℝ^d)}` on the nose. The Parseval
step itself is a *reading*, not a Lean theorem, exactly as on the equilibrium side; and were a
constant present it would be absorbed by the free budget `Ein` and would change no class of data
covered.

`Limit.PhysicalInitialDatum` is that hypothesis, plus `Limit.MemPhysSchwartz` for the smoothness,
and it differs from the display in exactly three recorded ways:

1. **the weight carries a Sobolev factor `⟨k,η⟩^{r}`** (`2d + 2 ≤ r`) where the source's carries
   none. This is the weight the repository already measures the datum at everywhere downstream
   (`Limit.SmallData`/`Density.gevreyNormSharp` — register entry
   `MATH-R11-smalldata-sharp-weight`), and here it is what buys the `S3` bundle's `L¹` clause from
   the `L²` one with **no radius spent** (`Limit.integrable_weighted_fibre_of_sq`);
2. **every velocity-moment order**, where the source truncates at `|α| ≤ m` — forced by
   `Limit.MomentData`'s own untruncated fields, the pre-approved GATE P20b-B
   (`DEC-P20b-data-allorder`);
3. **a per-mode reading** of the moment sum, which is *weaker* than the source's `k`-summed
   display and is proved so by `physicalDatumModeSum_le_physicalDatumGevreySum`.

## The two envelopes come from one application

The embedding is run once, at the reduced order `Limit.datumEmbedOrder d r = r − (d+1)` and the
Gevrey parameters `(λ₁, s)`; `Limit.exp_le_sobolevGevreyWeight` and
`Limit.rpow_le_sobolevGevreyWeight` then read `Limit.GevData`'s Gevrey envelope and
`Limit.MomentData`'s polynomial envelope off the *same* pointwise bound. Nothing is re-proved for
the second.

## The higher moments are a relabelled datum, not a shifted family

`Limit.physCompetitorFamily_velMoment` makes the `β`-th moment of the datum's family the **zeroth**
moment of the family of `v^β·h_in`, and `Limit.MemPhysSchwartz.velMoment` keeps that function in
the class. So `PhysicalInitialDatum.gevBound`/`.envBound` at `|β| > 0` are the `β = 0` statements at
a different physical datum, at the single arithmetic price `Ein (|β| + d + 1)` — the budget read
`d + 1` moment orders higher, which is the Sobolev threshold `d < 2(d+1)` of `lem:P11-sup`.

## Interval and regime

No time variable and no regularization scale. One radius `λ`, one exponent `s ≤ 1`, one weight
order `r ≥ 2d + 2`; every multi-index, every mode, every velocity frequency in `ℝ^d`.

## Source

`cleanLD.tex` `thm:MV` (`:124-126`), the displayed datum functional `ε` and the smallness
hypothesis's left-hand side.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The order bookkeeping, as named constants -/

/-- The Sobolev order the sup embedding is run at: `d + 1` orders below the order the datum
hypothesis is stated at. Those `d + 1` orders are spent on one Cauchy–Schwarz, and **no radius**
is spent. -/
def datumEmbedOrder (d : ℕ) (r : ℝ) : ℝ := r - ((d : ℝ) + 1)

/-- The embedding's Sobolev order `q := d + 1`, the smallest clearing `lem:P11-sup`'s threshold
`d < 2q`. -/
def datumSupOrder (d : ℕ) : ℕ := d + 1

theorem d_lt_two_datumSupOrder (d : ℕ) : d < 2 * datumSupOrder d := by
  unfold datumSupOrder; omega

/-- At `2d + 2 ≤ r` the embedding order still dominates the public envelope order `q₀ = d + 1`. -/
theorem envOrder_le_datumEmbedOrder {r : ℝ} (hr : 2 * (d : ℝ) + 2 ≤ r) :
    (d : ℝ) + 1 ≤ datumEmbedOrder d r := by
  unfold datumEmbedOrder; linarith

theorem datumEmbedOrder_nonneg {r : ℝ} (hr : 2 * (d : ℝ) + 2 ≤ r) :
    (0 : ℝ) ≤ datumEmbedOrder d r := by
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have := envOrder_le_datumEmbedOrder (d := d) hr
  linarith

theorem datumEmbedOrder_add (d : ℕ) (r : ℝ) : datumEmbedOrder d r + ((d : ℝ) + 1) = r := by
  unfold datumEmbedOrder; ring

theorem datumEmbedOrder_le (d : ℕ) (r : ℝ) : datumEmbedOrder d r ≤ r := by
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  unfold datumEmbedOrder; linarith

/-- The Cauchy–Schwarz slack `ρ = d + 1` clears `d < 2ρ` in every dimension. -/
theorem d_lt_two_slack (d : ℕ) : (d : ℝ) < 2 * ((d : ℝ) + 1) := by
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  linarith

/-! ## The weight is monotone in its Sobolev order -/

/-- `Ψ_{r',μ,p} ≤ Ψ_{r,μ,p}` for `r' ≤ r`, because `⟨k,η⟩ ≥ 1`. -/
theorem sobolevGevreyWeight_mono_order {r r' mu p : ℝ} (hle : r' ≤ r) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight r' mu p k η ≤ sobolevGevreyWeight r mu p k η := by
  rw [sobolevGevreyWeight, sobolevGevreyWeight]
  have hone : (1 : ℝ) ≤ mixedBracket k η := one_le_mixedBracket_of_nonneg k η
  have hmono : mixedBracket k η ^ r' ≤ mixedBracket k η ^ r :=
    Real.rpow_le_rpow_of_exponent_le hone hle
  exact mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le

/-- Square-integrability of a weighted fibre passes down the Sobolev order. -/
theorem integrable_sq_weight_of_le {r r' mu p : ℝ} (hle : r' ≤ r) (k : LatticeVec d)
    {c : EuclideanSpace ℝ (Fin d) → ℂ}
    (hc : Continuous c)
    (hI : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r mu p k ξ * ‖c ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r' mu p k ξ * ‖c ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r' mu p k ξ * ‖c ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((((continuous_sobolevGevreyWeight r' mu p k).mul hc.norm)).pow 2).aestronglyMeasurable
  refine hI.mono' hmeas (Filter.Eventually.of_forall fun ξ => ?_)
  have h0 : (0 : ℝ) ≤ sobolevGevreyWeight r' mu p k ξ * ‖c ξ‖ :=
    mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
  rw [Real.norm_of_nonneg (by positivity)]
  have hw := sobolevGevreyWeight_mono_order (d := d) hle (mu := mu) (p := p) k ξ
  have hstep : sobolevGevreyWeight r' mu p k ξ * ‖c ξ‖
      ≤ sobolevGevreyWeight r mu p k ξ * ‖c ξ‖ :=
    mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  exact pow_le_pow_left₀ h0 hstep 2

/-- The `√(∫ ·)` moment norm is monotone in the Sobolev order of the weight. -/
theorem sqrt_integral_sq_weight_mono {r r' mu p : ℝ} (hle : r' ≤ r) (k : LatticeVec d)
    {c : EuclideanSpace ℝ (Fin d) → ℂ}
    (hI : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r mu p k ξ * ‖c ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d), (sobolevGevreyWeight r' mu p k ξ * ‖c ξ‖) ^ 2)
      ≤ Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
        (sobolevGevreyWeight r mu p k ξ * ‖c ξ‖) ^ 2) := by
  refine Real.sqrt_le_sqrt ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => by positivity) hI
    (Filter.Eventually.of_forall fun ξ => ?_)
  have h0 : (0 : ℝ) ≤ sobolevGevreyWeight r' mu p k ξ * ‖c ξ‖ :=
    mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
  have hw := sobolevGevreyWeight_mono_order (d := d) hle (mu := mu) (p := p) k ξ
  exact pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) 2

/-! ## `thm:MV`'s displayed datum functional -/

/-- **`thm:MV`'s displayed `ε`, at one lattice mode.**

    ∑_{|α| ≤ N} ‖Ψ_{r,λ,s}(k,·)·(v^α h_in)^(k,·)‖_{L²_η} .

At `r = 0` and `N = ⌊m⌋` this is the `k`-th term of the source's display; the Sobolev factor is the
strengthening (1) of the module docstring. -/
def physicalDatumModeSum (N : ℕ) (r lam s : ℝ) (u : X d → EuclideanSpace ℝ (Fin d) → ℂ)
    (k : LatticeVec d) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d N, Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
    (sobolevGevreyWeight r lam s k ξ * ‖physCompetitorFamily u α k ξ‖) ^ 2)

theorem physicalDatumModeSum_nonneg (N : ℕ) (r lam s : ℝ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) (k : LatticeVec d) :
    0 ≤ physicalDatumModeSum N r lam s u k :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- **`thm:MV`'s displayed `ε` itself**, summed over the lattice — the Fourier-side reading of
`∑_{|α| ≤ N}‖e^{λ⟨∇_{x,v}⟩^{s}}(v^α h_in)‖_{L²_{x,v}}` through Parseval, at the weight order `r`
(the source's own display is the case `r = 0`).

⚠ **The lattice series is a `tsum`, so this quantity is the junk value `0` on a family whose
lattice series diverges** — the same trap `PhysicalInitialDatum.hL2` guards for the `√(∫ ·)`
spelling of `physicalDatumModeSum`. Nothing in this development consumes
`physicalDatumGevreySum`: it exists to *name* `thm:MV`'s displayed functional and to carry
`physicalDatumModeSum_le_physicalDatumGevreySum`, whose `hsummable` hypothesis is exactly the
finiteness the source's display asserts and is therefore where the guard is asked for. -/
def physicalDatumGevreySum (N : ℕ) (r lam s : ℝ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d N, Real.sqrt (∑' k : LatticeVec d,
    ∫ ξ : EuclideanSpace ℝ (Fin d),
      (sobolevGevreyWeight r lam s k ξ * ‖physCompetitorFamily u α k ξ‖) ^ 2)

/-- **The per-mode reading is weaker than the source's display**, which is why
`PhysicalInitialDatum.hsum` costs nothing: each lattice term of a convergent sum of nonnegative
terms is at most the sum.

Regime: every `d`, `N`, `r`, `λ`, `s`, `u`, `k`, under summability of the lattice series at each
retained multi-index. -/
theorem physicalDatumModeSum_le_physicalDatumGevreySum (N : ℕ) (r lam s : ℝ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ)
    (hsummable : ∀ α ∈ multiIndexLeDeg d N, Summable fun k : LatticeVec d =>
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        (sobolevGevreyWeight r lam s k ξ * ‖physCompetitorFamily u α k ξ‖) ^ 2)
    (k : LatticeVec d) :
    physicalDatumModeSum N r lam s u k ≤ physicalDatumGevreySum N r lam s u := by
  refine Finset.sum_le_sum fun α hα => ?_
  refine Real.sqrt_le_sqrt ?_
  refine (hsummable α hα).le_tsum k fun k' _ => ?_
  exact integral_nonneg fun ξ => by positivity

/-! ## The datum hypothesis -/

/-- **`thm:MV`'s datum hypothesis, on a literal physical perturbation.**

`u` is smooth and `2π`-periodic in position with Schwartz decay in velocity
(`Limit.MemPhysSchwartz`), and its mixed Fourier coefficients carry the source's displayed Gevrey
`L²` control, read per mode with the budget `Ein N` at moment order `N`.

The three recorded differences from `thm:MV`'s display are in the module docstring.

**Faithfulness: weaker: the displayed datum functional is read at the repository's sharp weight
`⟨k,η⟩^{r}e^{λ⟨k,η⟩^{s}}` rather than at the source's bare `e^{λ⟨k,η⟩^{s}}`, and at every
velocity-moment order rather than at the source's `|α| ≤ m`.** -/
structure PhysicalInitialDatum (r lam s : ℝ) (Ein : ℕ → ℝ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop where
  /-- The weight order clears the public envelope order plus the Cauchy–Schwarz slack. -/
  hr : 2 * (d : ℝ) + 2 ≤ r
  /-- The Gevrey radius is nonnegative. -/
  hlam : 0 ≤ lam
  /-- The Gevrey exponent is at most `1` — `lem:P11-sup`'s only condition on it. -/
  hs : s ≤ 1
  /-- `thm:MV`'s "smooth `h_in`", at every velocity-moment order. -/
  hclass : MemPhysSchwartz u
  /-- `h_in` is a function on `𝕋^d × ℝ^d`, i.e. `2π`-periodic in the position. -/
  hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v
  /-- Each weighted moment fibre is square-integrable — the finiteness `thm:MV`'s display
  asserts, without which the `√(∫ ·)` spelling below silently collapses to `0`. -/
  hL2 : ∀ (α : Fin d → ℕ) (k : LatticeVec d), Integrable
    (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r lam s k ξ * ‖physCompetitorFamily u α k ξ‖) ^ 2)
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- `thm:MV`'s displayed bound, read per mode. -/
  hsum : ∀ (N : ℕ) (k : LatticeVec d), physicalDatumModeSum N r lam s u k ≤ Ein N
  /-- The budget is monotone in the moment order — automatic for the source's own `ε`, which is a
  sum of nonnegative terms over a growing index set. -/
  hmono : Monotone Ein

/-! ## The constant -/

/-- **The amplitude of both envelopes.** `C_sup` at the embedding's parameters times the datum's
budget read `d + 1` moment orders above the retained one — the Sobolev threshold of
`lem:P11-sup`. Depends on `(d, r, λ, s, Ein, n)` only, hence is bound before the mode and the
velocity frequency. -/
def physDatumConst (d : ℕ) (r lam s : ℝ) (Ein : ℕ → ℝ) (n : ℕ) : ℝ :=
  Csup d (datumSupOrder d) lam s (datumEmbedOrder d r) * Ein (n + d + 1)

theorem physDatumConst_nonneg (d : ℕ) (r lam s : ℝ) {Ein : ℕ → ℝ} (n : ℕ)
    (hE : 0 ≤ Ein (n + d + 1)) : 0 ≤ physDatumConst d r lam s Ein n :=
  mul_nonneg (Csup_pos d (datumSupOrder d) (d_lt_two_datumSupOrder d) lam s
    (datumEmbedOrder d r)).le hE

theorem physDatumConst_mono (d : ℕ) (r lam s : ℝ) {Ein : ℕ → ℝ} (hmono : Monotone Ein) :
    Monotone (physDatumConst d r lam s Ein) := by
  intro n n' hnn
  refine mul_le_mul_of_nonneg_left (hmono ?_) (Csup_pos d (datumSupOrder d)
    (d_lt_two_datumSupOrder d) lam s (datumEmbedOrder d r)).le
  omega

/-! ## The pointwise weighted bound -/

namespace PhysicalInitialDatum

variable {r lam s : ℝ} {Ein : ℕ → ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Every moment fibre of the datum's family is continuous. -/
theorem continuous_momentFibre (D : PhysicalInitialDatum r lam s Ein u) (α : Fin d → ℕ)
    (k : LatticeVec d) : Continuous (physCompetitorFamily u α k) :=
  continuous_physCompetitorFamily_fibre D.hclass α k

/-- The naming identity at every multi-index. -/
theorem isVelocityMomentFamily (D : PhysicalInitialDatum r lam s Ein u) :
    IsVelocityMomentFamily (physCompetitorFamily u) :=
  isVelocityMomentFamily_physCompetitorFamily D.hclass

/-- `C^∞` of the datum's zeroth velocity-frequency fibre. -/
theorem contDiff_fibre (D : PhysicalInitialDatum r lam s Ein u) (k : LatticeVec d) :
    ContDiff ℝ ∞ (fun z : X d => physCompetitorFamily u 0 k (xToEuclidean z)) :=
  contDiff_infty_physCompetitorFamily_fibre D.hclass k

/-- **The moment-shifted datum is again an admissible datum**, at the budget read `|β|` orders up.
This is the whole of the `β`-shift: `Limit.physCompetitorFamily_velMoment` plus
`Limit.MemPhysSchwartz.velMoment`. -/
theorem momentShift (D : PhysicalInitialDatum r lam s Ein u) (β : Fin d → ℕ) :
    PhysicalInitialDatum r lam s (fun N => Ein (N + ∑ i, β i))
      (fun x v => CylinderFourier.velMonomial β v * u x v) := by
  classical
  refine ⟨D.hr, D.hlam, D.hs, D.hclass.velMoment β, ?_, ?_, ?_, ?_⟩
  · intro v n y
    change CylinderFourier.velMonomial β v * u (y + twoPiShift n) v
        = CylinderFourier.velMonomial β v * u y v
    have hp : u (y + twoPiShift n) v = u y v := D.hper v n y
    rw [hp]
  · intro α k
    refine (D.hL2 (α + β) k).congr (Filter.Eventually.of_forall fun ξ => ?_)
    change (sobolevGevreyWeight r lam s k ξ * ‖physCompetitorFamily u (α + β) k ξ‖) ^ 2
        = (sobolevGevreyWeight r lam s k ξ
            * ‖physCompetitorFamily
                (fun x v => CylinderFourier.velMonomial β v * u x v) α k ξ‖) ^ 2
    rw [norm_physCompetitorFamily_velMoment]
  · intro N k
    -- the shifted sum is a sub-sum of the datum's own sum at order `N + |β|`
    have hcongr : physicalDatumModeSum N r lam s
          (fun x v => CylinderFourier.velMonomial β v * u x v) k
        = ∑ α ∈ multiIndexLeDeg d N, Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
            (sobolevGevreyWeight r lam s k ξ * ‖physCompetitorFamily u (β + α) k ξ‖) ^ 2) := by
      unfold physicalDatumModeSum
      refine Finset.sum_congr rfl fun α _ => ?_
      refine congrArg Real.sqrt (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_))
      change (sobolevGevreyWeight r lam s k ξ
            * ‖physCompetitorFamily
                (fun x v => CylinderFourier.velMonomial β v * u x v) α k ξ‖) ^ 2
          = (sobolevGevreyWeight r lam s k ξ * ‖physCompetitorFamily u (β + α) k ξ‖) ^ 2
      rw [norm_physCompetitorFamily_velMoment, add_comm α β]
    rw [hcongr]
    have hinj : Set.InjOn (fun γ : Fin d → ℕ => β + γ) ↑(multiIndexLeDeg d N) :=
      fun _ _ _ _ h => add_left_cancel h
    have himg : (multiIndexLeDeg d N).image (fun γ => β + γ)
        ⊆ multiIndexLeDeg d (N + ∑ i, β i) := by
      intro γ hγ
      rw [Finset.mem_image] at hγ
      obtain ⟨δ, hδ, hrfl⟩ := hγ
      rw [← hrfl]
      exact add_mem_multiIndexLeDeg (by omega) hδ
    have hstep : ∑ α ∈ multiIndexLeDeg d N, Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
          (sobolevGevreyWeight r lam s k ξ * ‖physCompetitorFamily u (β + α) k ξ‖) ^ 2)
        = ∑ γ ∈ (multiIndexLeDeg d N).image (fun δ => β + δ),
            Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
              (sobolevGevreyWeight r lam s k ξ * ‖physCompetitorFamily u γ k ξ‖) ^ 2) := by
      rw [Finset.sum_image hinj]
    rw [hstep]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg himg
      fun _ _ _ => Real.sqrt_nonneg _) ?_
    exact D.hsum (N + ∑ i, β i) k
  · exact fun a b hab => D.hmono (by omega)

/-- **The pointwise weighted bound at the zeroth moment**, the single application of
`Limit.weightedSup_le_of_fibre_data` this layer makes. -/
theorem weightedSup_le (D : PhysicalInitialDatum r lam s Ein u) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (datumEmbedOrder d r) lam s k η * ‖physCompetitorFamily u 0 k η‖
      ≤ physDatumConst d r lam s Ein 0 := by
  have hle : datumEmbedOrder d r ≤ r := datumEmbedOrder_le d r
  have hL2' : ∀ α ∈ multiIndexLeDeg d (datumSupOrder d), ∀ k' : LatticeVec d, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (datumEmbedOrder d r) lam s k' ξ
          * ‖physCompetitorFamily u α k' ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun α _ k' => integrable_sq_weight_of_le hle k' (D.continuous_momentFibre α k') (D.hL2 α k')
  have hL1' : ∀ α ∈ multiIndexLeDeg d (datumSupOrder d), ∀ k' : LatticeVec d, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        sobolevGevreyWeight (datumEmbedOrder d r) lam s k' ξ * ‖physCompetitorFamily u α k' ξ‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro α _ k'
    refine integrable_weighted_fibre_of_sq (d_lt_two_slack d) k'
      (D.continuous_momentFibre α k').aestronglyMeasurable ?_
    rw [datumEmbedOrder_add]
    exact D.hL2 α k'
  have hsum' : ∀ k' : LatticeVec d, ∑ α ∈ multiIndexLeDeg d (datumSupOrder d),
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
        (sobolevGevreyWeight (datumEmbedOrder d r) lam s k' ξ
          * ‖physCompetitorFamily u α k' ξ‖) ^ 2) ≤ Ein (datumSupOrder d) := by
    intro k'
    refine le_trans (Finset.sum_le_sum fun α _ => ?_) (D.hsum (datumSupOrder d) k')
    exact sqrt_integral_sq_weight_mono hle k' (D.hL2 α k')
  have hmain := weightedSup_le_of_fibre_data (mu := lam) (p := s)
    (r := datumEmbedOrder d r) D.hlam D.hs (datumSupOrder d) (d_lt_two_datumSupOrder d)
    (physCompetitorFamily u) D.isVelocityMomentFamily D.contDiff_fibre hL1' hL2' hsum' k η
  have hconst : physDatumConst d r lam s Ein 0
      = Csup d (datumSupOrder d) lam s (datumEmbedOrder d r) * Ein (datumSupOrder d) := by
    unfold physDatumConst datumSupOrder
    congr 2
    omega
  rw [hconst]
  exact hmain

/-- **`GevData`'s datum envelope, at every multi-index.**

    e^{λ⟨k,η⟩^{s}}·‖(v^β h_in)^(k,η)‖ ≤ physDatumConst d r λ s Ein |β| .

The `β = 0` case is `weightedSup_le` with the Sobolev factor discarded; the general case is the
`β = 0` case at the relabelled datum `v^β·h_in`.

Faithfulness: exact, given the hypothesis (whose own divergence is recorded on
`PhysicalInitialDatum`). -/
theorem gevBound (D : PhysicalInitialDatum r lam s Ein u) (β : Fin d → ℕ) :
    GevBound lam s (physDatumConst d r lam s Ein (∑ i, β i)) (physCompetitorFamily u β) := by
  intro k η
  have hD := D.momentShift β
  have hmain := hD.weightedSup_le k η
  have hzero : ‖physCompetitorFamily (fun x v => CylinderFourier.velMonomial β v * u x v) 0 k η‖
      = ‖physCompetitorFamily u β k η‖ := by
    rw [norm_physCompetitorFamily_velMoment, zero_add]
  rw [hzero] at hmain
  have hconst : physDatumConst d r lam s (fun N => Ein (N + ∑ i, β i)) 0
      = physDatumConst d r lam s Ein (∑ i, β i) := by
    have harg : 0 + d + 1 + (∑ i, β i) = (∑ i, β i) + d + 1 := by omega
    simp only [physDatumConst]
    rw [harg]
  rw [hconst] at hmain
  refine le_trans ?_ hmain
  exact mul_le_mul_of_nonneg_right
    (exp_le_sobolevGevreyWeight (datumEmbedOrder_nonneg D.hr) lam s k η) (norm_nonneg _)

/-- **`MomentData`'s datum envelope, at every multi-index.**

    ⟨k,η⟩^{d+1}·‖(v^β h_in)^(k,η)‖ ≤ physDatumConst d r λ s Ein |β| ,

the public envelope order `q₀ = d + 1`. Same application as `gevBound`, with the Gevrey factor
discarded instead of the Sobolev one.

Faithfulness: exact, given the hypothesis. -/
theorem envBound (D : PhysicalInitialDatum r lam s Ein u) (β : Fin d → ℕ) :
    EnvBound ((d : ℝ) + 1) (physDatumConst d r lam s Ein (∑ i, β i))
      (physCompetitorFamily u β) := by
  intro k η
  have hD := D.momentShift β
  have hmain := hD.weightedSup_le k η
  have hzero : ‖physCompetitorFamily (fun x v => CylinderFourier.velMonomial β v * u x v) 0 k η‖
      = ‖physCompetitorFamily u β k η‖ := by
    rw [norm_physCompetitorFamily_velMoment, zero_add]
  rw [hzero] at hmain
  have hconst : physDatumConst d r lam s (fun N => Ein (N + ∑ i, β i)) 0
      = physDatumConst d r lam s Ein (∑ i, β i) := by
    have harg : 0 + d + 1 + (∑ i, β i) = (∑ i, β i) + d + 1 := by omega
    simp only [physDatumConst]
    rw [harg]
  rw [hconst] at hmain
  refine le_trans ?_ hmain
  exact mul_le_mul_of_nonneg_right
    (rpow_le_sobolevGevreyWeight (envOrder_le_datumEmbedOrder D.hr) D.hlam s k η) (norm_nonneg _)

/-- The budget is nonnegative at every order, read off any one envelope. -/
theorem physDatumConst_nonneg' (D : PhysicalInitialDatum r lam s Ein u) (n : ℕ) :
    0 ≤ physDatumConst d r lam s Ein n := by
  have hE : (0 : ℝ) ≤ Ein (n + d + 1) := by
    refine le_trans (physicalDatumModeSum_nonneg (n + d + 1) r lam s u 0) ?_
    exact D.hsum (n + d + 1) 0
  exact physDatumConst_nonneg d r lam s n hE

end PhysicalInitialDatum

end

end Limit

end LandauDamping
