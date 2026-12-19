import LandauDamping.Echo.ExponentAlgebra

/-!
# The scalar echo bound (M006, M007)

Bracket split, coordinate factorization and poly-conversion, then the scalar echo
integrand and its three regimes -- case E0, Region N, Region M -- combined into
`scalar_echo_bound`.

Split from the former single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean`
(9,020 lines, 261 declarations). **Mechanical move only** -- no statement or proof
text was altered. Layering is linear: each submodule imports the previous one.

## Migration notes -- the velocity-frequency type

Only the four bracket-split / coordinate-factorization lemmas of the M006 block mention the
velocity frequency `η` at all; everything downstream is phrased in the *scalar* coordinate
bracket `coordBracket` and is untouched. The source typed `η : PDEGeometry.X d = Fin d → ℝ`
(a **sup**-normed space, forcing the coordinate spellings `latticeFreqSq`/`etaFreqSq`);
here `η : EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)`, where `‖η‖` *is* the source's
`|η|` and `rmag η = ‖η‖`. The statements are otherwise verbatim.

Lemma-name map for the proofs:

| source | here |
|---|---|
| `MixedFrequencyWeights.mixedBracket` | `CylinderFourier.mixedBracket` |
| `sqrt_latticeFreqSq_le_mixedBracket` | `CylinderFourier.latticeNorm_le_mixedBracket` |
| `sqrt_etaFreqSq_le_mixedBracket` | `CylinderFourier.norm_le_mixedBracket` |
| `mixedBracket`/`mixedFreqSq` unfolding | `CylinderFourier.mixedBracket_eq_sqrt_sum` |

## Provenance

Migrated from `PDE/HarmonicAnalysis/EchoResonanceSum/ScalarEcho.lean` at TestProject tag
`phase4-echo-split` (`fb9f5ff`). Statements and proofs verbatim modulo the `η` re-typing above.
-/

open MeasureTheory
open scoped ENNReal NNReal
open CylinderFourier PeriodicBox SchurTest

namespace LandauDamping.Echo

variable {d : ℕ}

/-! ### Bracket split + coordinate factorization + poly-conversion (M006)

Elementary real-analysis infrastructure consumed by the scalar-echo bound
(`lemma_008`, M007), the resonant-core factorization (`lemma_010`, M008) and the
off-resonant region (`lemma_009`, M009).

* **`lemma_004`** (bracket split): the concavity lower bound
  `(A+B)ˢ ≥ ½(Aˢ+Bˢ)` for `0 ≤ s` (`half_add_rpow_le_add_rpow`), and its
  specialization to the mixed bracket `⟨m,η⟩ˢ ≥ ½(|m|ˢ+|η|ˢ)`
  (`half_add_rpow_le_mixedBracket_rpow`), splitting the Euclidean bracket into its
  lattice half `|m| = latMag m` and drift half `|η| = rmag η`.
* **`lemma_005`** (LOAD-BEARING coordinate factorization, arbitrary `d`): each
  1-D coordinate bracket `⟨mⱼ,ηⱼ⟩ = √(1+mⱼ²+ηⱼ²)` is dominated by the full
  bracket `⟨m,η⟩` — they share the SAME leading `+1`, and `⟨m,η⟩` carries *all*
  `d` coordinates — so averaging the `d` copies gives
  `⟨m,η⟩ˢ ≥ (1/d)·∑ⱼ ⟨mⱼ,ηⱼ⟩ˢ` (`mixedBracket_rpow_ge_coordBracket_sum`); hence
  `exp(-β⟨m,η⟩ˢ) ≤ ∏ⱼ exp(-(β/d)⟨mⱼ,ηⱼ⟩ˢ)`
  (`exp_neg_mixedBracket_rpow_le_prod`), the separable product M008 factorizes.
  The `1/d` is exactly the price of the shared `+1`: without a per-coordinate
  bracket ≥ 1 the average could not dominate the joint bracket.
* **`lemma_006`** (poly conversion, `C₀ = 1`): `Xᵅ·exp(-X) ≤ αᵅ·exp(-α)` for
  `α ≥ 0`, `X > 0` (`rpow_mul_exp_neg_le`); the maximum of `X ↦ Xᵅe^{-X}` is at
  `X = α`, proved from the tangent bound `log t ≤ t − 1`.
-/

/-- **`lemma_004` (concavity/averaging lower bound).**  For `0 ≤ s` and
`A, B ≥ 0`, `½(Aˢ + Bˢ) ≤ (A + B)ˢ`.  Each summand is `≤ (A+B)ˢ` by monotonicity
of `· ^ s`, so their average is too. -/
theorem half_add_rpow_le_add_rpow {s A B : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (1 / 2) * (A ^ s + B ^ s) ≤ (A + B) ^ s := by
  have h1 : A ^ s ≤ (A + B) ^ s := Real.rpow_le_rpow hA (by linarith) hs
  have h2 : B ^ s ≤ (A + B) ^ s := Real.rpow_le_rpow hB (by linarith) hs
  linarith

/-- **`lemma_004` bracket split.**  For `0 ≤ s`, the mixed bracket dominates the
average of its lattice and drift halves: `½(|m|ˢ + |η|ˢ) ≤ ⟨m,η⟩ˢ`, where
`|m| = latMag m` and `|η| = rmag η`.  Both `|m| ≤ ⟨m,η⟩` and `|η| ≤ ⟨m,η⟩` are the
`CylinderFourier` WM1 dominations. -/
theorem half_add_rpow_le_mixedBracket_rpow {s : ℝ} (hs : 0 ≤ s)
    (m : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    (1 / 2) * (latMag m ^ s + rmag η ^ s) ≤ mixedBracket m η ^ s := by
  have hlat : latMag m ≤ mixedBracket m η := CylinderFourier.latticeNorm_le_mixedBracket m η
  have heta : rmag η ≤ mixedBracket m η := CylinderFourier.norm_le_mixedBracket m η
  have h1 : latMag m ^ s ≤ mixedBracket m η ^ s :=
    Real.rpow_le_rpow (latMag_nonneg m) hlat hs
  have h2 : rmag η ^ s ≤ mixedBracket m η ^ s :=
    Real.rpow_le_rpow (rmag_nonneg η) heta hs
  linarith

/-- The 1-D coordinate bracket `⟨a,b⟩ = √(1 + a² + b²)` (the mixed bracket
specialized to a single lattice/velocity coordinate; representation choice R6). -/
noncomputable def coordBracket (a b : ℝ) : ℝ := Real.sqrt (1 + a ^ 2 + b ^ 2)

theorem coordBracket_nonneg (a b : ℝ) : 0 ≤ coordBracket a b := Real.sqrt_nonneg _

/-- **`lemma_005` coordinate domination (the "shared `+1`" point).**  Every 1-D
coordinate bracket is `≤` the full mixed bracket: the coordinate radicand
`1 + mⱼ² + ηⱼ²` reuses the *same* leading `1` as
`⟨m,η⟩² = 1 + ∑ mᵢ² + ∑ ηᵢ²` and merely drops the other (nonnegative)
coordinates. -/
theorem coordBracket_le_mixedBracket (m : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    coordBracket (m j : ℝ) (η j) ≤ mixedBracket m η := by
  rw [coordBracket, CylinderFourier.mixedBracket_eq_sqrt_sum]
  apply Real.sqrt_le_sqrt
  have hm : ((m j : ℝ)) ^ 2 ≤ ∑ i, ((m i : ℝ)) ^ 2 :=
    Finset.single_le_sum (f := fun i => ((m i : ℝ)) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have hη : (η j) ^ 2 ≤ ∑ i, (η i) ^ 2 :=
    Finset.single_le_sum (f := fun i => (η i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  linarith

/-- **`lemma_005` (LOAD-BEARING), coordinate factorization lower bound.**  For
`0 < d` and `0 ≤ s`, `(1/d)·∑ⱼ ⟨mⱼ,ηⱼ⟩ˢ ≤ ⟨m,η⟩ˢ`.  Each of the `d` terms is
`≤ ⟨m,η⟩ˢ` (monotone `· ^ s` on `coordBracket_le_mixedBracket`), so their sum is
`≤ d·⟨m,η⟩ˢ`; divide by `d`. -/
theorem mixedBracket_rpow_ge_coordBracket_sum (hd : 0 < d) {s : ℝ} (hs : 0 ≤ s)
    (m : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    (1 / (d : ℝ)) * ∑ j : Fin d, coordBracket (m j : ℝ) (η j) ^ s
      ≤ mixedBracket m η ^ s := by
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsum_le : ∑ j : Fin d, coordBracket (m j : ℝ) (η j) ^ s
      ≤ ∑ _j : Fin d, mixedBracket m η ^ s := by
    apply Finset.sum_le_sum
    intro j _
    exact Real.rpow_le_rpow (coordBracket_nonneg _ _)
      (coordBracket_le_mixedBracket m η j) hs
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  calc (1 / (d : ℝ)) * ∑ j : Fin d, coordBracket (m j : ℝ) (η j) ^ s
      ≤ (1 / (d : ℝ)) * ((d : ℝ) * mixedBracket m η ^ s) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = mixedBracket m η ^ s := by rw [one_div, inv_mul_cancel_left₀ hdne]

/-- **`lemma_005` exponential factorization.**  For `0 < d`, `0 ≤ s`, `0 ≤ β`,
`exp(-β·⟨m,η⟩ˢ) ≤ ∏ⱼ exp(-(β/d)·⟨mⱼ,ηⱼ⟩ˢ)`.  This is the coordinate lower bound
run through the (monotone) exponential; the product is the separable
coordinate factorization M008 sums over `ℤ^d`. -/
theorem exp_neg_mixedBracket_rpow_le_prod (hd : 0 < d) {s β : ℝ} (hs : 0 ≤ s)
    (hβ : 0 ≤ β) (m : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-β * mixedBracket m η ^ s)
      ≤ ∏ j : Fin d, Real.exp (-(β / (d : ℝ)) * coordBracket (m j : ℝ) (η j) ^ s) := by
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hkey := mixedBracket_rpow_ge_coordBracket_sum hd hs m η
  have hsum_eq : ∑ j : Fin d, -(β / (d : ℝ)) * coordBracket (m j : ℝ) (η j) ^ s
      = -(β / (d : ℝ)) * ∑ j : Fin d, coordBracket (m j : ℝ) (η j) ^ s := by
    rw [Finset.mul_sum]
  rw [hsum_eq]
  have h2 : (β / (d : ℝ)) * ∑ j : Fin d, coordBracket (m j : ℝ) (η j) ^ s
      ≤ β * mixedBracket m η ^ s := by
    calc (β / (d : ℝ)) * ∑ j : Fin d, coordBracket (m j : ℝ) (η j) ^ s
        = β * ((1 / (d : ℝ)) * ∑ j : Fin d, coordBracket (m j : ℝ) (η j) ^ s) := by ring
      _ ≤ β * mixedBracket m η ^ s := mul_le_mul_of_nonneg_left hkey hβ
  rw [neg_mul, neg_mul]
  linarith

/-- **`lemma_006` poly conversion (`C₀ = 1`).**  For `0 ≤ α` and `0 < X`,
`Xᵅ · exp(-X) ≤ αᵅ · exp(-α)`.  The map `X ↦ Xᵅ e^{-X}` peaks at `X = α`; the
bound is the tangent inequality `log(X/α) ≤ X/α − 1` scaled by `α`. -/
theorem rpow_mul_exp_neg_le {α X : ℝ} (hα : 0 ≤ α) (hX : 0 < X) :
    X ^ α * Real.exp (-X) ≤ α ^ α * Real.exp (-α) := by
  rcases hα.eq_or_lt with hα0 | hαpos
  · -- α = 0: reduces to `exp(-X) ≤ exp(-0)`.
    subst hα0
    rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  · -- α > 0: compare logs via `log(X/α) ≤ X/α − 1`.
    have hαne : α ≠ 0 := hαpos.ne'
    have hdiv : Real.log (X / α) ≤ X / α - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hX hαpos)
    rw [Real.log_div hX.ne' hαne] at hdiv
    have hcancel : α * (X / α) = X := by field_simp
    have hmul : α * (Real.log X - Real.log α) ≤ α * (X / α - 1) :=
      mul_le_mul_of_nonneg_left hdiv hαpos.le
    rw [mul_sub, mul_sub, mul_one, hcancel] at hmul
    rw [Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hαpos, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [mul_comm (Real.log X) α, mul_comm (Real.log α) α]
    linarith

/-! ### Scalar echo integrand + shared uniform preliminaries (M007.a)

The analytic heart of the packet (`lemma_008`, `eq:scalar-echo`) is a *scalar*
(single-active-coordinate) estimate.  This milestone pins the one shared
integrand `echoScalarG` and the theorem SURFACE `scalar_echo_bound` that the
three case bounds (E0 / Region N / Region M, milestones M007.b–d) and the
combine (M007.e) all consume, and proves the preliminaries `(P1)–(P4)` used by
*every* case.  No case-specific estimate lives here.

The integrand is variable-neutral in the abstract reals `ratioAmp, kj, ℓj, A`
(representation choice R-M007.1), with `lam P` kept concrete (Region M needs
`lam_sub_ge_timegap_quarter`, R-M007.2).  This is exactly what lets M011 reuse the crux
for the transposed *column* sum without re-proving it.

Rate constants (R-M007.3): the scalar coordinate rate is
`c' := c·λ_∞/d` and the reduced threshold rate is `c'' := c'/4 = c·λ_∞/(4d)`.

**Pinned M007 output surface (STATED here in prose; PROVED in M007.e).**  The
scalar echo bound `scalar_echo_bound` will read, with `α := echoAlpha s a`,
`c' := c·P.lamInf/d`, `c'' := c'/4`, and an explicit `C_⋆ := C_E0 + C_N + C_M`:

```
theorem scalar_echo_bound (hd : 0 < d) (P : LDParameters d)
    {s a c t κ σ kj ℓj A ratioAmp n : ℝ}
    (hs : 1/3 < s) (hs1 : s ≤ 1) (ha : 0 < a) (ha' : a < (3*s-1)/2) (hc : 0 < c)
    (ht : 1 ≤ t) (hκ : 1 ≤ κ) (hσ : κ/(2*Real.sqrt d) ≤ σ)
    (hσ' : σ ≤ (202/100)*κ) (hσpos : 0 < σ) (hamp : 0 ≤ ratioAmp)
    (hratio : ratioAmp ≤ 100/99) (hA : κ*t ≤ A) (hℓj : |ℓj| = σ)
    (hn : 0 ≤ n) (hn' : n = |kj - ℓj|) :
    ∫ τ in Set.Icc (t/2) t, echoScalarG P s c t ratioAmp kj ℓj A τ
      ≤ C_⋆ * κ ^ ((1 - s) * echoAlpha s a - 2) * Real.exp (-(c*P.lamInf/(4*d)) * n ^ s)
```

The exact binder list above is the M007 interface; M007.b–d prove the three
case pieces against `echoScalarG`, and M007.e assembles them. -/

/-- **The variable-neutral scalar echo integrand** (representation choice
R-M007.1).  `echoScalarG P s c t ratioAmp kj ℓj A τ` is the single-coordinate
reaction integrand of the resonant echo: the capped amplitude `ratioAmp`
(materializing `|k|/‖ℓ‖ ≤ 100/99`), the drift `t − τ`, the coordinate decay
`exp(-(c·λ_∞/d)·⟨kj−ℓj, kj t − ℓj τ⟩ˢ)` (with `c' = c·λ_∞/d` the scalar rate),
and the gain `exp((λ(t) − λ(τ))·Aˢ) = e^{-X}`, `X := (λ(τ) − λ(t))·Aˢ ≥ 0`.
The abstract reals `ratioAmp, kj, ℓj, A` decouple the crux from `Lat d` so both
the row (`κ = |k|`, `A = ⟨k,kt⟩`) and the column (transposed) instantiate it. -/
noncomputable def echoScalarG (P : LDParameters d) (s c t : ℝ)
    (ratioAmp kj ℓj A : ℝ) (τ : ℝ) : ℝ :=
  ratioAmp * (t - τ)
    * Real.exp (-(c * P.lamInf / (d : ℝ)) * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s)
    * Real.exp ((lam P t - lam P τ) * A ^ s)

/-- **(P1)** For `κ ≥ 1` the plain `κ^(-2)` is dominated by the threshold power
`κ^((1−s)·α − 2)` (`α = echoAlpha s a`).  The exponent only *increases* going
from `-2` to `(1−s)α − 2`, because `(1−s)·α ≥ 0` (`s ≤ 1` and `α > 1 > 0`); with
base `κ ≥ 1`, `Real.rpow_le_rpow_of_exponent_le` closes it.  This is the step
that upgrades the Region-N / E0 bare `κ^(-2)` to the packet threshold power. -/
theorem echo_kappa_neg2_le {s a κ : ℝ} (hs1 : s ≤ 1) (ha : 0 < a)
    (ha' : a < (3 * s - 1) / 2) (hκ : 1 ≤ κ) :
    κ ^ (-2 : ℝ) ≤ κ ^ ((1 - s) * echoAlpha s a - 2) := by
  apply Real.rpow_le_rpow_of_exponent_le hκ
  have hα : 0 < echoAlpha s a := lt_trans zero_lt_one (one_lt_echoAlpha ha hs1 ha')
  nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - s by linarith) hα.le]

/-- **(P2)** The `σ^(-2)` from the drift change-of-variables is controlled by
`κ^(-2)` up to the geometric factor `(2√d)²`, using the coordinate lower bound
`σ ≥ κ/(2√d)` (M005).  Both inverse squares are `Real.rpow` at exponent `-2`. -/
theorem sigma_inv_sq_le {κ σ : ℝ} (hd : 0 < d) (hκ : 1 ≤ κ) (hσpos : 0 < σ)
    (hσ : κ / (2 * Real.sqrt d) ≤ σ) :
    σ ^ (-2 : ℝ) ≤ (2 * Real.sqrt d) ^ 2 * κ ^ (-2 : ℝ) := by
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
  have hSpos : 0 < 2 * Real.sqrt d := by positivity
  have hrwσ : σ ^ (-2 : ℝ) = (σ ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hσpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrwκ : κ ^ (-2 : ℝ) = (κ ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hκpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrwσ, hrwκ]
  have hσ2 : (0 : ℝ) < σ ^ 2 := by positivity
  have hκ2 : (0 : ℝ) < κ ^ 2 := by positivity
  have hκSσ := (div_le_iff₀ hSpos).mp hσ
  have key : κ ^ 2 ≤ (2 * Real.sqrt d) ^ 2 * σ ^ 2 := by
    nlinarith [hκSσ, hκpos.le, mul_nonneg hSpos.le hσpos.le]
  rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hσ2 hκ2, one_mul]
  linarith [key]

/-- **(P3)** The gain `exp((λ(t) − λ(τ))·Aˢ) ≤ 1` on the resonant window
`τ ∈ [t/2, t]` (here supplied as `1 ≤ t`, `0 ≤ τ ≤ t`, `0 ≤ A`).  The exponent
is `≤ 0`: `λ(τ) − λ(t) ≥ 0` by the time-gap lower bound `lam_sub_ge_timegap_quarter`
(needs `t ≥ 1`), and `Aˢ ≥ 0`, so `(λ(t) − λ(τ))·Aˢ ≤ 0`.  Every case *drops*
the gain through this inequality. -/
theorem gain_le_one (P : LDParameters d) (s t τ A : ℝ)
    (ht : 1 ≤ t) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (hA : 0 ≤ A) :
    Real.exp ((lam P t - lam P τ) * A ^ s) ≤ 1 := by
  have hgap := lam_sub_ge_timegap_quarter P ht hτ0 hτt
  have hnum : 0 ≤ (P.a * P.delta / 4) * (t - τ) :=
    mul_nonneg (div_nonneg (mul_nonneg P.ha_lo.le P.hdelta.le) (by norm_num)) (by linarith)
  have hden : 0 < jbr τ ^ P.a * jbr t :=
    mul_pos (Real.rpow_pos_of_pos (jbr_pos τ) _) (jbr_pos t)
  have hnn : 0 ≤ lam P τ - lam P t := le_trans (div_nonneg hnum hden.le) hgap
  have hle0 : (lam P t - lam P τ) * A ^ s ≤ 0 := by
    nlinarith [mul_nonneg hnn (Real.rpow_nonneg hA s)]
  calc Real.exp ((lam P t - lam P τ) * A ^ s)
      ≤ Real.exp 0 := Real.exp_le_exp.mpr hle0
    _ = 1 := Real.exp_zero

/-- **(P4) nonnegativity.**  `echoScalarG ≥ 0` on the resonant window: with
`0 ≤ ratioAmp` and `τ ≤ t` every factor is nonnegative. -/
theorem echoScalarG_nonneg (P : LDParameters d) (s c t : ℝ)
    (ratioAmp kj ℓj A : ℝ) (hamp : 0 ≤ ratioAmp) {τ : ℝ} (hτt : τ ≤ t) :
    0 ≤ echoScalarG P s c t ratioAmp kj ℓj A τ := by
  unfold echoScalarG
  exact mul_nonneg (mul_nonneg (mul_nonneg hamp (by linarith)) (Real.exp_pos _).le)
    (Real.exp_pos _).le

/-- **(P4) continuity** of the scalar echo integrand in `τ`, the input to
`IntegrableOn`.  Each factor is continuous: `t − τ` is affine, the coordinate
bracket `√(1 + (kj−ℓj)² + (kj t − ℓj τ)²)` is continuous (positive radicand) so
its `rpow` and exponential are, and `lam P` is continuous (`continuous_lam`). -/
theorem continuous_echoScalarG (P : LDParameters d) (s c t : ℝ)
    (ratioAmp kj ℓj A : ℝ) :
    Continuous (fun τ : ℝ => echoScalarG P s c t ratioAmp kj ℓj A τ) := by
  have hbase : Continuous (fun τ : ℝ => coordBracket (kj - ℓj) (kj * t - ℓj * τ)) := by
    unfold coordBracket
    exact (continuous_const.add
      ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2)).sqrt
  have hcb : Continuous (fun τ : ℝ =>
      coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s) :=
    hbase.rpow_const (fun τ => Or.inl (by
      have : (0 : ℝ) < coordBracket (kj - ℓj) (kj * t - ℓj * τ) := by
        unfold coordBracket; exact Real.sqrt_pos.mpr (by positivity)
      exact this.ne'))
  have hexp1 : Continuous (fun τ : ℝ =>
      Real.exp (-(c * P.lamInf / (d : ℝ))
        * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s)) :=
    (continuous_const.mul hcb).rexp
  have hexp2 : Continuous (fun τ : ℝ => Real.exp ((lam P t - lam P τ) * A ^ s)) :=
    ((continuous_const.sub (continuous_lam P)).mul continuous_const).rexp
  unfold echoScalarG
  exact ((continuous_const.mul (continuous_const.sub continuous_id)).mul hexp1).mul hexp2

/-- **(P4) integrability** on the resonant window `[t/2, t]`: continuous on a
compact interval, so `IntegrableOn`.  Consumed by the case split (M007.e)
through `setIntegral_union`. -/
theorem integrableOn_echoScalarG (P : LDParameters d) (s c t : ℝ)
    (ratioAmp kj ℓj A : ℝ) :
    MeasureTheory.IntegrableOn (fun τ : ℝ => echoScalarG P s c t ratioAmp kj ℓj A τ)
      (Set.Icc (t / 2) t) :=
  (continuous_echoScalarG P s c t ratioAmp kj ℓj A).integrableOn_Icc

/-! ### Mode-uniform scalar echo constants (constant-hoist for M010.c)

The three case bounds (`echo_bound_E0`, `echo_bound_regionN`, `echo_bound_regionM`)
each produce a bounding constant that is a *closed form in `d, s, c, P` only*, with
**no dependence on the mode data** `σ, kⱼ, ℓⱼ, A, n`.  Exposing them as concrete
`noncomputable def`s (rather than as per-instance existentials) lets the resonant-row
assembly (M010.c) reuse a single mode-uniform `C_⋆ = echoScalarConst` across the
per-annulus reindex into `echo_core_bound`'s `∑_j ∑'_m` form.  The Region-N constant
carries the `exp`-beats-poly majorant `C₁` of `self_le_const_mul_exp_rpow`, exposed
here via a total `dite`-wrapped `Classical.choose` (`echoRegionNC1`); the value is
mode-independent and its defining bound is recovered by `echoRegionNC1_spec`. -/

/-- The `exp`-beats-poly majorant constant `C₁` (`self_le_const_mul_exp_rpow`) at rate
`c·λ_∞/(d·4·2ˢ)`, used by the Region-N poly-conversion.  Total via `dite`; the real
branch is selected whenever the rate and `s` are positive (`echoRegionNC1_spec`). -/
noncomputable def echoRegionNC1 {d : ℕ} (P : LDParameters d) (s c : ℝ) : ℝ :=
  if h : 0 < c * P.lamInf / (d : ℝ) / (4 * (2 : ℝ) ^ s) ∧ 0 < s then
    Classical.choose (GevreyScalarInequalities.self_le_const_mul_exp_rpow h.1 h.2)
  else 0

/-- Defining property of `echoRegionNC1`: it is positive and majorizes `r` by
`echoRegionNC1 · exp((c·λ_∞/(d·4·2ˢ))·rˢ)` for `r ≥ 1`. -/
theorem echoRegionNC1_spec {d : ℕ} (P : LDParameters d) (s c : ℝ)
    (hd : 0 < d) (hs : 0 < s) (hc : 0 < c) :
    0 < echoRegionNC1 P s c ∧
      ∀ r : ℝ, 1 ≤ r →
        r ≤ echoRegionNC1 P s c
          * Real.exp (c * P.lamInf / (d : ℝ) / (4 * (2 : ℝ) ^ s) * r ^ s) := by
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hβ : 0 < c * P.lamInf / (d : ℝ) / (4 * (2 : ℝ) ^ s) := by positivity
  have hcond : 0 < c * P.lamInf / (d : ℝ) / (4 * (2 : ℝ) ^ s) ∧ 0 < s := ⟨hβ, hs⟩
  unfold echoRegionNC1
  rw [dif_pos hcond]
  exact Classical.choose_spec (GevreyScalarInequalities.self_le_const_mul_exp_rpow hβ hs)

/-- Diagonal (`n = 0`) scalar echo constant `C_E0 = (100/99)·(2√d)²·echoConstD(c·λ_∞/d) s`. -/
noncomputable def echoE0Const {d : ℕ} (P : LDParameters d) (s c : ℝ) : ℝ :=
  (100 / 99) * (2 * Real.sqrt d) ^ 2 * echoConstD (c * P.lamInf / (d : ℝ)) s

theorem echoE0Const_nonneg {d : ℕ} (P : LDParameters d) (s c : ℝ) :
    0 ≤ echoE0Const P s c := by
  unfold echoE0Const
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (echoConstD_nonneg _ _)

/-- Region-N (echo-near) scalar echo constant
`C_N = (100/99)·(1/8)·(2√d)²·echoRegionNC1²`. -/
noncomputable def echoRegionNConst {d : ℕ} (P : LDParameters d) (s c : ℝ) : ℝ :=
  (100 / 99) * (1 / 8) * (2 * Real.sqrt d) ^ 2 * echoRegionNC1 P s c ^ 2

theorem echoRegionNConst_nonneg {d : ℕ} (P : LDParameters d) (s c : ℝ) :
    0 ≤ echoRegionNConst P s c := by
  unfold echoRegionNConst; positivity

/-- Region-M (echo-main) scalar echo constant
`C_M = (100/99)·Cpoly·c₂^(−α)·echoConstM(c·λ_∞/(2d)) s·(1/2)^(1−α)·(2√d)²`,
with `α = echoAlpha s P.a`, `Cpoly = α^α·e^{−α}`,
`c₂ = (P.a·P.delta/4)·(100/202)·((√2)^{P.a+1})⁻¹`. -/
noncomputable def echoRegionMConst {d : ℕ} (P : LDParameters d) (s c : ℝ) : ℝ :=
  (100 / 99)
    * (echoAlpha s P.a ^ echoAlpha s P.a * Real.exp (-echoAlpha s P.a))
    * ((P.a * P.delta / 4) * (100 / 202) * ((Real.sqrt 2) ^ (P.a + 1))⁻¹) ^ (-echoAlpha s P.a)
    * echoConstM (c * P.lamInf / (d : ℝ) / 2) s
    * (1 / 2 : ℝ) ^ (1 - echoAlpha s P.a)
    * (2 * Real.sqrt d) ^ 2

theorem echoRegionMConst_nonneg {d : ℕ} (P : LDParameters d) (s c : ℝ)
    (hα : 0 ≤ echoAlpha s P.a) : 0 ≤ echoRegionMConst P s c := by
  unfold echoRegionMConst
  have hc₂ : (0 : ℝ) < (P.a * P.delta / 4) * (100 / 202) * ((Real.sqrt 2) ^ (P.a + 1))⁻¹ :=
    mul_pos (mul_pos (div_pos (mul_pos P.ha_lo P.hdelta) (by norm_num)) (by norm_num))
      (inv_pos.mpr (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by norm_num)) _))
  have hCpoly : (0 : ℝ) ≤ echoAlpha s P.a ^ echoAlpha s P.a * Real.exp (-echoAlpha s P.a) :=
    mul_nonneg (Real.rpow_nonneg hα _) (Real.exp_pos _).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (by norm_num) hCpoly) (Real.rpow_nonneg hc₂.le _)) (echoConstM_nonneg _ _))
    (Real.rpow_nonneg (by norm_num) _)) (sq_nonneg _)

/-- The mode-uniform scalar echo constant `C_⋆ = C_E0 + C_N + C_M`. -/
noncomputable def echoScalarConst {d : ℕ} (P : LDParameters d) (s c : ℝ) : ℝ :=
  echoE0Const P s c + echoRegionNConst P s c + echoRegionMConst P s c

theorem echoScalarConst_nonneg {d : ℕ} (P : LDParameters d) (s c : ℝ)
    (hα : 0 ≤ echoAlpha s P.a) : 0 ≤ echoScalarConst P s c := by
  unfold echoScalarConst
  have h1 := echoE0Const_nonneg P s c
  have h2 := echoRegionNConst_nonneg P s c
  have h3 := echoRegionMConst_nonneg P s c hα
  linarith

/-! ### Case E0 (`n = 0`, diagonal active coordinate) — M007.b

The first of the three case bounds of the scalar echo estimate.  On the diagonal
`kj = ℓj` the difference mode `kj − ℓj = 0`, so the coordinate bracket collapses
to `⟨0, kj(t−τ)⟩ = √(1 + (kj(t−τ))²) ≥ |kj|(t−τ) = σ(t−τ)` (drift speed
`|kj| = σ`).  Dropping the gain `(P3)` and the amplitude cap `ratioAmp ≤ 100/99`,
the resonant integral is a scaled Region-D Gevrey integral: two affine changes of
variable (reflection `u = t − τ`, scaling `y = σ u`) turn
`∫_{[t/2,t]} (t−τ)·exp(−c'(σ(t−τ))ˢ) dτ` into `σ⁻²·∫_0^{σt/2} y·exp(−c'yˢ) dy`,
which enlarges (nonnegative integrand) to `σ⁻²·echoConstD c' s`.  Collecting
`(P2)` `σ⁻² ≤ (2√d)²κ⁻²` and `(P1)` `κ⁻² ≤ κ^{(1−s)α−2}` gives the uniform bound
with `C_E0 = (100/99)·(2√d)²·echoConstD c' s`.  (At `n = 0` the reduced-threshold
factor `exp(−c''·nˢ) = 1`, so it is absent from the E0 bound.) -/
theorem echo_bound_E0 (hd : 0 < d) (P : LDParameters d)
    {s a c t κ σ kj ℓj A ratioAmp : ℝ}
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha : 0 < a) (ha' : a < (3 * s - 1) / 2) (hc : 0 < c)
    (ht : 1 ≤ t) (hκ : 1 ≤ κ) (hσ : κ / (2 * Real.sqrt d) ≤ σ) (hσpos : 0 < σ)
    (hamp : 0 ≤ ratioAmp) (hratio : ratioAmp ≤ 100 / 99) (hA : κ * t ≤ A)
    (hℓj : |ℓj| = σ) (hkj : kj = ℓj) :
    ∫ τ in Set.Icc (t / 2) t, echoScalarG P s c t ratioAmp kj ℓj A τ
      ≤ (100 / 99) * (2 * Real.sqrt d) ^ 2 * echoConstD (c * P.lamInf / (d : ℝ)) s
          * κ ^ ((1 - s) * echoAlpha s a - 2) := by
  subst kj
  -- basic positivity facts
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set β : ℝ := c * P.lamInf / (d : ℝ) with hβdef
  have hβpos : 0 < β := by rw [hβdef]; positivity
  have hs0 : 0 < s := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hA0 : 0 ≤ A := le_trans (mul_nonneg hκpos.le ht0) hA
  have hσne : σ ≠ 0 := hσpos.ne'
  -- the drift profile `g` on `[0,∞)` and the reflected profile `F`
  set g : ℝ → ℝ := fun y => y * Real.exp (-β * y ^ s) with hg
  set F : ℝ → ℝ := fun u => u * Real.exp (-β * (σ * u) ^ s) with hF
  have hinner : Continuous (fun u : ℝ => (σ * u) ^ s) :=
    (continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr hs0.le)
  have hFcont : Continuous F := by
    simp only [hF]
    exact continuous_id.mul ((continuous_const.mul hinner).rexp)
  -- (Step I) pointwise bound on the resonant window: drop gain, cap amplitude,
  -- and use the diagonal coordinate lower bound `σ(t−τ) ≤ ⟨0, kj(t−τ)⟩`.
  have hpt : ∀ τ ∈ Set.Icc (t / 2) t,
      echoScalarG P s c t ratioAmp ℓj ℓj A τ ≤ (100 / 99) * F (t - τ) := by
    intro τ hτ
    obtain ⟨hτlo, hτhi⟩ := hτ
    have hτ0 : 0 ≤ τ := by linarith
    have htmτ : 0 ≤ t - τ := by linarith
    have hσ2 : σ ^ 2 = ℓj ^ 2 := by rw [← hℓj, sq_abs]
    have hcbge : σ * (t - τ) ≤ coordBracket (ℓj - ℓj) (ℓj * t - ℓj * τ) := by
      unfold coordBracket
      rw [← Real.sqrt_sq (mul_nonneg hσpos.le htmτ)]
      apply Real.sqrt_le_sqrt
      have harg : ℓj * t - ℓj * τ = ℓj * (t - τ) := by ring
      rw [harg]
      have hsq : (σ * (t - τ)) ^ 2 = (ℓj * (t - τ)) ^ 2 := by rw [mul_pow, mul_pow, hσ2]
      rw [hsq]
      nlinarith [sq_nonneg (ℓj - ℓj)]
    have hrpow : (σ * (t - τ)) ^ s ≤ coordBracket (ℓj - ℓj) (ℓj * t - ℓj * τ) ^ s :=
      Real.rpow_le_rpow (mul_nonneg hσpos.le htmτ) hcbge hs0.le
    have hexpdecay : Real.exp (-β * coordBracket (ℓj - ℓj) (ℓj * t - ℓj * τ) ^ s)
        ≤ Real.exp (-β * (σ * (t - τ)) ^ s) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hrpow hβpos.le)
    have hgain : Real.exp ((lam P t - lam P τ) * A ^ s) ≤ 1 :=
      gain_le_one P s t τ A ht hτ0 hτhi hA0
    simp only [echoScalarG]
    rw [← hβdef]
    simp only [hF]
    calc ratioAmp * (t - τ)
            * Real.exp (-β * coordBracket (ℓj - ℓj) (ℓj * t - ℓj * τ) ^ s)
            * Real.exp ((lam P t - lam P τ) * A ^ s)
        ≤ ratioAmp * (t - τ)
            * Real.exp (-β * coordBracket (ℓj - ℓj) (ℓj * t - ℓj * τ) ^ s) * 1 := by
          apply mul_le_mul_of_nonneg_left hgain
          exact mul_nonneg (mul_nonneg hamp htmτ) (Real.exp_pos _).le
      _ = ratioAmp
            * ((t - τ) * Real.exp (-β * coordBracket (ℓj - ℓj) (ℓj * t - ℓj * τ) ^ s)) := by
          ring
      _ ≤ ratioAmp * ((t - τ) * Real.exp (-β * (σ * (t - τ)) ^ s)) := by
          apply mul_le_mul_of_nonneg_left _ hamp
          exact mul_le_mul_of_nonneg_left hexpdecay htmτ
      _ ≤ 100 / 99 * ((t - τ) * Real.exp (-β * (σ * (t - τ)) ^ s)) := by
          apply mul_le_mul_of_nonneg_right hratio
          exact mul_nonneg htmτ (Real.exp_pos _).le
  -- (Step II) monotonicity of the set integral
  have hstep2 : ∫ τ in Set.Icc (t / 2) t, echoScalarG P s c t ratioAmp ℓj ℓj A τ
      ≤ ∫ τ in Set.Icc (t / 2) t, (100 / 99) * F (t - τ) := by
    refine setIntegral_mono_on (integrableOn_echoScalarG P s c t ratioAmp ℓj ℓj A) ?_
      measurableSet_Icc hpt
    exact (continuous_const.mul (hFcont.comp (continuous_const.sub continuous_id))).integrableOn_Icc
  -- (Step III) two affine changes of variable: `u = t − τ`, `y = σ u`
  have hCoV : ∫ τ in Set.Icc (t / 2) t, F (t - τ)
      = σ⁻¹ * σ⁻¹ * ∫ y in (0 : ℝ)..(σ * (t / 2)), g y := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : t / 2 ≤ t),
      intervalIntegral.integral_comp_sub_left F t, sub_self,
      show t - t / 2 = t / 2 from by ring]
    rw [show (∫ x in (0 : ℝ)..(t / 2), F x) = ∫ x in (0 : ℝ)..(t / 2), σ⁻¹ * g (σ * x) from
      intervalIntegral.integral_congr (fun x _ => by
        have hxeq : σ⁻¹ * (σ * x * Real.exp (-β * (σ * x) ^ s))
            = x * Real.exp (-β * (σ * x) ^ s) := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hσne, one_mul]
        simp only [hF, hg]
        exact hxeq.symm)]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left g hσne, mul_zero, smul_eq_mul, ← mul_assoc]
  -- (Step IV) enlarge `[0, σt/2]` to `[0,∞)` and identify `echoConstD`
  have hgint : IntegrableOn g (Set.Ici 0) := by
    rw [hg]; exact integrableOn_Ici_id_mul_exp_neg_rpow hβpos hs0
  have hJbound : ∫ y in (0 : ℝ)..(σ * (t / 2)), g y ≤ echoConstD β s := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ σ * (t / 2))]
    have hle : ∫ y in Set.Ioc (0 : ℝ) (σ * (t / 2)), g y ≤ ∫ y in Set.Ici (0 : ℝ), g y := by
      refine setIntegral_mono_set hgint ?_
        (Filter.EventuallySubset.of_subset (fun y hy => hy.1.le))
      exact (ae_restrict_iff' measurableSet_Ici).mpr
        (Filter.Eventually.of_forall
          (fun y hy => mul_nonneg (Set.mem_Ici.mp hy) (Real.exp_pos _).le))
    calc ∫ y in Set.Ioc (0 : ℝ) (σ * (t / 2)), g y
        ≤ ∫ y in Set.Ici (0 : ℝ), g y := hle
      _ = echoConstD β s := by simp only [echoConstD, hg]
  -- (Step V) collect the constants via `(P1)` and `(P2)`
  have hσinv2 : σ⁻¹ * σ⁻¹ = σ ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hσpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_two, mul_inv]
  have hCDnn : 0 ≤ echoConstD β s := echoConstD_nonneg β s
  have hcoefnn : 0 ≤ 100 / 99 * (2 * Real.sqrt d) ^ 2 * echoConstD β s :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCDnn
  have hfin : 100 / 99 * (σ⁻¹ * σ⁻¹ * echoConstD β s)
      ≤ 100 / 99 * (2 * Real.sqrt d) ^ 2 * echoConstD β s
          * κ ^ ((1 - s) * echoAlpha s a - 2) := by
    calc 100 / 99 * (σ⁻¹ * σ⁻¹ * echoConstD β s)
        = 100 / 99 * (σ ^ (-2 : ℝ) * echoConstD β s) := by rw [hσinv2]
      _ ≤ 100 / 99 * ((2 * Real.sqrt d) ^ 2 * κ ^ (-2 : ℝ) * echoConstD β s) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right (sigma_inv_sq_le hd hκ hσpos hσ) hCDnn
      _ = 100 / 99 * (2 * Real.sqrt d) ^ 2 * echoConstD β s * κ ^ (-2 : ℝ) := by ring
      _ ≤ 100 / 99 * (2 * Real.sqrt d) ^ 2 * echoConstD β s
            * κ ^ ((1 - s) * echoAlpha s a - 2) :=
          mul_le_mul_of_nonneg_left (echo_kappa_neg2_le hs1 ha ha' hκ) hcoefnn
  -- assembly
  calc ∫ τ in Set.Icc (t / 2) t, echoScalarG P s c t ratioAmp ℓj ℓj A τ
      ≤ ∫ τ in Set.Icc (t / 2) t, (100 / 99) * F (t - τ) := hstep2
    _ = 100 / 99 * ∫ τ in Set.Icc (t / 2) t, F (t - τ) := by
        rw [MeasureTheory.integral_const_mul]
    _ = 100 / 99 * (σ⁻¹ * σ⁻¹ * ∫ y in (0 : ℝ)..(σ * (t / 2)), g y) := by rw [hCoV]
    _ ≤ 100 / 99 * (σ⁻¹ * σ⁻¹ * echoConstD β s) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left hJbound
        exact mul_nonneg (inv_nonneg.mpr hσpos.le) (inv_nonneg.mpr hσpos.le)
    _ ≤ 100 / 99 * (2 * Real.sqrt d) ^ 2 * echoConstD β s
          * κ ^ ((1 - s) * echoAlpha s a - 2) := hfin

/-! ### Case Region N (`n ≥ 1`, echo-near, gain dropped, no threshold) — M007.c

The second case bound.  On the echo-*near* slice `RegionN` (drift length
`t − τ ≤ n t /(2σ)`, `n = |kj − ℓj| ≥ 1`) the resonant point `w(τ) = kj t − ℓj τ`
is bounded away from the origin: the reference value `w(t) = (kj − ℓj) t` has
`|w(t)| = n t`, and `|w(τ) − w(t)| = |ℓj|(t−τ) = σ(t−τ) ≤ n t / 2` on the slice, so
the scalar reverse triangle inequality gives `|w(τ)| ≥ n t / 2`, hence
`⟨kj−ℓj, w(τ)⟩ ≥ |w(τ)| ≥ n t / 2`.  Dropping the gain `(P3)` and the amplitude
cap, the exponential is a constant `exp(−c'(n t/2)ˢ)` and the residual integral of
the drift `t − τ` over the slice is `≤ (n t)²/(8σ²)` (enlarge the slice to
`[t − n t/(2σ), t]` and compute `∫ (t − τ) = ½ (n t/(2σ))²`).  The polynomial
`(n t)²` is absorbed into *half* the decay by `self_le_const_mul_exp_rpow` (rpow
decay, applied to `n t ≥ 1` and squared), leaving `exp(−(c'/2)(n t/2)ˢ)`; since
`t ≥ 1` and `s ≤ 1`, `(n t/2)ˢ ≥ ½ nˢ` upgrades this to `exp(−c'' nˢ)` with
`c'' = c'/4`.  Collecting `σ⁻² ≤ (2√d)²κ⁻²` `(P2)` yields the uniform bound with a
bare `κ⁻²` factor (M007.e upgrades it to `κ^{(1−s)α−2}` via `(P1)`).  No threshold
power is used, matching the source's flagged `Ξ` mishandling.  The constant is
existential (it carries the `self_le_const_mul_exp_rpow` majorant `C₁`), which is
honest: `C₁` is a definite finite value that M007.e sums into `C_⋆`. -/
theorem echo_bound_regionN (hd : 0 < d) (P : LDParameters d)
    {s a c t κ σ kj ℓj A ratioAmp n : ℝ}
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha : 0 < a) (ha' : a < (3 * s - 1) / 2) (hc : 0 < c)
    (ht : 1 ≤ t) (hκ : 1 ≤ κ) (hσ : κ / (2 * Real.sqrt d) ≤ σ) (hσpos : 0 < σ)
    (hamp : 0 ≤ ratioAmp) (hratio : ratioAmp ≤ 100 / 99) (hA : κ * t ≤ A)
    (hℓj : |ℓj| = σ) (hn1 : 1 ≤ n) (hn' : n = |kj - ℓj|) :
    ∫ τ in Set.Icc (t / 2) t ∩ RegionN t n σ, echoScalarG P s c t ratioAmp kj ℓj A τ
      ≤ echoRegionNConst P s c * κ ^ (-2 : ℝ)
        * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s) := by
  -- basic positivity facts
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set β : ℝ := c * P.lamInf / (d : ℝ) with hβdef
  have hβpos : 0 < β := by rw [hβdef]; positivity
  have hs0 : 0 < s := by linarith
  have ht0 : 0 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hA0 : 0 ≤ A := le_trans (mul_nonneg hκpos.le ht0) hA
  have hσne : σ ≠ 0 := hσpos.ne'
  have hnpos : 0 < n := by linarith
  have hnt1 : 1 ≤ n * t :=
    by nlinarith [mul_nonneg (show (0:ℝ) ≤ n - 1 by linarith) (show (0:ℝ) ≤ t - 1 by linarith)]
  have hnt0 : 0 ≤ n * t := by positivity
  have hc'' : c * P.lamInf / (4 * (d : ℝ)) = β / 4 := by rw [hβdef]; ring
  -- the exp-beats-poly majorant constant (rate `β/(4·2ˢ)`)
  obtain ⟨hC₁, hself⟩ := echoRegionNC1_spec P s c hd hs0 hc
  rw [← hβdef] at hself
  set C₁ : ℝ := echoRegionNC1 P s c with hC₁def
  show ∫ τ in Set.Icc (t / 2) t ∩ RegionN t n σ, echoScalarG P s c t ratioAmp kj ℓj A τ
      ≤ (100 / 99) * (1 / 8) * (2 * Real.sqrt d) ^ 2 * C₁ ^ 2 * κ ^ (-2 : ℝ)
        * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s)
  rw [hc'']
  set L : ℝ := n * t / (2 * σ) with hLdef
  have hL0 : 0 ≤ L := by rw [hLdef]; positivity
  have hSmeas : MeasurableSet (Set.Icc (t / 2) t ∩ RegionN t n σ) :=
    measurableSet_Icc.inter (measurableSet_RegionN t n σ)
  have hSsub : Set.Icc (t / 2) t ∩ RegionN t n σ ⊆ Set.Icc (t / 2) t := Set.inter_subset_left
  -- (Step I) pointwise bound: reverse triangle ⇒ coordBracket ≥ n t / 2, drop gain, cap amplitude.
  have hpt : ∀ τ ∈ Set.Icc (t / 2) t ∩ RegionN t n σ,
      echoScalarG P s c t ratioAmp kj ℓj A τ
        ≤ (100 / 99) * Real.exp (-β * (n * t / 2) ^ s) * (t - τ) := by
    intro τ hτ
    simp only [Set.mem_inter_iff, Set.mem_Icc, RegionN, Set.mem_setOf_eq] at hτ
    obtain ⟨⟨hτlo, hτhi⟩, hregN⟩ := hτ
    have hτ0 : 0 ≤ τ := by linarith
    have htmτ : 0 ≤ t - τ := by linarith
    -- `σ(t−τ) ≤ n t / 2` on the slice
    have hab : σ * (t - τ) ≤ n * t / 2 := by
      have h := mul_le_mul_of_nonneg_left hregN hσpos.le
      calc σ * (t - τ) ≤ σ * (n * t / (2 * σ)) := h
        _ = n * t / 2 := by field_simp
    -- `|w(τ) − w(t)| = σ(t−τ)` and `|w(t)| = n t`
    have habsdiff : |(kj * t - ℓj * t) - (kj * t - ℓj * τ)| = σ * (t - τ) := by
      have hdiff : (kj * t - ℓj * t) - (kj * t - ℓj * τ) = ℓj * (τ - t) := by ring
      rw [hdiff, abs_mul, hℓj, abs_of_nonpos (by linarith : τ - t ≤ 0)]; ring
    have habst : |kj * t - ℓj * t| = n * t := by
      have hfac : kj * t - ℓj * t = (kj - ℓj) * t := by ring
      rw [hfac, abs_mul, ← hn', abs_of_nonneg ht0]
    -- reverse triangle ⇒ `|w(τ)| ≥ n t / 2`
    have hrev : n * t / 2 ≤ |kj * t - ℓj * τ| := by
      have h := abs_sub_abs_le_abs_sub (kj * t - ℓj * t) (kj * t - ℓj * τ)
      rw [habst, habsdiff] at h
      linarith
    -- `coordBracket ≥ |w(τ)| ≥ n t / 2`
    have hcb_ge_abs : |kj * t - ℓj * τ| ≤ coordBracket (kj - ℓj) (kj * t - ℓj * τ) := by
      unfold coordBracket
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (kj - ℓj)]
    have hcb_ge : n * t / 2 ≤ coordBracket (kj - ℓj) (kj * t - ℓj * τ) :=
      le_trans hrev hcb_ge_abs
    have hrpow : (n * t / 2) ^ s ≤ coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s :=
      Real.rpow_le_rpow (by positivity) hcb_ge hs0.le
    have hexpdecay : Real.exp (-β * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s)
        ≤ Real.exp (-β * (n * t / 2) ^ s) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hrpow hβpos.le)
    have hgain : Real.exp ((lam P t - lam P τ) * A ^ s) ≤ 1 :=
      gain_le_one P s t τ A ht hτ0 hτhi hA0
    simp only [echoScalarG]
    rw [← hβdef]
    calc ratioAmp * (t - τ)
            * Real.exp (-β * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s)
            * Real.exp ((lam P t - lam P τ) * A ^ s)
        ≤ ratioAmp * (t - τ)
            * Real.exp (-β * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s) * 1 := by
          apply mul_le_mul_of_nonneg_left hgain
          exact mul_nonneg (mul_nonneg hamp htmτ) (Real.exp_pos _).le
      _ = ratioAmp
            * ((t - τ) * Real.exp (-β * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s)) := by
          ring
      _ ≤ ratioAmp * ((t - τ) * Real.exp (-β * (n * t / 2) ^ s)) := by
          apply mul_le_mul_of_nonneg_left _ hamp
          exact mul_le_mul_of_nonneg_left hexpdecay htmτ
      _ ≤ 100 / 99 * ((t - τ) * Real.exp (-β * (n * t / 2) ^ s)) := by
          apply mul_le_mul_of_nonneg_right hratio
          exact mul_nonneg htmτ (Real.exp_pos _).le
      _ = 100 / 99 * Real.exp (-β * (n * t / 2) ^ s) * (t - τ) := by ring
  -- (Step II) monotonicity of the set integral
  have hstep2 : ∫ τ in Set.Icc (t / 2) t ∩ RegionN t n σ, echoScalarG P s c t ratioAmp kj ℓj A τ
      ≤ ∫ τ in Set.Icc (t / 2) t ∩ RegionN t n σ,
          (100 / 99) * Real.exp (-β * (n * t / 2) ^ s) * (t - τ) := by
    refine setIntegral_mono_on ?_ ?_ hSmeas hpt
    · exact (integrableOn_echoScalarG P s c t ratioAmp kj ℓj A).mono_set hSsub
    · exact ((continuous_const.mul (continuous_const.sub continuous_id)).integrableOn_Icc).mono_set
        hSsub
  -- (Step III) drift-integral bound: enlarge the slice to `[t − L, t]` and compute
  have hInt : ∫ τ in Set.Icc (t / 2) t ∩ RegionN t n σ, (t - τ) ≤ L ^ 2 / 2 := by
    have hsub2 : Set.Icc (t / 2) t ∩ RegionN t n σ ⊆ Set.Icc (t - L) t := by
      intro τ hτ
      simp only [Set.mem_inter_iff, Set.mem_Icc, RegionN, Set.mem_setOf_eq] at hτ
      obtain ⟨⟨hτlo, hτhi⟩, hregN⟩ := hτ
      refine ⟨?_, hτhi⟩
      have : t - τ ≤ L := by rw [hLdef]; exact hregN
      linarith
    have hIntegrable : IntegrableOn (fun τ => t - τ) (Set.Icc (t - L) t) :=
      (continuous_const.sub continuous_id).integrableOn_Icc
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (t - L) t)] (fun τ => t - τ) :=
      (ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall (fun τ hτ => (by linarith [hτ.2] : (0 : ℝ) ≤ t - τ)))
    have hmono := setIntegral_mono_set hIntegrable hnonneg
      (Filter.EventuallySubset.of_subset hsub2)
    have hcompute : ∫ τ in Set.Icc (t - L) t, (t - τ) = L ^ 2 / 2 := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : t - L ≤ t),
        intervalIntegral.integral_sub intervalIntegrable_const
          intervalIntegral.intervalIntegrable_id,
        intervalIntegral.integral_const, integral_id]
      simp only [smul_eq_mul]; ring
    linarith [hmono, hcompute]
  -- (Step IV.a) exp-beats-poly: `(n t)²·e^{−c'(nt/2)ˢ} ≤ C₁²·e^{−(c'/2)(nt/2)ˢ}`
  have hpoly : (n * t) ^ 2 * Real.exp (-β * (n * t / 2) ^ s)
      ≤ C₁ ^ 2 * Real.exp (-(β / 2) * (n * t / 2) ^ s) := by
    have hyself : n * t ≤ C₁ * Real.exp ((β / (4 * (2 : ℝ) ^ s)) * (n * t) ^ s) :=
      hself (n * t) hnt1
    set ρ : ℝ := β / (4 * (2 : ℝ) ^ s) with hρ
    have h2s : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
    have hsq : (n * t) ^ 2 ≤ (C₁ * Real.exp (ρ * (n * t) ^ s)) ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self hnt0 hyself
    have hrhs : (C₁ * Real.exp (ρ * (n * t) ^ s)) ^ 2
        = C₁ ^ 2 * Real.exp (2 * ρ * (n * t) ^ s) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hys : (n * t) ^ s = (2 : ℝ) ^ s * (n * t / 2) ^ s := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
    have hcoef : 2 * ρ * (n * t) ^ s = (β / 2) * (n * t / 2) ^ s := by
      rw [hys, hρ]; field_simp; ring
    rw [hrhs, hcoef] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-β * (n * t / 2) ^ s)).le
    refine le_trans hmul (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  -- (Step IV.b) exp-reduction: `e^{−(c'/2)(nt/2)ˢ} ≤ e^{−(c'/4)nˢ}` (uses `t ≥ 1`, `s ≤ 1`)
  have hexpred : Real.exp (-(β / 2) * (n * t / 2) ^ s) ≤ Real.exp (-(β / 4) * n ^ s) := by
    have hkey : (β / 4) * n ^ s ≤ (β / 2) * (n * t / 2) ^ s := by
      have h1 : (n / 2) ^ s ≤ (n * t / 2) ^ s :=
        Real.rpow_le_rpow (by positivity)
          (by nlinarith [mul_nonneg hnpos.le (show (0:ℝ) ≤ t - 1 by linarith)]) hs0.le
      have h2 : (n / 2) ^ s = n ^ s * ((1 : ℝ) / 2) ^ s := by
        rw [← Real.mul_rpow hnpos.le (by norm_num)]; congr 1; ring
      have h3 : (1 : ℝ) / 2 ≤ ((1 : ℝ) / 2) ^ s := by
        calc (1 : ℝ) / 2 = ((1 : ℝ) / 2) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ ≤ ((1 : ℝ) / 2) ^ s := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs1
      have hns0 : 0 ≤ n ^ s := Real.rpow_nonneg hnpos.le s
      have hstep : n ^ s * (1 / 2) ≤ (n * t / 2) ^ s := by
        calc n ^ s * (1 / 2) ≤ n ^ s * ((1 : ℝ) / 2) ^ s :=
              mul_le_mul_of_nonneg_left h3 hns0
          _ = (n / 2) ^ s := h2.symm
          _ ≤ (n * t / 2) ^ s := h1
      calc (β / 4) * n ^ s = (β / 2) * (n ^ s * (1 / 2)) := by ring
        _ ≤ (β / 2) * (n * t / 2) ^ s :=
            mul_le_mul_of_nonneg_left hstep (by linarith)
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul]
    exact neg_le_neg hkey
  have hpe : (n * t) ^ 2 * Real.exp (-β * (n * t / 2) ^ s)
      ≤ C₁ ^ 2 * Real.exp (-(β / 4) * n ^ s) :=
    le_trans hpoly (mul_le_mul_of_nonneg_left hexpred (by positivity))
  -- (Step V) collect constants
  have hσinv2 : (1 : ℝ) / σ ^ 2 = σ ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hσpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have hLval : L ^ 2 / 2 = (n * t) ^ 2 / (8 * σ ^ 2) := by rw [hLdef]; field_simp; ring
  calc ∫ τ in Set.Icc (t / 2) t ∩ RegionN t n σ, echoScalarG P s c t ratioAmp kj ℓj A τ
      ≤ ∫ τ in Set.Icc (t / 2) t ∩ RegionN t n σ,
          (100 / 99) * Real.exp (-β * (n * t / 2) ^ s) * (t - τ) := hstep2
    _ = (100 / 99) * Real.exp (-β * (n * t / 2) ^ s)
          * ∫ τ in Set.Icc (t / 2) t ∩ RegionN t n σ, (t - τ) := by
        rw [MeasureTheory.integral_const_mul]
    _ ≤ (100 / 99) * Real.exp (-β * (n * t / 2) ^ s) * (L ^ 2 / 2) := by
        apply mul_le_mul_of_nonneg_left hInt; positivity
    _ = (100 / 99) * Real.exp (-β * (n * t / 2) ^ s) * ((n * t) ^ 2 / (8 * σ ^ 2)) := by
        rw [hLval]
    _ = (100 / 99) * (1 / 8) * (1 / σ ^ 2)
          * ((n * t) ^ 2 * Real.exp (-β * (n * t / 2) ^ s)) := by ring
    _ ≤ (100 / 99) * (1 / 8) * (1 / σ ^ 2)
          * (C₁ ^ 2 * Real.exp (-(β / 4) * n ^ s)) := by
        apply mul_le_mul_of_nonneg_left hpe; positivity
    _ = (100 / 99) * (1 / 8) * C₁ ^ 2 * (1 / σ ^ 2) * Real.exp (-(β / 4) * n ^ s) := by ring
    _ = (100 / 99) * (1 / 8) * C₁ ^ 2 * σ ^ (-2 : ℝ) * Real.exp (-(β / 4) * n ^ s) := by
        rw [hσinv2]
    _ ≤ (100 / 99) * (1 / 8) * C₁ ^ 2 * ((2 * Real.sqrt d) ^ 2 * κ ^ (-2 : ℝ))
          * Real.exp (-(β / 4) * n ^ s) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (sigma_inv_sq_le hd hκ hσpos hσ) (by positivity)
    _ = (100 / 99) * (1 / 8) * (2 * Real.sqrt d) ^ 2 * C₁ ^ 2 * κ ^ (-2 : ℝ)
          * Real.exp (-(β / 4) * n ^ s) := by ring

/-! ### Case Region M (`n ≥ 1`, echo-main) — M007.d support helpers

The highest-risk case bound.  Five reusable helpers isolate the delicate steps of
the source `E2` route (`lemma_008 §Hidden 1,2`):

* `jbr_le_sqrt2_mul` — the `⟨r⟩ ≤ √2·t` window bound (needs `t ≥ 1`, `r² ≤ t²`);
* `echo_X_lower_bound` — time-gap ⇒ `X ≥ c₂·v·κ^{s−1}·t^{s−1−a}` (pure real
  algebra, feeding `lam_sub_ge_timegap_quarter` and the two `√2` bounds);
* `echo_exp_neg_le_poly` — the poly-conversion consequence
  `e^{−X} ≤ (α^α e^{−α})·Xlb^{−α}` from the sup bound `rpow_mul_exp_neg_le`;
* `echo_rpow_neg_expand` / `echo_rpow_half_cancel` — the two `rpow` bookkeeping
  identities (reuse `echo_rpow_id_exponent`; do NOT re-derive the exponent algebra);
* `exp_neg_coordBracket_rpow_le_split` — the subadditivity split
  `e^{−β⟨a,b⟩ˢ} ≤ e^{−(β/2)|a|ˢ}·e^{−(β/2)|b|ˢ}`;
* `integral_comp_affine_even` — the affine change of variables `w = b − ℓ·τ` on
  the whole line for an even integrable profile (`|dw| = |ℓ| dτ`). -/

/-- **√2 window bound.**  For `1 ≤ t` and `r² ≤ t²`, the Japanese bracket
`⟨r⟩ = √(1+r²) ≤ √2·t`.  Applied to `⟨τ⟩` and `⟨t⟩` on `[t/2, t]`. -/
theorem jbr_le_sqrt2_mul {t r : ℝ} (ht : 1 ≤ t) (hr : r ^ 2 ≤ t ^ 2) :
    jbr r ≤ Real.sqrt 2 * t := by
  rw [jbr_real]
  rw [show Real.sqrt 2 * t = Real.sqrt (2 * t ^ 2) from by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]]
  apply Real.sqrt_le_sqrt
  nlinarith [hr, ht, sq_nonneg (t - 1)]

/-- **X lower bound (time-gap route, pure real algebra).**  From the I3 time-gap
`(Pa·Pd/4)·w/(Jτᵃ·Jt) ≤ λ(τ)−λ(t)`, the two `√2` window bounds `Jτ, Jt ≤ √2·t`,
`⟨k,kt⟩ ≥ (κt)` (as `(κt)ˢ ≤ Aˢ`) and `σ ≤ (202/100)κ`, the gain exponent
`X = (λ(τ)−λ(t))·Aˢ` is bounded below by `c₂·(σw)·κ^{s−1}·t^{s−1−a}`, with
`c₂ = (Pa·Pd/4)·(100/202)·(√2^{a+1})⁻¹` and `v = σw`. -/
theorem echo_X_lower_bound {s a t κ σ w A Jτ Jt Pa Pd lamdiff : ℝ}
    (hs0 : 0 < s) (ha : 0 < a) (ht : 1 ≤ t) (hκ : 1 ≤ κ) (hσpos : 0 < σ)
    (hσ' : σ ≤ (202 / 100) * κ) (hA : κ * t ≤ A)
    (hw : 0 < w) (hPa : 0 < Pa) (hPd : 0 < Pd)
    (hJτpos : 0 < Jτ) (hJtpos : 0 < Jt)
    (hJτ : Jτ ≤ Real.sqrt 2 * t) (hJt : Jt ≤ Real.sqrt 2 * t)
    (hG : (Pa * Pd / 4) * w / (Jτ ^ a * Jt) ≤ lamdiff) :
    (Pa * Pd / 4) * (100 / 202) * ((Real.sqrt 2) ^ (a + 1))⁻¹ * (σ * w)
        * κ ^ (s - 1) * t ^ (s - 1 - a)
      ≤ lamdiff * A ^ s := by
  have htpos : 0 < t := by linarith
  have hκpos : 0 < κ := by linarith
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnum : 0 ≤ (Pa * Pd / 4) * w := by positivity
  have hDpos : 0 < Jτ ^ a * Jt := by positivity
  have hG0 : 0 ≤ (Pa * Pd / 4) * w / (Jτ ^ a * Jt) := by positivity
  have hlam0 : 0 ≤ lamdiff := le_trans hG0 hG
  have hκt0 : 0 ≤ κ * t := by positivity
  have hAs : (κ * t) ^ s ≤ A ^ s := Real.rpow_le_rpow hκt0 hA hs0.le
  set Dub : ℝ := (Real.sqrt 2 * t) ^ a * (Real.sqrt 2 * t) with hDub
  have hDubpos : 0 < Dub := by rw [hDub]; positivity
  have hDle : Jτ ^ a * Jt ≤ Dub := by
    rw [hDub]
    exact mul_le_mul (Real.rpow_le_rpow hJτpos.le hJτ ha.le) hJt hJtpos.le (by positivity)
  have hDub_eq : Dub = (Real.sqrt 2) ^ (a + 1) * t ^ (a + 1) := by
    rw [hDub, Real.mul_rpow hs2.le htpos.le, Real.rpow_add hs2, Real.rpow_add htpos,
      Real.rpow_one, Real.rpow_one]; ring
  have hAsnn : 0 ≤ A ^ s := le_trans (Real.rpow_nonneg hκt0 s) hAs
  have step4 : (Pa * Pd / 4) * w / (Jτ ^ a * Jt) * A ^ s ≤ lamdiff * A ^ s :=
    mul_le_mul_of_nonneg_right hG hAsnn
  have step3 : (Pa * Pd / 4) * w / (Jτ ^ a * Jt) * (κ * t) ^ s
      ≤ (Pa * Pd / 4) * w / (Jτ ^ a * Jt) * A ^ s :=
    mul_le_mul_of_nonneg_left hAs hG0
  have step2 : (Pa * Pd / 4) * w / Dub * (κ * t) ^ s
      ≤ (Pa * Pd / 4) * w / (Jτ ^ a * Jt) * (κ * t) ^ s := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hκt0 s)
    exact div_le_div_of_nonneg_left hnum hDpos hDle
  have step1 : (Pa * Pd / 4) * (100 / 202) * ((Real.sqrt 2) ^ (a + 1))⁻¹ * (σ * w)
        * κ ^ (s - 1) * t ^ (s - 1 - a)
      ≤ (Pa * Pd / 4) * w / Dub * (κ * t) ^ s := by
    rw [show (Pa * Pd / 4) * w / Dub * (κ * t) ^ s
          = ((Pa * Pd / 4) * w * (κ * t) ^ s) / Dub from by ring,
        le_div_iff₀ hDubpos, hDub_eq, Real.mul_rpow hκpos.le htpos.le]
    have hS2 : (0:ℝ) < (Real.sqrt 2) ^ (a + 1) := Real.rpow_pos_of_pos hs2 _
    have Eκ : κ ^ s = κ ^ (s - 1) * κ := by
      rw [show κ ^ s = κ ^ (s - 1) * κ ^ (1:ℝ) from by rw [← Real.rpow_add hκpos]; ring_nf,
        Real.rpow_one]
    have Et : t ^ s = t ^ (s - 1 - a) * t ^ (a + 1) := by
      rw [← Real.rpow_add htpos]; ring_nf
    have hKa : 0 < κ ^ (s - 1) := Real.rpow_pos_of_pos hκpos _
    have hσk : (100 / 202 : ℝ) * σ ≤ κ := by linarith
    have lhs_eq : (Pa * Pd / 4) * (100 / 202) * ((Real.sqrt 2) ^ (a + 1))⁻¹ * (σ * w)
          * κ ^ (s - 1) * t ^ (s - 1 - a) * ((Real.sqrt 2) ^ (a + 1) * t ^ (a + 1))
        = (Pa * Pd / 4) * (100 / 202) * σ * w * κ ^ (s - 1) * (t ^ (s - 1 - a) * t ^ (a + 1)) := by
      have hS2ne : (Real.sqrt 2) ^ (a + 1) ≠ 0 := hS2.ne'
      field_simp
    rw [lhs_eq, ← Et, Eκ]
    have hbase : 0 ≤ (Pa * Pd / 4) * w * κ ^ (s - 1) * t ^ s := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hσk hbase, hKa, Real.rpow_pos_of_pos htpos s]
  calc (Pa * Pd / 4) * (100 / 202) * ((Real.sqrt 2) ^ (a + 1))⁻¹ * (σ * w)
          * κ ^ (s - 1) * t ^ (s - 1 - a)
      ≤ (Pa * Pd / 4) * w / Dub * (κ * t) ^ s := step1
    _ ≤ (Pa * Pd / 4) * w / (Jτ ^ a * Jt) * (κ * t) ^ s := step2
    _ ≤ (Pa * Pd / 4) * w / (Jτ ^ a * Jt) * A ^ s := step3
    _ ≤ lamdiff * A ^ s := step4

/-- **Poly-conversion consequence.**  From the sup bound `Xᵅ·e^{−X} ≤ αᵅ·e^{−α}`
(`rpow_mul_exp_neg_le`) and a positive lower bound `Xlb ≤ X`, the gain
`e^{−X} ≤ (αᵅ·e^{−α})·Xlb^{−α}` (`1−α < 0` handled by `rpow_le_rpow_of_nonpos`). -/
theorem echo_exp_neg_le_poly {X Xlb α : ℝ} (hXlb : 0 < Xlb) (hXlbX : Xlb ≤ X) (hα : 0 ≤ α)
    (hpoly : X ^ α * Real.exp (-X) ≤ α ^ α * Real.exp (-α)) :
    Real.exp (-X) ≤ (α ^ α * Real.exp (-α)) * Xlb ^ (-α) := by
  have hXpos : 0 < X := lt_of_lt_of_le hXlb hXlbX
  have hXα : 0 < X ^ α := Real.rpow_pos_of_pos hXpos _
  have h1 : Real.exp (-X) ≤ (α ^ α * Real.exp (-α)) * (X ^ α)⁻¹ := by
    rw [le_mul_inv_iff₀ hXα]
    calc Real.exp (-X) * X ^ α = X ^ α * Real.exp (-X) := by ring
      _ ≤ α ^ α * Real.exp (-α) := hpoly
  have h2 : (X ^ α)⁻¹ ≤ Xlb ^ (-α) := by
    rw [← Real.rpow_neg hXpos.le]
    exact Real.rpow_le_rpow_of_nonpos hXlb hXlbX (by linarith)
  calc Real.exp (-X) ≤ (α ^ α * Real.exp (-α)) * (X ^ α)⁻¹ := h1
    _ ≤ (α ^ α * Real.exp (-α)) * Xlb ^ (-α) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **`rpow` expansion of `Xlb^{−α}`.**  `(c·v·κ^{s−1}·t^{s−1−a})^{−α}
= c^{−α}·v^{−α}·κ^{(1−s)α}·t^{(1+a−s)α}` (`c, v, κ, t > 0`). -/
theorem echo_rpow_neg_expand {c v κ t s a α : ℝ} (hc : 0 < c) (hv : 0 < v) (hκ : 0 < κ)
    (ht : 0 < t) :
    (c * v * κ ^ (s - 1) * t ^ (s - 1 - a)) ^ (-α)
      = c ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * t ^ ((1 + a - s) * α) := by
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hκ.le _),
      Real.mul_rpow hc.le hv.le,
      ← Real.rpow_mul hκ.le, ← Real.rpow_mul ht.le]
  congr 2 <;> ring

/-- **`rpow` half-cancellation.**  `t^{α−1}·(n·t/2)^{1−α} = (1/2)^{1−α}·n^{1−α}`
for `t, n > 0` (the `t`-powers cancel; the `1/2` and `n` factor out). -/
theorem echo_rpow_half_cancel {t n α : ℝ} (ht : 0 < t) (hn : 0 < n) :
    t ^ (α - 1) * (n * t / 2) ^ (1 - α) = (1 / 2 : ℝ) ^ (1 - α) * n ^ (1 - α) := by
  have hstep : t ^ (α - 1) * (n * t) ^ (1 - α) = n ^ (1 - α) := by
    have hexp : (α - 1) + (1 - α) = 0 := by ring
    rw [Real.mul_rpow hn.le ht.le, ← mul_assoc,
      mul_comm (t ^ (α - 1)) (n ^ (1 - α)), mul_assoc, ← Real.rpow_add ht, hexp,
      Real.rpow_zero, mul_one]
  rw [show (n * t / 2 : ℝ) = (1 / 2) * (n * t) by ring,
      Real.mul_rpow (by norm_num) (by positivity)]
  rw [show t ^ (α - 1) * ((1 / 2 : ℝ) ^ (1 - α) * (n * t) ^ (1 - α))
        = (1 / 2 : ℝ) ^ (1 - α) * (t ^ (α - 1) * (n * t) ^ (1 - α)) by ring, hstep]

/-- **Coordinate-bracket subadditivity split.**  For `0 ≤ β`, `0 ≤ s`,
`e^{−β·⟨a,b⟩ˢ} ≤ e^{−(β/2)|a|ˢ}·e^{−(β/2)|b|ˢ}` (both `|a|, |b| ≤ ⟨a,b⟩`). -/
theorem exp_neg_coordBracket_rpow_le_split {β s a b : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    Real.exp (-β * coordBracket a b ^ s)
      ≤ Real.exp (-(β / 2) * |a| ^ s) * Real.exp (-(β / 2) * |b| ^ s) := by
  have hCB0 : 0 ≤ coordBracket a b := coordBracket_nonneg a b
  have haCB : |a| ≤ coordBracket a b := by
    unfold coordBracket
    rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg b]
  have hbCB : |b| ≤ coordBracket a b := by
    unfold coordBracket
    rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg a]
  have h1 : |a| ^ s ≤ coordBracket a b ^ s := Real.rpow_le_rpow (abs_nonneg _) haCB hs
  have h2 : |b| ^ s ≤ coordBracket a b ^ s := Real.rpow_le_rpow (abs_nonneg _) hbCB hs
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [h1, h2]

/-- **Affine change of variables on the whole line for an even profile.**  For
`ℓ ≠ 0` and an even integrable `F0`, `τ ↦ F0 (b − ℓτ)` is integrable and
`∫ F0 (b − ℓτ) dτ = |ℓ|⁻¹ ∫ F0`.  (`|dw| = |ℓ| dτ`, `w = b − ℓτ`.) -/
theorem integral_comp_affine_even {b ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (F0 : ℝ → ℝ) (hF0int : Integrable F0) (hF0even : ∀ w : ℝ, F0 (-w) = F0 w) :
    Integrable (fun τ : ℝ => F0 (b - ℓ * τ)) ∧
      (∫ τ : ℝ, F0 (b - ℓ * τ)) = |ℓ|⁻¹ * ∫ w : ℝ, F0 w := by
  set H : ℝ → ℝ := fun u => F0 (u - b) with hHdef
  have hEq : (fun τ : ℝ => F0 (b - ℓ * τ)) = (fun τ : ℝ => H (ℓ * τ)) := by
    funext τ
    simp only [hHdef]
    rw [show ℓ * τ - b = -(b - ℓ * τ) by ring, hF0even]
  have hHint : Integrable H := hF0int.comp_sub_right b
  refine ⟨?_, ?_⟩
  · rw [hEq]; exact (integrable_comp_mul_left_iff H hℓ).mpr hHint
  · rw [hEq, Measure.integral_comp_mul_left H ℓ]
    show |ℓ⁻¹| • (∫ u : ℝ, F0 (u - b)) = |ℓ|⁻¹ * ∫ w : ℝ, F0 w
    rw [integral_sub_right_eq_self F0 b, smul_eq_mul, abs_inv]

/-! ### Case Region M (`n ≥ 1`, echo-main) — M007.d

The third and highest-risk case bound.  On the echo-*main* slice `RegionM`
(drift length `t − τ > n t/(2σ)`, `n = |kj − ℓj| ≥ 1`) the gain is NOT dropped:
it carries the entire regularity threshold.  Route (source `E2`):

1. **time-gap → `X`:** with `v := σ(t−τ)`, `X = (λ(τ)−λ(t))·Aˢ ≥ c₂·v·κ^{s−1}·t^{s−1−a}`
   (`echo_X_lower_bound`; needs `⟨τ⟩,⟨t⟩ ≤ √2·t`, `σ ≤ (202/100)κ`, `A ≥ κt`);
2. **poly conversion:** `e^{−X} ≤ (αᵅe^{−α})·c₂^{−α}·v^{−α}·κ^{(1−s)α}·t^{α−1}`
   (`echo_exp_neg_le_poly` + `echo_rpow_neg_expand` + `echo_rpow_id_exponent`, `α := 1/(s−a)`);
3. **subadditivity + ordering pitfall:** `⟨kj−ℓj, w⟩ˢ` splits off `e^{−(β/2)nˢ}` and
   `e^{−(β/2)|w|ˢ}`; **`v^{1−α} ≤ (n t/2)^{1−α}` is capped POINTWISE on `{v > n t/2}`
   BEFORE the `w`-integral is enlarged to `ℝ`** (`1−α < 0`), then one affine change of
   variables `w = kj t − ℓj τ` (`integral_comp_affine_even`, `|dw| = σ dτ`);
4. **collect:** `t^{α−1}(n t/2)^{1−α} = (1/2)^{1−α} n^{1−α}` (`echo_rpow_half_cancel`),
   `σ^{−2} ≤ (2√d)²κ^{−2}` (P2), `n^{1−α} ≤ 1`, `e^{−(β/2)nˢ} ≤ e^{−(β/4)nˢ}`.

**Interface note (for M007.e):** this bound needs `hσ' : σ ≤ (202/100)κ` (in the
pinned `scalar_echo_bound` surface) and `haP : a = P.a` — the poly-conversion `a`
must equal the Gevrey-radius exponent `P.a` of the time-gap, forced by the
`t`-exponent cancellation `(1+a−s)α = α−1`.  `C_M` is existential (carries the
poly-conversion constant `αᵅe^{−α}` and `echoConstM (β/2) s`); a definite finite
value `M007.e` sums into `C_⋆`. -/
theorem echo_bound_regionM (hd : 0 < d) (P : LDParameters d)
    {s a c t κ σ kj ℓj A ratioAmp n : ℝ}
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha : 0 < a) (ha' : a < (3 * s - 1) / 2) (hc : 0 < c)
    (ht : 1 ≤ t) (hκ : 1 ≤ κ) (hσ : κ / (2 * Real.sqrt d) ≤ σ) (hσpos : 0 < σ)
    (hσ' : σ ≤ (202 / 100) * κ)
    (hamp : 0 ≤ ratioAmp) (hratio : ratioAmp ≤ 100 / 99) (hA : κ * t ≤ A)
    (hℓj : |ℓj| = σ) (hn1 : 1 ≤ n) (hn' : n = |kj - ℓj|) (haP : a = P.a) :
    ∫ τ in Set.Icc (t / 2) t ∩ RegionM t n σ, echoScalarG P s c t ratioAmp kj ℓj A τ
      ≤ echoRegionMConst P s c * κ ^ ((1 - s) * echoAlpha s a - 2)
          * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s) := by
  subst haP
  -- basic positivity facts
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set β : ℝ := c * P.lamInf / (d : ℝ) with hβdef
  have hβpos : 0 < β := by rw [hβdef]; positivity
  have hs0 : 0 < s := by linarith
  have ht0 : 0 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hA0 : 0 ≤ A := le_trans (mul_nonneg hκpos.le ht0) hA
  have hσne : σ ≠ 0 := hσpos.ne'
  have hnpos : 0 < n := by linarith
  have hℓjne : ℓj ≠ 0 := by
    intro h; rw [h, abs_zero] at hℓj; exact hσpos.ne' hℓj.symm
  set α : ℝ := echoAlpha s P.a with hαdef
  have hα1 : 1 < α := by rw [hαdef]; exact one_lt_echoAlpha ha hs1 ha'
  have hαpos : 0 < α := lt_trans zero_lt_one hα1
  have h1α : 1 - α ≤ 0 := by linarith
  have hidexp : (1 + P.a - s) * α = α - 1 := by rw [hαdef]; exact echo_rpow_id_exponent hs1 ha'
  -- the time-gap constant c₂ and the poly-conversion constant Cpoly
  set c₂ : ℝ := (P.a * P.delta / 4) * (100 / 202) * ((Real.sqrt 2) ^ (P.a + 1))⁻¹ with hc₂def
  have hc₂pos : 0 < c₂ := by
    rw [hc₂def]
    exact mul_pos (mul_pos (div_pos (mul_pos P.ha_lo P.hdelta) (by norm_num)) (by norm_num))
      (inv_pos.mpr (Real.rpow_pos_of_pos hs2pos _))
  set Cpoly : ℝ := α ^ α * Real.exp (-α) with hCpolydef
  have hCpoly_nonneg : 0 ≤ Cpoly := by
    rw [hCpolydef]; exact mul_nonneg (Real.rpow_nonneg hαpos.le _) (Real.exp_pos _).le
  -- the τ-independent majorant constant
  set K₀ : ℝ := (100 / 99) * Cpoly * c₂ ^ (-α) * κ ^ ((1 - s) * α) * t ^ (α - 1)
      * σ⁻¹ * (n * t / 2) ^ (1 - α) * Real.exp (-(β / 2) * n ^ s) with hK₀def
  have hc₂α_nn : (0 : ℝ) ≤ c₂ ^ (-α) := Real.rpow_nonneg hc₂pos.le _
  have hκα_nn : (0 : ℝ) ≤ κ ^ ((1 - s) * α) := Real.rpow_nonneg hκpos.le _
  have htα_nn : (0 : ℝ) ≤ t ^ (α - 1) := Real.rpow_nonneg htpos.le _
  have hK₀_nonneg : 0 ≤ K₀ := by
    rw [hK₀def]
    have h4 : (0 : ℝ) ≤ (n * t / 2) ^ (1 - α) := Real.rpow_nonneg (by positivity) _
    have hσinv : (0 : ℝ) ≤ σ⁻¹ := inv_nonneg.mpr hσpos.le
    have := (Real.exp_pos (-(β / 2) * n ^ s)).le
    positivity
  -- ==== pointwise bound on the RegionM slice ====
  have hpt : ∀ τ ∈ Set.Icc (t / 2) t ∩ RegionM t n σ,
      echoScalarG P s c t ratioAmp kj ℓj A τ
        ≤ K₀ * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) := by
    intro τ hτ
    simp only [Set.mem_inter_iff, Set.mem_Icc, RegionM, Set.mem_setOf_eq] at hτ
    obtain ⟨⟨hτlo, hτhi⟩, hregM⟩ := hτ
    have hτ0 : 0 ≤ τ := by linarith
    have htmτpos : 0 < t - τ := by
      have h0 : 0 < n * t / (2 * σ) := by positivity
      linarith
    set v : ℝ := σ * (t - τ) with hvdef
    have hvpos : 0 < v := by rw [hvdef]; exact mul_pos hσpos htmτpos
    have hregM' : n * t < 2 * (σ * (t - τ)) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * σ)] at hregM
      have he : (t - τ) * (2 * σ) = 2 * (σ * (t - τ)) := by ring
      linarith only [hregM, he]
    have hvgt : n * t / 2 < v := by rw [hvdef]; linarith only [hregM']
    -- √2 window bounds
    have htmτ0 : (0 : ℝ) ≤ t - τ := by linarith
    have htpτ0 : (0 : ℝ) ≤ t + τ := by linarith
    have hsqle : τ ^ 2 ≤ t ^ 2 := by
      have hprod := mul_nonneg htmτ0 htpτ0
      have he : (t - τ) * (t + τ) = t ^ 2 - τ ^ 2 := by ring
      linarith only [hprod, he]
    have hJτ : jbr τ ≤ Real.sqrt 2 * t := jbr_le_sqrt2_mul ht hsqle
    have hJt : jbr t ≤ Real.sqrt 2 * t := jbr_le_sqrt2_mul ht (le_refl _)
    -- X lower bound
    have hgapraw := lam_sub_ge_timegap_quarter P ht hτ0 hτhi
    have hXge0 := echo_X_lower_bound hs0 ha ht hκ hσpos hσ' hA htmτpos P.ha_lo P.hdelta
      (jbr_pos τ) (jbr_pos t) hJτ hJt hgapraw
    set X : ℝ := (lam P τ - lam P t) * A ^ s with hXdef
    set Xlb : ℝ := c₂ * v * κ ^ (s - 1) * t ^ (s - 1 - P.a) with hXlbdef
    have hXlb_eq : Xlb = (P.a * P.delta / 4) * (100 / 202) * ((Real.sqrt 2) ^ (P.a + 1))⁻¹
        * (σ * (t - τ)) * κ ^ (s - 1) * t ^ (s - 1 - P.a) := by
      rw [hXlbdef, hc₂def, hvdef]
    have hXlbpos : 0 < Xlb := by
      rw [hXlbdef]
      exact mul_pos (mul_pos (mul_pos hc₂pos hvpos) (Real.rpow_pos_of_pos hκpos _))
        (Real.rpow_pos_of_pos htpos _)
    have hXge : Xlb ≤ X := by rw [hXlb_eq, hXdef]; exact hXge0
    have hpoly : X ^ α * Real.exp (-X) ≤ α ^ α * Real.exp (-α) :=
      rpow_mul_exp_neg_le hαpos.le (lt_of_lt_of_le hXlbpos hXge)
    have hexpX : Real.exp (-X) ≤ Cpoly * Xlb ^ (-α) := by
      rw [hCpolydef]; exact echo_exp_neg_le_poly hXlbpos hXge hαpos.le hpoly
    have hXlbexp : Xlb ^ (-α) = c₂ ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * t ^ (α - 1) := by
      rw [hXlbdef, echo_rpow_neg_expand hc₂pos hvpos hκpos htpos, hidexp]
    have hgainEq : (lam P t - lam P τ) * A ^ s = -X := by rw [hXdef]; ring
    have hgain : Real.exp ((lam P t - lam P τ) * A ^ s)
        ≤ Cpoly * c₂ ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * t ^ (α - 1) := by
      rw [hgainEq]
      calc Real.exp (-X) ≤ Cpoly * Xlb ^ (-α) := hexpX
        _ = Cpoly * c₂ ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * t ^ (α - 1) := by
            rw [hXlbexp]; ring
    have hG_nonneg : 0 ≤ Cpoly * c₂ ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * t ^ (α - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCpoly_nonneg hc₂α_nn)
        (Real.rpow_nonneg hvpos.le _)) hκα_nn) htα_nn
    -- coordBracket split (rate β/2 each), with |kj - ℓj| = n
    have hsplit := exp_neg_coordBracket_rpow_le_split (β := β) (s := s)
      (a := kj - ℓj) (b := kj * t - ℓj * τ) hβpos.le hs0.le
    rw [← hn'] at hsplit
    have hsplit_nonneg : (0 : ℝ) ≤ Real.exp (-(β / 2) * n ^ s)
        * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) :=
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    -- the ordering-critical v cap (pointwise, on {v > n t/2})
    have hvcap : v ^ (1 - α) ≤ (n * t / 2) ^ (1 - α) :=
      Real.rpow_le_rpow_of_nonpos (div_pos (mul_pos hnpos htpos) (by norm_num)) hvgt.le h1α
    have htv : t - τ = σ⁻¹ * v := by
      rw [hvdef, ← mul_assoc, inv_mul_cancel₀ hσne, one_mul]
    have hvpow : v ^ (1 - α) = v * v ^ (-α) := by
      rw [show (1 : ℝ) - α = 1 + (-α) from by ring, Real.rpow_add hvpos, Real.rpow_one]
    have hKbar_nonneg : (0 : ℝ) ≤ (100 / 99) * Cpoly * c₂ ^ (-α) * κ ^ ((1 - s) * α)
        * t ^ (α - 1) * σ⁻¹ * Real.exp (-(β / 2) * n ^ s) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (by norm_num) hCpoly_nonneg) hc₂α_nn) hκα_nn) htα_nn) (inv_nonneg.mpr hσpos.le))
        (Real.exp_pos _).le
    simp only [echoScalarG]
    rw [← hβdef]
    calc ratioAmp * (t - τ) * Real.exp (-β * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s)
            * Real.exp ((lam P t - lam P τ) * A ^ s)
        ≤ ratioAmp * (t - τ) * Real.exp (-β * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s)
            * (Cpoly * c₂ ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * t ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hgain
            (mul_nonneg (mul_nonneg hamp htmτpos.le) (Real.exp_pos _).le)
      _ ≤ ratioAmp * (t - τ)
            * (Real.exp (-(β / 2) * n ^ s) * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s))
            * (Cpoly * c₂ ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * t ^ (α - 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsplit (mul_nonneg hamp htmτpos.le)) hG_nonneg
      _ ≤ (100 / 99) * (t - τ)
            * (Real.exp (-(β / 2) * n ^ s) * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s))
            * (Cpoly * c₂ ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * t ^ (α - 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hratio htmτpos.le) hsplit_nonneg) hG_nonneg
      _ = ((100 / 99) * Cpoly * c₂ ^ (-α) * κ ^ ((1 - s) * α) * t ^ (α - 1) * σ⁻¹
            * Real.exp (-(β / 2) * n ^ s)) * v ^ (1 - α)
            * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) := by
          rw [htv, hvpow]; ring
      _ ≤ ((100 / 99) * Cpoly * c₂ ^ (-α) * κ ^ ((1 - s) * α) * t ^ (α - 1) * σ⁻¹
            * Real.exp (-(β / 2) * n ^ s)) * (n * t / 2) ^ (1 - α)
            * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvcap hKbar_nonneg)
            (Real.exp_pos _).le
      _ = K₀ * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) := by rw [hK₀def]; ring
  -- ==== integral assembly ====
  have hSmeas : MeasurableSet (Set.Icc (t / 2) t ∩ RegionM t n σ) :=
    measurableSet_Icc.inter (measurableSet_RegionM t n σ)
  have hSsub : Set.Icc (t / 2) t ∩ RegionM t n σ ⊆ Set.Icc (t / 2) t := Set.inter_subset_left
  set F0 : ℝ → ℝ := fun w => Real.exp (-(β / 2) * |w| ^ s) with hF0def
  have hF0int : Integrable F0 := by
    rw [hF0def]; exact integrable_exp_neg_rpow_abs (half_pos hβpos) hs0
  have hF0even : ∀ w, F0 (-w) = F0 w := by intro w; simp only [hF0def, abs_neg]
  obtain ⟨hAffInt, hAffEq⟩ := integral_comp_affine_even hℓjne F0 hF0int hF0even
  have hAffInt' : Integrable (fun τ : ℝ => Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s)) := by
    have := hAffInt; simp only [hF0def] at this; exact this
  have hgcont : Continuous (fun τ : ℝ => Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s)) := by
    have h1 : Continuous (fun τ : ℝ => |kj * t - ℓj * τ|) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).abs
    exact (continuous_const.mul (h1.rpow_const (fun τ => Or.inr hs0.le))).rexp
  have hmaj_int : IntegrableOn (fun τ => K₀ * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s))
      (Set.Icc (t / 2) t ∩ RegionM t n σ) :=
    ((hgcont.integrableOn_Icc).mono_set hSsub).const_mul K₀
  have hmono : ∫ τ in Set.Icc (t / 2) t ∩ RegionM t n σ, echoScalarG P s c t ratioAmp kj ℓj A τ
      ≤ ∫ τ in Set.Icc (t / 2) t ∩ RegionM t n σ,
          K₀ * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) :=
    setIntegral_mono_on ((integrableOn_echoScalarG P s c t ratioAmp kj ℓj A).mono_set hSsub)
      hmaj_int hSmeas hpt
  have henlarge : ∫ τ in Set.Icc (t / 2) t ∩ RegionM t n σ,
        Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s)
      ≤ ∫ τ : ℝ, Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) := by
    have hIntUniv : IntegrableOn (fun τ : ℝ => Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s))
        Set.univ := by rw [integrableOn_univ]; exact hAffInt'
    have hle := setIntegral_mono_set hIntUniv
      ((ae_restrict_iff' MeasurableSet.univ).mpr
        (Filter.Eventually.of_forall (fun τ _ => (Real.exp_pos _).le)))
      (Filter.EventuallySubset.of_subset (Set.subset_univ (Set.Icc (t / 2) t ∩ RegionM t n σ)))
    rwa [setIntegral_univ] at hle
  have hEM : (∫ w : ℝ, Real.exp (-(β / 2) * |w| ^ s)) = echoConstM (β / 2) s := rfl
  have hCoVval : (∫ τ : ℝ, Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s))
      = σ⁻¹ * echoConstM (β / 2) s := by
    have h := hAffEq; simp only [hF0def] at h; rw [h, hℓj, hEM]
  -- final constant collection
  have hσinv2 : σ⁻¹ * σ⁻¹ = σ ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hσpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_two, mul_inv]
  have hDcap : t ^ (α - 1) * (n * t / 2) ^ (1 - α) = (1 / 2 : ℝ) ^ (1 - α) * n ^ (1 - α) :=
    echo_rpow_half_cancel htpos hnpos
  have hn1α : n ^ (1 - α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 h1α
  have hσ2le : σ ^ (-2 : ℝ) ≤ (2 * Real.sqrt d) ^ 2 * κ ^ (-2 : ℝ) :=
    sigma_inv_sq_le hd hκ hσpos hσ
  have hexpred : Real.exp (-(β / 2) * n ^ s) ≤ Real.exp (-(β / 4) * n ^ s) := by
    apply Real.exp_le_exp.mpr
    have : (β / 4) * n ^ s ≤ (β / 2) * n ^ s :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hnpos.le s)
    linarith
  have hκcomb : κ ^ ((1 - s) * α) * κ ^ (-2 : ℝ) = κ ^ ((1 - s) * α - 2) := by
    rw [← Real.rpow_add hκpos]; congr 1
  have hc4 : c * P.lamInf / (4 * (d : ℝ)) = β / 4 := by rw [hβdef]; ring
  -- the core three-factor bound
  have hcore : n ^ (1 - α) * σ ^ (-2 : ℝ) * Real.exp (-(β / 2) * n ^ s)
      ≤ 1 * ((2 * Real.sqrt d) ^ 2 * κ ^ (-2 : ℝ)) * Real.exp (-(β / 4) * n ^ s) :=
    mul_le_mul (mul_le_mul hn1α hσ2le (Real.rpow_nonneg hσpos.le _) (by norm_num))
      hexpred (Real.exp_pos _).le (by positivity)
  have hMeq : (100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s * (1 / 2 : ℝ) ^ (1 - α)
      * (2 * Real.sqrt d) ^ 2 = echoRegionMConst P s c := by
    unfold echoRegionMConst
    rw [hCpolydef, hc₂def, hβdef, hαdef]
  rw [← hMeq]
  · rw [hc4]
    have hPrefix_nonneg : 0 ≤ (100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s
        * κ ^ ((1 - s) * α) * (1 / 2 : ℝ) ^ (1 - α) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCpoly_nonneg)
        hc₂α_nn) (echoConstM_nonneg (β / 2) s)) hκα_nn) (Real.rpow_nonneg (by norm_num) _)
    calc ∫ τ in Set.Icc (t / 2) t ∩ RegionM t n σ, echoScalarG P s c t ratioAmp kj ℓj A τ
        ≤ ∫ τ in Set.Icc (t / 2) t ∩ RegionM t n σ,
            K₀ * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) := hmono
      _ = K₀ * ∫ τ in Set.Icc (t / 2) t ∩ RegionM t n σ,
            Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) := by
          rw [MeasureTheory.integral_const_mul]
      _ ≤ K₀ * ∫ τ : ℝ, Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) :=
          mul_le_mul_of_nonneg_left henlarge hK₀_nonneg
      _ = K₀ * (σ⁻¹ * echoConstM (β / 2) s) := by rw [hCoVval]
      _ = ((100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s) * κ ^ ((1 - s) * α)
            * ((1 / 2 : ℝ) ^ (1 - α) * n ^ (1 - α)) * σ ^ (-2 : ℝ)
            * Real.exp (-(β / 2) * n ^ s) := by
          rw [hK₀def, show (100 / 99) * Cpoly * c₂ ^ (-α) * κ ^ ((1 - s) * α) * t ^ (α - 1)
                * σ⁻¹ * (n * t / 2) ^ (1 - α) * Real.exp (-(β / 2) * n ^ s)
                * (σ⁻¹ * echoConstM (β / 2) s)
              = ((100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s) * κ ^ ((1 - s) * α)
                * (t ^ (α - 1) * (n * t / 2) ^ (1 - α)) * (σ⁻¹ * σ⁻¹)
                * Real.exp (-(β / 2) * n ^ s) from by ring, hDcap, hσinv2]
      _ = ((100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s * κ ^ ((1 - s) * α)
            * (1 / 2 : ℝ) ^ (1 - α))
            * (n ^ (1 - α) * σ ^ (-2 : ℝ) * Real.exp (-(β / 2) * n ^ s)) := by ring
      _ ≤ ((100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s * κ ^ ((1 - s) * α)
            * (1 / 2 : ℝ) ^ (1 - α))
            * (1 * ((2 * Real.sqrt d) ^ 2 * κ ^ (-2 : ℝ)) * Real.exp (-(β / 4) * n ^ s)) :=
          mul_le_mul_of_nonneg_left hcore hPrefix_nonneg
      _ = (100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s * (1 / 2 : ℝ) ^ (1 - α)
            * (2 * Real.sqrt d) ^ 2 * κ ^ ((1 - s) * α - 2) * Real.exp (-(β / 4) * n ^ s) := by
          rw [show ((100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s * κ ^ ((1 - s) * α)
                * (1 / 2 : ℝ) ^ (1 - α))
                * (1 * ((2 * Real.sqrt d) ^ 2 * κ ^ (-2 : ℝ)) * Real.exp (-(β / 4) * n ^ s))
              = (100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s * (1 / 2 : ℝ) ^ (1 - α)
                * (2 * Real.sqrt d) ^ 2 * (κ ^ ((1 - s) * α) * κ ^ (-2 : ℝ))
                * Real.exp (-(β / 4) * n ^ s) from by ring, hκcomb]

/-! ### Combine E0 / Region N / Region M → the scalar echo bound (M007.e)

The three case bounds `echo_bound_E0` (`n = 0`), `echo_bound_regionN` (echo-near,
`n ≥ 1`) and `echo_bound_regionM` (echo-main, `n ≥ 1`) assemble into the single
`scalar_echo_bound` crux surface pinned in M007.a.  The window `[t/2, t]` splits
along the exact `RegionN`/`RegionM` boundary (`t − τ ≤ n t/(2σ)` vs `>`), so the
two slices are disjoint and cover `[t/2, t]`; `setIntegral_union` turns the window
integral into `∫_N + ∫_M`, and the Region-N bare `κ^(-2)` is upgraded to the
threshold power `κ^((1−s)α − 2)` by `(P1)` (`echo_kappa_neg2_le`).  The bounding
constant is the **explicit** case sum `C_⋆ = C_E0 + C_N + C_M` (in the diagonal
`n = 0` branch just `C_E0`, since the reduced-threshold factor `e^{-c''·0ˢ} = 1`),
so no hidden constant is introduced.

**Surface refinements beyond the M007.a prose (both discharged trivially by the
row/column consumers).**  Two hypotheses are added to the pinned binder list:
`haP : a = P.a` — forced by `echo_bound_regionM` (the poly-conversion exponent `a`
in `α = 1/(s−a)` must equal the Gevrey-radius exponent `P.a` used by
`lam_sub_ge_timegap_quarter`; recorded already in M007.d) — and `hndich : n = 0 ∨ 1 ≤ n`
— the discreteness of the mode difference `n = |kⱼ − ℓⱼ|`, which is a nonnegative
integer for the lattice modes M008/M011 instantiate.  Without `hndich` the region
decomposition (whose case bounds require `1 ≤ n`) is unavailable for real
`n ∈ (0, 1)`; M008 supplies it from `Nat.eq_zero_or_pos`. -/
theorem scalar_echo_bound (hd : 0 < d) (P : LDParameters d)
    {s a c t κ σ kj ℓj A ratioAmp n : ℝ}
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha : 0 < a) (ha' : a < (3 * s - 1) / 2) (hc : 0 < c)
    (ht : 1 ≤ t) (hκ : 1 ≤ κ) (hσ : κ / (2 * Real.sqrt d) ≤ σ)
    (hσ' : σ ≤ (202 / 100) * κ) (hσpos : 0 < σ) (hamp : 0 ≤ ratioAmp)
    (hratio : ratioAmp ≤ 100 / 99) (hA : κ * t ≤ A) (hℓj : |ℓj| = σ)
    (hn : 0 ≤ n) (hn' : n = |kj - ℓj|) (haP : a = P.a) (hndich : n = 0 ∨ 1 ≤ n) :
    ∫ τ in Set.Icc (t / 2) t, echoScalarG P s c t ratioAmp kj ℓj A τ
      ≤ echoScalarConst P s c * κ ^ ((1 - s) * echoAlpha s a - 2)
          * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s) := by
  have hs0 : 0 < s := by linarith
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hκXnn : (0 : ℝ) ≤ κ ^ ((1 - s) * echoAlpha s a - 2) := Real.rpow_nonneg hκpos.le _
  have hEnn : (0 : ℝ) ≤ Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s) :=
    (Real.exp_pos _).le
  have hα : 0 ≤ echoAlpha s P.a := by
    rw [← haP]; exact le_of_lt (lt_trans zero_lt_one (one_lt_echoAlpha ha hs1 ha'))
  have hE0nn : 0 ≤ echoE0Const P s c := echoE0Const_nonneg P s c
  have hNnn : 0 ≤ echoRegionNConst P s c := echoRegionNConst_nonneg P s c
  have hMnn : 0 ≤ echoRegionMConst P s c := echoRegionMConst_nonneg P s c hα
  rcases hndich with rfl | hn1
  · -- Case `n = 0`: diagonal active coordinate, `e^{-c''·0ˢ} = 1`.
    have hkj : kj = ℓj := sub_eq_zero.mp (abs_eq_zero.mp hn'.symm)
    rw [Real.zero_rpow hs0.ne', mul_zero, Real.exp_zero, mul_one]
    calc ∫ τ in Set.Icc (t / 2) t, echoScalarG P s c t ratioAmp kj ℓj A τ
        ≤ echoE0Const P s c * κ ^ ((1 - s) * echoAlpha s a - 2) :=
          echo_bound_E0 hd P hs hs1 ha ha' hc ht hκ hσ hσpos hamp hratio hA hℓj hkj
      _ ≤ echoScalarConst P s c * κ ^ ((1 - s) * echoAlpha s a - 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hκXnn
          unfold echoScalarConst; linarith
  · -- Case `n ≥ 1`: measurable partition into the echo-near / echo-main slices.
    have hC_N :=
      echo_bound_regionN hd P hs hs1 ha ha' hc ht hκ hσ hσpos hamp hratio hA hℓj hn1 hn'
    have hC_M :=
      echo_bound_regionM hd P hs hs1 ha ha' hc ht hκ hσ hσpos hσ' hamp hratio hA hℓj hn1 hn' haP
    -- `RegionN ∪ RegionM = univ` (the `≤` / `>` boundary), so the two slices cover `[t/2, t]`.
    have hNM : RegionN t n σ ∪ RegionM t n σ = Set.univ := by
      ext τ
      simp only [Set.mem_union, RegionN, RegionM, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      rcases lt_or_ge (n * t / (2 * σ)) (t - τ) with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hunion : Set.Icc (t / 2) t
        = Set.Icc (t / 2) t ∩ RegionN t n σ ∪ Set.Icc (t / 2) t ∩ RegionM t n σ := by
      rw [← Set.inter_union_distrib_left, hNM, Set.inter_univ]
    have hdisj : Disjoint (Set.Icc (t / 2) t ∩ RegionN t n σ)
        (Set.Icc (t / 2) t ∩ RegionM t n σ) := by
      apply Set.disjoint_left.mpr
      intro τ hτN hτM
      simp only [Set.mem_inter_iff, RegionN, RegionM, Set.mem_setOf_eq] at hτN hτM
      linarith [hτN.2, hτM.2]
    have hSMmeas : MeasurableSet (Set.Icc (t / 2) t ∩ RegionM t n σ) :=
      measurableSet_Icc.inter (measurableSet_RegionM t n σ)
    have hIntN : MeasureTheory.IntegrableOn
        (fun τ => echoScalarG P s c t ratioAmp kj ℓj A τ) (Set.Icc (t / 2) t ∩ RegionN t n σ) :=
      (integrableOn_echoScalarG P s c t ratioAmp kj ℓj A).mono_set Set.inter_subset_left
    have hIntM : MeasureTheory.IntegrableOn
        (fun τ => echoScalarG P s c t ratioAmp kj ℓj A τ) (Set.Icc (t / 2) t ∩ RegionM t n σ) :=
      (integrableOn_echoScalarG P s c t ratioAmp kj ℓj A).mono_set Set.inter_subset_left
    calc ∫ τ in Set.Icc (t / 2) t, echoScalarG P s c t ratioAmp kj ℓj A τ
        = ∫ τ in Set.Icc (t / 2) t ∩ RegionN t n σ ∪ Set.Icc (t / 2) t ∩ RegionM t n σ,
            echoScalarG P s c t ratioAmp kj ℓj A τ := by rw [← hunion]
      _ = (∫ τ in Set.Icc (t / 2) t ∩ RegionN t n σ, echoScalarG P s c t ratioAmp kj ℓj A τ)
            + ∫ τ in Set.Icc (t / 2) t ∩ RegionM t n σ, echoScalarG P s c t ratioAmp kj ℓj A τ :=
          setIntegral_union hdisj hSMmeas hIntN hIntM
      _ ≤ echoRegionNConst P s c * κ ^ ((1 - s) * echoAlpha s a - 2)
              * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s)
            + echoRegionMConst P s c * κ ^ ((1 - s) * echoAlpha s a - 2)
              * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s) := by
          refine add_le_add (le_trans hC_N ?_) hC_M
          refine mul_le_mul_of_nonneg_right ?_ hEnn
          exact mul_le_mul_of_nonneg_left (echo_kappa_neg2_le hs1 ha ha' hκ) hNnn
      _ = (echoRegionNConst P s c + echoRegionMConst P s c)
            * (κ ^ ((1 - s) * echoAlpha s a - 2)
              * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s)) := by ring
      _ ≤ echoScalarConst P s c
            * (κ ^ ((1 - s) * echoAlpha s a - 2)
              * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hκXnn hEnn)
          unfold echoScalarConst; linarith
      _ = echoScalarConst P s c
            * κ ^ ((1 - s) * echoAlpha s a - 2)
            * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s) := by ring

end LandauDamping.Echo
