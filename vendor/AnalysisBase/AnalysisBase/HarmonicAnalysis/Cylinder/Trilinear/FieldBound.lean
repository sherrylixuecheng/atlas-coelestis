import AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.Estimate
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FrequencyLine

/-!
# The Fourier field symbol and the field-form trilinear estimate (P05b, milestones M005/M006)

The top of Wave C, re-homing the `FieldBound` section of
`TestProject/PDE/HarmonicAnalysis/TrilinearEstimate.lean`: the field symbol
`Ê(ℓ) = -i·ℓ·Ŵ(ℓ)·ρ̂(ℓ)`, its modulus identity, the field-to-density pointwise bound
`eq:P05b-field-bound` (`cor:P05b-field`), and the field-form composition `rem:P05b-assembly`.

## Which dimensions are welded here, and which are not

The lattice dimension `d` genuinely governs the field symbol: `fieldSymbol` is a `d`-vector, and
the on-line mixed bracket `mixedBracket ℓ (t • latticeToEuclidean ℓ)` feeds a `d`-vector into
*its own* velocity slot.  So `fieldSymbol`, `fieldSymbol_apply`, `norm_fieldSymbol` and
`field_density_pointwise_bound` take a single `d` — but only because no velocity-fiber datum
occurs in them at all, not because anything is welded.

`trilinear_estimate_field` **does** carry a velocity-fiber datum (`F`, `G` and the shift `c`), and
that dimension is **independent** of `d`: it is stated at `{d n}` like everything in
`Cylinder/Trilinear/Estimate.lean` (fork **P3.6-F2-A**).  The bracket's `d`-vector and the fibers'
`n`-dimensional domain are two unrelated velocity slots — the composition never identifies them.
The source writes this theorem at `n = d`; the repo statement is the generalization, and the
source's is its instance at `n := d`.

*(Recorded 2026-07-28: the slice-6 audit caught this. The first build of this module welded
`n = d` here on the mistaken grounds that it was "the source's own weld, for the same reason
`SourceNormalized/FrequencyLine.lean` is". That analogy does not transfer — `FrequencyLine` has a
single velocity slot, this theorem has two — and the identical proof goes through at `{d n}`
unchanged.)*

## The field symbol lives in `EuclideanSpace ℂ (Fin d)`

`fieldSymbol` is the first `ℂ`-scalar Euclidean space in the repo.  The `WithLp.toLp 2` idiom is
the same one `latticeToEuclidean` uses (item 18.1), and `EuclideanSpace.norm_eq` is stated for
`RCLike` scalars, so the coordinatewise norm computation in `norm_fieldSymbol` goes through
unchanged.

## No bare `‖ℓ‖` for a lattice frequency

The source writes the field modulus as `√(latticeFreqSq ℓ)`.  Here that real number is
`latticeNorm ℓ` — itself `‖latticeToEuclidean ℓ‖`, never the `Pi` sup norm `‖ℓ‖` — matching the
standing repo invariant.  `latticeFreqSq = latticeNorm ^ 2` is item 18.6 (`latticeNorm_sq`), so
`norm_fieldSymbol` and the `C_W` hypothesis of `field_density_pointwise_bound` /
`trilinear_estimate_field` say the same thing as the source's.

## Main declarations

* `fieldSymbol`, `fieldSymbol_apply` — the P05 field datum `Ê(ℓ) = -i·ℓ·Ŵ(ℓ)·ρ̂(ℓ)`.
* `norm_fieldSymbol` (M005 step 1) — `‖Ê ℓ‖ = |ℓ|·‖Ŵ ℓ‖·‖ρ̂ ℓ‖`.
* `field_density_pointwise_bound` (MR-3, `cor:P05b-field`, `eq:P05b-field-bound`).
* `trilinear_estimate_field` (M006, `rem:P05b-assembly`) — the field-form composition.

The on-line bracket split `mixedBracket ℓ (t • latticeToEuclidean ℓ) ≤ ⟨ℓ⟩·⟨t⟩` (M005 step 2) is
`mixedBracket_onLine_le_latticeBracket_mul` in `SourceNormalized/FrequencyLine.lean`, beside its
only input `mixedBracket_onLine_sq`.

No `Real.pi` and no periodic box occurs anywhere in this module or in its imports.
-/

namespace CylinderFourier

open MeasureTheory

variable {d : ℕ}

/-! ## The Fourier field symbol (milestone M005 step 1) -/

/-- **Fourier field symbol** `Ê(ℓ) = -i·ℓ·Ŵ(ℓ)·ρ̂(ℓ)`, the P05 field datum whose
mixed-bracket-weighted modulus is controlled by the density symbol `ρ̂`. -/
noncomputable def fieldSymbol (Wh rhoh : (Fin d → ℤ) → ℂ) (l : Fin d → ℤ) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun j => -Complex.I * (l j : ℂ) * Wh l * rhoh l

/-- The coordinates of the field symbol, by definition. -/
theorem fieldSymbol_apply (Wh rhoh : (Fin d → ℤ) → ℂ) (l : Fin d → ℤ) (j : Fin d) :
    fieldSymbol Wh rhoh l j = -Complex.I * (l j : ℂ) * Wh l * rhoh l := rfl

/-- **Field modulus identity (M005 step 1).**  `‖Ê ℓ‖ = |ℓ|·‖Ŵ ℓ‖·‖ρ̂ ℓ‖`, with `|ℓ|` the lattice
`ℓ²`-norm `latticeNorm ℓ` (the source spells the same real number `√(latticeFreqSq ℓ)`).

`EuclideanSpace.norm_eq` — available at `ℂ` scalars, being stated for `RCLike` — reduces the left
side to `√(∑ⱼ ‖Êⱼ‖²)`; coordinatewise `‖Êⱼ‖² = (ℓⱼ:ℝ)²·‖Ŵ ℓ‖²·‖ρ̂ ℓ‖²` because `‖-i‖ = 1`
(`norm_neg`, `Complex.norm_I`) and `‖(ℓⱼ:ℂ)‖ = |ℓⱼ|` (`Complex.norm_intCast`), so the sum is
`|ℓ|²·‖Ŵ ℓ‖²·‖ρ̂ ℓ‖²` by `latticeNorm_sq` (item 18.6) and `√` of a square of a nonnegative product
is the product. -/
theorem norm_fieldSymbol (Wh rhoh : (Fin d → ℤ) → ℂ) (l : Fin d → ℤ) :
    ‖fieldSymbol Wh rhoh l‖ = latticeNorm l * ‖Wh l‖ * ‖rhoh l‖ := by
  have hpt : ∀ i : Fin d, ‖fieldSymbol Wh rhoh l i‖ ^ 2
      = (l i : ℝ) ^ 2 * ‖Wh l‖ ^ 2 * ‖rhoh l‖ ^ 2 := by
    intro i
    rw [fieldSymbol_apply]
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast]
    rw [mul_pow, mul_pow, sq_abs]
  have hsum : (∑ i : Fin d, ‖fieldSymbol Wh rhoh l i‖ ^ 2)
      = latticeNorm l ^ 2 * (‖Wh l‖ ^ 2 * ‖rhoh l‖ ^ 2) := by
    rw [latticeNorm_sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpt i]; ring
  have hnn : (0 : ℝ) ≤ latticeNorm l * ‖Wh l‖ * ‖rhoh l‖ :=
    mul_nonneg (mul_nonneg (latticeNorm_nonneg l) (norm_nonneg _)) (norm_nonneg _)
  have hexp : latticeNorm l ^ 2 * (‖Wh l‖ ^ 2 * ‖rhoh l‖ ^ 2)
      = (latticeNorm l * ‖Wh l‖ * ‖rhoh l‖) ^ 2 := by ring
  rw [EuclideanSpace.norm_eq, hsum, hexp, Real.sqrt_sq hnn]

/-! ## The field-to-density pointwise bound (MR-3, `cor:P05b-field`) -/

/-- **Field-to-density pointwise bound `eq:P05b-field-bound` (MR-3, `cor:P05b-field`).**  Given
`Ŵ, ρ̂ : ℤ^d → ℂ` and a finite decay constant `C_W` bounding `|ℓ|·⟨ℓ⟩·‖Ŵ ℓ‖` over all `ℓ ≠ 0` — the
genuine hypothesis `hCW`, standing in for `C_W = sup_{ℓ≠0} |ℓ|·⟨ℓ⟩·‖Ŵ ℓ‖ < ∞` — the
mixed-bracket-weighted field symbol is controlled pointwise by the density symbol:

`⟨ℓ,tℓ⟩ · ‖Ê ℓ‖ ≤ C_W · ⟨t⟩ · ‖ρ̂ ℓ‖`  for every `ℓ ≠ 0` and every `t`,

where `⟨ℓ,tℓ⟩ = mixedBracket ℓ (t • latticeToEuclidean ℓ)`, `⟨t⟩ = √(1+t²)`,
`⟨ℓ⟩ = latticeBracket ℓ` and `|ℓ| = latticeNorm ℓ`.

Assembly of the modulus identity `norm_fieldSymbol` (M005 step 1), the on-line bracket split
`mixedBracket_onLine_le_latticeBracket_mul` (M005 step 2, `SourceNormalized/FrequencyLine.lean`)
and `hCW` at `ℓ`.  The constant is exactly `C_W`, with `⟨t⟩` explicit — no absorbed factor. `C_W`
is bound before `ℓ` and `t`, in the `∃ C, … ∧ ∀ x, …` orientation the repo requires. -/
theorem field_density_pointwise_bound (Wh rhoh : (Fin d → ℤ) → ℂ) (CW : ℝ)
    (hCW : ∀ m : Fin d → ℤ, m ≠ 0 → latticeNorm m * latticeBracket m * ‖Wh m‖ ≤ CW)
    (l : Fin d → ℤ) (hl : l ≠ 0) (t : ℝ) :
    mixedBracket l (t • latticeToEuclidean l) * ‖fieldSymbol Wh rhoh l‖
      ≤ CW * Real.sqrt (1 + t ^ 2) * ‖rhoh l‖ := by
  rw [norm_fieldSymbol]
  have hsplit := mixedBracket_onLine_le_latticeBracket_mul t l
  have hCWl := hCW l hl
  have hSt0 : (0 : ℝ) ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_nonneg _
  have hfac0 : (0 : ℝ) ≤ latticeNorm l * ‖Wh l‖ * ‖rhoh l‖ :=
    mul_nonneg (mul_nonneg (latticeNorm_nonneg l) (norm_nonneg _)) (norm_nonneg _)
  calc mixedBracket l (t • latticeToEuclidean l) * (latticeNorm l * ‖Wh l‖ * ‖rhoh l‖)
      ≤ latticeBracket l * Real.sqrt (1 + t ^ 2) * (latticeNorm l * ‖Wh l‖ * ‖rhoh l‖) :=
        mul_le_mul_of_nonneg_right hsplit hfac0
    _ = Real.sqrt (1 + t ^ 2) * (latticeNorm l * latticeBracket l * ‖Wh l‖) * ‖rhoh l‖ := by ring
    _ ≤ Real.sqrt (1 + t ^ 2) * CW * ‖rhoh l‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCWl hSt0) (norm_nonneg _)
    _ = CW * Real.sqrt (1 + t ^ 2) * ‖rhoh l‖ := by ring

/-! ## The field-form trilinear composition (M006, `rem:P05b-assembly`) -/

/-- **Field-form trilinear composition `rem:P05b-assembly` (M006).**  Composes the
field-to-density pointwise bound (M005) with the headline estimate `trilinear_estimate_l1H`
(M003.b) at the *field* multiplier `H_field ℓ = ⟨ℓ,tℓ⟩·‖Ê ℓ‖`, coerced to `ℂ` since it is a
nonnegative scalar.  For `q > d/2`, fibers `F, G` with `L²` memberships and finite mixed norms, a
per-mode velocity-shift family `c`, a finite decay constant `C_W ≥ 0` bounding `|ℓ|·⟨ℓ⟩·‖Ŵ ℓ‖` off
the origin, and a finite bracket-weighted `ℓ²` mass on `ρ̂`:

`‖∑_{(k,ℓ)} ∫ η, F k η · H_field ℓ · G (k−ℓ) (η − c ℓ)‖
    ≤ S_q · C_W · ⟨t⟩ · mixedL2 F · mixedL2 G · (∑_ℓ (⟨ℓ⟩^q ‖ρ̂ ℓ‖)²)^{1/2}`,

with `S_q = latticeBracketConst d q` and `⟨t⟩ = √(1+t²)`; the constant is exactly `S_q·C_W` with
`⟨t⟩` explicit — no absorbed factor.

Route: (1) the M005 pointwise bound upgrades to the weighted majorization
`⟨ℓ⟩^q·‖H_field ℓ‖ ≤ C_W·⟨t⟩·⟨ℓ⟩^q·‖ρ̂ ℓ‖` for **every** `ℓ` — at `ℓ = 0` because
`norm_fieldSymbol` and `latticeNorm_zero` (item 18.7) make `‖Ê 0‖ = 0`, elsewhere by
`field_density_pointwise_bound`.  Squared and summed (`Summable.of_nonneg_of_le`,
`Summable.tsum_le_tsum`) it supplies both the summability hypothesis M003.b needs and the factor
bound `√(∑' (⟨ℓ⟩^q‖H_field‖)²) ≤ C_W·⟨t⟩·√(∑' (⟨ℓ⟩^q‖ρ̂‖)²)`.  (2) `trilinear_estimate_l1H` at
`H = H_field` supplies the `S_q·mixedL2 F·mixedL2 G` prefactor, and the factor bound closes it. -/
theorem trilinear_estimate_field {n : ℕ} {q : ℝ} (hq : (d : ℝ) / 2 < q)
    (F G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) (Wh rhoh : (Fin d → ℤ) → ℂ)
    (CW t : ℝ) (hCW0 : 0 ≤ CW)
    (hCW : ∀ m : Fin d → ℤ, m ≠ 0 → latticeNorm m * latticeBracket m * ‖Wh m‖ ≤ CW)
    (c : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n))
    (hF : ∀ k, MemLp (F k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hG : ∀ k, MemLp (G k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hFsum : Summable fun k : Fin d → ℤ => fiberL2 F k ^ 2)
    (hGsum : Summable fun k : Fin d → ℤ => fiberL2 G k ^ 2)
    (hrho : Summable fun l : Fin d → ℤ => (latticeBracket l ^ q * ‖rhoh l‖) ^ 2) :
    ‖∑' p : (Fin d → ℤ) × (Fin d → ℤ),
        ∫ η, F p.1 η
          * ((mixedBracket p.2 (t • latticeToEuclidean p.2) * ‖fieldSymbol Wh rhoh p.2‖ : ℝ) : ℂ)
          * G (p.1 - p.2) (η - c p.2)‖
      ≤ latticeBracketConst d q * CW * Real.sqrt (1 + t ^ 2) * mixedL2 F * mixedL2 G
          * Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖rhoh l‖) ^ 2) := by
  -- The scalar field multiplier, coerced from its nonnegative real value.
  set Hf : (Fin d → ℤ) → ℂ :=
    fun l => ((mixedBracket l (t • latticeToEuclidean l) * ‖fieldSymbol Wh rhoh l‖ : ℝ) : ℂ)
    with hHf
  have hHfnorm : ∀ l : Fin d → ℤ,
      ‖Hf l‖ = mixedBracket l (t • latticeToEuclidean l) * ‖fieldSymbol Wh rhoh l‖ := fun l => by
    rw [hHf, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mixedBracket_nonneg _ _) (norm_nonneg _))]
  have hlb0 : ∀ l : Fin d → ℤ, (0 : ℝ) ≤ latticeBracket l := fun l =>
    mixedBracket_nonneg l (0 : EuclideanSpace ℝ (Fin 0))
  have hbracket_nonneg : ∀ l : Fin d → ℤ, (0 : ℝ) ≤ latticeBracket l ^ q := fun l =>
    Real.rpow_nonneg (hlb0 l) q
  have hSt0 : (0 : ℝ) ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_nonneg _
  -- Weighted pointwise majorization by `C_W·⟨t⟩·⟨ℓ⟩^q‖ρ̂ ℓ‖`, valid at every `ℓ`.
  have hlin : ∀ l : Fin d → ℤ, latticeBracket l ^ q * ‖Hf l‖
      ≤ CW * Real.sqrt (1 + t ^ 2) * (latticeBracket l ^ q * ‖rhoh l‖) := by
    intro l
    rw [hHfnorm l]
    by_cases hl : l = 0
    · subst hl
      have h0 : ‖fieldSymbol Wh rhoh (0 : Fin d → ℤ)‖ = 0 := by
        rw [norm_fieldSymbol, latticeNorm_zero, zero_mul, zero_mul]
      rw [h0, mul_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hCW0 hSt0)
        (mul_nonneg (hbracket_nonneg 0) (norm_nonneg _))
    · have hpt := field_density_pointwise_bound Wh rhoh CW hCW l hl t
      calc latticeBracket l ^ q
              * (mixedBracket l (t • latticeToEuclidean l) * ‖fieldSymbol Wh rhoh l‖)
          ≤ latticeBracket l ^ q * (CW * Real.sqrt (1 + t ^ 2) * ‖rhoh l‖) :=
            mul_le_mul_of_nonneg_left hpt (hbracket_nonneg l)
        _ = CW * Real.sqrt (1 + t ^ 2) * (latticeBracket l ^ q * ‖rhoh l‖) := by ring
  -- The squared majorization, for the `ℓ²` comparison.
  have hsq : ∀ l : Fin d → ℤ, (latticeBracket l ^ q * ‖Hf l‖) ^ 2
      ≤ (CW * Real.sqrt (1 + t ^ 2)) ^ 2 * (latticeBracket l ^ q * ‖rhoh l‖) ^ 2 := by
    intro l
    have hA0 : (0 : ℝ) ≤ latticeBracket l ^ q * ‖Hf l‖ :=
      mul_nonneg (hbracket_nonneg l) (norm_nonneg _)
    have h := mul_self_le_mul_self hA0 (hlin l)
    calc (latticeBracket l ^ q * ‖Hf l‖) ^ 2
        = (latticeBracket l ^ q * ‖Hf l‖) * (latticeBracket l ^ q * ‖Hf l‖) := pow_two _
      _ ≤ (CW * Real.sqrt (1 + t ^ 2) * (latticeBracket l ^ q * ‖rhoh l‖))
            * (CW * Real.sqrt (1 + t ^ 2) * (latticeBracket l ^ q * ‖rhoh l‖)) := h
      _ = (CW * Real.sqrt (1 + t ^ 2)) ^ 2 * (latticeBracket l ^ q * ‖rhoh l‖) ^ 2 := by ring
  have hmajsum : Summable fun l : Fin d → ℤ => (CW * Real.sqrt (1 + t ^ 2)) ^ 2
      * (latticeBracket l ^ q * ‖rhoh l‖) ^ 2 := hrho.mul_left _
  have hHsum : Summable fun l : Fin d → ℤ => (latticeBracket l ^ q * ‖Hf l‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hsq hmajsum
  -- The weighted-`ℓ²` factor bound.
  have hsqrt : Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖Hf l‖) ^ 2)
      ≤ CW * Real.sqrt (1 + t ^ 2)
          * Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖rhoh l‖) ^ 2) := by
    have htsum_le : (∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖Hf l‖) ^ 2)
        ≤ (CW * Real.sqrt (1 + t ^ 2)) ^ 2
            * ∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖rhoh l‖) ^ 2 := by
      rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum hsq hHsum hmajsum
    calc Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖Hf l‖) ^ 2)
        ≤ Real.sqrt ((CW * Real.sqrt (1 + t ^ 2)) ^ 2
            * ∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖rhoh l‖) ^ 2) :=
          Real.sqrt_le_sqrt htsum_le
      _ = CW * Real.sqrt (1 + t ^ 2)
            * Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖rhoh l‖) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hCW0 hSt0)]
  -- The headline estimate at `H = H_field`, then the factor bound.
  have hmain := trilinear_estimate_l1H hq F G Hf c hF hG hFsum hGsum hHsum
  have hAnonneg : (0 : ℝ) ≤ latticeBracketConst d q * mixedL2 F * mixedL2 G :=
    mul_nonneg (mul_nonneg (latticeBracketConst_pos hq).le (mixedL2_nonneg F)) (mixedL2_nonneg G)
  calc ‖∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          ∫ η, F p.1 η
            * ((mixedBracket p.2 (t • latticeToEuclidean p.2)
                * ‖fieldSymbol Wh rhoh p.2‖ : ℝ) : ℂ)
            * G (p.1 - p.2) (η - c p.2)‖
      ≤ latticeBracketConst d q * mixedL2 F * mixedL2 G
          * Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖Hf l‖) ^ 2) := hmain
    _ ≤ latticeBracketConst d q * mixedL2 F * mixedL2 G
          * (CW * Real.sqrt (1 + t ^ 2)
              * Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖rhoh l‖) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsqrt hAnonneg
    _ = latticeBracketConst d q * CW * Real.sqrt (1 + t ^ 2) * mixedL2 F * mixedL2 G
          * Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖rhoh l‖) ^ 2) := by ring

end CylinderFourier
