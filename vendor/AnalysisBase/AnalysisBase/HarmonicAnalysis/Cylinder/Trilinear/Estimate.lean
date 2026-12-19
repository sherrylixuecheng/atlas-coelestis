import AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.FiberNorm
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.LatticeSum

/-!
# The two headline trilinear shift-convolution estimates (P05b, milestones M002.b/M003.b/M004.b)

Wave C of the cylinder-Fourier layer, re-homing the assembly half of
`TestProject/PDE/HarmonicAnalysis/TrilinearEstimate.lean`: the fiber reduction `eq:P05b-reduced`
and the two headline estimates `eq:P05b-triprod-1` / `eq:P05b-triprod-2`.

The object estimated is the **signed double trilinear sum**

`∑_{(k,ℓ)} ∫ η, F k η · H ℓ · G (k−ℓ) (η − c ℓ)`,

over the product lattice `ℤ^d × ℤ^d`, with `F, G` bare coefficient families
(`Cylinder/Trilinear/FiberNorm.lean`), `H` a lattice symbol and `c` a *per-mode* velocity-shift
family (the intended instance being the P05 transport shift `ℓ ↦ t • latticeToEuclidean ℓ`).

## The three steps

* `trilinear_fiber_reduction` (**M002.b**) discharges the `η`-integral index by index using the
  per-mode Hölder atom `integral_norm_fiber_trilinear_le`, leaving a purely discrete comparison:
  the signed family converges absolutely and its total sum is bounded by the iterated majorant
  `∑_k ∑_ℓ fiberL2 F k · ‖H ℓ‖ · fiberL2 G (k−ℓ)`.  No three-variable Tonelli interchange is
  needed.
* `trilinear_estimate_l1H` (**M003.b**) composes that with the abstract scalar core
  `scalar_trilinear_core_l1H` (`Multiplier/LatticeSum.lean`, item T1), the bracket weight sitting
  on the symbol `H`.
* `trilinear_estimate_l1G` (**M004.b**) is the mirror, composing with
  `scalar_trilinear_core_l1G` (item T2), the bracket weight sitting on the fiber norms of `G`.

Both headline constants are exactly `S_q = latticeBracketConst d q`, with no hidden factor.

## Discharging the reduction's summability hypothesis

`trilinear_fiber_reduction` takes the product-index finiteness of the majorant as a hypothesis;
each headline estimate discharges it from its own three finite factors via
`summable_prod_of_nonneg`.  The inner `ℓ`-sums are `ℓ¹` by comparison and the outer `k`-sum is a
product of two `ℓ²` sequences, summable by discrete Cauchy–Schwarz
(`DiscreteConvolution.tsum_abs_mul_le_sqrt_tsum_sq`) once discrete Young
(`DiscreteConvolution.discrete_young_l1_l2`) has put the convolution in `ℓ²`.  Which factor plays
the `ℓ¹` role is the only difference between the two variants: `‖H ·‖` for variant 1 (from the
weighted embedding `weighted_l1_le_latticeBracketConst_mul_l2`), `fiberL2 G` for variant 2.

⚠️ Variant 2 deliberately has **no `Summable (fiberL2 G ·²)` hypothesis** — that `fiberL2 G ∈ ℓ²`
follows from `fiberL2 G ∈ ℓ¹`, which the weighted embedding supplies, and dropping the hypothesis
is the whole point of the variant.  The same asymmetry is already visible in item T2.

## Velocity dimension

Independent `{d n}` throughout (fork **P3.6-F2-A**): nothing here touches the velocity dimension,
which enters only through `fiberL2`/`integral_norm_fiber_trilinear_le`.  The source's statements
are the instances at `n = d`.  The `n = d` weld appears one module up, in
`Cylinder/Trilinear/FieldBound.lean`, where a `d`-vector is fed into the velocity slot.

## `Real.rpow` vs `npow`

`latticeBracket ℓ ^ q` is `Real.rpow` (the exponent `q` is a real Sobolev exponent); every `^ 2`
on a fiber norm, on `‖H ℓ‖` or on a weighted product is `npow`.  Same convention as
`Multiplier/LatticeSum.lean`.

## Main declarations

* `trilinear_fiber_reduction` (M002.b, `lem:P05b-reduce`, `eq:P05b-reduced`).
* `trilinear_estimate_l1H` (M003.b, `eq:P05b-triprod-1`).
* `trilinear_estimate_l1G` (M004.b, `eq:P05b-triprod-2`).

No `Real.pi` and no periodic box occurs anywhere in this module or in its imports.
-/

namespace CylinderFourier

open MeasureTheory

variable {d n : ℕ}

/-! ## The fiber reduction (milestone M002.b) -/

/-- **Fiber reduction `eq:P05b-reduced` (MR-0, `lem:P05b-reduce`).**  For bare coefficient families
`F, G`, a lattice symbol `H`, and a per-mode velocity-shift family `c`, if the majorant double
series is summable over the product index `(k, ℓ)`, then the signed double family of fiber
integrals converges absolutely and the norm of its total sum is bounded by the iterated majorant:

`‖∑_{(k,ℓ)} ∫ η, F k η · H ℓ · G (k−ℓ) (η − c ℓ)‖ ≤ ∑_k ∑_ℓ fiberL2 F k · ‖H ℓ‖ · fiberL2 G (k−ℓ)`.

The per-mode Hölder atom `integral_norm_fiber_trilinear_le` (M002.a) has already discharged the
`η`-integral for each `(k, ℓ)`, so no three-variable Tonelli interchange is needed: what remains is
`norm_integral_le_integral_norm` per index, `Summable.of_nonneg_of_le` for absolute convergence,
and `norm_tsum_le_tsum_norm` / `Summable.tsum_le_tsum` followed by `Summable.tsum_prod` to reach
the iterated form.  The two `MemLp` hypotheses are exactly the ones M002.a needs. -/
theorem trilinear_fiber_reduction (F G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (H : (Fin d → ℤ) → ℂ) (c : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n))
    (hF : ∀ k, MemLp (F k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hG : ∀ k, MemLp (G k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hsum : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
      fiberL2 F p.1 * ‖H p.2‖ * fiberL2 G (p.1 - p.2)) :
    Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
        ‖∫ η, F p.1 η * H p.2 * G (p.1 - p.2) (η - c p.2)‖)
      ∧ ‖∑' p : (Fin d → ℤ) × (Fin d → ℤ),
            ∫ η, F p.1 η * H p.2 * G (p.1 - p.2) (η - c p.2)‖
          ≤ ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ,
              fiberL2 F k * ‖H l‖ * fiberL2 G (k - l) := by
  -- Per-index bound: signed integral norm ≤ integral of norm ≤ the M002.a majorant.
  have hbound : ∀ p : (Fin d → ℤ) × (Fin d → ℤ),
      ‖∫ η, F p.1 η * H p.2 * G (p.1 - p.2) (η - c p.2)‖
        ≤ fiberL2 F p.1 * ‖H p.2‖ * fiberL2 G (p.1 - p.2) := by
    intro p
    calc ‖∫ η, F p.1 η * H p.2 * G (p.1 - p.2) (η - c p.2)‖
        ≤ ∫ η, ‖F p.1 η * H p.2 * G (p.1 - p.2) (η - c p.2)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ fiberL2 F p.1 * ‖H p.2‖ * fiberL2 G (p.1 - p.2) :=
          integral_norm_fiber_trilinear_le F G H (c p.2) p.1 p.2 (hF p.1) (hG (p.1 - p.2))
  -- Absolute convergence of the signed family, by comparison with the summable majorant.
  have hgnorm : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
      ‖∫ η, F p.1 η * H p.2 * G (p.1 - p.2) (η - c p.2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum
  refine ⟨hgnorm, ?_⟩
  -- Triangle inequality, term-by-term comparison, then the product-to-iterated rewrite.
  calc ‖∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          ∫ η, F p.1 η * H p.2 * G (p.1 - p.2) (η - c p.2)‖
      ≤ ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          ‖∫ η, F p.1 η * H p.2 * G (p.1 - p.2) (η - c p.2)‖ :=
        norm_tsum_le_tsum_norm hgnorm
    _ ≤ ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          fiberL2 F p.1 * ‖H p.2‖ * fiberL2 G (p.1 - p.2) :=
        Summable.tsum_le_tsum hbound hgnorm hsum
    _ = ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ,
          fiberL2 F k * ‖H l‖ * fiberL2 G (k - l) := hsum.tsum_prod

/-! ## Headline estimate, variant 1 — the bracket weight on `H` (milestone M003.b) -/

/-- **Headline trilinear estimate, variant 1 `eq:P05b-triprod-1` (MR-1, fiber form).**  For
`q > d/2`, fibers `F, G` with `L²` memberships and finite mixed norms, any per-mode velocity-shift
family `c`, and a lattice symbol `H` of finite bracket-weighted `ℓ²` mass:

`‖∑_{(k,ℓ)} ∫ η, F k η · H ℓ · G (k−ℓ) (η − c ℓ)‖
    ≤ S_q · mixedL2 F · mixedL2 G · (∑_ℓ (⟨ℓ⟩^q ‖H ℓ‖)²)^{1/2}`,

with `S_q = latticeBracketConst d q` and **no hidden factor**.

Pure assembly of `trilinear_fiber_reduction` (M002.b) with the abstract scalar core
`scalar_trilinear_core_l1H` (item T1, `Multiplier/LatticeSum.lean`) at `a = fiberL2 F`,
`b = fiberL2 G`, `c_ℓ = ‖H ℓ‖`.  The reduction's product-index hypothesis is discharged by
`summable_prod_of_nonneg`: the inner `ℓ`-sums are `ℓ¹` because `‖H ·‖ ∈ ℓ¹` (the weighted embedding
`weighted_l1_le_latticeBracketConst_mul_l2`, item E17) and each `fiberL2 G m` is bounded by its
`ℓ²` mass; the outer `k`-sum is the product of the two `ℓ²` sequences `fiberL2 F` and
`‖H ·‖ ∗ fiberL2 G` (discrete Young, item E13), summable by discrete Cauchy–Schwarz (item E5).
The two `√(∑' fiberL2 ·²)` factors are the `mixedL2` definition. -/
theorem trilinear_estimate_l1H {q : ℝ} (hq : (d : ℝ) / 2 < q)
    (F G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) (H : (Fin d → ℤ) → ℂ)
    (c : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n))
    (hF : ∀ k, MemLp (F k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hG : ∀ k, MemLp (G k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hFsum : Summable fun k : Fin d → ℤ => fiberL2 F k ^ 2)
    (hGsum : Summable fun k : Fin d → ℤ => fiberL2 G k ^ 2)
    (hH : Summable fun l : Fin d → ℤ => (latticeBracket l ^ q * ‖H l‖) ^ 2) :
    ‖∑' p : (Fin d → ℤ) × (Fin d → ℤ),
        ∫ η, F p.1 η * H p.2 * G (p.1 - p.2) (η - c p.2)‖
      ≤ latticeBracketConst d q * mixedL2 F * mixedL2 G
          * Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖H l‖) ^ 2) := by
  -- E17: `‖H ·‖ ∈ ℓ¹`, from the bracket-weighted embedding.
  obtain ⟨hcsum, -⟩ := weighted_l1_le_latticeBracketConst_mul_l2 hq H hH
  -- E13: discrete Young `ℓ¹ ∗ ℓ² → ℓ²` puts the convolution `‖H ·‖ ∗ fiberL2 G` in `ℓ²`.
  obtain ⟨hCBsum, -⟩ :=
    DiscreteConvolution.discrete_young_l1_l2 (fun l : Fin d → ℤ => ‖H l‖) (fiberL2 G)
      (fun _ => norm_nonneg _) (fiberL2_nonneg G) hcsum hGsum
  -- Each fiber-`G` norm is bounded by the `ℓ²` mass of `fiberL2 G`.
  have hGle : ∀ m : Fin d → ℤ, fiberL2 G m ≤ Real.sqrt (∑' k : Fin d → ℤ, fiberL2 G k ^ 2) :=
    fun m => by
      rw [← Real.sqrt_sq (fiberL2_nonneg G m)]
      exact Real.sqrt_le_sqrt (hGsum.le_tsum m fun _ _ => sq_nonneg _)
  -- For each fixed `k`, the convolution kernel is `ℓ¹` in `ℓ` (comparison with `‖H ·‖`).
  have hconv_sum : ∀ k : Fin d → ℤ, Summable fun l : Fin d → ℤ => ‖H l‖ * fiberL2 G (k - l) :=
    fun k => Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (norm_nonneg _) (fiberL2_nonneg G _))
      (fun l => mul_le_mul_of_nonneg_left (hGle (k - l)) (norm_nonneg _)) (hcsum.mul_right _)
  -- Product-index summability of the majorant: exactly M002.b's hypothesis.
  have hsum : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
      fiberL2 F p.1 * ‖H p.2‖ * fiberL2 G (p.1 - p.2) := by
    refine (summable_prod_of_nonneg fun p =>
      mul_nonneg (mul_nonneg (fiberL2_nonneg F p.1) (norm_nonneg _))
        (fiberL2_nonneg G _)).mpr ⟨fun k => ?_, ?_⟩
    · -- inner `ℓ`-summability, `k` fixed
      dsimp only
      have hre : (fun l : Fin d → ℤ => fiberL2 F k * ‖H l‖ * fiberL2 G (k - l))
          = fun l : Fin d → ℤ => fiberL2 F k * (‖H l‖ * fiberL2 G (k - l)) := by
        funext l; ring
      rw [hre]
      exact (hconv_sum k).mul_left _
    · -- outer `k`-summability of the inner sums
      dsimp only
      have hBeq : (fun k : Fin d → ℤ => ∑' l : Fin d → ℤ, fiberL2 F k * ‖H l‖ * fiberL2 G (k - l))
          = fun k : Fin d → ℤ => fiberL2 F k * ∑' l : Fin d → ℤ, ‖H l‖ * fiberL2 G (k - l) := by
        funext k
        rw [← tsum_mul_left]
        exact tsum_congr fun l => by ring
      rw [hBeq]
      exact summable_abs_iff.mp
        (DiscreteConvolution.tsum_abs_mul_le_sqrt_tsum_sq (fiberL2 F)
          (fun k : Fin d → ℤ => ∑' l : Fin d → ℤ, ‖H l‖ * fiberL2 G (k - l)) hFsum hCBsum).1
  -- Compose the reduction (M002.b) with the abstract scalar core (M003.a).
  calc ‖∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          ∫ η, F p.1 η * H p.2 * G (p.1 - p.2) (η - c p.2)‖
      ≤ ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, fiberL2 F k * ‖H l‖ * fiberL2 G (k - l) :=
        (trilinear_fiber_reduction F G H c hF hG hsum).2
    _ = ∑' k : Fin d → ℤ, fiberL2 F k * ∑' l : Fin d → ℤ, ‖H l‖ * fiberL2 G (k - l) := by
        refine tsum_congr fun k => ?_
        rw [← tsum_mul_left]
        exact tsum_congr fun l => by ring
    _ ≤ latticeBracketConst d q * mixedL2 F * mixedL2 G
          * Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖H l‖) ^ 2) := by
        have hcore := scalar_trilinear_core_l1H hq (fiberL2 F) (fiberL2 G) H
          (fiberL2_nonneg F) (fiberL2_nonneg G) hFsum hGsum hH
        simpa only [mixedL2] using hcore

/-! ## Headline estimate, variant 2 — the bracket weight on `G` (milestone M004.b) -/

/-- **Headline trilinear estimate, variant 2 `eq:P05b-triprod-2` (MR-2, fiber form).**  For
`q > d/2`, fibers `F, G` with `L²` memberships, a finite mixed norm on `F`, a lattice symbol `H` of
finite *plain* `ℓ²` mass, a finite *bracket-weighted* mixed mass on `G`, and any per-mode
velocity-shift family `c`:

`‖∑_{(k,ℓ)} ∫ η, F k η · H ℓ · G (k−ℓ) (η − c ℓ)‖
    ≤ S_q · mixedL2 F · (∑_ℓ ‖H ℓ‖²)^{1/2} · (∑_k (⟨k⟩^q fiberL2 G k)²)^{1/2}`,

with `S_q = latticeBracketConst d q` and no hidden factor.  The weighted factor
`(∑_k (⟨k⟩^q fiberL2 G k)²)^{1/2}` is exactly `‖⟨k⟩^q G‖_{ℓ²_k L²_η}`.

The mirror of `trilinear_estimate_l1H`: there `H` carries the bracket weight and `fiberL2 G ∈ ℓ²`;
here `H ∈ ℓ²` plainly and `fiberL2 G` carries the weight, so `fiberL2 G ∈ ℓ¹` via the weighted
embedding (item E17, applied to the `ℂ`-coercion of the nonnegative `fiberL2 G`).

⚠️ **There is no `Summable (fiberL2 G ·²)` hypothesis**, matching the source: `fiberL2 G ∈ ℓ²`
follows from `fiberL2 G ∈ ℓ¹`, and not assuming it is the whole point of this variant.

Assembly of `trilinear_fiber_reduction` (M002.b) with `scalar_trilinear_core_l1G` (item T2), the
roles swapped relative to variant 1: discrete Young (item E13) runs with the `ℓ¹` kernel
`fiberL2 G` and the `ℓ²` factor `‖H ·‖`, and its output is matched to the majorant convolution by
the reflection reindex `ℓ ↦ k − ℓ` (`Equiv.subLeft`). -/
theorem trilinear_estimate_l1G {q : ℝ} (hq : (d : ℝ) / 2 < q)
    (F G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) (H : (Fin d → ℤ) → ℂ)
    (c : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n))
    (hF : ∀ k, MemLp (F k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hG : ∀ k, MemLp (G k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hFsum : Summable fun k : Fin d → ℤ => fiberL2 F k ^ 2)
    (hH : Summable fun l : Fin d → ℤ => ‖H l‖ ^ 2)
    (hGweighted : Summable fun k : Fin d → ℤ => (latticeBracket k ^ q * fiberL2 G k) ^ 2) :
    ‖∑' p : (Fin d → ℤ) × (Fin d → ℤ),
        ∫ η, F p.1 η * H p.2 * G (p.1 - p.2) (η - c p.2)‖
      ≤ latticeBracketConst d q * mixedL2 F * Real.sqrt (∑' l : Fin d → ℤ, ‖H l‖ ^ 2)
          * Real.sqrt (∑' k : Fin d → ℤ, (latticeBracket k ^ q * fiberL2 G k) ^ 2) := by
  -- The `ℂ`-coercion of the nonnegative fiber norm has norm equal to it.
  have hnorm : ∀ l : Fin d → ℤ, ‖((fiberL2 G l : ℝ) : ℂ)‖ = fiberL2 G l := fun l => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fiberL2_nonneg G l)]
  -- E17 on the coerced weighted sequence: `fiberL2 G ∈ ℓ¹`.
  have hGw' : Summable fun l : Fin d → ℤ =>
      (latticeBracket l ^ q * ‖((fiberL2 G l : ℝ) : ℂ)‖) ^ 2 := by
    simpa only [hnorm] using hGweighted
  obtain ⟨hbsum0, -⟩ :=
    weighted_l1_le_latticeBracketConst_mul_l2 hq (fun m : Fin d → ℤ => ((fiberL2 G m : ℝ) : ℂ))
      hGw'
  have hbsum : Summable fun l : Fin d → ℤ => fiberL2 G l := by
    simpa only [hnorm] using hbsum0
  -- E13: discrete Young with the `ℓ¹` kernel `fiberL2 G` and the `ℓ²` factor `‖H ·‖`.
  obtain ⟨hCBsum, -⟩ :=
    DiscreteConvolution.discrete_young_l1_l2 (fiberL2 G) (fun l : Fin d → ℤ => ‖H l‖)
      (fiberL2_nonneg G) (fun _ => norm_nonneg _) hbsum hH
  -- Reflection reindex `ℓ ↦ k − ℓ` matches Young's convolution to the majorant's.
  have hinner : ∀ k : Fin d → ℤ,
      (∑' l : Fin d → ℤ, ‖H l‖ * fiberL2 G (k - l))
        = ∑' l : Fin d → ℤ, fiberL2 G l * ‖H (k - l)‖ := by
    intro k
    have hre := (Equiv.subLeft k).tsum_eq fun l : Fin d → ℤ => ‖H l‖ * fiberL2 G (k - l)
    simp only [Equiv.subLeft_apply, sub_sub_cancel] at hre
    rw [← hre]
    exact tsum_congr fun l => mul_comm _ _
  have hCBsum' : Summable fun k : Fin d → ℤ =>
      (∑' l : Fin d → ℤ, ‖H l‖ * fiberL2 G (k - l)) ^ 2 := by
    simpa only [hinner] using hCBsum
  -- Each `‖H j‖` is bounded by the `ℓ²` mass of `H`.
  have hHle : ∀ j : Fin d → ℤ, ‖H j‖ ≤ Real.sqrt (∑' l : Fin d → ℤ, ‖H l‖ ^ 2) := fun j => by
    rw [← Real.sqrt_sq (norm_nonneg (H j))]
    exact Real.sqrt_le_sqrt (hH.le_tsum j fun _ _ => sq_nonneg _)
  -- The shifted fiber `ℓ ↦ fiberL2 G (k − ℓ)` is `ℓ¹` for each fixed `k`.
  have hGshift_sum : ∀ k : Fin d → ℤ, Summable fun l : Fin d → ℤ => fiberL2 G (k - l) :=
    fun k => by
      have h := (Equiv.subLeft k).summable_iff.mpr hbsum
      simpa only [Function.comp_def, Equiv.subLeft_apply] using h
  -- For each fixed `k`, the convolution kernel is `ℓ¹` in `ℓ`.
  have hconv_sum : ∀ k : Fin d → ℤ, Summable fun l : Fin d → ℤ => ‖H l‖ * fiberL2 G (k - l) :=
    fun k => Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (norm_nonneg _) (fiberL2_nonneg G _))
      (fun l => mul_le_mul_of_nonneg_right (hHle l) (fiberL2_nonneg G _))
      ((hGshift_sum k).mul_left _)
  -- Product-index summability of the majorant: exactly M002.b's hypothesis.
  have hsum : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
      fiberL2 F p.1 * ‖H p.2‖ * fiberL2 G (p.1 - p.2) := by
    refine (summable_prod_of_nonneg fun p =>
      mul_nonneg (mul_nonneg (fiberL2_nonneg F p.1) (norm_nonneg _))
        (fiberL2_nonneg G _)).mpr ⟨fun k => ?_, ?_⟩
    · -- inner `ℓ`-summability, `k` fixed
      dsimp only
      have hre : (fun l : Fin d → ℤ => fiberL2 F k * ‖H l‖ * fiberL2 G (k - l))
          = fun l : Fin d → ℤ => fiberL2 F k * (‖H l‖ * fiberL2 G (k - l)) := by
        funext l; ring
      rw [hre]
      exact (hconv_sum k).mul_left _
    · -- outer `k`-summability of the inner sums
      dsimp only
      have hBeq : (fun k : Fin d → ℤ => ∑' l : Fin d → ℤ, fiberL2 F k * ‖H l‖ * fiberL2 G (k - l))
          = fun k : Fin d → ℤ => fiberL2 F k * ∑' l : Fin d → ℤ, ‖H l‖ * fiberL2 G (k - l) := by
        funext k
        rw [← tsum_mul_left]
        exact tsum_congr fun l => by ring
      rw [hBeq]
      exact summable_abs_iff.mp
        (DiscreteConvolution.tsum_abs_mul_le_sqrt_tsum_sq (fiberL2 F)
          (fun k : Fin d → ℤ => ∑' l : Fin d → ℤ, ‖H l‖ * fiberL2 G (k - l)) hFsum hCBsum').1
  -- Compose the reduction (M002.b) with the abstract scalar core (M004.a).
  calc ‖∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          ∫ η, F p.1 η * H p.2 * G (p.1 - p.2) (η - c p.2)‖
      ≤ ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, fiberL2 F k * ‖H l‖ * fiberL2 G (k - l) :=
        (trilinear_fiber_reduction F G H c hF hG hsum).2
    _ = ∑' k : Fin d → ℤ, fiberL2 F k * ∑' l : Fin d → ℤ, ‖H l‖ * fiberL2 G (k - l) := by
        refine tsum_congr fun k => ?_
        rw [← tsum_mul_left]
        exact tsum_congr fun l => by ring
    _ ≤ latticeBracketConst d q * mixedL2 F * Real.sqrt (∑' l : Fin d → ℤ, ‖H l‖ ^ 2)
          * Real.sqrt (∑' k : Fin d → ℤ, (latticeBracket k ^ q * fiberL2 G k) ^ 2) := by
        have hcore := scalar_trilinear_core_l1G hq (fiberL2 F) (fiberL2 G) H
          (fiberL2_nonneg F) (fiberL2_nonneg G) hFsum hH hGweighted
        simpa only [mixedL2] using hcore

end CylinderFourier
