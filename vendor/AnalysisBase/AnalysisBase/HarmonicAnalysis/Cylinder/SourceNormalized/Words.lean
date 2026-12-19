import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket

/-!
# Velocity monomials, the velocity bracket, and polynomial moment comparability

Blueprint items 25.1–25.9 — tex B **Def 9** (`v^α`), tex B **Def 11**'s `⟨v⟩` clause, and tex B
**Thm 4** (polynomial moment comparability).  **Mathlib-only plus `Multiplier/Bracket`**: no
Fourier transform, no measure theory, no `Lp`.

## Design: coordinate words, not multi-indices (fork `F7-A`, human-signed-off 2026-07-26)

tex B Def 9's multi-index `α ∈ ℕⁿ` with `|α| = N` is represented here by a **word**
`j : Fin N → Fin n`; the monomial `v^α` is `wordMonomial j v = ∏ i, v (j i)` and (in
`SourceNormalized/EtaDeriv.lean`) the derivative `∂_η^α` is Mathlib's iterated line derivative
`∂^{wordDir j}`.  Three payoffs:

1. no new derivative definition and no derivative-commutation lemma is needed — Mathlib's
   `LineDeriv.iteratedLineDerivOp` *is* the object;
2. `∑_{j : Fin N → Fin n} (v^j)² = ‖v‖^{2N}` is one application of `Fintype.sum_pow`
   (`sum_sq_wordMonomial`), which is what makes tex B **Thm 4** acquire the **explicit** constants
   `c = 2^{-m}` and `C = 1` (`momentSq_le`, `le_momentSq`) instead of an opaque `∃ c C`;
3. the induction behind tex B Thm 3 becomes `iteratedLineDerivOp_succ_left`.

**Disclosed weakening (k):** words over-count multi-indices by a multiplicity `≤ N!`.  Every tex B
statement affected is an equivalence *up to constants* `c_{n,m}`, `C_{n,m}`, which absorbs the
over-count; the one exact pointwise identity (tex B Thm 3) is per-word and therefore unaffected.
Both `v^α` and `∂_η^α` are independent of the order of the word, and every multi-index is realized
by some word, so nothing is lost — only the bookkeeping changes.

## No second Japanese bracket

tex B Def 11's `⟨v⟩ = (1 + |v|²)^{1/2}` is `mixedBracket` at **position dimension `0`**
(items 18.10/18.17), so `velocityBracket` is *defined* as `mixedBracket (0 : Fin 0 → ℤ)` and the
whole positivity/monotonicity API of items 18.11–18.20 transfers with no new proof.  A second
bracket `def` with its own positivity lemmas is exactly the duplicate encoding earlier audits
flagged.

## Main declarations

* `velocityBracket` (25.1) — tex B **Def 11**'s `⟨v⟩` — with `velocityBracket_eq_sqrt`,
  `velocityBracket_pos`, `one_le_velocityBracket`, `velocityBracket_sq`.
* `wordMonomial` (25.2) — tex B **Def 9**'s `v^α`, word form — with `wordMonomial_nil`,
  `wordMonomial_succ`, `abs_wordMonomial_le`.
* `wordDir` (25.3) — the direction list fed to Mathlib's `∂^{·}`.
* `sum_sq_wordMonomial` (25.4) — `∑_j (v^j)² = ‖v‖^{2N}`, the identity that makes Thm 4 explicit.
* `momentSq` (25.5) — tex B **Thm 4**'s `∑_{α ∈ 𝓐_{n,m}} |v^α|²`, word form — with
  `momentSq_eq_sum_pow` (25.6).
* `momentSq_le` (25.7) and `le_momentSq` (25.8) — the two-sided bound with the **explicit**
  constants `1` and `2^{-m}`.
* **`momentComparability` (25.9)** — tex B **Thm 4**.
-/

namespace CylinderFourier

variable {n : ℕ}

/-! ## Coordinate helpers on `EuclideanSpace` -/

/-- The squared Euclidean norm as a coordinate sum.  Extracted because both
`sum_sq_wordMonomial` and `abs_apply_le_norm` consume it (the same computation appears inline in
`mixedBracket_eq_sqrt_sum`, item 18.14). -/
theorem norm_sq_eq_sum_sq (v : EuclideanSpace ℝ (Fin n)) : ‖v‖ ^ 2 = ∑ j, (v j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- Every coordinate of a Euclidean vector is bounded by its norm. -/
theorem abs_apply_le_norm (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |v i| ≤ ‖v‖ := by
  have h : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    exact Finset.single_le_sum (f := fun j => (v j) ^ 2) (fun j _ => sq_nonneg (v j))
      (Finset.mem_univ i)
  calc |v i| = Real.sqrt ((v i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (‖v‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = ‖v‖ := Real.sqrt_sq (norm_nonneg v)

/-- The real inner product on `EuclideanSpace ℝ (Fin n)` in coordinates.

Mathlib has no direct `simp` route here: the `InnerProductSpace ℝ ℝ` instance on the *factors* of
`PiLp 2 (fun _ => ℝ)` is `RCLike.toInnerProductSpaceReal`, for which neither `RCLike.inner_apply`
nor `RCLike.inner_apply'` fires.  So the identity is obtained by polarization from
`norm_sq_eq_sum_sq`, once and for all. -/
theorem real_inner_euclidean_eq_sum (x y : EuclideanSpace ℝ (Fin n)) :
    (inner ℝ x y : ℝ) = ∑ i, x i * y i := by
  have hxy := norm_sq_eq_sum_sq (x + y)
  have hx := norm_sq_eq_sum_sq x
  have hy := norm_sq_eq_sum_sq y
  have hadd : ∀ i, (x + y) i = x i + y i := fun i => rfl
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← sq, ← sq, ← sq, hxy, hx, hy]
  rw [Finset.sum_congr rfl (g := fun i => (x i + y i) ^ 2) (fun i _ => by rw [hadd i]),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Item 25.1 — the velocity bracket  [tex B **Def 11**, `⟨v⟩` clause] -/

/-- **Item 25.1.  The velocity Japanese bracket** (tex B **Def 11**'s `⟨v⟩`):

`⟨v⟩ := (1 + |v|²)^{1/2}`.

**Defined as** `mixedBracket` at position dimension `0`, so the entire bracket API of items
18.11–18.20 applies verbatim and no second positivity proof is written. -/
noncomputable def velocityBracket (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  mixedBracket (0 : Fin 0 → ℤ) v

/-- **Item 25.1.  Tex B Def 11 verbatim**: `⟨v⟩ = (1 + |v|²)^{1/2}`. -/
theorem velocityBracket_eq_sqrt (v : EuclideanSpace ℝ (Fin n)) :
    velocityBracket v = Real.sqrt (1 + ‖v‖ ^ 2) := by
  rw [velocityBracket, mixedBracket, latticeNorm_zero]
  norm_num

theorem velocityBracket_pos (v : EuclideanSpace ℝ (Fin n)) : 0 < velocityBracket v :=
  mixedBracket_pos _ v

theorem one_le_velocityBracket (v : EuclideanSpace ℝ (Fin n)) : 1 ≤ velocityBracket v :=
  one_le_mixedBracket _ v

/-- The algebraic handle: `⟨v⟩² = 1 + |v|²` (natural exponent). -/
theorem velocityBracket_sq (v : EuclideanSpace ℝ (Fin n)) :
    velocityBracket v ^ 2 = 1 + ‖v‖ ^ 2 := by
  rw [velocityBracket, mixedBracket_sq, latticeNorm_zero]
  ring

/-- The velocity bracket is continuous. The single shared copy: `LineTrace/Marginal.lean` and
`SourceNormalized/VelocityMoments.lean` both used to carry their own (identically named) proof of
this fact, which is a latent name collision rather than a build error (neither file imports the
other, so each compiled in isolation); centralized here since both already depend on this file. -/
theorem continuous_velocityBracket : Continuous (velocityBracket : EuclideanSpace ℝ (Fin n) → ℝ) :=
  continuous_mixedBracket (0 : Fin 0 → ℤ)

/-- **Phase-3 slice 2, item 3.  The zero-lattice-frequency dictionary entry**: the mixed bracket at
the zero lattice frequency is the velocity bracket, *for every ambient position dimension `d`*:

`⟨0, η⟩ = ⟨η⟩`.

`velocityBracket` is *defined* as `mixedBracket (0 : Fin 0 → ℤ)` (item 25.1), so the content here is
exactly that the position dimension of the zero frequency does not matter.  Needed because
`mixedBracket_translate`'s right-hand side carries the ambient `d`, not literally `0`.

Helper: no source label.  Distinct from `mixedBracket_velocity_zero` (item 18.17), which sets the
*velocity* frequency to zero. -/
theorem mixedBracket_lattice_zero {d : ℕ} (η : EuclideanSpace ℝ (Fin n)) :
    mixedBracket (0 : Fin d → ℤ) η = velocityBracket η := by
  rw [velocityBracket_eq_sqrt, mixedBracket, latticeNorm_zero]
  norm_num

/-! ### Additions for Phase-3 slice 4 — the velocity-bracket Peetre bound and the `√2` bound at an
embedded lattice frequency

Phase-3 slice 4 items 4a.11 and 4a.12, from
`TestProject/PDE/HarmonicAnalysis/MixedBracketGeometry.lean`'s milestones **R5(a)** and **R1**.
Item 4a.11 is a *named instance* rather than new mathematics: `velocityBracket` is **defined** as
`mixedBracket (0 : Fin 0 → ℤ)` (item 25.1), so the source's R5(a) is Phase-3 slice 2's
`mixedBracket_translate` at the zero lattice frequency in position dimension `0`.  It is named
because the source names it and because the source's R5(b) time-weight split consumes it, which
turns the reuse claim into something Lean checks rather than something the blueprint asserts.

⚠️ Item 4a.12 binds the *position* dimension `d` locally (this file's `variable` line is `{n : ℕ}`
only); item 4a.11 (`velocityBracket_add_le`) binds no `d` at all — its zero lattice frequency sits
at the literal dimension `0`, not at the ambient `d`. (Corrected post-audit: an earlier draft of
this note said both items bind `{d}` locally.) -/

/-- **Phase-3 slice 4, item 4a.11** (source `velocityBracket_add_le`, milestone **M007/R5(a)**).
**The Peetre submultiplicativity of the velocity bracket**:

`⟨x + y⟩ ≤ √2 · ⟨x⟩ · ⟨y⟩`.

A *named instance*, with no new content: `velocityBracket` is `mixedBracket (0 : Fin 0 → ℤ)` (item
25.1), so this is `mixedBracket_translate` (Phase-3 slice 2) at the zero lattice frequency in
position dimension `0` — the same constant `√2`, where the source proves it from scratch by a
coordinatewise `Finset.sum_le_sum`.  The two-leg generalization on the mixed bracket is
`mixedBracket_peetre` (item 4a.9, `Multiplier/Bracket.lean`). -/
theorem velocityBracket_add_le (x y : EuclideanSpace ℝ (Fin n)) :
    velocityBracket (x + y) ≤ Real.sqrt 2 * velocityBracket x * velocityBracket y :=
  mixedBracket_translate (0 : Fin 0 → ℤ) x y

/-- **Phase-3 slice 4, item 4a.12** (source `sqrt_two_le_velocityBracket_latticeVecToX`, milestone
**R1**).  The velocity bracket of an *embedded nonzero lattice point* is at least `√2`:

`√2 ≤ ⟨k⟩`  for `k : Fin d → ℤ`, `k ≠ 0`,

where `k` enters through `latticeToEuclidean k : EuclideanSpace ℝ (Fin d)` (item 18.1), i.e. the
velocity-frequency dimension here **is** the position dimension `d`.

⚠️ **Not an instance of `sqrt_two_le_mixedBracket`** (item 4a.8): there the nonzero frequency sits
in the *lattice* slot, here the lattice slot is `0` and the embedded frequency sits in the
*velocity* slot.  The content is the same integer quantization `1 ≤ |k|²` (item 4a.6) fed to a
different slot of `⟨·, ·⟩`.

Vacuous at `d = 0`, where `k ≠ 0` is unsatisfiable. -/
theorem sqrt_two_le_velocityBracket_latticeToEuclidean {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    Real.sqrt 2 ≤ velocityBracket (latticeToEuclidean k) := by
  rw [velocityBracket_eq_sqrt]
  refine Real.sqrt_le_sqrt ?_
  rw [← latticeNorm]
  nlinarith [one_le_latticeNorm_sq hk]

/-! ## Items 25.2–25.4 — velocity monomials, word form  [tex B **Def 9**, `v^α` clause] -/

/-- **Item 25.2.  The velocity monomial attached to a coordinate word** (tex B **Def 9**'s `v^α`,
word form — fork `F7-A`):

`v^j := ∏_{i < N} v_{j(i)}`  for a word `j : Fin N → Fin n`.

A multi-index `α ∈ ℕⁿ` with `|α| = N` is represented by any word `j` whose fibre over each
coordinate `i` has cardinality `α i`; the value does not depend on the order of the word.  See
the module docstring, weakening (k). -/
noncomputable def wordMonomial {N : ℕ} (j : Fin N → Fin n) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i, v (j i)

/-- The empty word gives the monomial `1` (the multi-index `α = 0`). -/
@[simp]
theorem wordMonomial_nil (j : Fin 0 → Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    wordMonomial j v = 1 := by
  rw [wordMonomial]
  simp

/-- Peeling the first letter off a word. -/
theorem wordMonomial_succ {N : ℕ} (j : Fin (N + 1) → Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    wordMonomial j v = v (j 0) * wordMonomial (Fin.tail j) v := by
  rw [wordMonomial, wordMonomial, Fin.prod_univ_succ]
  rfl

/-- **Item 25.2.**  A word monomial of length `N` is bounded by `‖v‖^N`. -/
theorem abs_wordMonomial_le {N : ℕ} (j : Fin N → Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    |wordMonomial j v| ≤ ‖v‖ ^ N := by
  rw [wordMonomial, Finset.abs_prod]
  calc ∏ i, |v (j i)| ≤ ∏ _i : Fin N, ‖v‖ :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => abs_apply_le_norm v (j i))
    _ = ‖v‖ ^ N := by simp

/-- **Item 25.3.  The direction list of a word.**  The `N` coordinate directions read off a word
`j`, i.e. the list of unit vectors that Mathlib's iterated line derivative `∂^{·}` consumes; this
is how tex B Def 9's `∂_η^α` is realized without any new derivative definition (see
`SourceNormalized/EtaDeriv.lean`). -/
noncomputable def wordDir {N : ℕ} (j : Fin N → Fin n) : Fin N → EuclideanSpace ℝ (Fin n) :=
  fun i => EuclideanSpace.single (j i) 1

@[simp]
theorem norm_wordDir {N : ℕ} (j : Fin N → Fin n) (i : Fin N) : ‖wordDir j i‖ = 1 := by
  rw [wordDir]
  simp

/-- **Item 25.4.  The identity that makes tex B Thm 4 explicit.**  Summing the squared word
monomials of a *fixed length* `N` over all `n^N` words gives exactly `‖v‖^{2N}`:

`∑_{j : Fin N → Fin n} (v^j)² = ‖v‖^{2N}`.

One application of `Fintype.sum_pow`; this is where the word representation pays for itself. -/
theorem sum_sq_wordMonomial (N : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin N → Fin n, wordMonomial j v ^ 2) = ‖v‖ ^ (2 * N) := by
  calc (∑ j : Fin N → Fin n, wordMonomial j v ^ 2)
      = ∑ j : Fin N → Fin n, ∏ i, ((fun a : Fin n => (v a) ^ 2) (j i)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [wordMonomial, ← Finset.prod_pow]
    _ = (∑ a : Fin n, (v a) ^ 2) ^ N := (Fintype.sum_pow (fun a : Fin n => (v a) ^ 2) N).symm
    _ = (‖v‖ ^ 2) ^ N := by rw [← norm_sq_eq_sum_sq]
    _ = ‖v‖ ^ (2 * N) := (pow_mul ‖v‖ 2 N).symm

/-! ## Items 25.5–25.9 — polynomial moment comparability  [tex B **Thm 4**] -/

/-- **Item 25.5.  The word-indexed velocity moment sum** — tex B **Thm 4**'s
`∑_{α ∈ 𝓐_{n,m}} |v^α|²`, with the source's index set `𝓐_{n,m}` (multi-indices of order `≤ m`)
replaced by the words of length `≤ m` (weakening (k)):

`M_m(v) := ∑_{N ≤ m} ∑_{j : Fin N → Fin n} (v^j)²`. -/
noncomputable def momentSq (m : ℕ) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ N ∈ Finset.range (m + 1), ∑ j : Fin N → Fin n, wordMonomial j v ^ 2

theorem momentSq_nonneg (m : ℕ) (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ momentSq m v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp]
theorem momentSq_zero (v : EuclideanSpace ℝ (Fin n)) : momentSq 0 v = 1 := by
  rw [momentSq]
  simp

/-- Distributing a scalar over the (doubly indexed) moment sum — the shape the cylinder-side
integral manipulations of `SourceNormalized/EtaDeriv.lean` consume. -/
theorem momentSq_mul (m : ℕ) (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    momentSq m v * c
      = ∑ N ∈ Finset.range (m + 1), ∑ j : Fin N → Fin n, wordMonomial j v ^ 2 * c := by
  rw [momentSq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun N _ => Finset.sum_mul _ _ _

/-- **Item 25.6.**  The closed form of the moment sum: `M_m(v) = ∑_{N ≤ m} ‖v‖^{2N}`. -/
theorem momentSq_eq_sum_pow (m : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    momentSq m v = ∑ N ∈ Finset.range (m + 1), ‖v‖ ^ (2 * N) := by
  rw [momentSq]
  exact Finset.sum_congr rfl fun N _ => sum_sq_wordMonomial N v

/-- The binomial expansion of the bracket power, in the shape the two-sided bound consumes:
`⟨v⟩^{2m} = ∑_{N ≤ m} ‖v‖^{2N} · C(m, N)`. -/
theorem velocityBracket_pow_eq_sum (m : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    velocityBracket v ^ (2 * m)
      = ∑ N ∈ Finset.range (m + 1), ‖v‖ ^ (2 * N) * (m.choose N : ℝ) := by
  rw [pow_mul, velocityBracket_sq, show (1 : ℝ) + ‖v‖ ^ 2 = ‖v‖ ^ 2 + 1 by ring, add_pow]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [one_pow, mul_one, ← pow_mul]

/-- **Item 25.7.**  The upper half of tex B Thm 4, with the **explicit** constant `C = 1`:

`M_m(v) ≤ ⟨v⟩^{2m}`.

Termwise, from `1 ≤ C(m, N)` for `N ≤ m`. -/
theorem momentSq_le (m : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    momentSq m v ≤ velocityBracket v ^ (2 * m) := by
  rw [momentSq_eq_sum_pow, velocityBracket_pow_eq_sum]
  refine Finset.sum_le_sum fun N hN => ?_
  have hle : N ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)
  have h1 : (1 : ℝ) ≤ (m.choose N : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hle).ne'
  exact le_mul_of_one_le_right (pow_nonneg (norm_nonneg v) (2 * N)) h1

/-- **Item 25.8.**  The lower half of tex B Thm 4, with the **explicit** constant `c = 2^{-m}`:

`2^{-m} ⟨v⟩^{2m} ≤ M_m(v)`.

Termwise, from `C(m, N) ≤ 2^m` (`Nat.choose_le_two_pow`). -/
theorem le_momentSq (m : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    (2 : ℝ) ^ (-(m : ℤ)) * velocityBracket v ^ (2 * m) ≤ momentSq m v := by
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hkey : ∑ N ∈ Finset.range (m + 1), ‖v‖ ^ (2 * N) * (m.choose N : ℝ)
      ≤ (2 : ℝ) ^ m * ∑ N ∈ Finset.range (m + 1), ‖v‖ ^ (2 * N) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun N _ => ?_
    have h2 : ((m.choose N : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.choose_le_two_pow m N
    calc ‖v‖ ^ (2 * N) * (m.choose N : ℝ)
        ≤ ‖v‖ ^ (2 * N) * (2 : ℝ) ^ m := by
          exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg v) (2 * N))
      _ = (2 : ℝ) ^ m * ‖v‖ ^ (2 * N) := by ring
  rw [momentSq_eq_sum_pow, velocityBracket_pow_eq_sum, zpow_neg, zpow_natCast]
  calc ((2 : ℝ) ^ m)⁻¹ * ∑ N ∈ Finset.range (m + 1), ‖v‖ ^ (2 * N) * (m.choose N : ℝ)
      ≤ ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * ∑ N ∈ Finset.range (m + 1), ‖v‖ ^ (2 * N)) := by
        gcongr
    _ = ∑ N ∈ Finset.range (m + 1), ‖v‖ ^ (2 * N) := by
        field_simp

/-- **Item 25.9.  Tex B Thm 4 — polynomial moment comparability.**

`∃ c C, 0 < c ∧ c ≤ C ∧ ∀ v, c ⟨v⟩^{2m} ≤ M_m(v) ≤ C ⟨v⟩^{2m}`.

The two constants are bound **outside** the `∀ v` (AGENTS "constants uniform-by-type"), and are
additionally *exhibited*: `c = 2^{-m}` and `C = 1` (items 25.7/25.8).  That makes this statement
**stronger** than tex B Thm 4, which only asserts existence.  Word-indexed (weakening (k)). -/
theorem momentComparability (n m : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin n),
      c * velocityBracket v ^ (2 * m) ≤ momentSq m v
        ∧ momentSq m v ≤ C * velocityBracket v ^ (2 * m) := by
  refine ⟨(2 : ℝ) ^ (-(m : ℤ)), 1, by positivity, ?_, fun v => ⟨le_momentSq m v, ?_⟩⟩
  · rw [zpow_neg, zpow_natCast]
    refine inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  · rw [one_mul]
    exact momentSq_le m v

end CylinderFourier
