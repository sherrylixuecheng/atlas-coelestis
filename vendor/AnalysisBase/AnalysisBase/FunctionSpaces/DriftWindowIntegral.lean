import AnalysisBase.FunctionSpaces.OneDimIntegralEstimates
import AnalysisBase.Geometry.PeriodicBox
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket

/-!
# The drift window integral

The transverse-resonance input of a lattice echo estimate, in its `ℝ≥0∞` form.  Along the drift
line `τ ↦ t·k - τ·ℓ` in `EuclideanSpace ℝ (Fin d)` the motion has speed `|ℓ|`, so the time spent
within a fixed distance of the resonance set `{t·k = τ·ℓ}` is `O(1/|ℓ|)`; the Gevrey weight
`exp(-β·‖·‖^s)` makes that quantitative:

`∫_ℝ exp(-β·‖t·k - τ·ℓ‖^s) dτ ≤ W / |ℓ|`  (`ℓ ≠ 0`, `t` fixed), and
`∫_ℝ exp(-β·‖t·k - τ·ℓ‖^s) dt ≤ W / |k|`  (`k ≠ 0`, `τ` fixed),

with one constant `W = W(d, β, s)` uniform in `k`, `ℓ` and in the frozen time variable.  Both
halves are stated and proved separately, on purpose: they are *not* the same statement up to
renaming — the second needs an extra evenness flip, because the drift vector is affine in each
variable with the roles of "offset" and "slope" exchanged.

## Provenance

Source: `IntakeTex/P12_density_reaction_kernel_pedantic.tex` §A.3, `lem:P12-window`
(`eq:P12-window`), with the constant `eq:P12-Wstar`, in the LandauDamping repo.  The P12
blueprint's decision gate **D3** (branch BASE) homes this here rather than in the domain repo:
nothing below mentions a Vlasov equation, a Gevrey radius, or a Landau-damping parameter bundle —
it is a statement about a lattice, a Euclidean norm, and one scalar profile.

**The one recorded weakening.**  The source computes the closed form
`W(β) = 2√d · Γ(1 + 1/s) · β^{-1/s}`.  This module produces `W` **existentially** — `∃ W, 0 ≤ W ∧
…` — establishing finiteness and the `1/|ℓ|` scaling, but not the Gamma-function value.  That is
the repo's constant convention (`AGENTS.md`, "constants uniform-by-type") and it is what the
consumer needs; the named witness `driftWindowConst` is `√d · gevreyLineIntegral β s`, whose
Gamma evaluation is simply not carried out.

## The sup-norm trap

`‖ℓ‖` for `ℓ : Fin d → ℤ` is Mathlib's `Pi` **sup** norm, *not* the source's
`|ℓ| = (∑ⱼ ℓⱼ²)^{1/2}`.  Every statement here writes `latticeNorm ℓ`, which
`CylinderFourier.latticeNorm_eq_sqrt_sum` certifies is the source's `|ℓ|`.  Substituting `‖ℓ‖`
would compile and would make the window bound **false**.

## Main results

* `gevreyLineIntegral` / `gevreyLineIntegral_nonneg` — the whole-line mass
  `∫_ℝ exp(-β·|w|^s) dw` of the scalar Gevrey profile, and its nonnegativity.
* `driftWindowConst` / `driftWindowConst_nonneg` — the window constant `√d · gevreyLineIntegral`,
  and its nonnegativity.
* `exists_coord_of_lattice_norm` — the **max-coordinate selector**: a nonzero lattice point has a
  coordinate `ℓⱼ ≠ 0` with `|ℓ| ≤ √d·|ℓⱼ|`.  Mechanism: `Finset.exists_max_image` picks the
  coordinate maximizing `|ℓᵢ|`, then `∑ᵢ ℓᵢ² ≤ d·ℓⱼ²` and monotonicity of `√`.
* `abs_drift_coord_le_norm` — one coordinate of the drift vector is dominated by its Euclidean
  norm.  Mechanism: `‖v‖² = ∑ᵢ (vᵢ)²` plus `Finset.single_le_sum`.
* `lintegral_exp_neg_rpow_abs_affine` — the scalar core: for `c ≠ 0`,
  `∫⁻ τ, ofReal (exp(-β·|b - c·τ|^s)) = ofReal (gevreyLineIntegral β s / |c|)`.  Mechanism: the
  affine change of variables `OneDimIntegralEstimates.integral_comp_affine_even` on the even
  profile, transported to `ℝ≥0∞` by `ofReal_integral_eq_lintegral_ofReal`.
* `exists_driftWindowConst` — the `dτ` half of `eq:P12-window` (hypothesis `ℓ ≠ 0`, bound
  `W / latticeNorm ℓ`).
* `exists_driftWindowConst'` — the `dt` half of `eq:P12-window` (hypothesis `k ≠ 0`, bound
  `W / latticeNorm k`).

## Namespace

`CylinderFourier`, per decision gate **D3**, so that the bracket/lattice vocabulary these
statements are written in (`latticeNorm`, `latticeToEuclidean`) needs no qualification and no
statement changes if the module is later moved inside the Cylinder tree.
-/

namespace CylinderFourier

open MeasureTheory Set

variable {d : ℕ}

/-! ## The two named constants -/

/-- **The whole-line mass of the scalar Gevrey profile**, `∫_ℝ exp(-β·|w|^s) dw`.  Finite for
`β > 0` and `s > 0` (`OneDimIntegralEstimates.integrable_exp_neg_rpow_abs`); the source's
`eq:P12-Wstar` evaluates it as `2·Γ(1 + 1/s)·β^{-1/s}`, which is deliberately **not** computed
here.  The power is `Real.rpow`. -/
noncomputable def gevreyLineIntegral (β s : ℝ) : ℝ := ∫ w : ℝ, Real.exp (-β * |w| ^ s)

/-- The Gevrey line mass is nonnegative (its integrand is a positive exponential). -/
theorem gevreyLineIntegral_nonneg (β s : ℝ) : 0 ≤ gevreyLineIntegral β s :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- **The drift-window constant** `W = √d · ∫_ℝ exp(-β·|w|^s) dw`.  The `√d` is the loss in
passing from a single coordinate `|ℓⱼ|` to the full lattice norm `|ℓ|`
(`exists_coord_of_lattice_norm`).  Existential in the source's sense: this is *a* finite admissible
constant, not the source's closed form. -/
noncomputable def driftWindowConst (d : ℕ) (β s : ℝ) : ℝ :=
  Real.sqrt (d : ℝ) * gevreyLineIntegral β s

/-- The drift-window constant is nonnegative. -/
theorem driftWindowConst_nonneg (d : ℕ) (β s : ℝ) : 0 ≤ driftWindowConst d β s :=
  mul_nonneg (Real.sqrt_nonneg _) (gevreyLineIntegral_nonneg β s)

/-! ## The max-coordinate selector -/

/-- **Max-coordinate selector for a nonzero lattice point.**  For `0 < d` and `ℓ ≠ 0` there is a
coordinate `j` with

`latticeNorm ℓ ≤ √d · |ℓⱼ|`  and  `(ℓⱼ : ℝ) ≠ 0`.

`latticeNorm` — *not* `‖ℓ‖`, which is the `Pi` sup norm — is the source's `|ℓ|`.

Proof: `Finset.exists_max_image` picks `j` maximizing `|ℓᵢ|`; then `∑ᵢ ℓᵢ² ≤ d·ℓⱼ²` coordinatewise,
and `√` is monotone with `√(d·ℓⱼ²) = √d·|ℓⱼ|`.  Nonvanishing of `ℓⱼ` comes from maximality against
any coordinate where `ℓ` is nonzero. -/
theorem exists_coord_of_lattice_norm (hd : 0 < d) (l : PeriodicBox.LatticeVec d) (hl : l ≠ 0) :
    ∃ j : Fin d, latticeNorm l ≤ Real.sqrt (d : ℝ) * |(l j : ℝ)| ∧ (l j : ℝ) ≠ 0 := by
  -- `Fin d` is nonempty, so a maximizing coordinate exists.
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fin.pos_iff_nonempty.mp hd
  obtain ⟨j, -, hjmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin d)) (fun i => |(l i : ℝ)|) hne
  -- `ℓⱼ ≠ 0`: maximality against any coordinate where `ℓ` does not vanish.
  obtain ⟨i0, hi0⟩ : ∃ i : Fin d, l i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hl
    exact ⟨i, hi⟩
  have hi0R : (0 : ℝ) < |(l i0 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hi0)
  have hjpos : (0 : ℝ) < |(l j : ℝ)| := lt_of_lt_of_le hi0R (hjmax i0 (Finset.mem_univ i0))
  refine ⟨j, ?_, abs_pos.mp hjpos⟩
  -- Coordinatewise `ℓᵢ² ≤ ℓⱼ²`, hence `∑ᵢ ℓᵢ² ≤ d·ℓⱼ²`.
  have hsum : ∑ i, ((l i : ℝ)) ^ 2 ≤ (d : ℝ) * ((l j : ℝ)) ^ 2 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)), ((l i : ℝ)) ^ 2 ≤ ((l j : ℝ)) ^ 2 := by
      intro i _
      have h : |(l i : ℝ)| ≤ |(l j : ℝ)| := hjmax i (Finset.mem_univ i)
      have hi : (0 : ℝ) ≤ |(l i : ℝ)| := abs_nonneg _
      calc ((l i : ℝ)) ^ 2 = |(l i : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ |(l j : ℝ)| ^ 2 := by nlinarith
        _ = ((l j : ℝ)) ^ 2 := sq_abs _
    calc ∑ i, ((l i : ℝ)) ^ 2 ≤ ∑ _i : Fin d, ((l j : ℝ)) ^ 2 := Finset.sum_le_sum hterm
      _ = (d : ℝ) * ((l j : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Take square roots.
  calc latticeNorm l = Real.sqrt (∑ i, ((l i : ℝ)) ^ 2) := latticeNorm_eq_sqrt_sum l
    _ ≤ Real.sqrt ((d : ℝ) * ((l j : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (d : ℝ) * |(l j : ℝ)| := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq_eq_abs]

/-- **A coordinate of the drift vector is dominated by its Euclidean norm.**  For lattice points
`k, ℓ` and reals `t, τ`, the `j`-th coordinate of `t·k - τ·ℓ` (viewed in `EuclideanSpace`) obeys

`|t·kⱼ - τ·ℓⱼ| ≤ ‖t • latticeToEuclidean k - τ • latticeToEuclidean ℓ‖`.

Proof: `‖v‖² = ∑ᵢ (vᵢ)²` (from `EuclideanSpace.norm_eq`), then `Finset.single_le_sum` and
monotonicity of `√`. -/
theorem abs_drift_coord_le_norm (k l : PeriodicBox.LatticeVec d) (t τ : ℝ) (j : Fin d) :
    |t * (k j : ℝ) - τ * (l j : ℝ)|
      ≤ ‖t • latticeToEuclidean k - τ • latticeToEuclidean l‖ := by
  set v : EuclideanSpace ℝ (Fin d) :=
    t • latticeToEuclidean k - τ • latticeToEuclidean l with hv
  have hvj : v j = t * (k j : ℝ) - τ * (l j : ℝ) := by
    simp [hv, latticeToEuclidean_apply]
  have hnormsq : ‖v‖ ^ 2 = ∑ i, (v i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hle : (v j) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [hnormsq]
    exact Finset.single_le_sum (f := fun i => (v i) ^ 2) (fun i _ => sq_nonneg (v i))
      (Finset.mem_univ j)
  calc |t * (k j : ℝ) - τ * (l j : ℝ)| = |v j| := by rw [hvj]
    _ = Real.sqrt ((v j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (‖v‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = ‖v‖ := Real.sqrt_sq (norm_nonneg v)

/-! ## The scalar core -/

/-- **The scalar drift-window integral, in `ℝ≥0∞`.**  For `β > 0`, `s > 0` and a nonzero slope
`c`,

`∫⁻ τ, ofReal (exp(-β·|b - c·τ|^s)) = ofReal (gevreyLineIntegral β s / |c|)`.

An identity, not merely a bound: the affine substitution `w = b - c·τ` is exact.  Powers are
`Real.rpow`.

Proof: `OneDimIntegralEstimates.integral_comp_affine_even` at the even integrable profile
`w ↦ exp(-β·|w|^s)` evaluates the Bochner integral as `|c|⁻¹ · gevreyLineIntegral β s`; the
nonnegative integrand is transported to `∫⁻` by `ofReal_integral_eq_lintegral_ofReal`. -/
theorem lintegral_exp_neg_rpow_abs_affine {β s : ℝ} (hβ : 0 < β) (hs0 : 0 < s) (b : ℝ) {c : ℝ}
    (hc : c ≠ 0) :
    (∫⁻ τ : ℝ, ENNReal.ofReal (Real.exp (-β * |b - c * τ| ^ s)))
      = ENNReal.ofReal (gevreyLineIntegral β s / |c|) := by
  have hF0int : Integrable (fun w : ℝ => Real.exp (-β * |w| ^ s)) :=
    OneDimIntegralEstimates.integrable_exp_neg_rpow_abs hβ hs0
  have hF0even : ∀ w : ℝ, Real.exp (-β * |(-w)| ^ s) = Real.exp (-β * |w| ^ s) := by
    intro w; rw [abs_neg]
  obtain ⟨hint, hval⟩ :=
    OneDimIntegralEstimates.integral_comp_affine_even hc (fun w : ℝ => Real.exp (-β * |w| ^ s))
      hF0int hF0even
  -- Beta-reduced restatements, so that `rw` has syntactic matches to work with.
  have hint' : Integrable (fun τ : ℝ => Real.exp (-β * |b - c * τ| ^ s)) := hint
  have hval' : (∫ τ : ℝ, Real.exp (-β * |b - c * τ| ^ s))
      = |c|⁻¹ * ∫ w : ℝ, Real.exp (-β * |w| ^ s) := hval
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ)] fun τ : ℝ => Real.exp (-β * |b - c * τ| ^ s) :=
    Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint' hnn, hval']
  simp only [gevreyLineIntegral]
  rw [div_eq_inv_mul]

/-! ## The two halves of the window bound -/

/-- **Drift window, `dτ` half** (P12 `lem:P12-window`, first display of `eq:P12-window`).  For
`0 < d`, `β > 0` and `s > 0` there is a single constant `W ≥ 0` — uniform in both lattice points
and in the frozen time `t` — with

`∫⁻ τ, ofReal (exp(-β·‖t·k - τ·ℓ‖^s)) ≤ ofReal (W / latticeNorm ℓ)`  for every `ℓ ≠ 0`.

`latticeNorm ℓ` is the source's `|ℓ|`; `‖ℓ‖` would be the `Pi` sup norm and would make this false.

Proof: `exists_coord_of_lattice_norm` picks `j` with `ℓⱼ ≠ 0` and `|ℓ| ≤ √d·|ℓⱼ|`;
`abs_drift_coord_le_norm` plus antitonicity of `r ↦ exp(-β·r^s)` majorizes the integrand
pointwise by `exp(-β·|t·kⱼ - ℓⱼ·τ|^s)`; `lintegral_exp_neg_rpow_abs_affine` evaluates that as
`gevreyLineIntegral β s / |ℓⱼ|`; and `1/|ℓⱼ| ≤ √d/|ℓ|` converts the coordinate denominator into
the lattice one. -/
theorem exists_driftWindowConst (hd : 0 < d) {β s : ℝ} (hβ : 0 < β) (hs0 : 0 < s) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (k l : PeriodicBox.LatticeVec d), l ≠ 0 → ∀ t : ℝ,
      (∫⁻ τ : ℝ, ENNReal.ofReal
          (Real.exp (-β * ‖t • latticeToEuclidean k - τ • latticeToEuclidean l‖ ^ s)))
        ≤ ENNReal.ofReal (W / latticeNorm l) := by
  refine ⟨driftWindowConst d β s, driftWindowConst_nonneg d β s, ?_⟩
  intro k l hl t
  obtain ⟨j, hj, hlj⟩ := exists_coord_of_lattice_norm hd l hl
  have hljpos : (0 : ℝ) < |(l j : ℝ)| := abs_pos.mpr hlj
  have hNpos : 0 < latticeNorm l := latticeNorm_pos hl
  -- Pointwise majorant: drop from the full drift vector to its `j`-th coordinate.
  have hpt : ∀ τ : ℝ,
      ENNReal.ofReal (Real.exp (-β * ‖t • latticeToEuclidean k - τ • latticeToEuclidean l‖ ^ s))
        ≤ ENNReal.ofReal (Real.exp (-β * |t * (k j : ℝ) - (l j : ℝ) * τ| ^ s)) := by
    intro τ
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hcoord : |t * (k j : ℝ) - (l j : ℝ) * τ|
        ≤ ‖t • latticeToEuclidean k - τ • latticeToEuclidean l‖ := by
      rw [show t * (k j : ℝ) - (l j : ℝ) * τ = t * (k j : ℝ) - τ * (l j : ℝ) by ring]
      exact abs_drift_coord_le_norm k l t τ j
    have hrpow : |t * (k j : ℝ) - (l j : ℝ) * τ| ^ s
        ≤ ‖t • latticeToEuclidean k - τ • latticeToEuclidean l‖ ^ s :=
      Real.rpow_le_rpow (abs_nonneg _) hcoord hs0.le
    have hmul := mul_le_mul_of_nonneg_left hrpow hβ.le
    linarith
  -- `1/|ℓⱼ| ≤ √d/|ℓ|`, which is what turns the coordinate denominator into the lattice one.
  have hconst : gevreyLineIntegral β s / |(l j : ℝ)|
      ≤ driftWindowConst d β s / latticeNorm l := by
    have hG : 0 ≤ gevreyLineIntegral β s := gevreyLineIntegral_nonneg β s
    rw [div_le_div_iff₀ hljpos hNpos, driftWindowConst]
    nlinarith [mul_le_mul_of_nonneg_left hj hG]
  calc (∫⁻ τ : ℝ, ENNReal.ofReal
          (Real.exp (-β * ‖t • latticeToEuclidean k - τ • latticeToEuclidean l‖ ^ s)))
      ≤ ∫⁻ τ : ℝ, ENNReal.ofReal (Real.exp (-β * |t * (k j : ℝ) - (l j : ℝ) * τ| ^ s)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (gevreyLineIntegral β s / |(l j : ℝ)|) :=
        lintegral_exp_neg_rpow_abs_affine hβ hs0 (t * (k j : ℝ)) hlj
    _ ≤ ENNReal.ofReal (driftWindowConst d β s / latticeNorm l) :=
        ENNReal.ofReal_le_ofReal hconst

/-- **Drift window, `dt` half** (P12 `lem:P12-window`, second display of `eq:P12-window`).  The
companion of `exists_driftWindowConst` with the roles of `(t, k)` and `(τ, ℓ)` exchanged: the
hypothesis is `k ≠ 0`, the integration variable is `t`, and the bound is `W / latticeNorm k`.

**Written out, not deduced "by symmetry."**  The drift vector `t·k - τ·ℓ` is affine in each
variable but with the offset and slope roles swapped, so as a function of `t` the relevant scalar
is `τ·ℓⱼ - kⱼ·t`, which is the *negative* of the one appearing in the `dτ` half.  The extra step
is an evenness flip (`|x| = |-x|`) that has no counterpart there; the source's own machine-check
list warns against asserting this direction without proving it.

Proof: as in `exists_driftWindowConst`, with the selector applied to `k`, and with
`|t·kⱼ - τ·ℓⱼ| = |τ·ℓⱼ - kⱼ·t|` inserted before the affine evaluation. -/
theorem exists_driftWindowConst' (hd : 0 < d) {β s : ℝ} (hβ : 0 < β) (hs0 : 0 < s) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (k l : PeriodicBox.LatticeVec d), k ≠ 0 → ∀ τ : ℝ,
      (∫⁻ t : ℝ, ENNReal.ofReal
          (Real.exp (-β * ‖t • latticeToEuclidean k - τ • latticeToEuclidean l‖ ^ s)))
        ≤ ENNReal.ofReal (W / latticeNorm k) := by
  refine ⟨driftWindowConst d β s, driftWindowConst_nonneg d β s, ?_⟩
  intro k l hk τ
  obtain ⟨j, hj, hkj⟩ := exists_coord_of_lattice_norm hd k hk
  have hkjpos : (0 : ℝ) < |(k j : ℝ)| := abs_pos.mpr hkj
  have hNpos : 0 < latticeNorm k := latticeNorm_pos hk
  -- Pointwise majorant.  Note the scalar is `τ·ℓⱼ - kⱼ·t`, the NEGATIVE of the one appearing in
  -- `exists_driftWindowConst`; the flip is `abs_neg` and has no counterpart there.
  have hpt : ∀ t : ℝ,
      ENNReal.ofReal (Real.exp (-β * ‖t • latticeToEuclidean k - τ • latticeToEuclidean l‖ ^ s))
        ≤ ENNReal.ofReal (Real.exp (-β * |τ * (l j : ℝ) - (k j : ℝ) * t| ^ s)) := by
    intro t
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hcoord : |τ * (l j : ℝ) - (k j : ℝ) * t|
        ≤ ‖t • latticeToEuclidean k - τ • latticeToEuclidean l‖ := by
      rw [show τ * (l j : ℝ) - (k j : ℝ) * t = -(t * (k j : ℝ) - τ * (l j : ℝ)) by ring, abs_neg]
      exact abs_drift_coord_le_norm k l t τ j
    have hrpow : |τ * (l j : ℝ) - (k j : ℝ) * t| ^ s
        ≤ ‖t • latticeToEuclidean k - τ • latticeToEuclidean l‖ ^ s :=
      Real.rpow_le_rpow (abs_nonneg _) hcoord hs0.le
    have hmul := mul_le_mul_of_nonneg_left hrpow hβ.le
    linarith
  -- `1/|kⱼ| ≤ √d/|k|`.
  have hconst : gevreyLineIntegral β s / |(k j : ℝ)|
      ≤ driftWindowConst d β s / latticeNorm k := by
    have hG : 0 ≤ gevreyLineIntegral β s := gevreyLineIntegral_nonneg β s
    rw [div_le_div_iff₀ hkjpos hNpos, driftWindowConst]
    nlinarith [mul_le_mul_of_nonneg_left hj hG]
  calc (∫⁻ t : ℝ, ENNReal.ofReal
          (Real.exp (-β * ‖t • latticeToEuclidean k - τ • latticeToEuclidean l‖ ^ s)))
      ≤ ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-β * |τ * (l j : ℝ) - (k j : ℝ) * t| ^ s)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (gevreyLineIntegral β s / |(k j : ℝ)|) :=
        lintegral_exp_neg_rpow_abs_affine hβ hs0 (τ * (l j : ℝ)) hkj
    _ ≤ ENNReal.ofReal (driftWindowConst d β s / latticeNorm k) :=
        ENNReal.ofReal_le_ofReal hconst

end CylinderFourier
