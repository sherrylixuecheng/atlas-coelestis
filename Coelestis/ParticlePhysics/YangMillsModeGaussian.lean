import Coelestis.ParticlePhysics.YangMillsSectorNormalForm
import Coelestis.RateTheory.InstantonRateLaplace

set_option autoImplicit false

/-!
# PP-13: rotation-invariant sector heat trace, finite Gaussian integrals and the forced running coupling

Sixth step of the PP-13 derivation chain. It replaces three remaining inputs by theorems.

* **Rotation as a statement about the whole heat trace.** The heat-trace density of one abelian
  sector (`sectorHeatTrace`) is defined from the rotation invariants `-½ tr F²` and `½ tr F⁴` of
  the field alone. It is unchanged by every orthogonal rotation `F ↦ QᵀFQ`, for every proper time
  `s` (`sectorHeatTrace_rotation`), not only in its `a₂` coefficient. For the block form it is the
  product of the two Landau plane factors (`sectorHeatTrace_block`), so by the orthogonal normal
  form every sector's heat trace is, for every `s`, that of a two-plane field
  (`sectorHeatTrace_eq_normalForm`, `sectorHeatTrace_eq_twoPlane`).
* **Gaussian integral = product of mode weights, for every finite truncation.** For a
  positive-definite real symmetric `N × N` operator `A`, Mathlib's Gaussian integral and the
  spectral theorem give `-log (∫ e^{-⟨x,Ax⟩/2} dx / (2π)^{N/2}) = Σᵢ ½ log λᵢ`
  (`gaussian_neg_log_eq_sum_eigenvalues`, diagonal case `gaussian_diagonal_neg_log`). Removing the
  proper-time cut-offs, the per-mode weights `w(λᵢ) - w(1)` sum to exactly this
  (`truncated_modeWeights_gaussian`, `truncated_modeWeights_gaussian_posDef`), in particular for
  any finite set of positive torus modes (`torus_truncation_gaussian`). The regularised action is
  the limit of the truncated weighted mode sums over finite mode sets
  (`modeAction_truncation_limit`).
* **The matching condition forces the running coupling.** The explicit coupling
  `g(μ) = (1/g₀² + (b₀/8π²) log(μ/Λ))^{-1/2}` satisfies `g(Λ) = g₀` and solves
  `μ dg/dμ = -b₀ g³/(16π²)` wherever the bracket is positive (`oneLoopRunning_solves`); two
  positive solutions on `μ > a` that agree at `Λ` coincide (`beta_solution_unique`).

Setting: flat Euclidean space, constant abelian sectors, natural units; Gaussian integrals over
`ℝ^N` with Lebesgue measure. Not covered: unitary equivalence of the continuum operators `-D²` for
`F` and `QᵀFQ` (the statement here is equality of the heat traces for all `s`); Gaussian
truncations need positive eigenvalues, so Nielsen–Olesen modes (`e > b`) are excluded; the
infinite-dimensional Gaussian integral is defined as the limit over truncations; the explicit
solution exists only below the Landau pole (for `b₀ > 0`, above `Λ_QCD`).
-/

namespace Coelestis.ParticlePhysics

open Matrix Filter Topology

/-! ## (1) Heat trace of a sector as a rotation-invariant function of `F` -/

/-- `b² + c² = -½ tr F²` for a constant abelian field `F`. -/
noncomputable def fieldInvariantP (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := -trace (M * M) / 2

/-- `b⁴ + c⁴ = ½ tr F⁴`. -/
noncomputable def fieldInvariantQ (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := trace (M * M * (M * M)) / 2

/-- Larger of `b², c²`, from the invariants. -/
noncomputable def fieldPlaneSqHi (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (fieldInvariantP M + Real.sqrt (2 * fieldInvariantQ M - fieldInvariantP M ^ 2)) / 2

/-- Smaller of `b², c²`, from the invariants. -/
noncomputable def fieldPlaneSqLo (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (fieldInvariantP M - Real.sqrt (2 * fieldInvariantQ M - fieldInvariantP M ^ 2)) / 2

/-- Heat-trace density of one abelian sector with constant field `F` and spin coupling `e`,
  defined from the rotation invariants of `F`: `Π_planes (s bᵢ / sinh s bᵢ) e^{se} / (4πs)²`. -/
noncomputable def sectorHeatTrace (M : Matrix (Fin 4) (Fin 4) ℝ) (e s : ℝ) : ℝ :=
  planeFactor (Real.sqrt (fieldPlaneSqHi M)) s * planeFactor (Real.sqrt (fieldPlaneSqLo M)) s /
    (4 * Real.pi * s) ^ 2 * Real.exp (s * e)

private lemma trace_orthogonal_conj (Q X : Matrix (Fin 4) (Fin 4) ℝ) (hQQ : Qᵀ * Q = 1) :
    trace (Qᵀ * X * Q) = trace X := by
  have hQQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQQ
  rw [trace_mul_comm, ← Matrix.mul_assoc, hQQ', Matrix.one_mul]

private lemma conj_mul_conj (Q X Y : Matrix (Fin 4) (Fin 4) ℝ) (hQQ : Qᵀ * Q = 1) :
    Qᵀ * X * Q * (Qᵀ * Y * Q) = Qᵀ * (X * Y) * Q := by
  have hQQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQQ
  calc Qᵀ * X * Q * (Qᵀ * Y * Q) = Qᵀ * X * (Q * Qᵀ) * Y * Q := by simp only [Matrix.mul_assoc]
    _ = Qᵀ * (X * Y) * Q := by rw [hQQ', Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **Rotation invariance of the sector heat trace**: for every orthogonal `Q` and every `s`, the
  rotated field `QᵀFQ` has the same heat trace as `F`. -/
theorem sectorHeatTrace_rotation (M Q : Matrix (Fin 4) (Fin 4) ℝ) (hQQ : Qᵀ * Q = 1) (e s : ℝ) :
    sectorHeatTrace (Qᵀ * M * Q) e s = sectorHeatTrace M e s := by
  have hP : fieldInvariantP (Qᵀ * M * Q) = fieldInvariantP M := by
    simp only [fieldInvariantP, conj_mul_conj Q M M hQQ, trace_orthogonal_conj Q _ hQQ]
  have hQ : fieldInvariantQ (Qᵀ * M * Q) = fieldInvariantQ M := by
    simp only [fieldInvariantQ, conj_mul_conj Q M M hQQ, conj_mul_conj Q (M * M) (M * M) hQQ,
      trace_orthogonal_conj Q _ hQQ]
  simp only [sectorHeatTrace, fieldPlaneSqHi, fieldPlaneSqLo, hP, hQ]

private lemma planeFactor_abs (b s : ℝ) : planeFactor |b| s = planeFactor b s := by
  rcases abs_choice b with h | h
  · rw [h]
  · rw [h]
    by_cases hb : b = 0
    · subst hb; simp
    · have hb' : -b ≠ 0 := neg_ne_zero.mpr hb
      simp only [planeFactor, hb, hb', ↓reduceIte, mul_neg, Real.sinh_neg, neg_div_neg_eq]

private lemma planeFactor_sqrt_sq (b s : ℝ) : planeFactor (Real.sqrt (b ^ 2)) s = planeFactor b s := by
  rw [Real.sqrt_sq_eq_abs, planeFactor_abs]

private lemma twoPlaneBlock_sq_trace (b c : ℝ) :
    trace (twoPlaneBlock b c * twoPlaneBlock b c) = -(2 * b ^ 2 + 2 * c ^ 2) := by
  simp [twoPlaneBlock, trace, Matrix.mul_apply, Fin.sum_univ_four]
  ring

private lemma twoPlaneBlock_four_trace (b c : ℝ) :
    trace (twoPlaneBlock b c * twoPlaneBlock b c * (twoPlaneBlock b c * twoPlaneBlock b c)) =
      2 * b ^ 4 + 2 * c ^ 4 := by
  simp [twoPlaneBlock, trace, Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- For the block form the invariant heat trace is the product of the two plane factors. -/
theorem sectorHeatTrace_block (b c e s : ℝ) :
    sectorHeatTrace (twoPlaneBlock b c) e s =
      planeFactor b s * planeFactor c s / (4 * Real.pi * s) ^ 2 * Real.exp (s * e) := by
  have hP : fieldInvariantP (twoPlaneBlock b c) = b ^ 2 + c ^ 2 := by
    rw [fieldInvariantP, twoPlaneBlock_sq_trace]; ring
  have hQ : fieldInvariantQ (twoPlaneBlock b c) = b ^ 4 + c ^ 4 := by
    rw [fieldInvariantQ, twoPlaneBlock_four_trace]; ring
  have hDisc : Real.sqrt (2 * (b ^ 4 + c ^ 4) - (b ^ 2 + c ^ 2) ^ 2) = |b ^ 2 - c ^ 2| := by
    rw [← Real.sqrt_sq_eq_abs]; congr 1; ring
  simp only [sectorHeatTrace, fieldPlaneSqHi, fieldPlaneSqLo, hP, hQ, hDisc]
  rcases le_total (c ^ 2) (b ^ 2) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have h1 : (b ^ 2 + c ^ 2 + (b ^ 2 - c ^ 2)) / 2 = b ^ 2 := by ring
    have h2 : (b ^ 2 + c ^ 2 - (b ^ 2 - c ^ 2)) / 2 = c ^ 2 := by ring
    rw [h1, h2, planeFactor_sqrt_sq, planeFactor_sqrt_sq]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have h1 : (b ^ 2 + c ^ 2 + -(b ^ 2 - c ^ 2)) / 2 = c ^ 2 := by ring
    have h2 : (b ^ 2 + c ^ 2 - -(b ^ 2 - c ^ 2)) / 2 = b ^ 2 := by ring
    rw [h1, h2, planeFactor_sqrt_sq, planeFactor_sqrt_sq]
    ring

/-- **Every sector's heat trace is the two-plane heat trace of its normal form, for every `s`.** -/
theorem sectorHeatTrace_eq_normalForm (M : Matrix (Fin 4) (Fin 4) ℝ) (hAnti : Mᵀ = -M) (e : ℝ) :
    ∃ b c : ℝ, ∀ s, sectorHeatTrace M e s =
      planeFactor b s * planeFactor c s / (4 * Real.pi * s) ^ 2 * Real.exp (s * e) := by
  obtain ⟨Q, hQQ, b, c, hNF⟩ := antisymm_normal_form M hAnti
  refine ⟨b, c, fun s => ?_⟩
  rw [← sectorHeatTrace_rotation M Q hQQ, hNF, sectorHeatTrace_block]

/-- The invariant sector heat trace is the `k = 1` two-plane heat trace of the normal form. -/
theorem sectorHeatTrace_eq_twoPlane (b c e s : ℝ) :
    sectorHeatTrace (twoPlaneBlock b c) e s =
      twoPlaneHeatTrace (fun _ : Fin 1 => b) (fun _ => c) (fun _ => e) s := by
  rw [sectorHeatTrace_block, twoPlaneHeatTrace]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  ring

/-! ## (2) Finite Gaussian integrals as products of per-mode weights -/

/-- `-log` of the normalised Gaussian integral of a positive-definite operator is `Σ ½ log λᵢ`
  over its eigenvalues. -/
theorem gaussian_neg_log_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    -Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card ι)) =
      ∑ i, 1 / 2 * Real.log (hA.1.eigenvalues i) := by
  rw [Coelestis.RateTheory.gaussian_integral_posDef A hA 1 one_pos, mul_one]
  have hDet : A.det = ∏ i, hA.1.eigenvalues i := by
    rw [hA.1.det_eq_prod_eigenvalues]; simp
  have hEv : ∀ i, 0 < hA.1.eigenvalues i := hA.eigenvalues_pos
  have hProd : 0 < ∏ i, hA.1.eigenvalues i := Finset.prod_pos fun i _ => hEv i
  have hPow : (0 : ℝ) < (2 * Real.pi) ^ Fintype.card ι := by positivity
  rw [hDet, Real.sqrt_div' _ hProd.le, div_div_cancel_left₀ (Real.sqrt_pos.mpr hPow).ne',
    Real.log_inv, neg_neg, Real.log_sqrt hProd.le,
    Real.log_prod (fun i _ => (hEv i).ne'), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The same for an explicitly diagonal operator with positive eigenvalues `λᵢ`. -/
theorem gaussian_diagonal_neg_log {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℝ)
    (hPos : ∀ i, 0 < lam i) :
    -Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (diagonal lam *ᵥ x)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card ι)) = ∑ i, 1 / 2 * Real.log (lam i) := by
  have hA : (diagonal lam).PosDef := posDef_diagonal_iff.mpr hPos
  rw [Coelestis.RateTheory.gaussian_integral_posDef _ hA 1 one_pos, mul_one, det_diagonal]
  have hProd : 0 < ∏ i, lam i := Finset.prod_pos fun i _ => hPos i
  have hPow : (0 : ℝ) < (2 * Real.pi) ^ Fintype.card ι := by positivity
  rw [Real.sqrt_div' _ hProd.le, div_div_cancel_left₀ (Real.sqrt_pos.mpr hPow).ne',
    Real.log_inv, neg_neg, Real.log_sqrt hProd.le,
    Real.log_prod (fun i _ => (hPos i).ne'), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Finite truncation: Gaussian integral = product of mode weights.** For finitely many positive
  modes, the sum of the proper-time weights (relative to the reference eigenvalue `1`) tends, as
  the cut-offs are removed, to `-log` of the normalised Gaussian integral of the diagonal operator. -/
theorem truncated_modeWeights_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ι → ℝ)
    (hPos : ∀ i, 0 < lam i) :
    Tendsto (fun p : ℝ × ℝ => ∑ i, (modeWeight (lam i) p.1 p.2 - modeWeight 1 p.1 p.2))
      ((𝓝[>] 0) ×ˢ atTop)
      (𝓝 (-Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (diagonal lam *ᵥ x)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card ι)))) := by
  rw [gaussian_diagonal_neg_log lam hPos]
  exact tendsto_finsetSum _ fun i _ => modeWeight_sub_tendsto (lam i) (hPos i)

/-- The same for a general positive-definite operator, through its eigenvalues. -/
theorem truncated_modeWeights_gaussian_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    Tendsto (fun p : ℝ × ℝ =>
        ∑ i, (modeWeight (hA.1.eigenvalues i) p.1 p.2 - modeWeight 1 p.1 p.2))
      ((𝓝[>] 0) ×ˢ atTop)
      (𝓝 (-Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card ι)))) := by
  rw [gaussian_neg_log_eq_sum_eigenvalues A hA]
  exact tendsto_finsetSum _ fun i _ => modeWeight_sub_tendsto _ (hA.eigenvalues_pos i)

/-- **Torus truncations.** For any finite set `S` of torus modes of one sector with positive
  eigenvalues, the truncated weight sum is `-log` of the normalised Gaussian integral over those
  modes once the cut-offs are removed. -/
theorem torus_truncation_gaussian (b e L : ℝ) (S : Finset (ℕ × ℤ × ℤ))
    (hPos : ∀ x ∈ S, 0 < torusEigenvalue b e L x) :
    Tendsto (fun p : ℝ × ℝ => ∑ x : S,
        (modeWeight (torusEigenvalue b e L x) p.1 p.2 - modeWeight 1 p.1 p.2))
      ((𝓝[>] 0) ×ˢ atTop)
      (𝓝 (-Real.log ((∫ y : S → ℝ, Real.exp (-(y ⬝ᵥ
          (diagonal (fun x : S => torusEigenvalue b e L x) *ᵥ y)) / (2 * 1))) /
        Real.sqrt ((2 * Real.pi) ^ Fintype.card S)))) := by
  classical
  exact truncated_modeWeights_gaussian (fun x : S => torusEigenvalue b e L x)
    (fun x => hPos x x.2)

/-- The regularised torus action is the limit of its truncated weighted mode sums over finite sets
  of modes. -/
theorem modeAction_truncation_limit {k : ℕ} (b e : Fin k → ℝ) (hb : ∀ j, 0 < b j) {L Λ μ : ℝ}
    (hL : 0 < L) (hΛ : 0 < Λ) (hμ : 0 < μ) :
    Tendsto (fun S : Finset (ℕ × ℤ × ℤ) => ∑ x ∈ S, ∑ j, b j / (2 * Real.pi * L ^ 2) *
        modeWeight (torusEigenvalue (b j) (e j) L x) (1 / Λ ^ 2) (1 / μ ^ 2))
      atTop (𝓝 (modeAction b e L Λ μ)) :=
  modeAction_eq_sum_modeWeights b e hb hL hΛ hμ

/-! ## (3) The matching condition is the unique solution of the β-function equation -/

/-- Explicit one-loop running coupling `(1/g₀² + (b₀/(8π²)) log(μ/Λ))^{-1/2}`. -/
noncomputable def oneLoopRunning (g₀ Λ b₀ μ : ℝ) : ℝ :=
  (1 / g₀ ^ 2 + b₀ / (8 * Real.pi ^ 2) * Real.log (μ / Λ)) ^ (-(1 / 2 : ℝ))

/-- Existence: where `1/g₀² + (b₀/(8π²)) log(μ/Λ) > 0`, the explicit coupling solves
  `μ dg/dμ = -b₀ g³/(16π²)`, and `g(Λ) = g₀`. -/
theorem oneLoopRunning_solves (g₀ Λ b₀ : ℝ) (hg₀ : 0 < g₀) (hΛ : 0 < Λ) :
    oneLoopRunning g₀ Λ b₀ Λ = g₀ ∧
    ∀ μ, 0 < μ → 0 < 1 / g₀ ^ 2 + b₀ / (8 * Real.pi ^ 2) * Real.log (μ / Λ) →
      HasDerivAt (oneLoopRunning g₀ Λ b₀)
        (-b₀ * oneLoopRunning g₀ Λ b₀ μ ^ 3 / (16 * Real.pi ^ 2) / μ) μ := by
  refine ⟨?_, fun μ hμ hPos => ?_⟩
  · rw [oneLoopRunning, div_self hΛ.ne', Real.log_one, mul_zero, add_zero, one_div,
      Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hg₀.le]
    norm_num
    rw [Real.rpow_neg_one, inv_inv]
  · set u : ℝ → ℝ := fun x => 1 / g₀ ^ 2 + b₀ / (8 * Real.pi ^ 2) * Real.log (x / Λ)
    have hu : HasDerivAt u (b₀ / (8 * Real.pi ^ 2) * (1 / μ)) μ := by
      have h := ((hasDerivAt_id' μ).div_const Λ).log (by positivity)
      have h2 := h.const_mul (b₀ / (8 * Real.pi ^ 2))
      have h3 := h2.const_add (1 / g₀ ^ 2)
      convert h3 using 1
      field_simp
    have hR := hu.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hPos.ne')
    have hEq : oneLoopRunning g₀ Λ b₀ = fun x => u x ^ (-(1 / 2 : ℝ)) := rfl
    rw [hEq]
    convert hR using 1
    have hv : 0 < u μ := hPos
    rw [show (u μ ^ (-(1 / 2 : ℝ))) ^ 3 = u μ ^ (-(1 / 2 : ℝ) - 1) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]; norm_num]
    field_simp
    ring

/-- Uniqueness: two positive differentiable solutions of `μ dg/dμ = -b₀ g³/(16π²)` on `μ > a`
  (with `0 ≤ a < Λ`) that agree at `Λ` agree everywhere on `μ > a`. -/
theorem beta_solution_unique (g₁ g₂ g₁' g₂' : ℝ → ℝ) (Λ b₀ a : ℝ) (ha : 0 ≤ a) (haΛ : a < Λ)
    (hPos₁ : ∀ μ, a < μ → 0 < g₁ μ) (hPos₂ : ∀ μ, a < μ → 0 < g₂ μ)
    (hD₁ : ∀ μ, a < μ → HasDerivAt g₁ (g₁' μ) μ) (hD₂ : ∀ μ, a < μ → HasDerivAt g₂ (g₂' μ) μ)
    (hB₁ : ∀ μ, a < μ → μ * g₁' μ = -b₀ * g₁ μ ^ 3 / (16 * Real.pi ^ 2))
    (hB₂ : ∀ μ, a < μ → μ * g₂' μ = -b₀ * g₂ μ ^ 3 / (16 * Real.pi ^ 2))
    (hInit : g₁ Λ = g₂ Λ) : ∀ μ, a < μ → g₁ μ = g₂ μ := by
  -- `h_i(μ) = 1/g_i² - (b₀/(8π²)) log μ` has zero derivative on `μ > a`
  have hZero : ∀ (g g' : ℝ → ℝ), (∀ μ, a < μ → 0 < g μ) → (∀ μ, a < μ → HasDerivAt g (g' μ) μ) →
      (∀ μ, a < μ → μ * g' μ = -b₀ * g μ ^ 3 / (16 * Real.pi ^ 2)) →
      ∀ x, a < x → HasDerivAt (fun x => 1 / g x ^ 2 - b₀ / (8 * Real.pi ^ 2) * Real.log x) 0 x := by
    intro g g' hP hD hB x hx
    have hx0 : 0 < x := lt_of_le_of_lt ha hx
    have h1 := ((hD x hx).pow 2).inv (pow_ne_zero 2 (hP x hx).ne')
    have h2 := (Real.hasDerivAt_log hx0.ne').const_mul (b₀ / (8 * Real.pi ^ 2))
    have h := h1.sub h2
    have hFun : (fun x => 1 / g x ^ 2 - b₀ / (8 * Real.pi ^ 2) * Real.log x) =
        (fun x => g x ^ 2)⁻¹ - fun x => b₀ / (8 * Real.pi ^ 2) * Real.log x := by
      funext y; simp [one_div]
    rw [hFun]
    convert h using 1
    have hgx := hP x hx
    have hg' : g' x = -b₀ * g x ^ 3 / (16 * Real.pi ^ 2) / x := by
      rw [eq_div_iff hx0.ne', mul_comm]; exact hB x hx
    rw [hg']
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hConst : ∀ (g g' : ℝ → ℝ), (∀ μ, a < μ → 0 < g μ) →
      (∀ μ, a < μ → HasDerivAt g (g' μ) μ) →
      (∀ μ, a < μ → μ * g' μ = -b₀ * g μ ^ 3 / (16 * Real.pi ^ 2)) → ∀ x y, a < x → x < y →
      1 / g x ^ 2 - b₀ / (8 * Real.pi ^ 2) * Real.log x =
        1 / g y ^ 2 - b₀ / (8 * Real.pi ^ 2) * Real.log y := by
    intro g g' hP hD hB x y hx hxy
    obtain ⟨c, hc, hcEq⟩ := exists_hasDerivAt_eq_slope
      (fun x => 1 / g x ^ 2 - b₀ / (8 * Real.pi ^ 2) * Real.log x) (fun _ => 0) hxy
      (fun z hz => (hZero g g' hP hD hB z (lt_of_lt_of_le hx hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hZero g g' hP hD hB z (lt_trans hx hz.1))
    have hne : y - x ≠ 0 := (sub_pos.mpr hxy).ne'
    rw [eq_comm, div_eq_zero_iff] at hcEq
    rcases hcEq with h | h
    · linarith
    · exact absurd h hne
  have hEqAt : ∀ μ, a < μ → 1 / g₁ μ ^ 2 = 1 / g₂ μ ^ 2 := by
    intro μ hμ
    have hΛa : a < Λ := haΛ
    rcases lt_trichotomy μ Λ with hlt | heq | hgt
    · have h1 := hConst g₁ g₁' hPos₁ hD₁ hB₁ μ Λ hμ hlt
      have h2 := hConst g₂ g₂' hPos₂ hD₂ hB₂ μ Λ hμ hlt
      rw [hInit] at h1
      linarith
    · subst heq; rw [hInit]
    · have h1 := hConst g₁ g₁' hPos₁ hD₁ hB₁ Λ μ hΛa hgt
      have h2 := hConst g₂ g₂' hPos₂ hD₂ hB₂ Λ μ hΛa hgt
      rw [hInit] at h1
      linarith
  intro μ hμ
  have h := hEqAt μ hμ
  have hp1 := hPos₁ μ hμ
  have hp2 := hPos₂ μ hμ
  have hsq : g₁ μ ^ 2 = g₂ μ ^ 2 := by
    field_simp at h; linarith
  exact (pow_left_inj₀ hp1.le hp2.le two_ne_zero).mp hsq

end Coelestis.ParticlePhysics
