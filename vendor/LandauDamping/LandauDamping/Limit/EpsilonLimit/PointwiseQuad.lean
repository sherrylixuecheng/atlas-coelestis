import LandauDamping.Limit.EpsilonLimit.PointwiseUniform

/-!
# P15 Layer E — the **regularized** quadratic term passes to the unregularized one at `α = 0`

`PointwiseShear.lean` proves that `unregQuad` — the *bare* quadratic term — evaluated at the
regularized profiles converges to `unregQuad` at the limit.  That is not yet what the Duhamel
identity of `eq:reg-profile` contains.  Its integrand is `regProfileRhs`, whose quadratic half is

    regQuad ε W t b = S_ε ( 𝓕_ε[b](t) · 𝒟ₜ (S_ε b) ) ,

carrying the Gaussian symbol `σ_ε` **twice** (outside the whole product and inside the streaming
factor) and the *regularized* field `𝓕_ε` rather than the bare one.  This module removes all three
regularizers at once and, crucially, does so **uniformly on the horizon** `[0,T]`.

## Why uniformly, and not merely pointwise in the time

The packet's deliverable is a `HasDerivAt` for the limiting representative.  The classical route to
it — dominated convergence of the Duhamel integrals, then the fundamental theorem of calculus —
needs the limiting right-hand side to be *continuous in time*, which in turn needs the regularized
moments to be jointly continuous in `(t, η)`; `RegClass` supplies smoothness in `η` at frozen `t`
and differentiability in `t` at frozen `η`, and separate continuity is not joint continuity.  The
route taken instead is `hasDerivAt_of_tendstoUniformlyOn`: a uniform-on-an-open-interval limit of
derivatives differentiates the limit, with **no continuity hypothesis anywhere**.  That is why
every convergence below is stated as `TendstoUniformlyOn` on `[0,T]` rather than as `Tendsto` at a
frozen time.

The three uniformities this costs are all already paid for:

* the field, by `EpsilonLimitSetup.tendstoUniformlyOn_fieldCoeff` (whose regularizer error
  `norm_fieldCoeff_sub_bare_le` is bounded by a scale-only quantity);
* the moment at the moving evaluation points, by
  `EpsilonLimitSetup.tendstoUniformlyOn_regZeroMoment_curve`;
* the Gaussian symbol, by `tendstoUniformlyOn_sepsSymbol` — `1 − e^{−ε²B²} ≤ ε²B²`, and `B` is
  bounded along each fixed internal mode because the shift `η − s·ℓ` stays in a bounded set for
  `s ∈ [0,T]`.

The internal-mode sum is then handled by the **uniform** Tannery theorem
(`tendstoUniformlyOn_tsum_of_dominated`) against the horizon-uniform majorant
`shearTailMajorantOn`, which is `PointwiseShear.lean`'s `shearTailMajorant` with the streaming
factor `‖η − s·k‖` replaced by its horizon bound `‖η‖ + T‖k‖`.

**Scope: `α = 0` only**, the locked scope of
`_formalization/p15e_nonlinear_graph_pointwise_replan.md`.

Interval and regime: the horizon `[0, T]`, every mode `k`, every velocity frequency `η`, along the
full positive-scale filter `𝓝[Ioi 0] 0`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-! ## The Gaussian symbol at a vanishing scale -/

/-- The Gaussian symbol differs from `1` by at most `ε²⟨k,η⟩²`: `1 − e^{−x} ≤ x`. -/
theorem norm_sepsSymbol_sub_one_le {d n : ℕ} (eps : ℝ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin n)) :
    ‖((sepsSymbol eps k eta : ℝ) : ℂ) - 1‖ ≤ eps ^ 2 * mixedBracket k eta ^ 2 := by
  have hle : sepsSymbol eps k eta ≤ 1 := sepsSymbol_le_one eps k eta
  have hx : (0 : ℝ) ≤ eps ^ 2 * mixedBracket k eta ^ 2 := by positivity
  have hexp : 1 - eps ^ 2 * mixedBracket k eta ^ 2 ≤ sepsSymbol eps k eta := by
    have h := Real.add_one_le_exp (-(eps ^ 2) * mixedBracket k eta ^ 2)
    rw [sepsSymbol_def]
    linarith
  have hcoe : ((sepsSymbol eps k eta : ℝ) : ℂ) - 1
      = (((sepsSymbol eps k eta - 1 : ℝ)) : ℂ) := by push_cast; ring
  rw [hcoe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

/-- **The Gaussian symbol tends to `1` uniformly along any bounded curve of frequencies.**

The hypothesis is exactly what the bound `1 − e^{−ε²B²} ≤ ε²B²` needs: the mixed bracket stays
bounded along the curve.  At a fixed internal mode and `s ∈ [0,T]` this holds because the shifted
velocity frequency `η − s·ℓ` stays in a bounded set. -/
theorem tendstoUniformlyOn_sepsSymbol {kappa : Type*} {S : Set kappa}
    (kap : kappa → LatticeVec d) (xi : kappa → EuclideanSpace ℝ (Fin d)) {Cb : ℝ}
    (hB : ∀ x ∈ S, mixedBracket (kap x) (xi x) ^ 2 ≤ Cb) :
    TendstoUniformlyOn (fun (eps : ℝ) (x : kappa) => ((sepsSymbol eps (kap x) (xi x) : ℝ) : ℂ))
      (fun _ => (1 : ℂ)) (𝓝[Set.Ioi 0] 0) S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro delta hdelta
  have hsq : Tendsto (fun eps : ℝ => eps ^ 2 * Cb) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have hid : Tendsto (fun eps : ℝ => eps) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
      tendsto_id.mono_left inf_le_left
    have h2 : Tendsto (fun eps : ℝ => eps ^ 2 * Cb) (𝓝[Set.Ioi 0] 0) (𝓝 ((0 : ℝ) ^ 2 * Cb)) :=
      (hid.pow 2).mul_const Cb
    simpa using h2
  filter_upwards [(tendsto_order.1 hsq).2 delta hdelta] with eps heps x hx
  have hb := hB x hx
  have hstep : ‖((sepsSymbol eps (kap x) (xi x) : ℝ) : ℂ) - 1‖
      ≤ eps ^ 2 * mixedBracket (kap x) (xi x) ^ 2 :=
    norm_sepsSymbol_sub_one_le eps (kap x) (xi x)
  have hmono : eps ^ 2 * mixedBracket (kap x) (xi x) ^ 2 ≤ eps ^ 2 * Cb :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  rw [dist_eq_norm']
  calc ‖((sepsSymbol eps (kap x) (xi x) : ℝ) : ℂ) - 1‖
      ≤ eps ^ 2 * mixedBracket (kap x) (xi x) ^ 2 := hstep
    _ ≤ eps ^ 2 * Cb := hmono
    _ < delta := heps

/-! ## The horizon-uniform majorant -/

/-- The shift `η − s·k` stays in a bounded set for `s ∈ [0,T]`. -/
theorem norm_shift_le_of_mem_Icc {T s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖eta - s • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
      ≤ ‖eta‖ + T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ := by
  have habs : |s| = s := abs_of_nonneg hs.1
  calc ‖eta - s • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
      ≤ ‖eta‖ + ‖s • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ := norm_sub_le _ _
    _ = ‖eta‖ + s * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ := by
        rw [norm_smul, Real.norm_eq_abs, habs]
    _ ≤ ‖eta‖ + T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ := by
        have := mul_le_mul_of_nonneg_right hs.2
          (norm_nonneg (latticeToEuclidean k : EuclideanSpace ℝ (Fin d)))
        linarith

/-- The amplitude of the **horizon-uniform** shear majorant: `shearTailConst` with the streaming
factor `‖η − s·k‖` replaced by its horizon bound `‖η‖ + T‖k‖`, so that nothing depends on the
time. -/
noncomputable def shearTailConstOn (d : ℕ) (P : LDParameters d) (q0 C_W gamma M T : ℝ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ) * bareFieldDecayConst d P q0 C_W gamma M *
    (‖eta‖ + T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖) *
    zeroMomentSupConst d P q0 M

/-- The horizon-uniform majorant of the `α = 0` shear sum: summable in the internal mode and
independent of both the scale and the time. -/
noncomputable def shearTailMajorantOn (d : ℕ) (P : LDParameters d) (q0 C_W gamma M T : ℝ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) : LatticeVec d → ℝ :=
  fun l => shearTailConstOn d P q0 C_W gamma M T k eta * latticeBracket l ^ (-q0)

theorem summable_shearTailMajorantOn (d : ℕ) (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0) (C_W gamma M T : ℝ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Summable (shearTailMajorantOn d P q0 C_W gamma M T k eta) := by
  have hhalf : (d : ℝ) / 2 < q0 / 2 := by
    have hd := hq0.lt_of_dim
    linarith
  have hbase : Summable (fun l : LatticeVec d => latticeBracket l ^ (-q0)) := by
    refine (summable_latticeBracket_rpow_neg (d := d) hhalf).congr fun l => ?_
    congr 1
    ring
  exact hbase.mul_left _

/-- Inside the horizon the time-dependent majorant of `PointwiseShear.lean` is dominated by the
horizon-uniform one. -/
theorem shearTailMajorant_le_on {d : ℕ} {P : LDParameters d} {q0 C_W gamma M T : ℝ}
    (hq : d < 2 * Nat.floor P.m) (hCW : 0 < C_W) (hM : 0 ≤ M) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d))
    (l : LatticeVec d) :
    shearTailMajorant d P q0 C_W gamma M s k eta l
      ≤ shearTailMajorantOn d P q0 C_W gamma M T k eta l := by
  have hbfd : 0 ≤ bareFieldDecayConst d P q0 C_W gamma M := bareFieldDecayConst_nonneg d P hq hCW hM
  have hzms : 0 ≤ zeroMomentSupConst d P q0 M := zeroMomentSupConst_nonneg d P hq q0 hM
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hshift := norm_shift_le_of_mem_Icc hs k eta
  have hconst : shearTailConst d P q0 C_W gamma M s k eta
      ≤ shearTailConstOn d P q0 C_W gamma M T k eta := by
    rw [shearTailConst, shearTailConstOn]
    have hpre : (0 : ℝ) ≤ (d : ℝ) * bareFieldDecayConst d P q0 C_W gamma M := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hshift hpre) hzms
  have hrpow : (0 : ℝ) ≤ latticeBracket l ^ (-q0) :=
    Real.rpow_nonneg (le_trans zero_le_one (one_le_latticeBracket l)) _
  rw [shearTailMajorant, shearTailMajorantOn]
  exact mul_le_mul_of_nonneg_right hconst hrpow

/-! ## Domination of the regularized shear summands -/

/-- Every summand of the **regularized** `α = 0` shear sum is dominated by the horizon-uniform
majorant, at every positive scale and every horizon time.

The two data of `norm_shearTerm_dtMul_le_of_bounds` are genuinely different here: the field is the
regularized `𝓕_ε`, whose internal-mode decay is `norm_fieldCoeff_reg_le`, and the streaming datum
is `S_ε â₀`, whose sup bound is `norm_Seps_regZeroMoment_le`. -/
theorem EpsilonLimitSetup.norm_shearTerm_reg_le_on {P : LDParameters d} (D : EpsilonLimitSetup P)
    {eps : ℝ} (heps : 0 < eps) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) (l : LatticeVec d) :
    ‖shearTerm s (fieldCoeff eps D.W ((D.S eps).a s 0) s)
        (dtMul s (Seps eps ((D.S eps).a s 0))) k eta l‖
      ≤ shearTailMajorantOn d P D.q0 D.C_W D.gamma D.M D.T k eta l := by
  have hC := D.C 1 one_pos
  refine le_trans (norm_shearTerm_dtMul_le_of_bounds s _ _
    (fun m j => D.norm_fieldCoeff_reg_le heps hs m j)
    (fun m xi => D.norm_Seps_regZeroMoment_le heps hs m xi) k eta l) ?_
  exact shearTailMajorant_le_on hC.hq hC.hCW D.M_nonneg hs k eta l

/-- The same domination at the limiting datum. -/
theorem EpsilonLimitSetup.norm_shearTerm_limit_le_on {P : LDParameters d} (D : EpsilonLimitSetup P)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) D.T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) (l : LatticeVec d) :
    ‖shearTerm s (bareFieldCoeff D.W (D.limitCoeffRep s) s)
        (dtMul s (D.limitCoeffRep s)) k eta l‖
      ≤ shearTailMajorantOn d P D.q0 D.C_W D.gamma D.M D.T k eta l := by
  have hC := D.C 1 one_pos
  refine le_trans (norm_shearTerm_dtMul_le s D.W (D.limitCoeffRep s)
    (fun m j => D.norm_bareFieldCoeff_limit_le hs m j)
    (fun m xi => D.norm_limitCoeffRep_le hs m xi) k eta l) ?_
  exact shearTailMajorant_le_on hC.hq hC.hCW D.M_nonneg hs k eta l

/-! ## Termwise uniform convergence of the regularized shear summands -/

/-- **The uniform convergence of one internal-mode summand.**

Each summand is, after the shear invariance `Nonlinear.dtSymbol_shift`, a product of three factors:
the regularized field mode, the streaming symbol (scale-free) and the Gaussian-damped moment at the
sheared point.  All three converge uniformly on the horizon and all three limits are bounded there,
so `tendstoUniformlyOn_mul_of_bounded` applies twice and `tendstoUniformlyOn_finset_sum` closes the
`Fin d`-sum. -/
theorem EpsilonLimitSetup.tendstoUniformlyOn_shearTerm_reg {P : LDParameters d}
    (D : EpsilonLimitSetup P) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d))
    (l : LatticeVec d) :
    TendstoUniformlyOn
      (fun (eps : ℝ) (s : ℝ) => shearTerm s (fieldCoeff eps D.W ((D.S eps).a s 0) s)
        (dtMul s (Seps eps ((D.S eps).a s 0))) k eta l)
      (fun s => shearTerm s (bareFieldCoeff D.W (D.limitCoeffRep s) s)
        (dtMul s (D.limitCoeffRep s)) k eta l)
      (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) := by
  classical
  have hC := D.C 1 one_pos
  have hbfd0 : (0 : ℝ) ≤ bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M :=
    bareFieldDecayConst_nonneg d P hC.hq hC.hCW D.M_nonneg
  have hzms0 : (0 : ℝ) ≤ zeroMomentSupConst d P D.q0 D.M :=
    zeroMomentSupConst_nonneg d P hC.hq D.q0 D.M_nonneg
  have hshift0 : (0 : ℝ) ≤ ‖eta‖ + D.T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ := by
    have h1 : (0 : ℝ) ≤ ‖eta‖ := norm_nonneg _
    have h2 : (0 : ℝ) ≤ D.T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ :=
      mul_nonneg D.hT0 (norm_nonneg _)
    linarith
  set Bq : ℝ := 1 + bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M with hBq
  set Bs : ℝ := 1 + zeroMomentSupConst d P D.q0 D.M with hBs
  set Bd : ℝ := 1 + (‖eta‖ + D.T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖) with hBd
  have hBq1 : (1 : ℝ) ≤ Bq := by rw [hBq]; linarith
  have hBs1 : (1 : ℝ) ≤ Bs := by rw [hBs]; linarith
  have hBd1 : (1 : ℝ) ≤ Bd := by rw [hBd]; linarith
  have hBdBs0 : (0 : ℝ) ≤ Bd * Bs := mul_nonneg (by linarith) (by linarith)
  set B : ℝ := Bq + Bs + Bd + Bd * Bs with hBdef
  have hB0 : (0 : ℝ) ≤ B := by rw [hBdef]; linarith
  have hBqB : Bq ≤ B := by rw [hBdef]; linarith
  have hBsB : Bs ≤ B := by rw [hBdef]; linarith
  have hBdB : Bd ≤ B := by rw [hBdef]; linarith
  have hBdsB : Bd * Bs ≤ B := by rw [hBdef]; linarith
  -- the three uniform convergences
  have hfield : ∀ j : Fin d, TendstoUniformlyOn
      (fun (eps : ℝ) (s : ℝ) => fieldCoeff eps D.W ((D.S eps).a s 0) s l j)
      (fun s => bareFieldCoeff D.W (D.limitCoeffRep s) s l j)
      (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) := fun j => D.tendstoUniformlyOn_fieldCoeff l j
  have hCb : ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      mixedBracket (k - l) (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) ^ 2
        ≤ 1 + latticeNorm (k - l) ^ 2 +
          (‖eta‖ + D.T * ‖(latticeToEuclidean l : EuclideanSpace ℝ (Fin d))‖) ^ 2 := by
    intro s hs
    have hshift := norm_shift_le_of_mem_Icc hs l eta
    have hn0 : (0 : ℝ) ≤ ‖eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))‖ :=
      norm_nonneg _
    have hsq : mixedBracket (k - l)
        (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) ^ 2
        = 1 + latticeNorm (k - l) ^ 2 +
          ‖eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
      rw [mixedBracket, Real.sq_sqrt (by positivity)]
    rw [hsq]
    nlinarith
  have hsym : TendstoUniformlyOn
      (fun (eps : ℝ) (s : ℝ) => ((sepsSymbol eps (k - l)
        (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) : ℝ) : ℂ))
      (fun _ => (1 : ℂ)) (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) :=
    tendstoUniformlyOn_sepsSymbol (fun _ => k - l)
      (fun s => eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) hCb
  have hmom : TendstoUniformlyOn
      (fun (eps : ℝ) (s : ℝ) => (D.S eps).a s 0 (k - l)
        (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))))
      (fun s => D.limitCoeffRep s (k - l)
        (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))))
      (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) :=
    D.tendstoUniformlyOn_regZeroMoment_curve (fun _ => k - l)
      (fun s => eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
  -- bounds on the limits
  have hbmom : ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ‖D.limitCoeffRep s (k - l)
        (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))‖ ≤ B := by
    intro s hs
    have h := D.norm_limitCoeffRep_le hs (k - l)
      (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
    have : zeroMomentSupConst d P D.q0 D.M ≤ B := le_trans (by rw [hBs]; linarith) hBsB
    linarith
  have hbone : ∀ s ∈ Set.Icc (0 : ℝ) D.T, ‖(1 : ℂ)‖ ≤ B := by
    intro s _
    have : (1 : ℝ) ≤ B := le_trans hBs1 hBsB
    simpa using this
  have hprod : TendstoUniformlyOn
      (fun (eps : ℝ) (s : ℝ) => ((sepsSymbol eps (k - l)
          (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) : ℝ) : ℂ) *
        (D.S eps).a s 0 (k - l)
          (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))))
      (fun s => (1 : ℂ) * D.limitCoeffRep s (k - l)
        (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))))
      (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) :=
    tendstoUniformlyOn_mul_of_bounded hB0 hsym hmom hbone hbmom
  have hbdt : ∀ (j : Fin d), ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ‖Nonlinear.dtSymbol s k eta j‖ ≤ B := by
    intro j s hs
    have h1 := norm_dtSymbol_le_shift s k eta j
    have h2 := norm_shift_le_of_mem_Icc hs k eta
    have h3 : (‖eta‖ + D.T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖) ≤ B :=
      le_trans (by rw [hBd]; linarith) hBdB
    linarith
  have hdtsym : ∀ j : Fin d, TendstoUniformlyOn
      (fun (_ : ℝ) (s : ℝ) => Nonlinear.dtSymbol s k eta j)
      (fun s => Nonlinear.dtSymbol s k eta j) (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) :=
    fun _ => tendstoUniformlyOn_of_const
  have hmid : ∀ j : Fin d, TendstoUniformlyOn
      (fun (eps : ℝ) (s : ℝ) => Nonlinear.dtSymbol s k eta j *
        (((sepsSymbol eps (k - l)
          (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) : ℝ) : ℂ) *
        (D.S eps).a s 0 (k - l)
          (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))))
      (fun s => Nonlinear.dtSymbol s k eta j *
        ((1 : ℂ) * D.limitCoeffRep s (k - l)
          (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))))
      (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) := by
    intro j
    refine tendstoUniformlyOn_mul_of_bounded hB0 (hdtsym j) hprod (hbdt j) ?_
    intro s hs
    have h := hbmom s hs
    simpa using h
  have hbfield : ∀ (j : Fin d), ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ‖bareFieldCoeff D.W (D.limitCoeffRep s) s l j‖ ≤ B := by
    intro j s hs
    have h := D.norm_bareFieldCoeff_limit_le hs l j
    have hrp : latticeBracket l ^ (-D.q0) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_latticeBracket l)
        (by simpa using hC.hq0.pos.le)
    have hstep : bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M * latticeBracket l ^ (-D.q0)
        ≤ bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M := by
      have := mul_le_mul_of_nonneg_left hrp hbfd0
      simpa using this
    have hq : bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M ≤ B :=
      le_trans (by rw [hBq]; linarith) hBqB
    linarith
  have hbmid : ∀ (j : Fin d), ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ‖Nonlinear.dtSymbol s k eta j *
        ((1 : ℂ) * D.limitCoeffRep s (k - l)
          (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))))‖ ≤ B := by
    intro j s hs
    have h1 := norm_dtSymbol_le_shift s k eta j
    have h2 := norm_shift_le_of_mem_Icc hs k eta
    have h3 := D.norm_limitCoeffRep_le hs (k - l)
      (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
    rw [norm_mul, one_mul]
    have hbound : ‖Nonlinear.dtSymbol s k eta j‖ *
        ‖D.limitCoeffRep s (k - l)
          (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))‖
        ≤ (‖eta‖ + D.T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖) *
            zeroMomentSupConst d P D.q0 D.M := by
      refine mul_le_mul (le_trans h1 h2) h3 (norm_nonneg _) ?_
      have h4 : (0 : ℝ) ≤ ‖eta‖ := norm_nonneg _
      have h5 : (0 : ℝ) ≤ D.T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ :=
        mul_nonneg D.hT0 (norm_nonneg _)
      linarith
    have hBB : (‖eta‖ + D.T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖) *
        zeroMomentSupConst d P D.q0 D.M ≤ Bd * Bs := by
      have hA : (‖eta‖ + D.T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖) ≤ Bd := by
        rw [hBd]; linarith
      have hA0 : (0 : ℝ) ≤ ‖eta‖ + D.T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ := by
        have h4 : (0 : ℝ) ≤ ‖eta‖ := norm_nonneg _
        have h5 : (0 : ℝ) ≤ D.T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ :=
          mul_nonneg D.hT0 (norm_nonneg _)
        linarith
      have hB2 : zeroMomentSupConst d P D.q0 D.M ≤ Bs := by rw [hBs]; linarith
      nlinarith
    linarith [hbound, hBB, hBdsB]
  have hterm : ∀ j : Fin d, TendstoUniformlyOn
      (fun (eps : ℝ) (s : ℝ) => fieldCoeff eps D.W ((D.S eps).a s 0) s l j *
        (Nonlinear.dtSymbol s k eta j *
          (((sepsSymbol eps (k - l)
            (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) : ℝ) : ℂ) *
          (D.S eps).a s 0 (k - l)
            (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))))))
      (fun s => bareFieldCoeff D.W (D.limitCoeffRep s) s l j *
        (Nonlinear.dtSymbol s k eta j *
          ((1 : ℂ) * D.limitCoeffRep s (k - l)
            (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))))))
      (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) :=
    fun j => tendstoUniformlyOn_mul_of_bounded hB0 (hfield j) (hmid j) (hbfield j) (hbmid j)
  have hsum := tendstoUniformlyOn_finset_sum (Finset.univ : Finset (Fin d))
    (fun j _ => hterm j)
  have hleft : ∀ (eps : ℝ) (s : ℝ),
      shearTerm s (fieldCoeff eps D.W ((D.S eps).a s 0) s)
          (dtMul s (Seps eps ((D.S eps).a s 0))) k eta l
        = ∑ j ∈ Finset.univ, fieldCoeff eps D.W ((D.S eps).a s 0) s l j *
            (Nonlinear.dtSymbol s k eta j *
              (((sepsSymbol eps (k - l)
                (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))) : ℝ) : ℂ) *
              (D.S eps).a s 0 (k - l)
                (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))))) := by
    intro eps s
    simp only [shearTerm, dtMul_apply, Seps_apply, Nonlinear.dtSymbol_shift]
  have hright : ∀ s : ℝ,
      shearTerm s (bareFieldCoeff D.W (D.limitCoeffRep s) s)
          (dtMul s (D.limitCoeffRep s)) k eta l
        = ∑ j ∈ Finset.univ, bareFieldCoeff D.W (D.limitCoeffRep s) s l j *
            (Nonlinear.dtSymbol s k eta j *
              ((1 : ℂ) * D.limitCoeffRep s (k - l)
                (eta - s • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))))) := by
    intro s
    simp only [shearTerm, dtMul_apply, Nonlinear.dtSymbol_shift, one_mul]
  simpa only [← hleft, ← hright] using hsum

/-! ## The regularized quadratic term, uniformly on the horizon -/

/-- **The main convergence of this module.**  The regularized shear product of `eq:reg-profile`
converges, uniformly on the horizon and at every fixed frequency, to the *unregularized* shear
product of `eq:unreg-profile` at the canonical continuous representative.

The internal-mode sum is passed to the limit by the uniform Tannery theorem against
`shearTailMajorantOn`; the outer Gaussian symbol is a bounded factor tending uniformly to one. -/
theorem EpsilonLimitSetup.tendstoUniformlyOn_regQuad {P : LDParameters d}
    (D : EpsilonLimitSetup P) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    TendstoUniformlyOn
      (fun (eps : ℝ) (s : ℝ) => regQuad eps D.W s ((D.S eps).a s 0) k eta)
      (fun s => unregQuad D.W s (fun _ => D.limitCoeffRep s) 0 k eta)
      (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) := by
  have hC := D.C 1 one_pos
  have hsummable := summable_shearTailMajorantOn d P hC.hq0 D.C_W D.gamma D.M D.T k eta
  -- the internal-mode sums converge uniformly
  have htsum : TendstoUniformlyOn
      (fun (eps : ℝ) (s : ℝ) => ∑' l : LatticeVec d,
        shearTerm s (fieldCoeff eps D.W ((D.S eps).a s 0) s)
          (dtMul s (Seps eps ((D.S eps).a s 0))) k eta l)
      (fun s => ∑' l : LatticeVec d, shearTerm s (bareFieldCoeff D.W (D.limitCoeffRep s) s)
        (dtMul s (D.limitCoeffRep s)) k eta l)
      (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) := by
    refine tendstoUniformlyOn_tsum_of_dominated hsummable ?_ ?_
      (fun l => D.tendstoUniformlyOn_shearTerm_reg k eta l)
    · filter_upwards [self_mem_nhdsWithin] with eps heps s hs l
      exact D.norm_shearTerm_reg_le_on heps hs k eta l
    · intro s hs l
      exact D.norm_shearTerm_limit_le_on hs k eta l
  -- the outer Gaussian symbol
  have hCb : ∀ s ∈ Set.Icc (0 : ℝ) D.T, mixedBracket k eta ^ 2 ≤ mixedBracket k eta ^ 2 :=
    fun _ _ => le_refl _
  have hsym : TendstoUniformlyOn
      (fun (eps : ℝ) (_ : ℝ) => ((sepsSymbol eps k eta : ℝ) : ℂ))
      (fun _ => (1 : ℂ)) (𝓝[Set.Ioi 0] 0) (Set.Icc (0 : ℝ) D.T) :=
    tendstoUniformlyOn_sepsSymbol (fun _ => k) (fun _ => eta) hCb
  set Mtot : ℝ := ∑' l : LatticeVec d, shearTailMajorantOn d P D.q0 D.C_W D.gamma D.M D.T k eta l
    with hMtot
  have hMtot0 : (0 : ℝ) ≤ Mtot := by
    rw [hMtot]
    refine tsum_nonneg fun l => ?_
    exact le_trans (norm_nonneg _)
      (D.norm_shearTerm_limit_le_on ⟨le_refl (0 : ℝ), D.hT0⟩ k eta l)
  set B : ℝ := 1 + Mtot with hBdef
  have hB0 : (0 : ℝ) ≤ B := by rw [hBdef]; linarith
  have hb1 : ∀ s ∈ Set.Icc (0 : ℝ) D.T, ‖(1 : ℂ)‖ ≤ B := by
    intro s _
    have : (1 : ℝ) ≤ B := by rw [hBdef]; linarith
    simpa using this
  have hb2 : ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ‖∑' l : LatticeVec d, shearTerm s (bareFieldCoeff D.W (D.limitCoeffRep s) s)
        (dtMul s (D.limitCoeffRep s)) k eta l‖ ≤ B := by
    intro s hs
    have hnorm : Summable (fun l : LatticeVec d =>
        ‖shearTerm s (bareFieldCoeff D.W (D.limitCoeffRep s) s)
          (dtMul s (D.limitCoeffRep s)) k eta l‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun l => D.norm_shearTerm_limit_le_on hs k eta l) hsummable
    have hle : ‖∑' l : LatticeVec d, shearTerm s (bareFieldCoeff D.W (D.limitCoeffRep s) s)
        (dtMul s (D.limitCoeffRep s)) k eta l‖ ≤ Mtot := by
      refine le_trans (norm_tsum_le_tsum_norm hnorm) ?_
      exact hnorm.tsum_le_tsum (fun l => D.norm_shearTerm_limit_le_on hs k eta l) hsummable
    rw [hBdef]; linarith
  have hmul := tendstoUniformlyOn_mul_of_bounded hB0 hsym htsum hb1 hb2
  have hleft : ∀ (eps : ℝ) (s : ℝ),
      regQuad eps D.W s ((D.S eps).a s 0) k eta
        = ((sepsSymbol eps k eta : ℝ) : ℂ) * ∑' l : LatticeVec d,
            shearTerm s (fieldCoeff eps D.W ((D.S eps).a s 0) s)
              (dtMul s (Seps eps ((D.S eps).a s 0))) k eta l := fun _ _ => rfl
  have hright : ∀ s : ℝ,
      unregQuad D.W s (fun _ => D.limitCoeffRep s) 0 k eta
        = (1 : ℂ) * ∑' l : LatticeVec d,
            shearTerm s (bareFieldCoeff D.W (D.limitCoeffRep s) s)
              (dtMul s (D.limitCoeffRep s)) k eta l := by
    intro s
    rw [unregQuad_zero, one_mul, shearDot_eq_tsum_shearTerm]
  simpa only [← hleft, ← hright] using hmul

end

end Limit

end LandauDamping
