import LandauDamping.Echo.ScalarEcho

/-!
# Resonant core and the easy regions (M008, M009)

The `ℤ^d` factorization and threshold giving `echo_core_bound`, plus the diagonal
`D` and off-resonant `O` regions.

Split from the former single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean`
(9,020 lines, 261 declarations). **Mechanical move only** -- no statement or proof
text was altered. Layering is linear: each submodule imports the previous one.

## Migration notes -- the velocity-frequency type

The `ℤ^d`-factorization block (M008) is `η`-free. The two easy regions (M009) carry the
drift vector `W = kt − ℓτ = modeVel t k - modeVel τ ℓ`, which the source typed in the
**sup**-normed `PDEGeometry.X d = Fin d → ℝ`; here it lives in
`EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)`, where `rmag W = ‖W‖` and
`CylinderFourier.mixedBracket k W = √(1 + latticeNorm k ^ 2 + ‖W‖ ^ 2)`. Statements are
verbatim modulo that re-typing; only three proof steps differ:

| source | here |
|---|---|
| `sqrt_etaFreqSq_le_mixedBracket` | `CylinderFourier.norm_le_mixedBracket` |
| coordinatewise `funext i; simp; ring` for `kt − kτ = (t−τ)•k` | `module` on `EuclideanSpace` |
| `(… : Fin d → ℝ)` ascriptions on the drift vector | `(… : EuclideanSpace ℝ (Fin d))` |

## Provenance

Migrated from `PDE/HarmonicAnalysis/EchoResonanceSum/ResonantCore.lean` at TestProject tag
`phase4-echo-split` (`fb9f5ff`). Statements and proofs verbatim modulo the `W` re-typing above.
-/

open MeasureTheory
open scoped ENNReal NNReal
open CylinderFourier PeriodicBox SchurTest

namespace LandauDamping.Echo

variable {d : ℕ}

/-! ### Resonant core: ℤ^d factorization + threshold (`lemma_010`, M008)

The resonant core sum, after the coordinate reduction (`lemma_005`, M006:
`exp_neg_mixedBracket_rpow_le_prod`) and the scalar echo bound (`lemma_008`, M007:
`scalar_echo_bound`), is a lattice sum over `ℤ^d` of a *separable* reduced
majorant: at the active coordinate `j_⋆` the mode carries the reduced-threshold
rate `c'' = c·λ_∞/(4d)`, and the `d − 1` spectator coordinates carry the scalar
rate `c' = c·λ_∞/d`.  Since the spectators were only dropped via
`⟨m_i, W_i⟩ ≥ |m_i|`, the summand factorizes over coordinates and the whole
lattice sum is a `d`-fold product of the 1-D tail `S1_s`.

This milestone supplies the three pieces of Step 4 (`eq:threshold`):

* `tsum_latticeVec_prod` — the ℤ^d = ∏ℤ **factorization** of an `ℝ≥0∞` product
  (`Fin.consEquiv` induction on `d`; the "enlarge to all `m ∈ ℤ^d`" device is the
  nonneg upper bound built into the `ENNReal.ofReal` termwise monotonicity below);
* `echo_core_active_le` — for a **fixed** active coordinate `j`, the reduced
  majorant lattice sum is `≤ (S1_s(c''))^d`, using `c'' ≤ c'` spectator
  monotonicity to enlarge each spectator rate down to `c''` and then factorizing;
* `echo_core_active_bound` / `echo_core_bound` — multiply by the constant
  `C_⋆ · κ^{(1−s)α−2}`, apply the **threshold** `κ^{(1−s)α−2} ≤ 1` (M002,
  `echo_kappa_rpow_le_one`), and sum over the `d` choices of `j_⋆`, giving the
  `lemma_010` bound `S_core ≤ C_⋆ · d · (S1_s(c''))^d`.

The reduced majorant is stated with abstract per-coordinate exponentials
(matching the output of `exp_neg_mixedBracket_rpow_le_prod` after the spectator
drop `coordBracket ≥ |·|`), so the region-decomposition milestone (M010) binds it
to the concrete kernel `Sch`/`echoRowSum` when it selects `j_⋆` and enlarges the
resonant window; the analytic content of Step 4 lives entirely here. -/

/-- **ℤ^d = ∏ℤ factorization (`ℝ≥0∞`).**  For any nonnegative `ℝ≥0∞`-valued weight
`g : ℤ → ℝ≥0∞`, the lattice sum of the coordinate product factorizes as the
`d`-fold power of the 1-D sum.  Proved by induction on `d` along `Fin.consEquiv`
(splitting the leading coordinate off `Fin (n+1)`), using the unconditional
`ENNReal` Tonelli/`tsum_mul` lemmas — no summability side condition. -/
theorem tsum_latticeVec_prod (g : ℤ → ℝ≥0∞) :
    ∀ d : ℕ, ∑' m : LatticeVec d, ∏ i, g (m i) = (∑' p : ℤ, g p) ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ n ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).tsum_eq (fun m => ∏ i, g (m i))]
      have hcongr : ∀ x : ℤ × (Fin n → ℤ),
          (∏ i, g ((Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)) x i))
            = g x.1 * ∏ i, g (x.2 i) := by
        intro x
        simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ]
      simp_rw [hcongr]
      rw [ENNReal.tsum_prod']
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right, ih, pow_succ, mul_comm]

/-- **Reduced-core lattice sum at a fixed active coordinate (`≤ (S1_s(c''))^d`).**
For a chosen active coordinate `j`, the reduced majorant carries the fast rate
`c''` at `j` and the slower rate `c'` at every spectator `i ≠ j`.  Using
`c'' ≤ c'` (spectator monotonicity: a smaller rate only *enlarges* the
exponential), each spectator factor `e^{-c'|m_i|ˢ} ≤ e^{-c''|m_i|ˢ}`, so the
whole product is `≤ ∏_i e^{-c''|m_i|ˢ}`; the factorization
(`tsum_latticeVec_prod`) then gives the `d`-fold power of `echoLatConst1 c'' s`.
The `ENNReal.ofReal` wrapper makes the "enlarge to all `m ∈ ℤ^d`" a clean
nonnegative upper bound. -/
theorem echo_core_active_le {s c' c'' : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hc'' : 0 < c'') (hcc : c'' ≤ c') (j : Fin d) :
    (∑' m : LatticeVec d,
        ENNReal.ofReal ((∏ i ∈ Finset.univ.erase j, Real.exp (-c' * |(m i : ℝ)| ^ s))
             * Real.exp (-c'' * |(m j : ℝ)| ^ s)))
      ≤ ENNReal.ofReal ((echoLatConst1 c'' s) ^ d) := by
  have hsum : Summable (fun p : ℤ => Real.exp (-c'' * |(p : ℝ)| ^ s)) :=
    summable_exp_neg_int_rpow hc'' hs hs1
  simp only [echoLatConst1]
  set g0 : ℤ → ℝ := fun p => Real.exp (-c'' * |(p : ℝ)| ^ s) with hg0
  -- termwise: reduced majorant `≤ ∏ i, g0 (m i)` (spectator rate `c' ↦ c''`).
  have hstep : ∀ m : LatticeVec d,
      ENNReal.ofReal ((∏ i ∈ Finset.univ.erase j, Real.exp (-c' * |(m i : ℝ)| ^ s))
             * Real.exp (-c'' * |(m j : ℝ)| ^ s))
        ≤ ENNReal.ofReal (∏ i, g0 (m i)) := by
    intro m
    apply ENNReal.ofReal_le_ofReal
    have hspec : (∏ i ∈ Finset.univ.erase j, Real.exp (-c' * |(m i : ℝ)| ^ s))
        ≤ ∏ i ∈ Finset.univ.erase j, g0 (m i) := by
      apply Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
      intro i _
      apply Real.exp_le_exp.mpr
      have hrp : (0 : ℝ) ≤ |(m i : ℝ)| ^ s := Real.rpow_nonneg (abs_nonneg _) s
      nlinarith [hrp]
    calc (∏ i ∈ Finset.univ.erase j, Real.exp (-c' * |(m i : ℝ)| ^ s))
              * Real.exp (-c'' * |(m j : ℝ)| ^ s)
        ≤ (∏ i ∈ Finset.univ.erase j, g0 (m i)) * g0 (m j) :=
          mul_le_mul_of_nonneg_right hspec (Real.exp_pos _).le
      _ = ∏ i, g0 (m i) := by
          rw [mul_comm]
          exact Finset.mul_prod_erase Finset.univ (fun i => g0 (m i)) (Finset.mem_univ j)
  calc (∑' m : LatticeVec d,
          ENNReal.ofReal ((∏ i ∈ Finset.univ.erase j, Real.exp (-c' * |(m i : ℝ)| ^ s))
               * Real.exp (-c'' * |(m j : ℝ)| ^ s)))
      ≤ ∑' m : LatticeVec d, ENNReal.ofReal (∏ i, g0 (m i)) :=
        ENNReal.tsum_le_tsum hstep
    _ = ∑' m : LatticeVec d, ∏ i, ENNReal.ofReal (g0 (m i)) := by
        congr 1; funext m
        exact ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)
    _ = (∑' p : ℤ, ENNReal.ofReal (g0 p)) ^ d :=
        tsum_latticeVec_prod (fun p => ENNReal.ofReal (g0 p)) d
    _ = (ENNReal.ofReal (∑' p : ℤ, g0 p)) ^ d := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hsum]
    _ = ENNReal.ofReal ((∑' p : ℤ, g0 p) ^ d) :=
        (ENNReal.ofReal_pow (tsum_nonneg (fun _ => (Real.exp_pos _).le)) d).symm

/-- **Reduced-core bound at a fixed active coordinate, with the constant and
threshold.**  Multiply `echo_core_active_le` by the nonnegative constant
`C_⋆ · κ^{(1−s)α−2}` (pulled out of the `tsum`), then discharge the **threshold**
`κ^{(1−s)α−2} ≤ 1` (`echo_kappa_rpow_le_one`, M002), leaving
`C_⋆ · (S1_s(c''))^d`. -/
theorem echo_core_active_bound {s a c' c'' κ Cstar : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (ha : 0 < a) (ha' : a < (3 * s - 1) / 2)
    (hc'' : 0 < c'') (hcc : c'' ≤ c') (hCstar : 0 ≤ Cstar) (hκ : 1 ≤ κ) (j : Fin d) :
    (∑' m : LatticeVec d,
        ENNReal.ofReal (Cstar * κ ^ ((1 - s) * echoAlpha s a - 2)
          * ((∏ i ∈ Finset.univ.erase j, Real.exp (-c' * |(m i : ℝ)| ^ s))
             * Real.exp (-c'' * |(m j : ℝ)| ^ s))))
      ≤ ENNReal.ofReal (Cstar * (echoLatConst1 c'' s) ^ d) := by
  have hκ0 : (0 : ℝ) ≤ κ := le_trans zero_le_one hκ
  have hθ : κ ^ ((1 - s) * echoAlpha s a - 2) ≤ 1 := echo_kappa_rpow_le_one hs1 ha' hκ
  set S : ℝ := (echoLatConst1 c'' s) ^ d with hS
  have hSnn : 0 ≤ S := pow_nonneg (echoLatConst1_nonneg c'' s) d
  have hcnn : 0 ≤ Cstar * κ ^ ((1 - s) * echoAlpha s a - 2) :=
    mul_nonneg hCstar (Real.rpow_nonneg hκ0 _)
  calc (∑' m : LatticeVec d,
          ENNReal.ofReal (Cstar * κ ^ ((1 - s) * echoAlpha s a - 2)
            * ((∏ i ∈ Finset.univ.erase j, Real.exp (-c' * |(m i : ℝ)| ^ s))
               * Real.exp (-c'' * |(m j : ℝ)| ^ s))))
      = ∑' m : LatticeVec d, ENNReal.ofReal (Cstar * κ ^ ((1 - s) * echoAlpha s a - 2))
          * ENNReal.ofReal ((∏ i ∈ Finset.univ.erase j, Real.exp (-c' * |(m i : ℝ)| ^ s))
               * Real.exp (-c'' * |(m j : ℝ)| ^ s)) := by
        congr 1; funext m; rw [ENNReal.ofReal_mul hcnn]
    _ = ENNReal.ofReal (Cstar * κ ^ ((1 - s) * echoAlpha s a - 2))
          * ∑' m : LatticeVec d, ENNReal.ofReal ((∏ i ∈ Finset.univ.erase j,
              Real.exp (-c' * |(m i : ℝ)| ^ s)) * Real.exp (-c'' * |(m j : ℝ)| ^ s)) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Cstar * κ ^ ((1 - s) * echoAlpha s a - 2)) * ENNReal.ofReal S := by
        gcongr
        exact echo_core_active_le hs hs1 hc'' hcc j
    _ = ENNReal.ofReal (Cstar * κ ^ ((1 - s) * echoAlpha s a - 2) * S) :=
        (ENNReal.ofReal_mul hcnn).symm
    _ ≤ ENNReal.ofReal (Cstar * S) := by
        apply ENNReal.ofReal_le_ofReal
        have hstep2 : Cstar * κ ^ ((1 - s) * echoAlpha s a - 2) * S ≤ Cstar * 1 * S := by
          apply mul_le_mul_of_nonneg_right _ hSnn
          exact mul_le_mul_of_nonneg_left hθ hCstar
        simpa using hstep2

/-- **Resonant-core bound (`lemma_010`, `eq:threshold`).**  Summing
`echo_core_active_bound` over the `d` possible active coordinates `j_⋆` gives the
`lemma_010` bound `S_core(t,k) ≤ C_⋆ · d · (S1_s(c''))^d`.  This is the finite
constant (`≲ 1`) that the row assembly (`lemma_011`, M010) plugs in for the
resonant contribution, after its measurable region decomposition selects the
active coordinate and enlarges the resonant window to `[t/2, t]`. -/
theorem echo_core_bound {s a c' c'' κ Cstar : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (ha : 0 < a) (ha' : a < (3 * s - 1) / 2)
    (hc'' : 0 < c'') (hcc : c'' ≤ c') (hCstar : 0 ≤ Cstar) (hκ : 1 ≤ κ) :
    (∑ j : Fin d,
        ∑' m : LatticeVec d,
          ENNReal.ofReal (Cstar * κ ^ ((1 - s) * echoAlpha s a - 2)
            * ((∏ i ∈ Finset.univ.erase j, Real.exp (-c' * |(m i : ℝ)| ^ s))
               * Real.exp (-c'' * |(m j : ℝ)| ^ s))))
      ≤ ENNReal.ofReal (Cstar * (d : ℝ) * (echoLatConst1 c'' s) ^ d) := by
  set S : ℝ := (echoLatConst1 c'' s) ^ d with hS
  calc (∑ j : Fin d,
          ∑' m : LatticeVec d,
            ENNReal.ofReal (Cstar * κ ^ ((1 - s) * echoAlpha s a - 2)
              * ((∏ i ∈ Finset.univ.erase j, Real.exp (-c' * |(m i : ℝ)| ^ s))
                 * Real.exp (-c'' * |(m j : ℝ)| ^ s))))
      ≤ ∑ _j : Fin d, ENNReal.ofReal (Cstar * S) :=
        Finset.sum_le_sum
          (fun j _ => echo_core_active_bound hs hs1 ha ha' hc'' hcc hCstar hκ j)
    _ = (d : ℝ≥0∞) * ENNReal.ofReal (Cstar * S) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ENNReal.ofReal ((d : ℝ) * (Cstar * S)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    _ = ENNReal.ofReal (Cstar * (d : ℝ) * S) := by congr 1; ring

/-! ### Easy regions: diagonal D and off-resonant O (`lemma_009`, M009)

The two *easy* contributions to the row bound (`lemma_011`, M010), stated in the
variable-neutral analytic form M010 binds to the concrete kernel `Sch`/
`echoRowSum` (mirroring the M008 scope split):

* **Region D** (diagonal `ℓ = k`, `m = 0`): the drift integral over `[t/2, t]`
  of `(t−τ)·exp(-β·⟨0, k(t−τ)⟩ˢ)` is bounded by the finite constant
  `C_D = echoConstD β s = ∫₀^∞ u e^{−βuˢ}du` (M003).  The bracket `⟨0,·⟩ ≥ |·|`
  and `|k| ≥ 1` reduce the integrand to `(t−τ)e^{−β(t−τ)ˢ}`, and the reflection
  change of variables `u = t − τ` maps `[t/2, t]` into `[0, ∞)`.
* **Region O** (off-resonant `|kt − ℓτ| ≥ (1/100)|k|t` on the integration set):
  the subadditivity split (`lemma_004`, M006) peels off `e^{−(β/2)|m|ˢ}`; the
  off-resonant lower bound plus the `t²/8` drift integral and the exp-beats-poly
  sup in `y = |k|t` give the per-mode bound `≤ (C_O)·e^{−(β/2)|m|ˢ}`; summing over
  `m ∈ ℤ^d` yields `RegionO ≤ C_O·S_s(β/2)` (`S_s = echoLatConstD (β/2) s`, M004,
  the *full* Euclidean `d`-D tail — not factorized).  Here `β = c·λ_∞`. -/

/-- **Region D reduced-integrand bound (reflection change of variables).**  For
`β > 0`, `0 < s`, `∫_{[t/2,t]} (t−τ)·e^{−β(t−τ)ˢ} dτ ≤ echoConstD β s`.  The
reflection `u = t − τ` (`integral_comp_sub_left`, via indicators) maps `[t/2,t]`
onto `[0, t/2] ⊆ [0,∞)`, and the nonnegative Region-D integrand is dominated by
its integral over `[0,∞) = C_D` (M003 `integrableOn_Ici_id_mul_exp_neg_rpow`). -/
theorem echo_regionD_reduced_bound {β s t : ℝ} (hβ : 0 < β) (hs : 0 < s) (ht : 0 ≤ t) :
    (∫ τ in Set.Icc (t / 2) t, (t - τ) * Real.exp (-β * (t - τ) ^ s)) ≤ echoConstD β s := by
  set g : ℝ → ℝ := fun u => u * Real.exp (-β * u ^ s) with hg
  -- reflection `u = t − τ` on the interval maps `[t/2,t]` onto `[0, t/2]`
  have hrefl : (∫ τ in Set.Icc (t / 2) t, g (t - τ))
      = ∫ u in Set.Icc (0 : ℝ) (t / 2), g u := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : t / 2 ≤ t),
      intervalIntegral.integral_comp_sub_left g t,
      show t - t = (0 : ℝ) by ring, show t - t / 2 = t / 2 by ring,
      intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ t / 2),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hint : IntegrableOn g (Set.Ici 0) := integrableOn_Ici_id_mul_exp_neg_rpow hβ hs
  have hsub : Set.Icc (0 : ℝ) (t / 2) ⊆ Set.Ici 0 := fun x hx => Set.mem_Ici.mpr hx.1
  have hmono : (∫ u in Set.Icc (0 : ℝ) (t / 2), g u) ≤ echoConstD β s :=
    setIntegral_mono_set hint
      ((ae_restrict_iff' measurableSet_Ici).mpr
        (ae_of_all _ fun u hu => mul_nonneg (Set.mem_Ici.mp hu) (Real.exp_pos _).le))
      (Filter.EventuallySubset.of_subset hsub)
  calc (∫ τ in Set.Icc (t / 2) t, (t - τ) * Real.exp (-β * (t - τ) ^ s))
      = ∫ τ in Set.Icc (t / 2) t, g (t - τ) := rfl
    _ = ∫ u in Set.Icc (0 : ℝ) (t / 2), g u := hrefl
    _ ≤ echoConstD β s := hmono

/-- **Region D bound (`lemma_009`, diagonal).**  For a nonzero mode `k` with
`|k| = rmag (kvec k) ≥ 1`, the diagonal drift integral is bounded by `C_D`:
`∫_{[t/2,t]} (t−τ)·e^{−β·⟨0, kt−kτ⟩ˢ} dτ ≤ echoConstD β s`.  Pointwise, the drift
bracket `⟨0, kt−kτ⟩ ≥ |kt−kτ| = (t−τ)|k| ≥ (t−τ)`, so the integrand is dominated
by the reduced Region-D profile; then `echo_regionD_reduced_bound`. -/
theorem echo_bound_regionD {β s t : ℝ} (hβ : 0 < β) (hs : 0 < s) (ht : 0 ≤ t)
    (k : Lat d) (hk : 1 ≤ rmag (kvec k)) :
    (∫ τ in Set.Icc (t / 2) t, (t - τ)
        * Real.exp (-β * mixedBracket (0 : LatticeVec d)
            (modeVel t k - modeVel τ k) ^ s)) ≤ echoConstD β s := by
  refine le_trans ?_ (echo_regionD_reduced_bound (t := t) hβ hs ht)
  -- continuity of the two integrands (for `IntegrableOn` on the compact window)
  have hWcont : Continuous
      (fun τ : ℝ => (modeVel t k - modeVel τ k : EuclideanSpace ℝ (Fin d))) :=
    continuous_const.sub (continuous_modeVel k)
  have hLHScont : Continuous (fun τ : ℝ => (t - τ)
      * Real.exp (-β * mixedBracket (0 : LatticeVec d) (modeVel t k - modeVel τ k) ^ s)) :=
    (continuous_const.sub continuous_id).mul
      ((continuous_const.mul
        (((continuous_mixedBracket_snd (0 : LatticeVec d)).comp hWcont).rpow_const
          (fun τ => Or.inl (mixedBracket_pos _ _).ne'))).rexp)
  have hRHScont : Continuous (fun τ : ℝ => (t - τ) * Real.exp (-β * (t - τ) ^ s)) :=
    (continuous_const.sub continuous_id).mul
      ((continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
        (fun _ => Or.inr hs.le))).rexp)
  refine setIntegral_mono_on hLHScont.continuousOn.integrableOn_Icc
    hRHScont.continuousOn.integrableOn_Icc measurableSet_Icc (fun τ hτ => ?_)
  obtain ⟨hτlo, hτhi⟩ := hτ
  have hd0 : (0 : ℝ) ≤ t - τ := by linarith
  -- rmag of the diagonal drift vector
  have hW : (modeVel t k - modeVel τ k : EuclideanSpace ℝ (Fin d)) = (t - τ) • kvec k := by
    simp only [modeVel, kvec]
    module
  have hrmagW : rmag (modeVel t k - modeVel τ k) = (t - τ) * rmag (kvec k) := by
    rw [hW, rmag_smul, abs_of_nonneg hd0]
  -- bracket ≥ drift length ≥ (t − τ)
  have hbr_ge : (t - τ) ≤ mixedBracket (0 : LatticeVec d) (modeVel t k - modeVel τ k) := by
    have h1 : rmag (modeVel t k - modeVel τ k)
        ≤ mixedBracket (0 : LatticeVec d) (modeVel t k - modeVel τ k) :=
      CylinderFourier.norm_le_mixedBracket _ _
    have h2 : (t - τ) ≤ rmag (modeVel t k - modeVel τ k) := by
      rw [hrmagW]; nlinarith [hd0, hk]
    linarith
  have hrpow : (t - τ) ^ s
      ≤ mixedBracket (0 : LatticeVec d) (modeVel t k - modeVel τ k) ^ s :=
    Real.rpow_le_rpow hd0 hbr_ge hs.le
  have hexp : Real.exp (-β * mixedBracket (0 : LatticeVec d) (modeVel t k - modeVel τ k) ^ s)
      ≤ Real.exp (-β * (t - τ) ^ s) := by
    apply Real.exp_le_exp.mpr; nlinarith [hrpow, hβ.le]
  exact mul_le_mul_of_nonneg_left hexp hd0

/-- **Region O exp-beats-poly sup constant `C_O` (finiteness).**  For `γ > 0`,
`0 < s`, the profile `y ↦ y²·e^{−γ(y/100)ˢ}` is bounded on `[1,∞)` by a finite
constant `C ≥ 0`.  Proof: `(y/100)ˢ = (1/100)ˢ·yˢ`, so with `γ' = γ·(1/100)ˢ`,
the Gevrey self-bound (`self_le_const_mul_exp_rpow` at rate `γ'/2`) gives
`y·e^{−(γ'/2)yˢ} ≤ C₁`, and squaring yields `y²·e^{−γ'yˢ} ≤ C₁²`. -/
theorem exists_regionO_sup_bound {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y → y ^ 2 * Real.exp (-γ * (y / 100) ^ s) ≤ C := by
  set γ' : ℝ := γ * (1 / 100 : ℝ) ^ s with hγ'
  have h100 : (0 : ℝ) < (1 / 100 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hγ'pos : 0 < γ' := by rw [hγ']; positivity
  obtain ⟨C₁, hC₁pos, hb⟩ := GevreyScalarInequalities.self_le_const_mul_exp_rpow
    (β := γ' / 2) (s := s) (by positivity) hs
  refine ⟨C₁ ^ 2, by positivity, fun y hy => ?_⟩
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le one_pos hy
  have hpow : (y / 100 : ℝ) ^ s = y ^ s * (1 / 100 : ℝ) ^ s := by
    rw [show (y / 100 : ℝ) = y * (1 / 100) by ring, Real.mul_rpow hy0.le (by norm_num)]
  have hle : y * Real.exp (-(γ' / 2) * y ^ s) ≤ C₁ := by
    have h := mul_le_mul_of_nonneg_right (hb y hy) (Real.exp_pos (-(γ' / 2) * y ^ s)).le
    rwa [mul_assoc, ← Real.exp_add,
      show (γ' / 2) * y ^ s + -(γ' / 2) * y ^ s = 0 by ring, Real.exp_zero, mul_one] at h
  have hnn : 0 ≤ y * Real.exp (-(γ' / 2) * y ^ s) := by positivity
  have hsq : (y * Real.exp (-(γ' / 2) * y ^ s)) ^ 2 ≤ C₁ ^ 2 := by
    nlinarith [hle, hnn, hC₁pos.le]
  have hexpand : (y * Real.exp (-(γ' / 2) * y ^ s)) ^ 2 = y ^ 2 * Real.exp (-γ' * y ^ s) := by
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add,
      show -(γ' / 2) * y ^ s + -(γ' / 2) * y ^ s = -γ' * y ^ s by ring]
  calc y ^ 2 * Real.exp (-γ * (y / 100) ^ s)
      = y ^ 2 * Real.exp (-γ' * y ^ s) := by
        rw [hpow, hγ']; congr 2; ring
    _ = (y * Real.exp (-(γ' / 2) * y ^ s)) ^ 2 := hexpand.symm
    _ ≤ C₁ ^ 2 := hsq

/-- **Region O per-mode bound (`lemma_009`, off-resonant).**  For a mode pair
`k, ℓ` with `|k|, |ℓ| ≥ 1`, on any measurable window `S ⊆ [t/2, t]` where the
off-resonant condition `(1/100)|k|t ≤ |kt − ℓτ|` holds, the per-mode drift
integral is bounded by `(C/8)·e^{−(β/2)|m|ˢ}` (`m = k − ℓ`, `C` the Region-O sup
constant of `exists_regionO_sup_bound` at rate `β/2`).  Route: subadditivity split
`⟨m, W⟩ˢ ≥ ½(|m|ˢ + |W|ˢ)` (M006), the off-resonant lower bound on `|W|`,
`|k|/|ℓ| ≤ |k|`, `∫_S (t−τ) ≤ t²/8`, and the sup bound in `y = |k|t ≥ 1` (using
`|k|t² ≤ (|k|t)²`). -/
theorem echo_bound_regionO_permode {β s t : ℝ} (hβ : 0 < β) (hs : 0 < s) (ht : 1 ≤ t)
    {C : ℝ} (hC : ∀ y : ℝ, 1 ≤ y → y ^ 2 * Real.exp (-(β / 2) * (y / 100) ^ s) ≤ C)
    (k ℓ : Lat d) (hk : 1 ≤ rmag (kvec k)) (hℓ : 1 ≤ rmag (kvec ℓ))
    {S : Set ℝ} (hSmeas : MeasurableSet S) (hSsub : S ⊆ Set.Icc (t / 2) t)
    (hO : ∀ τ ∈ S, (1 / 100) * rmag (kvec k) * t ≤ rmag (modeVel t k - modeVel τ ℓ)) :
    (∫ τ in S, (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
        * Real.exp (-β * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s))
      ≤ (C / 8) * Real.exp (-(β / 2) * latMag (k.val - ℓ.val) ^ s) := by
  set K : ℝ := rmag (kvec k) with hK
  set L : ℝ := rmag (kvec ℓ) with hL
  set m : LatticeVec d := k.val - ℓ.val with hm
  have hK0 : 0 ≤ K := rmag_nonneg _
  have hKpos : 0 < K := lt_of_lt_of_le one_pos hk
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hℓ
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
  -- the tail-independent constant `D0 = K·e^{−(β/2)((1/100)Kt)ˢ}·e^{−(β/2)|m|ˢ}`
  set D0 : ℝ := K * Real.exp (-(β / 2) * ((1 / 100) * K * t) ^ s)
      * Real.exp (-(β / 2) * latMag m ^ s) with hD0
  have hD0nn : 0 ≤ D0 := by rw [hD0]; positivity
  -- continuity of the integrand (for `IntegrableOn` on `[t/2,t] ⊇ S`)
  have hWcont : ∀ ℓ' : Lat d, Continuous
      (fun τ : ℝ => (modeVel t k - modeVel τ ℓ' : EuclideanSpace ℝ (Fin d))) :=
    fun ℓ' => continuous_const.sub (continuous_modeVel ℓ')
  have hfcont : Continuous (fun τ : ℝ => (K / L) * (t - τ)
      * Real.exp (-β * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).mul
      ((continuous_const.mul (((continuous_mixedBracket_snd (k.val - ℓ.val)).comp
        (hWcont ℓ)).rpow_const (fun τ => Or.inl (mixedBracket_pos _ _).ne'))).rexp))
  have hgcont : Continuous (fun τ : ℝ => D0 * (t - τ)) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  have hfInt : IntegrableOn (fun τ : ℝ => (K / L) * (t - τ)
      * Real.exp (-β * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) S :=
    (hfcont.continuousOn.integrableOn_Icc).mono_set hSsub
  have hgInt : IntegrableOn (fun τ : ℝ => D0 * (t - τ)) S :=
    (hgcont.continuousOn.integrableOn_Icc).mono_set hSsub
  -- pointwise bound on `S`: integrand ≤ D0·(t − τ)
  have hpt : ∀ τ ∈ S, (K / L) * (t - τ)
        * Real.exp (-β * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
      ≤ D0 * (t - τ) := by
    intro τ hτS
    obtain ⟨hτlo, hτhi⟩ := hSsub hτS
    have hd0 : (0 : ℝ) ≤ t - τ := by linarith
    set W : EuclideanSpace ℝ (Fin d) := modeVel t k - modeVel τ ℓ with hW
    -- subadditivity split of the bracket
    have hsplit : (1 / 2) * (latMag m ^ s + rmag W ^ s) ≤ mixedBracket m W ^ s :=
      half_add_rpow_le_mixedBracket_rpow hs.le m W
    have hexpsplit : Real.exp (-β * mixedBracket m W ^ s)
        ≤ Real.exp (-(β / 2) * latMag m ^ s) * Real.exp (-(β / 2) * rmag W ^ s) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [hsplit, hβ.le]
    -- off-resonant lower bound on |W|
    have hWlow : (1 / 100) * K * t ≤ rmag W := hO τ hτS
    have hWlow0 : (0 : ℝ) ≤ (1 / 100) * K * t := by positivity
    have hWrpow : ((1 / 100) * K * t) ^ s ≤ rmag W ^ s :=
      Real.rpow_le_rpow hWlow0 hWlow hs.le
    have hexpW : Real.exp (-(β / 2) * rmag W ^ s)
        ≤ Real.exp (-(β / 2) * ((1 / 100) * K * t) ^ s) := by
      apply Real.exp_le_exp.mpr; nlinarith [hWrpow, hβ.le]
    -- |k|/|ℓ| ≤ |k|
    have hratio : K / L ≤ K := by
      rw [div_le_iff₀ hLpos]; nlinarith [hK0, hℓ]
    -- assemble
    have hexpnn1 : 0 ≤ Real.exp (-(β / 2) * latMag m ^ s) := (Real.exp_pos _).le
    have hexpnn2 : 0 ≤ Real.exp (-(β / 2) * ((1 / 100) * K * t) ^ s) := (Real.exp_pos _).le
    have hfac1 : Real.exp (-β * mixedBracket m W ^ s)
        ≤ Real.exp (-(β / 2) * latMag m ^ s) * Real.exp (-(β / 2) * ((1 / 100) * K * t) ^ s) :=
      le_trans hexpsplit (mul_le_mul_of_nonneg_left hexpW hexpnn1)
    have hcoef : (K / L) * (t - τ) ≤ K * (t - τ) := mul_le_mul_of_nonneg_right hratio hd0
    calc (K / L) * (t - τ) * Real.exp (-β * mixedBracket m W ^ s)
        ≤ (K / L) * (t - τ)
            * (Real.exp (-(β / 2) * latMag m ^ s)
              * Real.exp (-(β / 2) * ((1 / 100) * K * t) ^ s)) :=
          mul_le_mul_of_nonneg_left hfac1 (mul_nonneg (div_nonneg hK0 hLpos.le) hd0)
      _ ≤ K * (t - τ)
            * (Real.exp (-(β / 2) * latMag m ^ s)
              * Real.exp (-(β / 2) * ((1 / 100) * K * t) ^ s)) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg hexpnn1 hexpnn2)
      _ = D0 * (t - τ) := by rw [hD0]; ring
  -- integrate the pointwise bound and evaluate `∫_S (t − τ) ≤ t²/8`
  have hInt_Icc : (∫ τ in Set.Icc (t / 2) t, (t - τ)) = t ^ 2 / 8 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : t / 2 ≤ t),
      intervalIntegral.integral_comp_sub_left (fun x => x) t, integral_id]
    ring
  have hInt_S_nonneg : (∫ τ in S, (t - τ)) ≤ t ^ 2 / 8 := by
    rw [← hInt_Icc]
    refine setIntegral_mono_set
      (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc ?_ (Filter.EventuallySubset.of_subset hSsub)
    · exact (ae_restrict_iff' measurableSet_Icc).mpr
        (ae_of_all _ fun τ hτ => by
          have h2 : τ ≤ t := (Set.mem_Icc.mp hτ).2
          exact sub_nonneg.mpr h2)
  calc (∫ τ in S, (K / L) * (t - τ)
        * Real.exp (-β * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s))
      ≤ ∫ τ in S, D0 * (t - τ) := setIntegral_mono_on hfInt hgInt hSmeas hpt
    _ = D0 * ∫ τ in S, (t - τ) := integral_const_mul D0 _
    _ ≤ D0 * (t ^ 2 / 8) := mul_le_mul_of_nonneg_left hInt_S_nonneg hD0nn
    _ ≤ (C / 8) * Real.exp (-(β / 2) * latMag m ^ s) := by
        -- D0·t²/8 = (1/8)·(K·t²·e^{−(β/2)((1/100)Kt)ˢ})·e^{−(β/2)|m|ˢ}, sup at y = Kt
        have hy : (1 : ℝ) ≤ K * t := by nlinarith [hk, ht]
        have hquad : K * t ^ 2 ≤ (K * t) ^ 2 := by nlinarith [hk, ht0.le, sq_nonneg t]
        have hyeq : ((K * t) / 100) ^ s = ((1 / 100) * K * t) ^ s := by
          congr 1; ring
        have hsup : (K * t) ^ 2 * Real.exp (-(β / 2) * ((1 / 100) * K * t) ^ s) ≤ C := by
          have := hC (K * t) hy; rwa [hyeq] at this
        have hEnn : 0 ≤ Real.exp (-(β / 2) * ((1 / 100) * K * t) ^ s) := (Real.exp_pos _).le
        have hstep : K * t ^ 2 * Real.exp (-(β / 2) * ((1 / 100) * K * t) ^ s) ≤ C :=
          le_trans (mul_le_mul_of_nonneg_right hquad hEnn) hsup
        rw [hD0]
        have hexpm : 0 ≤ Real.exp (-(β / 2) * latMag m ^ s) := (Real.exp_pos _).le
        nlinarith [hstep, hexpm, mul_le_mul_of_nonneg_right hstep hexpm]

/-- **Region O `ℤ^d`-tail assembly (`S_s`).**  Summing the per-mode Region-O
majorant `A·e^{−(β/2)|m|ˢ}` over the full lattice `m ∈ ℤ^d` gives
`A·S_s(β/2) = A·echoLatConstD (β/2) s`, the finite Euclidean `d`-D Gevrey tail
(M004 `summable_exp_neg_latMag_rpow`).  Enlarging the off-resonant `ℓ`-sum to all
`m ∈ ℤ^d` is the nonnegative upper bound M010 uses. -/
theorem echo_regionO_tsum {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hs1 : s ≤ 1) {A : ℝ}
    (hA : 0 ≤ A) :
    (∑' m : LatticeVec d, ENNReal.ofReal (A * Real.exp (-(β / 2) * latMag m ^ s)))
      = ENNReal.ofReal (A * echoLatConstD (d := d) (β / 2) s) := by
  have hsum : Summable (fun m : LatticeVec d => Real.exp (-(β / 2) * latMag m ^ s)) :=
    summable_exp_neg_latMag_rpow (by positivity) hs hs1
  have hsumA : Summable (fun m : LatticeVec d => A * Real.exp (-(β / 2) * latMag m ^ s)) :=
    hsum.mul_left A
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg hA (Real.exp_pos _).le) hsumA,
    tsum_mul_left]
  rfl

end LandauDamping.Echo
