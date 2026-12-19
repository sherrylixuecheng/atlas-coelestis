import LandauDamping.Limit.Profile.VolterraIntegrability.Bounds

/-!
# P22 Layer E item E3, part 2 — joint continuity of the two profile terms

`Limit/Profile/VolterraIntegrability/Bounds.lean` supplies the *size* of `eq:reg-profile`'s two
terms; this module supplies their *regularity*. Everything downstream — measurability in `ξ` for
the fibre integrals, measurability in `s` for the time integrals, and joint measurability for the
Fubini clause — is read off **one** statement per term:

    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => regBg  ε W p.1 (A p.1) (∇_v f̂⁰) k p.2
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => regQuad ε W p.1 (A p.1)          k p.2

⚠ **Separate continuity in `s` and in `ξ` would not give joint measurability**, which is the
hazard blueprint item E6 flags; this module proves the joint statement directly and never uses the
separated one.

## Where the time-continuity actually comes from

The only nonobvious leg is the *field*: `Ê_ε[A(s)](s, l)` carries the density trace
`ρ̂_ε(s, l) = Π_ε(l)∫Θ_ε(s·l − ζ)A(s)(l, ζ)dζ`, an integral in which `s` moves **both** the
Gaussian's centre and the integrand. Dominated convergence at a point `s₀` closes it, and the
majorant is the envelope's own decay `S(s)·⟨l,ζ⟩^{-q0}` — integrable exactly at `q0 > d`
(`Limit.integrable_mixedBracket_rpow_neg_order`). That is the **only** place in item E3 where the
threshold `d < q0` is spent, and it is why the budget `S` is required to be locally bounded in
time (`hSloc`): the barrier of Layer A grades its constant by the horizon, so no single `S` serves
all of `ℝ`, but every compact time window has one.

`Limit.thetaepsHeatMax` and `Limit.thetaepsHeat_le_max` are stated here rather than beside
`FieldTrace.thetaepsHeat` only to avoid a whole-tree rebuild of `Base/`; they are candidates for
promotion into `Base/GevreySymbol/HeatKernel.lean` the next time that file is touched.

## Interval and regime

Every `d`, every `0 < ε`, every `q0 > d`, every real time (**no** `s ≥ 0`), every mode, every
kernel symbol `W` obeying `ass:P00-potential`. Nothing here is an inequality except the two
majorants.

## Source

`IntakeTex/P11_*`: the `hprofile` slot of `LandauDamping.Density.volterra_flat`. The continuity
statements are class constructs and carry no source label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## Two continuity primitives for the Gaussian factors -/

/-- `Θ_ε` composed with a continuous map is continuous: a constant times `exp` of a continuous
real function. -/
theorem continuous_thetaepsHeat_comp {X : Type*} [TopologicalSpace X] (ε : ℝ)
    {g : X → EuclideanSpace ℝ (Fin d)} (hg : Continuous g) :
    Continuous fun x : X => thetaepsHeat ε (g x) := by
  simp only [thetaepsHeat_def]
  exact continuous_const.mul
    (Real.continuous_exp.comp (((hg.norm.pow 2).neg).div_const (4 * ε ^ 2)))

/-- `σ_ε` composed with a continuous map is continuous: `exp` of a continuous real function,
through `CylinderFourier.continuous_mixedBracket`. -/
theorem continuous_sepsSymbol_comp {X : Type*} [TopologicalSpace X] (ε : ℝ) (k : LatticeVec d)
    {g : X → EuclideanSpace ℝ (Fin d)} (hg : Continuous g) :
    Continuous fun x : X => sepsSymbol ε k (g x) := by
  simp only [sepsSymbol_def]
  exact Real.continuous_exp.comp
    (continuous_const.mul (((continuous_mixedBracket k).comp hg).pow 2))

/-- **The heat kernel's sup norm**, `(4πε²)^{-d/2}` — the value at `w = 0`. A named constant with
its own positivity lemma; never evaluated. -/
def thetaepsHeatMax (d : ℕ) (ε : ℝ) : ℝ := (4 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2)

theorem thetaepsHeatMax_pos {ε : ℝ} (hε : 0 < ε) : 0 < thetaepsHeatMax d ε :=
  Real.rpow_pos_of_pos (by positivity) _

theorem thetaepsHeat_le_max {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin d)) :
    thetaepsHeat ε w ≤ thetaepsHeatMax d ε := by
  rw [thetaepsHeat_def, thetaepsHeatMax]
  have hbase : (0 : ℝ) < (4 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hexp : Real.exp (-(‖w‖ ^ 2) / (4 * ε ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hden : (0 : ℝ) < 4 * ε ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hden.le
  nlinarith [hbase, hexp]

/-! ## The fibre majorant at `q0 > d`

`Limit.jbr_le_mixedBracket` (`Limit/FieldUniform.lean`) is the landed `⟨η⟩ ≤ ⟨k, η⟩`. -/

/-- **The fibre majorant.** `η ↦ ⟨k, η⟩^{-q0}` is integrable on `ℝ^d` above the threshold, at
every mode. Dominated by `⟨η⟩^{-q0}` (`Limit.integrable_jbr_rpow_neg`).

Distinct from `Limit.integrable_mixedBracket_rpow_neg`, which is the same statement at the
**doubled** order `-2q0` (the `L²`-side exponent). -/
theorem integrable_mixedBracket_rpow_neg_order {q0 : ℝ} (hd : (d : ℝ) < q0)
    (k : LatticeVec d) :
    Integrable (fun η : EuclideanSpace ℝ (Fin d) => mixedBracket k η ^ (-q0))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous fun η : EuclideanSpace ℝ (Fin d) => mixedBracket k η ^ (-q0) :=
    (continuous_mixedBracket k).rpow_const fun η => Or.inl (mixedBracket_pos k η).ne'
  refine Integrable.mono' (integrable_jbr_rpow_neg (d := d) hd) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun η => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (mixedBracket_pos k η).le _)]
  exact Real.rpow_le_rpow_of_nonpos (jbr_pos η) (jbr_le_mixedBracket k η)
    (by linarith [le_trans (Nat.cast_nonneg d) hd.le])

/-! ## The density trace and the field, continuous in time -/

/-- **The dominated-convergence step, isolated.** For a time-dependent coefficient field with a
locally bounded envelope budget and jointly continuous fibres, the `Θ_ε`-convolution against a
continuously moving centre is continuous in time.

The majorant is `Θ_ε^max · M · ⟨l, ζ⟩^{-q0}`, uniform on a neighbourhood of each time — this is
the **only** consumer of `d < q0` in item E3. -/
theorem continuous_integral_thetaepsHeat_mul_of_envBound {ε q0 : ℝ} (hε : 0 < ε)
    (hd : (d : ℝ) < q0) {A : ℝ → MixedCoeffField d d} {S : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (S s) (A s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → S s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => A p.1 m p.2)
    (l : LatticeVec d) {w : ℝ → EuclideanSpace ℝ (Fin d)} (hw : Continuous w) :
    Continuous fun s : ℝ =>
      ∫ ζ : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε (w s - ζ) : ℂ) * A s l ζ := by
  have hAfib : ∀ s : ℝ, Continuous fun ζ : EuclideanSpace ℝ (Fin d) => A s l ζ := fun s =>
    (hcont l).comp (continuous_const.prodMk continuous_id)
  have hFfib : ∀ s : ℝ, Continuous fun ζ : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε (w s - ζ) : ℂ) * A s l ζ := by
    intro s
    exact (Complex.continuous_ofReal.comp
      (continuous_thetaepsHeat_comp ε (continuous_const.sub continuous_id))).mul (hAfib s)
  have hFtime : ∀ ζ : EuclideanSpace ℝ (Fin d), Continuous fun s : ℝ =>
      (thetaepsHeat ε (w s - ζ) : ℂ) * A s l ζ := by
    intro ζ
    exact (Complex.continuous_ofReal.comp
        (continuous_thetaepsHeat_comp ε (hw.sub continuous_const))).mul
      ((hcont l).comp (continuous_id.prodMk continuous_const))
  rw [continuous_iff_continuousAt]
  intro s₀
  obtain ⟨M, hM⟩ := hSloc (|s₀| + 1)
  have habs0 : |(0 : ℝ)| ≤ |s₀| + 1 := by
    rw [abs_zero]
    positivity
  have hM0 : (0 : ℝ) ≤ M := le_trans (henv 0).nonneg (hM 0 habs0)
  have hnear : ∀ᶠ s in nhds s₀, |s| ≤ |s₀| + 1 := by
    refine Metric.eventually_nhds_iff.2 ⟨1, one_pos, fun {y} hy => ?_⟩
    rw [Real.dist_eq] at hy
    have h := abs_sub_abs_le_abs_sub y s₀
    linarith
  refine continuousAt_of_dominated
    (bound := fun ζ : EuclideanSpace ℝ (Fin d) =>
      thetaepsHeatMax d ε * (M * mixedBracket l ζ ^ (-q0)))
    (Filter.Eventually.of_forall fun s => (hFfib s).aestronglyMeasurable) ?_ ?_
    (Filter.Eventually.of_forall fun ζ => (hFtime ζ).continuousAt)
  · filter_upwards [hnear] with s hs
    refine Filter.Eventually.of_forall fun ζ => ?_
    have hA : ‖A s l ζ‖ ≤ M * mixedBracket l ζ ^ (-q0) := by
      refine le_trans ((henv s).norm_le_rpow_neg l ζ) ?_
      exact mul_le_mul_of_nonneg_right (hM s hs)
        (Real.rpow_nonneg (mixedBracket_pos l ζ).le _)
    have hth : ‖((thetaepsHeat ε (w s - ζ) : ℝ) : ℂ)‖ ≤ thetaepsHeatMax d ε := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (thetaepsHeat_nonneg hε _)]
      exact thetaepsHeat_le_max hε _
    rw [norm_mul]
    exact mul_le_mul hth hA (norm_nonneg _) (thetaepsHeatMax_pos (d := d) hε).le
  · exact ((integrable_mixedBracket_rpow_neg_order hd l).const_mul M).const_mul
      (thetaepsHeatMax d ε)

/-- **The density trace is continuous in time** at every mode, for a solution-shaped family.
`Π_ε(l)` is a constant; the convolution is
`Limit.continuous_integral_thetaepsHeat_mul_of_envBound` at the moving centre `s ↦ s·l`. -/
theorem continuous_densityTrace_of_envBound {ε q0 : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    {A : ℝ → MixedCoeffField d d} {S : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (S s) (A s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → S s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => A p.1 m p.2)
    (l : LatticeVec d) :
    Continuous fun s : ℝ => densityTrace ε (A s) s l := by
  have hrw : (fun s : ℝ => densityTrace ε (A s) s l)
      = fun s : ℝ => (Pieps ε l : ℂ) * ∫ ζ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (s • latticeToEuclidean l - ζ) : ℂ) * A s l ζ := by
    funext s
    rw [densityTrace_def, Jeps_apply]
  rw [hrw]
  exact continuous_const.mul (continuous_integral_thetaepsHeat_mul_of_envBound hε hd henv hSloc
    hcont l (continuous_id.smul continuous_const))

/-- **The regularized field coefficient is continuous in time** at every mode and component: a
constant times the density trace. -/
theorem continuous_fieldCoeff_of_envBound {ε q0 : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (W : LatticeVec d → ℂ) {A : ℝ → MixedCoeffField d d} {S : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (S s) (A s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → S s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => A p.1 m p.2)
    (l : LatticeVec d) (j : Fin d) :
    Continuous fun s : ℝ => fieldCoeff ε W (A s) s l j := by
  have hrw : (fun s : ℝ => fieldCoeff ε W (A s) s l j)
      = fun s : ℝ => (-Complex.I * (l j : ℂ) * W l) * densityTrace ε (A s) s l := by
    funext s
    rw [fieldCoeff_apply]
  rw [hrw]
  exact continuous_const.mul (continuous_densityTrace_of_envBound hε hd henv hSloc hcont l)

/-! ## The two terms of `eq:reg-profile`, jointly continuous -/

/-- **The background term is jointly continuous in `(s, ξ)`.** The homogeneous collapse
(`Limit.regBg_zero_apply`) makes it a finite sum of (field coefficient in `s`) times (a translate
of `∇_v f̂⁰` in `(s, ξ)`). -/
theorem continuous_regBg_of_envBound {ε q0 : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (W : LatticeVec d → ℂ) {A : ℝ → MixedCoeffField d d} {S : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (S s) (A s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → S s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => A p.1 m p.2)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (β : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 β m η = 0)
    (hf0cont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ)
    (k : LatticeVec d) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      regBg ε W p.1 (A p.1) (gradVCoeff f0 0) k p.2 := by
  classical
  have hcoord : ∀ j : Fin d,
      Continuous fun v : EuclideanSpace ℝ (Fin d) => ((v j : ℝ) : ℂ) := by
    intro j
    exact Complex.continuous_ofReal.comp
      ((continuous_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous)
  have hshift : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      p.2 - p.1 • latticeToEuclidean (d := d) k :=
    continuous_snd.sub (continuous_fst.smul continuous_const)
  have hrw : (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        regBg ε W p.1 (A p.1) (gradVCoeff f0 0) k p.2)
      = fun p : ℝ × EuclideanSpace ℝ (Fin d) => ∑ j : Fin d,
          fieldCoeff ε W (A p.1) p.1 k j
            * gradVCoeff f0 0 j 0 (p.2 - p.1 • latticeToEuclidean k) := by
    funext p
    exact regBg_zero_apply ε W p.1 (A p.1) hf0hom k p.2
  rw [hrw]
  refine continuous_finsetSum _ fun j _ => ?_
  refine Continuous.mul
    ((continuous_fieldCoeff_of_envBound hε hd W henv hSloc hcont k j).comp continuous_fst) ?_
  simp only [gradVCoeff_zero_apply]
  exact (continuous_const.mul ((hcoord j).comp hshift)).mul (hf0cont.comp hshift)

/-- **The quadratic term is jointly continuous in `(s, ξ)`.** `Π_ε`'s finite support
(`Limit.regQuad_eq_finsum`) turns the lattice `tsum` into a finite sum, after which every factor is
a continuous function of `(s, ξ)`: the two Gaussian symbols, the streaming symbol `i(ξ − s·k)`, the
field coefficients (continuous in `s` alone) and the datum at the sheared argument. -/
theorem continuous_regQuad_of_envBound {ε q0 : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (W : LatticeVec d → ℂ) {A : ℝ → MixedCoeffField d d} {S : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (S s) (A s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → S s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => A p.1 m p.2)
    (k : LatticeVec d) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => regQuad ε W p.1 (A p.1) k p.2 := by
  classical
  have hcoord : ∀ j : Fin d,
      Continuous fun v : EuclideanSpace ℝ (Fin d) => ((v j : ℝ) : ℂ) := by
    intro j
    exact Complex.continuous_ofReal.comp
      ((continuous_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous)
  have hrw : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => regQuad ε W p.1 (A p.1) k p.2)
      = fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
          (sepsSymbol ε k p.2 : ℂ) * ∑ l ∈ regModes (d := d) hε,
            (∑ j : Fin d, fieldCoeff ε W (A p.1) p.1 l j * Nonlinear.dtSymbol p.1 k p.2 j)
              * ((sepsSymbol ε (k - l) (p.2 - p.1 • latticeToEuclidean l) : ℝ) : ℂ)
              * A p.1 (k - l) (p.2 - p.1 • latticeToEuclidean l) := by
    funext p
    exact regQuad_eq_finsum hε W p.1 (A p.1) k p.2
  rw [hrw]
  refine Continuous.mul
    (Complex.continuous_ofReal.comp (continuous_sepsSymbol_comp ε k continuous_snd)) ?_
  refine continuous_finsetSum _ fun l _ => ?_
  have hshiftl : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      p.2 - p.1 • latticeToEuclidean (d := d) l :=
    continuous_snd.sub (continuous_fst.smul continuous_const)
  have hshiftk : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      p.2 - p.1 • latticeToEuclidean (d := d) k :=
    continuous_snd.sub (continuous_fst.smul continuous_const)
  have hdt : ∀ j : Fin d, Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      Nonlinear.dtSymbol p.1 k p.2 j := by
    intro j
    simp only [Nonlinear.dtSymbol_apply]
    exact continuous_const.mul ((hcoord j).comp hshiftk)
  refine Continuous.mul (Continuous.mul ?_ ?_) ?_
  · refine continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_fieldCoeff_of_envBound hε hd W henv hSloc hcont l j).comp
      continuous_fst).mul (hdt j)
  · exact Complex.continuous_ofReal.comp (continuous_sepsSymbol_comp ε (k - l) hshiftl)
  · exact (hcont (k - l)).comp (continuous_fst.prodMk hshiftl)

end

end Limit

end LandauDamping
