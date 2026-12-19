import LandauDamping.Limit.GlobalData.VoltSplit
import LandauDamping.Gevrey.Density.BootstrapImprovement.Split

/-!
# P23 Layer I item I2 — `GlobalData13.hvolt` at the source-split pinning

Blueprint item I2 of `_formalization/p23_globaldata_assembly.blueprint.md` §4, at **GATE P23-A
branch (A-i)** (`DEC-P23-source-split`): `H := H^{in} + T_HL + T_nl + H^{def}`, so that
`GlobalData13.hHsplit` is `rfl` and `GlobalData13.hvolt` is the theorem. One idea: assemble
`eq:P11-D-exact-flat` at the constructed solution out of the four pieces the `GlobalData13`
transcription names.

## The chain, in four steps

1. `Limit.volterra_flat_of_solution` (fed by `Limit.volterra_hprofile_of_solution_of_envBound`,
   whose eight analytic licences P22 item E3 discharges) gives
   `ρ̂_ε(t,k) = H^{in}_prof + H^{nl}_prof + ∫_{(0,t]} K^♭_ε(t−τ,k)ρ̂_ε(τ,k) dτ` at `0 ≤ t`;
2. `Limit.profileHin` is `GlobalData13.hHinf`'s right-hand side once the mode cutoff crosses the
   `ξ`-integral and the datum is renamed by `hinit`;
3. `Limit.profileHnl` is `Density.Hnl` (item I1) and `Density.Hnl_eq_THL_add_Tnl` splits it into
   `T_HL + T_nl`, at the four integrability slots
   `Limit.split_integrability_of_solution` supplies and the summability slot
   `Limit.summable_norm_nlSummand` supplies;
4. the kernel defect converts `K^♭_ε` into the `ε`-independent `Kern` by additivity of the
   `τ`-integral, which needs both halves integrable on the window.

## ⚠ Where `K^♭_ε·ρ̂`'s integrability comes from, and why not from continuity of `K^♭_ε`

Step 4's `∫ K^♭_ε·ρ̂ = H^{def} + ∫ Kern·ρ̂` is `MeasureTheory.integral_add`, so both summands must
be integrable on `Set.Ioc 0 t`. `Kern·ρ̂` is continuous (`Density.Kern` is a polynomial in the time
slot times `f̂⁰` at a moving point, and `ρ̂_ε` is P23 item H2), but `K^♭_ε` is a Gaussian
convolution and its time regularity is blueprint item **I5**, which this item does not own.

It is not needed: **`K^♭_ε(t−τ,k)·ρ̂_ε(τ,k)` is exactly `−Density.bgTrace`**
(`Density.bgTrace_eq_neg_Kflat_mul`, unconditional), and the integrability of `bgTrace` on the
window is the `hbgt` clause of `Limit.volterra_integrability_of_solution` — already in hand,
because it is one of the eight licences step 1 spends anyway. So step 4 costs one pointwise
identity (`Limit.pieps_integral_regBg_eq_bgTrace`) and no new analysis.

## Interval and regime

`0 < ε`, `q₀ > d`, `C_W > 0`, `γ ≥ 1`, `ass:P00-potential`; a `Limit.RegProfileSolution` carrying
the pointwise envelope with a window-bounded budget (`henv`/`hSloc`, P23 item G2′) and jointly
continuous fibres (`hcont`, P23 item H1), and the equilibrium's envelope one order higher.
The conclusion is stated a.e. on `Set.Ioc 0 T` at `k ≠ 0` because `GlobalData13.hvolt` is; it is in
fact proved at **every** `t ∈ Set.Ioc 0 T` and at **every** `k`, neither restriction being used.

## Source

`IntakeTex/P11_density_source_easy_terms_pedantic.tex`, `eq:P11-D-exact-flat` (`:2183`), the
conclusion of `prop:P11-volterra-flat`.

## Main theorems

* `pieps_integral_regBg_eq_bgTrace` — the background summand of the Duhamel identity is
  `Density.bgTrace`, pointwise in `τ`.
* `integrableOn_Kflat_mul_densityTrace`, `integrableOn_Kern_mul_densityTrace` — the two window
  integrabilities step 4 needs.
* `hvolt_of_solution` — **I2**, `eq:P11-D-exact-flat`, i.e. `GlobalData13.hvolt`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The background summand is `Density.bgTrace` -/

/-- **The Duhamel identity's background summand, named.**

    Π_ε(k)∫ Θ_ε(tk−ξ)·(∇_v-paired background)(τ,k,ξ) dξ = bgTrace ε W f̂⁰ ρ̂ t τ k .

`Limit.Jeps_regBg_trace` moves the mode cutoff out and collapses the equilibrium's homogeneity;
`Limit.bgTrace_integrand_eq` is the four-factor match that identifies the integrands. This is the
step `Limit.volterra_hprofile_of_solution` performs inline as its `hbg`; naming it is what lets
item I2 read the *integrability* of `bgTrace` off `Limit.volterra_integrability_of_solution`
without any statement about `Density.Kflat`.

Faithfulness: exact — no hypothesis beyond the equilibrium's homogeneity `hf0hom` and the naming
equation `hf0hat`. -/
theorem pieps_integral_regBg_eq_bgTrace (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (hf0hom : ∀ (α : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 α m η = 0)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (hf0hat : ∀ v, f0hat v = f0 0 0 v)
    (b : ℝ → MixedCoeffField d d) (τ t : ℝ) (k : LatticeVec d) :
    (Pieps ε k : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
          * regBg ε W τ (b τ) (gradVCoeff f0 0) k ξ
      = Density.bgTrace ε W f0hat (fun s => densityTrace ε (b s) s) t τ k := by
  have h17 := Jeps_regBg_trace ε W f0 hf0hom (b τ) τ t k
  rw [Jeps_apply] at h17
  simp only [h17, Density.bgTrace]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [bgTrace_integrand_eq ε W f0 hf0hat (b τ) τ k]
  ring

/-! ## The two window integrabilities of the kernel step -/

/-- **`K^♭_ε(t−·,k)·ρ̂_ε(·,k)` is integrable on `Set.Ioc 0 t`** — through `Density.bgTrace`, not
through any regularity of `Density.Kflat`. See the module docstring.

Faithfulness: exact. -/
theorem integrableOn_Kflat_mul_densityTrace {P : LDParameters d} {ε q0 C_W gamma : ℝ}
    (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    {W : LatticeVec d → ℂ}
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    (S : RegProfileSolution P ε W) {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (S.a s 0))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => S.a p.1 0 m p.2)
    {Sf0 : ℝ} (hf0env : EnvBound (q0 + 1) Sf0 (S.f0 0))
    (hf0cont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) => S.f0 0 0 ξ)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (hf0hat : ∀ v, f0hat v = S.f0 0 0 v)
    {t : ℝ} (ht : 0 ≤ t) (k : LatticeVec d) :
    IntegrableOn (fun tau : ℝ => Density.Kflat ε W f0hat (t - tau) k
      * densityTrace ε (S.a tau 0) tau k) (Set.Ioc 0 t) := by
  have hbgt := (volterra_integrability_of_solution hε hd hCW hgam hW S henv hSloc hcont
    hf0env hf0cont ht k).2.2.2.2.2.2.1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hbgt
  have hbg : IntegrableOn (fun tau : ℝ =>
      Density.bgTrace ε W f0hat (fun s => densityTrace ε (S.a s 0) s) t tau k) (Set.Ioc 0 t) :=
    hbgt.congr (Filter.Eventually.of_forall fun tau =>
      pieps_integral_regBg_eq_bgTrace ε W S.f0 S.hf0hom hf0hat (fun s => S.a s 0) tau t k)
  refine hbg.neg.congr (Filter.Eventually.of_forall fun tau => ?_)
  change -(Density.bgTrace ε W f0hat (fun s => densityTrace ε (S.a s 0) s) t tau k)
      = Density.Kflat ε W f0hat (t - tau) k * densityTrace ε (S.a tau 0) tau k
  rw [Density.bgTrace_eq_neg_Kflat_mul ε W f0hat (fun s => densityTrace ε (S.a s 0) s) t tau k,
    neg_neg]

/-- **`Kern(t−·,k)·ρ̂_ε(·,k)` is integrable on `Set.Ioc 0 t`** — both factors are continuous in
time, so the product is continuous and the window is bounded. `Density.Kern` is
`−u|k|²Ŵ(k)f̂⁰(uk)`, a polynomial in `u` against a continuous fibre; `ρ̂_ε` is P23 item H2.

Faithfulness: exact. -/
theorem integrableOn_Kern_mul_densityTrace {ε q0 : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (W : LatticeVec d → ℂ) {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (hf0hat : Continuous f0hat)
    (t : ℝ) (k : LatticeVec d) :
    IntegrableOn (fun tau : ℝ => Density.Kern W f0hat (t - tau) k
      * densityTrace ε (b tau) tau k) (Set.Ioc 0 t) := by
  have hKern : Continuous fun tau : ℝ => Density.Kern W f0hat (t - tau) k := by
    simp only [Density.Kern_def]
    exact ((((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).neg.mul
      continuous_const).mul continuous_const).mul
      (hf0hat.comp ((continuous_const.sub continuous_id).smul continuous_const)))
  have hrho : Continuous fun tau : ℝ => densityTrace ε (b tau) tau k :=
    continuous_densityTrace_of_envBound hε hd henv hSloc hcont k
  exact (hKern.mul hrho).integrableOn_Ioc

/-! ## I2 -/

/-- **P23 item I2 — `eq:P11-D-exact-flat`, i.e. `GlobalData13.hvolt`, at the (A-i) pinning.**

    ρ̂_ε(t,k) = (H^{in} + T_HL + T_nl + H^{def})(t,k)
                 + ∫_{(0,t]} Kern(t−τ,k) ρ̂_ε(τ,k) dτ ,

a.e. on `Set.Ioc 0 T`, at every `k ≠ 0`.

The four source pieces are **binders with their `Gevrey/GlobalClosure/Data.lean` defining
equations** (`hHinf`, `hTHLf_eq`, `hTnlf_eq`, `hHdeff_eq`), which is what makes this theorem the
`hvolt` field at the `GlobalData13` pinning of `DEC-P23-source-split` branch (A-i) rather than a
statement about four particular lambdas: `hHsplit` is then `rfl` and this is the only relating
hypothesis with content.

`hinit` renames the solution's datum to the bundle's `fin` field; at the constructed solution it is
conclusion 2 of `Limit.exists_regProfileSolution_globalData13_unconditional`.

Faithfulness: **weaker** — `Limit.volterra_flat_of_solution`'s own recorded narrowing is inherited:
`Density.volterra_flat`'s conclusion is reproved on `0 ≤ t` rather than `volterra_flat` being
instantiated, because its `hprofile` field is quantified over all real `t` while the Duhamel
identity of `eq:P10-D-duhamel` holds forward in time only. On the forward half-line — which is the
whole range `eq:P11-D-exact-flat` speaks about, and strictly more than the a.e. statement
`GlobalData13.hvolt` asks for — nothing is weakened. -/
theorem hvolt_of_solution (P : LDParameters d) {ε q0 C_W gamma : ℝ}
    (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    {W : LatticeVec d → ℂ}
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    (S : RegProfileSolution P ε W) {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (S.a s 0))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => S.a p.1 0 m p.2)
    {Sf0 : ℝ} (hf0env : EnvBound (q0 + 1) Sf0 (S.f0 0))
    (hf0cont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) => S.f0 0 0 ξ)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (hf0hat : ∀ v, f0hat v = S.f0 0 0 v)
    {fin : (Fin d → ℕ) → MixedCoeffField d d}
    (hinit : ∀ (k : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)), S.a 0 0 k ξ = fin 0 k ξ)
    (Hin THLf Tnlf Hdeff : ℝ → LatticeVec d → ℂ)
    (hHinf : ∀ (t : ℝ) (k : LatticeVec d), Hin t k
      = ∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * (Pieps ε k : ℂ) * fin 0 k ξ)
    (hTHLf_eq : ∀ (t : ℝ) (k : LatticeVec d), THLf t k
      = Density.THL P ε W (fun tau k' => densityTrace ε (S.a tau 0) tau k')
          (fun tau => S.a tau 0)
          (fun k' xi => ((Pieps ε k' * sepsSymbol ε k' xi : ℝ) : ℂ)) t k)
    (hTnlf_eq : ∀ (t : ℝ) (k : LatticeVec d), Tnlf t k
      = Density.Tnl P ε W (fun tau k' => densityTrace ε (S.a tau 0) tau k')
          (fun tau => S.a tau 0)
          (fun k' xi => ((Pieps ε k' * sepsSymbol ε k' xi : ℝ) : ℂ)) t k)
    (hHdeff_eq : ∀ (t : ℝ) (k : LatticeVec d), Hdeff t k
      = ∫ tau in Set.Ioc (0 : ℝ) t,
          (Density.Kflat ε W f0hat (t - tau) k - Density.Kern W f0hat (t - tau) k)
            * densityTrace ε (S.a tau 0) tau k) :
    ∀ T : ℝ, 0 < T → ∀ k : LatticeVec d, k ≠ 0 →
      ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
        densityTrace ε (S.a t 0) t k
          = (Hin t k + THLf t k + Tnlf t k + Hdeff t k)
            + ∫ tau in Set.Ioc (0 : ℝ) t, Density.Kern W f0hat (t - tau) k
                * densityTrace ε (S.a tau 0) tau k := by
  classical
  have hf0hatc : Continuous f0hat := by
    have : f0hat = fun ξ : EuclideanSpace ℝ (Fin d) => S.f0 0 0 ξ := funext hf0hat
    rw [this]
    exact hf0cont
  intro T _hT k _hk
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t htmem
  have ht : (0 : ℝ) ≤ t := htmem.1.le
  -- step 1: the flat Volterra identity at the solution
  have hprofile := volterra_hprofile_of_solution_of_envBound hε hd hCW hgam hW S henv hSloc
    hcont hf0env hf0cont hf0hat ht k
  have hflat := volterra_flat_of_solution S hf0hat ht k hprofile
  -- step 2: the initial-data term
  have hcross : (Pieps ε k : ℂ) * ∫ ξ : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * S.a 0 0 k ξ
      = ∫ ξ : EuclideanSpace ℝ (Fin d), (Pieps ε k : ℂ)
          * ((thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * S.a 0 0 k ξ) :=
    (integral_const_mul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ((Pieps ε k : ℝ) : ℂ)
      (fun ξ => (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * S.a 0 0 k ξ)).symm
  have hHin : profileHin ε (S.a 0 0) t k = Hin t k := by
    rw [hHinf t k, profileHin, hcross]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hinit k ξ]
    ring
  -- step 3: the nonlinear term, matched to `Density.Hnl` and split along the region partition
  have hI1 := profileHnl_eq_Hnl P W S ht k
  have hHL := split_integrability_of_solution hε hd hCW hgam W hW henv hSloc hcont ht k
    (fun tau xi l => Density.indHL k l.1 tau xi)
    (fun l => measurable_indHL_prod k l.1)
    (fun tau xi l => Density.norm_indHL_le_one k l.1 tau xi)
  have hNL := split_integrability_of_solution hε hd hCW hgam W hW henv hSloc hcont ht k
    (fun tau xi l => Density.indNotHL k l.1 tau xi)
    (fun l => measurable_indNotHL_prod k l.1)
    (fun tau xi l => Density.norm_indNotHL_le_one k l.1 tau xi)
  have hsplit := Density.Hnl_eq_THL_add_Tnl P ε W
    (fun tau k' => densityTrace ε (S.a tau 0) tau k') (fun tau => S.a tau 0)
    (fun k' xi => ((Pieps ε k' * sepsSymbol ε k' xi : ℝ) : ℂ)) t k
    (fun tau xi => summable_norm_nlSummand hε W (fun s => S.a s 0) tau k xi)
    hHL.1 hNL.1 hHL.2 hNL.2
  have hnl : profileHnl ε W S.a t k = THLf t k + Tnlf t k := by
    rw [hI1, hsplit, hTHLf_eq t k, hTnlf_eq t k]
  -- step 4: the kernel defect
  have hKflat := integrableOn_Kflat_mul_densityTrace hε hd hCW hgam hW S henv hSloc hcont
    hf0env hf0cont hf0hat ht k
  have hKern := integrableOn_Kern_mul_densityTrace (b := fun s => S.a s 0) hε hd W henv hSloc
    hcont hf0hatc t k
  have hdef : IntegrableOn (fun tau : ℝ =>
      (Density.Kflat ε W f0hat (t - tau) k - Density.Kern W f0hat (t - tau) k)
        * densityTrace ε (S.a tau 0) tau k) (Set.Ioc 0 t) :=
    (hKflat.sub hKern).congr (Filter.Eventually.of_forall fun tau => by
      simp only [Pi.sub_apply]
      ring)
  have hK : (∫ tau in Set.Ioc (0 : ℝ) t, Density.Kflat ε W f0hat (t - tau) k
        * densityTrace ε (S.a tau 0) tau k)
      = Hdeff t k + ∫ tau in Set.Ioc (0 : ℝ) t, Density.Kern W f0hat (t - tau) k
          * densityTrace ε (S.a tau 0) tau k := by
    rw [hHdeff_eq t k, ← integral_add hdef hKern]
    refine integral_congr_ae (Filter.Eventually.of_forall fun tau => ?_)
    ring
  rw [hflat, hHin, hnl, hK]
  ring

end

end Limit

end LandauDamping
