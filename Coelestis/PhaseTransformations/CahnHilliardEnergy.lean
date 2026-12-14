import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# PT-12 · Cahn–Hilliard equation: mass conservation and free-energy decrease (proof)

Proofs of the statements in `CoelestisStatements/PhaseTransformations/CahnHilliardEnergy.lean`,
under the same names. Catalogue id PT-12. Gradient energy `κ (∂ₓc)²/2`, `μ = f′(c) − κ ∂ₓ²c`;
PT-13's `κ'` (energy `κ'|∇c|²`) is `κ/2`.

**Proof sketch** (the structure of MK-13, `Coelestis/Microstructure/AllenCahn.lean`).
* *Differentiation under the integral.* For a jointly continuous `t`-derivative, dominated
  differentiation (`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`) with a
  constant bound on the compact rectangle `[t₀ − 1, t₀ + 1] × [0, L]` gives
  `d/dt ∫₀^L G(t, x) dx = ∫₀^L ∂ₜG(t, x) dx` (lemma `hasDerivAt_intervalIntegral`).
* *Periodicity.* `∂ₓc`, `∂ₓ²c`, `∂ₜc` inherit the period from `c` (uniqueness of derivatives); then
  `μ = f′(c) − κ ∂ₓ²c` and `∂ₓμ` are periodic.
* *Mass.* `∫₀^L ∂ₜc = M ∫₀^L ∂ₓ²μ = M (∂ₓμ(L) − ∂ₓμ(0)) = 0` (fundamental theorem of calculus).
* *Free energy.* `dF/dt = ∫ (f′(c) ∂ₜc + κ ∂ₓc ∂ₓ∂ₜc)`. Integration by parts
  (`intervalIntegral.integral_mul_deriv_eq_deriv_mul`) twice, both boundary terms cancelling by
  periodicity: `∫ ∂ₓc ∂ₓ(∂ₜc) = −∫ ∂ₓ²c ∂ₜc` and `∫ μ ∂ₓ²μ = −∫ (∂ₓμ)²`. With `f′(c) = μ + κ∂ₓ²c`
  and `∂ₜc = M ∂ₓ²μ`: `dF/dt = ∫ μ ∂ₜc = M ∫ μ ∂ₓ²μ = −M ∫ (∂ₓμ)²`.
* *Smooth version.* For a `C²` function `G` on `ℝ²` the partials are read off `fderiv G` and
  `fderiv (fderiv G)` applied to `(1, 0)` and `(0, 1)`; continuity comes from `C²` and the mixed
  partials agree by Schwarz (`ContDiffAt.isSymmSndFDerivAt`). This is applied to `G = c` (`C⁴ ⊆ C²`)
  and to `G = μ`, which is `C²` because `f′` is `C²` (`f ∈ C³`) and `∂ₓ²c` is `C²` (`c ∈ C⁴`).

Reuses Mathlib's parametric interval integral, integration by parts, FTC and symmetric second
derivative, following MK-13's proof (whose helper lemmas are private and are restated here).
-/

namespace Coelestis.PhaseTransformations

open Filter Topology MeasureTheory Set Function

/-- Mass (amount of solute) in one period at time `t`: `∫₀^L c(t, x) dx`. -/
noncomputable def cahnHilliardMass (L : ℝ) (c : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, c t x

/-- Cahn–Hilliard free energy of one period at time `t`:
`F(t) = ∫₀^L (f(c) + κ (∂ₓc)²/2) dx`, with `∂ₓc` the Mathlib derivative `deriv (c t)`. -/
noncomputable def cahnHilliardEnergy (f : ℝ → ℝ) (κ L : ℝ) (c : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (f (c t x) + κ * deriv (c t) x ^ 2 / 2)

/-- Chemical potential `μ(t, x) = f′(c(t, x)) − κ ∂ₓ²c(t, x)`, with Mathlib derivatives. -/
noncomputable def cahnHilliardPotential (f : ℝ → ℝ) (κ : ℝ) (c : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv f (c t x) - κ * deriv (deriv (c t)) x

/-! ### Auxiliary lemmas -/

/-- A derivative of an `L`-periodic function is `L`-periodic. -/
private lemma periodic_of_hasDerivAt {L : ℝ} {g g' : ℝ → ℝ} (hPer : ∀ x, g (x + L) = g x)
    (hD : ∀ x, HasDerivAt g (g' x) x) (x : ℝ) : g' (x + L) = g' x := by
  have h1 : HasDerivAt (g ∘ fun y => y + L) (g' (x + L) * 1) x :=
    (hD (x + L)).comp x ((hasDerivAt_id' x).add_const L)
  rw [mul_one] at h1
  have h2 : (g ∘ fun y => y + L) = g := funext hPer
  rw [h2] at h1
  exact h1.unique (hD x)

/-- The time derivative of a field that is `L`-periodic in `x` at all times is `L`-periodic. -/
private lemma periodic_dt {L : ℝ} {c ct : ℝ → ℝ → ℝ} (hPer : ∀ t x, c t (x + L) = c t x)
    (hDt : ∀ t x, HasDerivAt (fun s => c s x) (ct t x) t) (t x : ℝ) :
    ct t (x + L) = ct t x := by
  have h1 : HasDerivAt (fun s => c s (x + L)) (ct t (x + L)) t := hDt t (x + L)
  have h2 : (fun s => c s (x + L)) = fun s => c s x := funext fun s => hPer s x
  rw [h2] at h1
  exact h1.unique (hDt t x)

/-- Differentiation under the interval integral for a jointly continuous `t`-derivative. -/
private lemma hasDerivAt_intervalIntegral {L : ℝ} {G G' : ℝ → ℝ → ℝ}
    (hG : ∀ t, Continuous (G t)) (hG' : Continuous (uncurry G'))
    (hD : ∀ t x, HasDerivAt (fun s => G s x) (G' t x) t) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..L, G t x) (∫ x in (0 : ℝ)..L, G' t₀ x) t₀ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall t₀ 1 |>.prod (isCompact_uIcc (a := (0 : ℝ)) (b := L)))
    |>.exists_bound_of_continuousOn hG'.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := L) (F := G) (F' := G') (x₀ := t₀) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds t₀ one_pos)
    (Eventually.of_forall fun t => (hG t).aestronglyMeasurable)
    ((hG t₀).intervalIntegrable _ _)
    ((hG'.comp (Continuous.prodMk_right t₀)).aestronglyMeasurable)
    (ae_of_all _ fun x hx t ht => hC (t, x) ⟨ht, uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (ae_of_all _ fun x _ t _ => hD t x)
  exact key.2

/-- Periodicity of `μ = df(c) − κ cxx` and of `μx`. -/
private lemma periodic_mu {κ L : ℝ} {df : ℝ → ℝ} {c cx cxx μ μx : ℝ → ℝ → ℝ}
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hDx : ∀ t x, HasDerivAt (c t) (cx t x) x)
    (hDxx : ∀ t x, HasDerivAt (cx t) (cxx t x) x)
    (hDμ : ∀ t x, HasDerivAt (μ t) (μx t x) x)
    (hμ : ∀ t x, μ t x = df (c t x) - κ * cxx t x) (t : ℝ) :
    (∀ x, μ t (x + L) = μ t x) ∧ ∀ x, μx t (x + L) = μx t x := by
  have hPx : ∀ x, cx t (x + L) = cx t x := periodic_of_hasDerivAt (hPer t) (hDx t)
  have hPxx : ∀ x, cxx t (x + L) = cxx t x := periodic_of_hasDerivAt hPx (hDxx t)
  have hPμ : ∀ x, μ t (x + L) = μ t x := fun x => by rw [hμ, hμ, hPer, hPxx]
  exact ⟨hPμ, periodic_of_hasDerivAt hPμ (hDμ t)⟩

/-! ### Explicit-hypotheses version -/

/-- PT-12.1: mass conservation `d/dt ∫₀^L c dx = 0` for an `L`-periodic solution of
`∂ₜc = M ∂ₓ²μ`, `μ = f′(c) − κ ∂ₓ²c`, with the needed smoothness as explicit hypotheses. -/
theorem hasDerivAt_cahnHilliardMass {M κ L : ℝ} {df : ℝ → ℝ}
    {c ct cx cxx μ μx μxx : ℝ → ℝ → ℝ}
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hDx : ∀ t x, HasDerivAt (c t) (cx t x) x)
    (hDxx : ∀ t x, HasDerivAt (cx t) (cxx t x) x)
    (hDt : ∀ t x, HasDerivAt (fun s => c s x) (ct t x) t)
    (hDμ : ∀ t x, HasDerivAt (μ t) (μx t x) x)
    (hDμx : ∀ t x, HasDerivAt (μx t) (μxx t x) x)
    (hCont : Continuous (uncurry c)) (hContT : Continuous (uncurry ct))
    (hContμxx : Continuous (uncurry μxx))
    (hμ : ∀ t x, μ t x = df (c t x) - κ * cxx t x)
    (hPDE : ∀ t x, ct t x = M * μxx t x) (t₀ : ℝ) :
    HasDerivAt (cahnHilliardMass L c) 0 t₀ := by
  have c0 : Continuous fun p : ℝ × ℝ => c p.1 p.2 := hCont
  have key := hasDerivAt_intervalIntegral (L := L) (G := c) (G' := ct)
    (fun t => c0.comp (Continuous.prodMk_right t)) hContT hDt t₀
  refine key.congr_deriv ?_
  have hμxx : Continuous (μxx t₀) := hContμxx.comp (Continuous.prodMk_right t₀)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (fun x _ => hDμx t₀ x) (hμxx.intervalIntegrable _ _)
  have hP := (periodic_mu hPer hDx hDxx hDμ hμ t₀).2 0
  rw [zero_add] at hP
  simp_rw [hPDE]
  rw [intervalIntegral.integral_const_mul, hFTC, hP, sub_self, mul_zero]

/-- PT-12.2: under the hypotheses of PT-12.1 the mass in one period is the same at all times. -/
theorem cahnHilliardMass_const {M κ L : ℝ} {df : ℝ → ℝ}
    {c ct cx cxx μ μx μxx : ℝ → ℝ → ℝ}
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hDx : ∀ t x, HasDerivAt (c t) (cx t x) x)
    (hDxx : ∀ t x, HasDerivAt (cx t) (cxx t x) x)
    (hDt : ∀ t x, HasDerivAt (fun s => c s x) (ct t x) t)
    (hDμ : ∀ t x, HasDerivAt (μ t) (μx t x) x)
    (hDμx : ∀ t x, HasDerivAt (μx t) (μxx t x) x)
    (hCont : Continuous (uncurry c)) (hContT : Continuous (uncurry ct))
    (hContμxx : Continuous (uncurry μxx))
    (hμ : ∀ t x, μ t x = df (c t x) - κ * cxx t x)
    (hPDE : ∀ t x, ct t x = M * μxx t x) (t s : ℝ) :
    cahnHilliardMass L c t = cahnHilliardMass L c s := by
  have hD := hasDerivAt_cahnHilliardMass hPer hDx hDxx hDt hDμ hDμx hCont hContT hContμxx hμ hPDE
  exact is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt) (fun t => (hD t).deriv) t s

/-- PT-12.3: free-energy identity `dF/dt = −M ∫₀^L (∂ₓμ)² dx` for an `L`-periodic solution of
`∂ₜc = M ∂ₓ²μ`, `μ = f′(c) − κ ∂ₓ²c`, with the needed smoothness as explicit hypotheses. -/
theorem hasDerivAt_cahnHilliardEnergy {M κ L : ℝ} {f df : ℝ → ℝ}
    {c ct cx cxx cxt μ μx μxx : ℝ → ℝ → ℝ}
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hDx : ∀ t x, HasDerivAt (c t) (cx t x) x)
    (hDxx : ∀ t x, HasDerivAt (cx t) (cxx t x) x)
    (hDt : ∀ t x, HasDerivAt (fun s => c s x) (ct t x) t)
    (hDxt : ∀ t x, HasDerivAt (fun s => cx s x) (cxt t x) t)
    (hMixed : ∀ t x, HasDerivAt (ct t) (cxt t x) x)
    (hDμ : ∀ t x, HasDerivAt (μ t) (μx t x) x)
    (hDμx : ∀ t x, HasDerivAt (μx t) (μxx t x) x)
    (hDf : ∀ u, HasDerivAt f (df u) u) (hContDf : Continuous df)
    (hCont : Continuous (uncurry c)) (hContX : Continuous (uncurry cx))
    (hContXX : Continuous (uncurry cxx)) (hContT : Continuous (uncurry ct))
    (hContXT : Continuous (uncurry cxt))
    (hContμx : Continuous (uncurry μx)) (hContμxx : Continuous (uncurry μxx))
    (hμ : ∀ t x, μ t x = df (c t x) - κ * cxx t x)
    (hPDE : ∀ t x, ct t x = M * μxx t x) (t₀ : ℝ) :
    HasDerivAt (cahnHilliardEnergy f κ L c) (-(M * ∫ x in (0 : ℝ)..L, μx t₀ x ^ 2)) t₀ := by
  have c0 : Continuous fun p : ℝ × ℝ => c p.1 p.2 := hCont
  have c1 : Continuous fun p : ℝ × ℝ => cx p.1 p.2 := hContX
  have c2 : Continuous fun p : ℝ × ℝ => ct p.1 p.2 := hContT
  have c3 : Continuous fun p : ℝ × ℝ => cxt p.1 p.2 := hContXT
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun u => (hDf u).continuousAt
  set G : ℝ → ℝ → ℝ := fun t x => f (c t x) + κ * cx t x ^ 2 / 2 with hGdef
  set G' : ℝ → ℝ → ℝ := fun t x => df (c t x) * ct t x + κ * cx t x * cxt t x with hG'def
  have hE : cahnHilliardEnergy f κ L c = fun t => ∫ x in (0 : ℝ)..L, G t x := by
    funext t
    unfold cahnHilliardEnergy
    congr 1; funext x
    rw [(hDx t x).deriv]
  have hGc : ∀ t, Continuous (G t) := fun t => by
    have a : Continuous (cx t) := c1.comp (Continuous.prodMk_right t)
    have b : Continuous (c t) := c0.comp (Continuous.prodMk_right t)
    simp only [hGdef]; fun_prop
  have hG'c : Continuous (uncurry G') := by
    show Continuous fun p : ℝ × ℝ => df (c p.1 p.2) * ct p.1 p.2 + κ * cx p.1 p.2 * cxt p.1 p.2
    fun_prop
  have hderiv : ∀ t x, HasDerivAt (fun s => G s x) (G' t x) t := by
    intro t x
    have h := ((hDf (c t x)).comp t (hDt t x)).add
      ((((hDxt t x).fun_pow 2).const_mul κ).div_const 2)
    refine h.congr_deriv ?_
    simp only [hG'def]; push_cast; ring
  rw [hE]
  refine (hasDerivAt_intervalIntegral hGc hG'c hderiv t₀).congr_deriv ?_
  -- slices at `t₀`
  have hc0 : Continuous (c t₀) := c0.comp (Continuous.prodMk_right t₀)
  have hcx : Continuous (cx t₀) := c1.comp (Continuous.prodMk_right t₀)
  have hcxx : Continuous (cxx t₀) := hContXX.comp (Continuous.prodMk_right t₀)
  have hct : Continuous (ct t₀) := c2.comp (Continuous.prodMk_right t₀)
  have hcxt : Continuous (cxt t₀) := c3.comp (Continuous.prodMk_right t₀)
  have hμx : Continuous (μx t₀) := hContμx.comp (Continuous.prodMk_right t₀)
  have hμxx : Continuous (μxx t₀) := hContμxx.comp (Continuous.prodMk_right t₀)
  have hμc : Continuous (μ t₀) :=
    continuous_iff_continuousAt.2 fun x => (hDμ t₀ x).continuousAt
  -- periodic boundary values
  have hPx : cx t₀ L = cx t₀ 0 := by
    simpa using periodic_of_hasDerivAt (hPer t₀) (hDx t₀) 0
  have hPt : ct t₀ L = ct t₀ 0 := by simpa using periodic_dt hPer hDt t₀ 0
  obtain ⟨hPμ, hPμx⟩ := periodic_mu hPer hDx hDxx hDμ hμ t₀
  have hPμL : μ t₀ L = μ t₀ 0 := by simpa using hPμ 0
  have hPμxL : μx t₀ L = μx t₀ 0 := by simpa using hPμx 0
  -- two integrations by parts
  have hparts1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (fun x _ => hDxx t₀ x) (fun x _ => hMixed t₀ x)
    (hcxx.intervalIntegrable _ _) (hcxt.intervalIntegrable _ _)
  rw [hPx, hPt, sub_self, zero_sub] at hparts1
  have hparts2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (fun x _ => hDμ t₀ x) (fun x _ => hDμx t₀ x)
    (hμx.intervalIntegrable _ _) (hμxx.intervalIntegrable _ _)
  rw [hPμL, hPμxL, sub_self, zero_sub] at hparts2
  -- assemble
  have hsplit : ∫ x in (0 : ℝ)..L, G' t₀ x =
      (∫ x in (0 : ℝ)..L, μ t₀ x * ct t₀ x) + κ * (∫ x in (0 : ℝ)..L, cxx t₀ x * ct t₀ x) +
        κ * ∫ x in (0 : ℝ)..L, cx t₀ x * cxt t₀ x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext x
    simp only [hG'def]; rw [hμ]; ring
  have hμct : ∫ x in (0 : ℝ)..L, μ t₀ x * ct t₀ x =
      M * ∫ x in (0 : ℝ)..L, μ t₀ x * μxx t₀ x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x
    rw [hPDE]; ring
  have hsq : ∫ x in (0 : ℝ)..L, μx t₀ x ^ 2 = ∫ x in (0 : ℝ)..L, μx t₀ x * μx t₀ x := by
    congr 1; funext x; ring
  rw [hsplit, hμct, hparts1, hparts2, hsq]
  ring

/-- PT-12.4: under the hypotheses of PT-12.3 with `M ≥ 0` and `L ≥ 0`, the dissipation
`−M ∫₀^L (∂ₓμ)²` is `≤ 0` and the free energy is non-increasing in time. -/
theorem cahnHilliardEnergy_antitone {M κ L : ℝ} {f df : ℝ → ℝ}
    {c ct cx cxx cxt μ μx μxx : ℝ → ℝ → ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hDx : ∀ t x, HasDerivAt (c t) (cx t x) x)
    (hDxx : ∀ t x, HasDerivAt (cx t) (cxx t x) x)
    (hDt : ∀ t x, HasDerivAt (fun s => c s x) (ct t x) t)
    (hDxt : ∀ t x, HasDerivAt (fun s => cx s x) (cxt t x) t)
    (hMixed : ∀ t x, HasDerivAt (ct t) (cxt t x) x)
    (hDμ : ∀ t x, HasDerivAt (μ t) (μx t x) x)
    (hDμx : ∀ t x, HasDerivAt (μx t) (μxx t x) x)
    (hDf : ∀ u, HasDerivAt f (df u) u) (hContDf : Continuous df)
    (hCont : Continuous (uncurry c)) (hContX : Continuous (uncurry cx))
    (hContXX : Continuous (uncurry cxx)) (hContT : Continuous (uncurry ct))
    (hContXT : Continuous (uncurry cxt))
    (hContμx : Continuous (uncurry μx)) (hContμxx : Continuous (uncurry μxx))
    (hμ : ∀ t x, μ t x = df (c t x) - κ * cxx t x)
    (hPDE : ∀ t x, ct t x = M * μxx t x) :
    (∀ t, -(M * ∫ x in (0 : ℝ)..L, μx t x ^ 2) ≤ 0) ∧ Antitone (cahnHilliardEnergy f κ L c) := by
  have hD := hasDerivAt_cahnHilliardEnergy hPer hDx hDxx hDt hDxt hMixed hDμ hDμx hDf hContDf
    hCont hContX hContXX hContT hContXT hContμx hContμxx hμ hPDE
  have hnp : ∀ t, -(M * ∫ x in (0 : ℝ)..L, μx t x ^ 2) ≤ 0 := fun t =>
    neg_nonpos.2 (mul_nonneg hM (intervalIntegral.integral_nonneg hL fun x _ => sq_nonneg _))
  refine ⟨hnp, antitone_of_deriv_nonpos (fun t => (hD t).differentiableAt) fun t => ?_⟩
  rw [(hD t).deriv]
  exact hnp t

/-! ### Partial derivatives of a `C²` function on `ℝ²` -/

section Partials

variable {G : ℝ × ℝ → ℝ}

/-- `∂ₓG(t, x)`. -/
private noncomputable def px (G : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ := fderiv ℝ G (t, x) (0, 1)
/-- `∂ₜG(t, x)`. -/
private noncomputable def pt (G : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ := fderiv ℝ G (t, x) (1, 0)
/-- `∂ₓ²G(t, x)`. -/
private noncomputable def pxx (G : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ G) (t, x) (0, 1) (0, 1)
/-- `∂ₜ∂ₓG(t, x)`. -/
private noncomputable def pxt (G : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ G) (t, x) (1, 0) (0, 1)

private lemma hasDerivAt_pathX (t x : ℝ) :
    HasDerivAt (fun y : ℝ => (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
  (hasDerivAt_const x t).prodMk (hasDerivAt_id x)

private lemma hasDerivAt_pathT (t x : ℝ) :
    HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t x)

private lemma hasFDerivAt_of_C2 (hG : ContDiff ℝ 2 G) (p : ℝ × ℝ) :
    HasFDerivAt G (fderiv ℝ G p) p :=
  (hG.differentiable (by norm_num) p).hasFDerivAt

private lemma hasFDerivAt_fderiv_of_C2 (hG : ContDiff ℝ 2 G) (p : ℝ × ℝ) :
    HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p :=
  ((hG.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p).hasFDerivAt

private lemma hasDerivAt_px_x (hG : ContDiff ℝ 2 G) (t x : ℝ) :
    HasDerivAt (fun y => G (t, y)) (px G t x) x :=
  (hasFDerivAt_of_C2 hG (t, x)).comp_hasDerivAt x (hasDerivAt_pathX t x)

private lemma hasDerivAt_pt_t (hG : ContDiff ℝ 2 G) (t x : ℝ) :
    HasDerivAt (fun s => G (s, x)) (pt G t x) t :=
  (hasFDerivAt_of_C2 hG (t, x)).comp_hasDerivAt (f := fun s : ℝ => (s, x)) t (hasDerivAt_pathT t x)

private lemma hasDerivAt_fderiv_apply (hG : ContDiff ℝ 2 G) (v : ℝ × ℝ) (g : ℝ → ℝ × ℝ)
    (g' : ℝ × ℝ) (s : ℝ) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun y => fderiv ℝ G (g y) v) (fderiv ℝ (fderiv ℝ G) (g s) g' v) s := by
  have h := ((hasFDerivAt_fderiv_of_C2 hG (g s)).comp_hasDerivAt s hg).clm_apply
    (hasDerivAt_const s v)
  simpa using h

private lemma hasDerivAt_pxx (hG : ContDiff ℝ 2 G) (t x : ℝ) :
    HasDerivAt (px G t) (pxx G t x) x :=
  hasDerivAt_fderiv_apply hG _ _ _ _ (hasDerivAt_pathX t x)

private lemma hasDerivAt_pxt_t (hG : ContDiff ℝ 2 G) (t x : ℝ) :
    HasDerivAt (fun s => px G s x) (pxt G t x) t :=
  hasDerivAt_fderiv_apply hG _ _ _ _ (hasDerivAt_pathT t x)

private lemma hasDerivAt_pxt_x (hG : ContDiff ℝ 2 G) (t x : ℝ) :
    HasDerivAt (pt G t) (pxt G t x) x := by
  have h := hasDerivAt_fderiv_apply hG ((1 : ℝ), (0 : ℝ)) _ _ _ (hasDerivAt_pathX t x)
  have hsymm : ∀ v w, fderiv ℝ (fderiv ℝ G) (t, x) v w = fderiv ℝ (fderiv ℝ G) (t, x) w v :=
    (hG.contDiffAt (x := (t, x))).isSymmSndFDerivAt (by simp)
  rw [hsymm] at h
  exact h

private lemma continuous_fderiv_apply (hG : ContDiff ℝ 2 G) (v : ℝ × ℝ) :
    Continuous fun p : ℝ × ℝ => fderiv ℝ G p v :=
  (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma continuous_fderiv2_apply (hG : ContDiff ℝ 2 G) (v w : ℝ × ℝ) :
    Continuous fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ G) p v w :=
  (((hG.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
    continuous_const).clm_apply continuous_const

private lemma continuous_px (hG : ContDiff ℝ 2 G) : Continuous (uncurry (px G)) :=
  continuous_fderiv_apply hG _

private lemma continuous_pt (hG : ContDiff ℝ 2 G) : Continuous (uncurry (pt G)) :=
  continuous_fderiv_apply hG _

private lemma continuous_pxx (hG : ContDiff ℝ 2 G) : Continuous (uncurry (pxx G)) :=
  continuous_fderiv2_apply hG _ _

private lemma continuous_pxt (hG : ContDiff ℝ 2 G) : Continuous (uncurry (pxt G)) :=
  continuous_fderiv2_apply hG _ _

end Partials

/-- All hypotheses of the explicit versions, derived from `c ∈ C⁴`, `f ∈ C³` and the equation in
`deriv` form. The chemical potential is `G = μ` as a function on `ℝ²`. -/
private lemma explicit_of_contDiff {M κ : ℝ} {f : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hC4 : ContDiff ℝ 4 (uncurry c)) (hf3 : ContDiff ℝ 3 f)
    (hPDE : ∀ t x, deriv (fun s => c s x) t =
      M * deriv (deriv (cahnHilliardPotential f κ c t)) x) :
    let Gμ : ℝ × ℝ → ℝ := fun p => deriv f (c p.1 p.2) - κ * pxx (uncurry c) p.1 p.2
    ContDiff ℝ 2 Gμ ∧
      (∀ t, cahnHilliardPotential f κ c t = fun y => Gμ (t, y)) ∧
      (∀ t x, deriv (fun s => c s x) t = pt (uncurry c) t x) ∧
      (∀ t x, pt (uncurry c) t x = M * pxx Gμ t x) := by
  intro Gμ
  have hC2 : ContDiff ℝ 2 (uncurry c) := hC4.of_le (by norm_num)
  have hpxx : ContDiff ℝ 2 fun p : ℝ × ℝ => pxx (uncurry c) p.1 p.2 := by
    have h2 : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (uncurry c))) :=
      (hC4.fderiv_right (m := 3) (by norm_num)).fderiv_right (by norm_num)
    exact (h2.clm_apply contDiff_const).clm_apply contDiff_const
  have hdf : ContDiff ℝ 2 (deriv f) := hf3.deriv'
  have hGμ : ContDiff ℝ 2 Gμ := (hdf.comp hC2).sub (contDiff_const.mul hpxx)
  have hcx : ∀ t, deriv (c t) = px (uncurry c) t := fun t =>
    funext fun y => (hasDerivAt_px_x hC2 t y).deriv
  have hcxx : ∀ t, deriv (deriv (c t)) = pxx (uncurry c) t := fun t => by
    rw [hcx]; exact funext fun y => (hasDerivAt_pxx hC2 t y).deriv
  have hpot : ∀ t, cahnHilliardPotential f κ c t = fun y => Gμ (t, y) := fun t => by
    funext y; simp only [cahnHilliardPotential, Gμ, hcxx]
  have hdt : ∀ t x, deriv (fun s => c s x) t = pt (uncurry c) t x := fun t x =>
    (hasDerivAt_pt_t hC2 t x).deriv
  refine ⟨hGμ, hpot, hdt, fun t x => ?_⟩
  have h := hPDE t x
  have hμx : deriv (fun y => Gμ (t, y)) = px Gμ t := funext fun y => (hasDerivAt_px_x hGμ t y).deriv
  rw [hdt, hpot, hμx, (hasDerivAt_pxx hGμ t x).deriv] at h
  exact h

/-! ### Smooth version -/

/-- PT-12.5: mass conservation `d/dt ∫₀^L c dx = 0` for a `C⁴`, `L`-periodic solution of
`∂ₜc = M ∂ₓ²μ`, `μ = f′(c) − κ ∂ₓ²c`, with `f` of class `C³`. -/
theorem hasDerivAt_cahnHilliardMass_of_contDiff {M κ L : ℝ} {f : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hC4 : ContDiff ℝ 4 (uncurry c)) (hf3 : ContDiff ℝ 3 f)
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hPDE : ∀ t x, deriv (fun s => c s x) t =
      M * deriv (deriv (cahnHilliardPotential f κ c t)) x) (t₀ : ℝ) :
    HasDerivAt (cahnHilliardMass L c) 0 t₀ := by
  obtain ⟨hGμ, -, -, hPDE'⟩ := explicit_of_contDiff hC4 hf3 hPDE
  have hC2 : ContDiff ℝ 2 (uncurry c) := hC4.of_le (by norm_num)
  exact hasDerivAt_cahnHilliardMass (M := M) (κ := κ) (df := deriv f)
    (μ := fun t y => deriv f (c t y) - κ * pxx (uncurry c) t y) hPer
    (hasDerivAt_px_x hC2) (hasDerivAt_pxx hC2) (hasDerivAt_pt_t hC2)
    (hasDerivAt_px_x hGμ) (hasDerivAt_pxx hGμ) hC2.continuous (continuous_pt hC2)
    (continuous_pxx hGμ) (fun _ _ => rfl) hPDE' t₀

/-- PT-12.6: a `C⁴`, `L`-periodic solution of the Cahn–Hilliard equation (`f` of class `C³`) has
the same mass in one period at all times. -/
theorem cahnHilliardMass_const_of_contDiff {M κ L : ℝ} {f : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hC4 : ContDiff ℝ 4 (uncurry c)) (hf3 : ContDiff ℝ 3 f)
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hPDE : ∀ t x, deriv (fun s => c s x) t =
      M * deriv (deriv (cahnHilliardPotential f κ c t)) x) (t s : ℝ) :
    cahnHilliardMass L c t = cahnHilliardMass L c s := by
  have hD := hasDerivAt_cahnHilliardMass_of_contDiff hC4 hf3 hPer hPDE
  exact is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt) (fun t => (hD t).deriv) t s

/-- PT-12.7: free-energy identity `dF/dt = −M ∫₀^L (∂ₓμ)² dx` for a `C⁴`, `L`-periodic solution
of `∂ₜc = M ∂ₓ²μ`, `μ = f′(c) − κ ∂ₓ²c`, with `f` of class `C³`. -/
theorem hasDerivAt_cahnHilliardEnergy_of_contDiff {M κ L : ℝ} {f : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hC4 : ContDiff ℝ 4 (uncurry c)) (hf3 : ContDiff ℝ 3 f)
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hPDE : ∀ t x, deriv (fun s => c s x) t =
      M * deriv (deriv (cahnHilliardPotential f κ c t)) x) (t₀ : ℝ) :
    HasDerivAt (cahnHilliardEnergy f κ L c)
      (-(M * ∫ x in (0 : ℝ)..L, deriv (cahnHilliardPotential f κ c t₀) x ^ 2)) t₀ := by
  obtain ⟨hGμ, hpot, -, hPDE'⟩ := explicit_of_contDiff hC4 hf3 hPDE
  have hC2 : ContDiff ℝ 2 (uncurry c) := hC4.of_le (by norm_num)
  have hfd : ∀ u, HasDerivAt f (deriv f u) u := fun u =>
    ((hf3.differentiable (by norm_num)) u).hasDerivAt
  rw [hpot t₀, funext fun y => (hasDerivAt_px_x hGμ t₀ y).deriv]
  exact hasDerivAt_cahnHilliardEnergy (M := M) (κ := κ) (df := deriv f)
    (μ := fun t y => deriv f (c t y) - κ * pxx (uncurry c) t y) hPer
    (hasDerivAt_px_x hC2) (hasDerivAt_pxx hC2) (hasDerivAt_pt_t hC2) (hasDerivAt_pxt_t hC2)
    (hasDerivAt_pxt_x hC2) (hasDerivAt_px_x hGμ) (hasDerivAt_pxx hGμ) hfd
    (hf3.continuous_deriv (by norm_num)) hC2.continuous (continuous_px hC2) (continuous_pxx hC2)
    (continuous_pt hC2) (continuous_pxt hC2) (continuous_px hGμ) (continuous_pxx hGμ)
    (fun _ _ => rfl) hPDE' t₀

/-- PT-12.8: a `C⁴`, `L`-periodic solution (`L ≥ 0`) of the Cahn–Hilliard equation with `M ≥ 0`
and `f` of class `C³` has non-increasing free energy. -/
theorem cahnHilliardEnergy_antitone_of_contDiff {M κ L : ℝ} {f : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hC4 : ContDiff ℝ 4 (uncurry c)) (hf3 : ContDiff ℝ 3 f)
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hPDE : ∀ t x, deriv (fun s => c s x) t =
      M * deriv (deriv (cahnHilliardPotential f κ c t)) x) :
    Antitone (cahnHilliardEnergy f κ L c) := by
  have hD := hasDerivAt_cahnHilliardEnergy_of_contDiff hC4 hf3 hPer hPDE
  refine antitone_of_deriv_nonpos (fun t => (hD t).differentiableAt) fun t => ?_
  rw [(hD t).deriv]
  exact neg_nonpos.2 (mul_nonneg hM (intervalIntegral.integral_nonneg hL fun x _ => sq_nonneg _))

end Coelestis.PhaseTransformations
