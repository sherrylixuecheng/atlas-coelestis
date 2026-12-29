import Coelestis.Microstructure.HerringBalance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# MK-08 · von Neumann–Mullins law for a two-dimensional grain

**Theory.** In a two-dimensional polycrystal whose grain boundaries all have the same energy
(tension) `γ` and mobility `M`, every boundary moves along its normal with speed `v = M γ κ`
(curvature-driven motion, MK-09), and boundaries meet three at a time at triple junctions in
Herring balance (MK-05), hence at 120°. The area `A` of a grain with `n` sides then changes at the
rate `dA/dt = (π M γ / 3)(n − 6)`, independent of the grain's size and shape: grains with fewer
than six sides shrink, six-sided grains keep their area, grains with more than six sides grow.

**Setting.** One grain at one instant. Its boundary is a closed curve made of `n` smooth sides,
traversed counter-clockwise (interior on the left). Side `k` is parametrised by arc length on
`[0, L k]`; `κ k s` is its signed curvature (positive where the side bends towards the grain's
interior) and `v k s` its inward normal velocity. At the vertex `k` (where side `k` ends and side
`k + 1` begins) three boundaries meet, with unit tangent vectors `a k`, `b k`, `c k` in
`EuclideanSpace ℝ (Fin 2)` pointing away from the junction: `a k` and `b k` are the two sides of
this grain and `c k` is the third boundary, between the two neighbouring grains. `ext k` is the
exterior (turning) angle of the boundary at vertex `k`.

**Assumptions, all explicit hypotheses (none is proved here).**
* `hbal` — isotropic Herring balance at every junction, `γ a + γ b + γ c = 0` with `γ > 0` (MK-05).
* `hext` — the grain occupies the sector between its two sides, so the tangent turns by
  `π − ∠(a k, b k)` at the vertex (the exterior angle of a corner with unoriented interior angle
  `∠(a k, b k)`).
* `hUmlauf` — Hopf's Umlaufsatz for the closed piecewise-smooth boundary: the total turning of the
  tangent, curvature integrals of the sides plus exterior angles at the corners, is `2π`.
* `hv` — curvature-driven motion `v = M γ κ` along every side (MK-09).
* `harea` — the rate of change of the enclosed area is minus the integral of the inward normal
  velocity over the boundary, `dA/dt = −∮ v ds` (Reynolds transport for a moving domain).

**Statements.** Exterior angle `π/3` at each junction (from MK-05's 120° angles); total curvature of
the sides `∑ₖ ∫ κ ds = 2π − n π / 3`; the von Neumann–Mullins law; the sign of the rate; and, for
constant `n` on a time interval, the area is linear in time, `A(t) = A(0) + (π M γ / 3)(n − 6) t`.

**Proof sketch.** MK-05 (`isotropic_junction_angles`) gives `∠(a k, b k) = 2π/3`, so every exterior
angle is `π/3` and the Umlaufsatz leaves `∑ₖ ∫ κ ds = 2π − n π / 3`. Integrating `v = M γ κ` side
by side and inserting into `dA/dt = −∮ v ds` gives `−M γ (2π − n π / 3) = (π M γ / 3)(n − 6)`. The
linear evolution follows from the mean value theorem.

**Reynolds step (MK-08.6, MK-08.7, appended 2026-12-25).** The area is taken as the Green
(shoelace) functional `A = ½ ∮ (x dy − y dx)` of the closed chain of sides
`u ↦ (X k (t, u), Y k (t, u))`, `u ∈ [0, 1]`, each `C²` in `(t, u)`, with side `k` ending where side
`k + 1` (cyclically, `finRotate`) begins at every time. Differentiating under the integral,
commuting the mixed partials and integrating by parts in `u`, the boundary terms telescope around
the closed chain, giving `dA/dt = ∑ₖ ∫₀¹ (∂ₜX ∂ᵤY − ∂ₜY ∂ᵤX) du = −∮ v ds`, `v` the inward normal
velocity. This discharges the `harea` input of MK-08.3: `von_neumann_mullins_green` proves
`dA/dt = (π M γ / 3)(n − 6)` for the Green area of a moving `C²` boundary from the Herring, Umlaufsatz
and motion-law hypotheses alone.

**Turning step (MK-08.8, MK-08.9, appended 2026-12-26).** Writing the unit tangent of side `k`
as the complex number `T = (∂ᵤX + i ∂ᵤY) / ‖∂ᵤγ‖`, the Frenet equation `∂ᵤT = i κ ‖∂ᵤγ‖ T` gives
`T(1) = exp(i ∫ κ ds) T(0)` on each side; composing with the corner rotations `exp(i ext)` around
the closed chain shows that the total turning `∑ₖ ∫ κ ds + ∑ ext` is `2π` times an integer (the
rotation index). Any bound placing it strictly within `2π` of `2π` then forces the Umlaufsatz
identity; `von_neumann_mullins_frenet` uses this in place of the identity itself.

**Not covered.** Hopf's theorem that a simple closed curve has rotation index one (here replaced by
the turning bound `|∑ₖ ∫ κ ds + ∑ ext − 2π| < 2π`) and the velocity law itself (inputs); the
identification of the
Green functional with the Lebesgue area of the enclosed region (Green's theorem for a Jordan
domain);
existence and regularity of the boundary motion; topological events (side-switching T1 and grain
vanishing T2), which change `n`; anisotropic boundary energy or mobility; triple-junction drag;
three dimensions (MacPherson–Srolovitz).

Catalogue id MK-08 (propositions MK-08.1 to MK-08.9).
-/

namespace Coelestis.Microstructure

open InnerProductGeometry Real

/-- **Exterior angle at an isotropic triple junction (MK-08.1).** If three boundaries of equal
tension `γ > 0` with unit tangents `a, b, c` are in Herring balance, and the grain lies in the sector
between `a` and `b`, the boundary of the grain turns by `π/3` at the junction. -/
theorem exterior_angle_eq_pi_div_three (γ ext : ℝ) (a b c : EuclideanSpace ℝ (Fin 2))
    (hγ : 0 < γ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hbal : γ • a + γ • b + γ • c = 0) (hext : ext = π - angle a b) :
    ext = π / 3 := by
  have h := (isotropic_junction_angles γ a b c hγ ha hb hc hbal).2.2
  rw [hext, h]
  ring

/-- **Total curvature of the sides (MK-08.2).** For a grain with `n` sides meeting its neighbours
at isotropic triple junctions, the integrated curvature of all sides together is `2π − n π / 3`. -/
theorem total_side_curvature (n : ℕ) (γ : ℝ) (hγ : 0 < γ) (L : Fin n → ℝ) (κ : Fin n → ℝ → ℝ)
    (ext : Fin n → ℝ) (a b c : Fin n → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) (hc : ∀ k, ‖c k‖ = 1)
    (hbal : ∀ k, γ • a k + γ • b k + γ • c k = 0)
    (hext : ∀ k, ext k = π - angle (a k) (b k))
    (hUmlauf : ∑ k, (∫ s in (0)..(L k), κ k s) + ∑ k, ext k = 2 * π) :
    ∑ k, (∫ s in (0)..(L k), κ k s) = 2 * π - n * π / 3 := by
  have hx : ∀ k, ext k = π / 3 := fun k =>
    exterior_angle_eq_pi_div_three γ (ext k) (a k) (b k) (c k) hγ (ha k) (hb k) (hc k) (hbal k)
      (hext k)
  simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hUmlauf
  linarith

/-- **von Neumann–Mullins law (MK-08.3).** Under the hypotheses listed in the module docstring
(isotropic Herring balance at the `n` junctions, Umlaufsatz, `v = M γ κ`, `dA/dt = −∮ v ds`), the
area of the grain changes at the rate `dA/dt = (π M γ / 3)(n − 6)`. -/
theorem von_neumann_mullins (n : ℕ) (M γ dAdt : ℝ) (hγ : 0 < γ) (L : Fin n → ℝ)
    (κ v : Fin n → ℝ → ℝ) (ext : Fin n → ℝ) (a b c : Fin n → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) (hc : ∀ k, ‖c k‖ = 1)
    (hbal : ∀ k, γ • a k + γ • b k + γ • c k = 0)
    (hext : ∀ k, ext k = π - angle (a k) (b k))
    (hUmlauf : ∑ k, (∫ s in (0)..(L k), κ k s) + ∑ k, ext k = 2 * π)
    (hv : ∀ k, ∀ s ∈ Set.uIcc 0 (L k), v k s = M * γ * κ k s)
    (harea : dAdt = -∑ k, ∫ s in (0)..(L k), v k s) :
    dAdt = π * M * γ / 3 * (n - 6) := by
  have hκ := total_side_curvature n γ hγ L κ ext a b c ha hb hc hbal hext hUmlauf
  have hvi : ∀ k, (∫ s in (0)..(L k), v k s) = M * γ * ∫ s in (0)..(L k), κ k s := by
    intro k
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (hv k)
  simp only [hvi, ← Finset.mul_sum, hκ] at harea
  rw [harea]
  ring

/-- **Sign of the rate (MK-08.4).** For positive mobility and tension, the von Neumann–Mullins rate
`(π M γ / 3)(n − 6)` is negative for `n < 6` (the grain shrinks), zero for `n = 6` and positive for
`n > 6` (the grain grows). -/
theorem von_neumann_mullins_sign (n : ℕ) (M γ : ℝ) (hM : 0 < M) (hγ : 0 < γ) :
    (π * M * γ / 3 * (n - 6) < 0 ↔ n < 6) ∧ (π * M * γ / 3 * (n - 6) = 0 ↔ n = 6) ∧
      (0 < π * M * γ / 3 * (n - 6) ↔ 6 < n) := by
  have hc : 0 < π * M * γ / 3 := by positivity
  have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_neg_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact_mod_cast (show (n : ℝ) < 6 by linarith)
      · exact absurd h (not_lt.2 hc.le)
    · intro h
      have : (n : ℝ) < 6 := by exact_mod_cast h
      exact Or.inl ⟨hc, by linarith⟩
  · rw [mul_eq_zero, or_iff_right hc.ne', sub_eq_zero]
    exact_mod_cast Iff.rfl
  · rw [mul_pos_iff_of_pos_left hc, sub_pos]
    exact_mod_cast Iff.rfl

/-- **Linear area evolution (MK-08.5).** If, on a time interval `[0, T]` during which the grain
keeps `n` sides, its area `A` is continuous and has derivative `(π M γ / 3)(n − 6)` at every interior
time (as MK-08.3 gives at each instant), then `A(t) = A(0) + (π M γ / 3)(n − 6) t` on `[0, T]`. -/
theorem area_linear_in_time (n : ℕ) (M γ T : ℝ) (A : ℝ → ℝ)
    (hcont : ContinuousOn A (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt A (π * M * γ / 3 * (n - 6)) t) :
    ∀ t ∈ Set.Icc 0 T, A t = A 0 + π * M * γ / 3 * (n - 6) * t := by
  intro t ht
  rcases ht.1.lt_or_eq with h0 | h0
  · set r := π * M * γ / 3 * (n - 6)
    have hcont' : ContinuousOn A (Set.Icc 0 t) := hcont.mono (Set.Icc_subset_Icc le_rfl ht.2)
    have hd : ∀ x ∈ Set.Ioo 0 t, HasDerivAt A r x := fun x hx =>
      hderiv x ⟨hx.1, hx.2.trans_le ht.2⟩
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope A (fun _ => r) h0 hcont' hd
    rw [sub_zero, eq_div_iff h0.ne'] at hc
    linarith
  · subst h0; ring

-- ==== appended: R-LEDGER-E (Claude Opus 5.5 medium, 2026-12-25) ====

section Reynolds

open Set Filter Topology MeasureTheory

/-- Time derivative of a function of `(time, curve parameter)`. -/
noncomputable def partialTime (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

/-- Parameter derivative of a function of `(time, curve parameter)`. -/
noncomputable def partialParam (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

/-- Green (shoelace) area `½ ∮ (x dy − y dx)` of a closed boundary made of `n` sides, side `k`
being `u ↦ (X k (t, u), Y k (t, u))` on `[0, 1]`. -/
noncomputable def greenArea {n : ℕ} (X Y : Fin n → ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / 2 * ∑ k, ∫ u in (0 : ℝ)..1,
    (X k (t, u) * partialParam (Y k) (t, u) - Y k (t, u) * partialParam (X k) (t, u))

/-- Speed `‖∂ᵤγ‖` of the side `γ = (X, Y)`. -/
noncomputable def sideSpeed (X Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (partialParam X p ^ 2 + partialParam Y p ^ 2)

/-- Inward normal velocity of a counter-clockwise side: the velocity `∂ₜγ` against the inward
unit normal `J ∂ᵤγ / ‖∂ᵤγ‖`, `J (a, b) = (−b, a)`. -/
noncomputable def inwardNormalVelocity (X Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (partialTime Y p * partialParam X p - partialTime X p * partialParam Y p) / sideSpeed X Y p

lemma hasDerivAt_partialTime {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t u : ℝ) :
    HasDerivAt (fun s => f (s, u)) (partialTime f (t, u)) t := by
  have h := ((hf.differentiable one_ne_zero) (t, u)).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t u))
  exact h

lemma hasDerivAt_partialParam {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (t u : ℝ) :
    HasDerivAt (fun s => f (t, s)) (partialParam f (t, u)) u := by
  have h := ((hf.differentiable one_ne_zero) (t, u)).hasFDerivAt.comp_hasDerivAt u
    (HasDerivAt.prodMk (hasDerivAt_const u t) (hasDerivAt_id' u))
  exact h

lemma continuous_partialTime {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialTime f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma continuous_partialParam {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialParam f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma contDiff_partialTime {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (partialTime f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma contDiff_partialParam {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (partialParam f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- Mixed partial derivatives of a `C²` function commute. -/
lemma partialTime_partialParam {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    partialTime (partialParam f) p = partialParam (partialTime f) p := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hsymm := (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) =
    fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)
  rw [fderiv_clm_apply (hd p) (differentiableAt_const _),
    fderiv_clm_apply (hd p) (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hsymm _ _

/-- Leibniz rule on `[0, 1]` for a continuous integrand with a continuous time derivative. -/
lemma hasDerivAt_integral_unit {G G' : ℝ × ℝ → ℝ} (hG : Continuous G) (hG' : Continuous G')
    (hd : ∀ x u : ℝ, HasDerivAt (fun s => G (s, u)) (G' (x, u)) x) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ u in (0 : ℝ)..1, G (t, u)) (∫ u in (0 : ℝ)..1, G' (t₀, u)) t₀ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (hG'.continuousOn (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc 0 1))
  have hs : Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hcont : ∀ x : ℝ, Continuous fun u : ℝ => G (x, u) := fun x =>
    hG.comp (continuous_const.prodMk continuous_id)
  have hcont' : ∀ x : ℝ, Continuous fun u : ℝ => G' (x, u) := fun x =>
    hG'.comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (F := fun x u => G (x, u)) (F' := fun x u => G' (x, u))
    hs (Eventually.of_forall fun x => (hcont x).aestronglyMeasurable)
    ((hcont t₀).intervalIntegrable _ _) (hcont' t₀).aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · refine Eventually.of_forall fun u hu x hx => hC (x, u) ⟨Ioo_subset_Icc_self hx, ?_⟩
    rw [uIoc_of_le zero_le_one] at hu
    exact Ioc_subset_Icc_self hu
  · exact Eventually.of_forall fun u _ x _ => hd x u

/-- **Reynolds transport for the Green area (MK-08.6).** For a closed boundary made of `n` sides
`u ↦ (X k (t, u), Y k (t, u))`, `u ∈ [0, 1]`, each `C²` in `(t, u)`, whose side `k` ends where side
`k + 1` (cyclically) begins at every time, the Green area changes at the rate
`∑ₖ ∫₀¹ (∂ₜX ∂ᵤY − ∂ₜY ∂ᵤX) du`. -/
theorem greenArea_hasDerivAt {n : ℕ} (X Y : Fin n → ℝ × ℝ → ℝ)
    (hX : ∀ k, ContDiff ℝ 2 (X k)) (hY : ∀ k, ContDiff ℝ 2 (Y k))
    (hcloseX : ∀ k t, X k (t, 1) = X (finRotate n k) (t, 0))
    (hcloseY : ∀ k t, Y k (t, 1) = Y (finRotate n k) (t, 0)) (t : ℝ) :
    HasDerivAt (greenArea X Y)
      (∑ k, ∫ u in (0 : ℝ)..1,
        (partialTime (X k) (t, u) * partialParam (Y k) (t, u) -
          partialTime (Y k) (t, u) * partialParam (X k) (t, u))) t := by
  have hX1 : ∀ k, ContDiff ℝ 1 (X k) := fun k => (hX k).of_le (by norm_num)
  have hY1 : ∀ k, ContDiff ℝ 1 (Y k) := fun k => (hY k).of_le (by norm_num)
  -- boundary term `B = X ∂ₜY − Y ∂ₜX`
  let B : Fin n → ℝ × ℝ → ℝ := fun k p =>
    X k p * partialTime (Y k) p - Y k p * partialTime (X k) p
  let F' : Fin n → ℝ × ℝ → ℝ := fun k p =>
    partialTime (X k) p * partialParam (Y k) p + X k p * partialTime (partialParam (Y k)) p -
      (partialTime (Y k) p * partialParam (X k) p + Y k p * partialTime (partialParam (X k)) p)
  have hdk : ∀ k, HasDerivAt (fun t => ∫ u in (0 : ℝ)..1,
      (X k (t, u) * partialParam (Y k) (t, u) - Y k (t, u) * partialParam (X k) (t, u)))
      (∫ u in (0 : ℝ)..1, F' k (t, u)) t := by
    intro k
    refine hasDerivAt_integral_unit (G := fun p => X k p * partialParam (Y k) p -
      Y k p * partialParam (X k) p) ?_ ?_ ?_ t
    · exact ((hX1 k).continuous.mul (continuous_partialParam (hY1 k))).sub
        ((hY1 k).continuous.mul (continuous_partialParam (hX1 k)))
    · exact (((continuous_partialTime (hX1 k)).mul (continuous_partialParam (hY1 k))).add
        ((hX1 k).continuous.mul (continuous_partialTime (contDiff_partialParam (hY k))))).sub
        (((continuous_partialTime (hY1 k)).mul (continuous_partialParam (hX1 k))).add
        ((hY1 k).continuous.mul (continuous_partialTime (contDiff_partialParam (hX k)))))
    · intro x u
      exact ((hasDerivAt_partialTime (hX1 k) x u).mul
        (hasDerivAt_partialTime (contDiff_partialParam (hY k)) x u)).sub
        ((hasDerivAt_partialTime (hY1 k) x u).mul
        (hasDerivAt_partialTime (contDiff_partialParam (hX k)) x u))
  have hsum := (HasDerivAt.sum (u := Finset.univ) fun k _ => hdk k).const_mul (1 / 2 : ℝ)
  have hfun : greenArea X Y = fun y => 1 / 2 * (∑ k, fun t => ∫ u in (0 : ℝ)..1,
      (X k (t, u) * partialParam (Y k) (t, u) - Y k (t, u) * partialParam (X k) (t, u))) y := by
    funext s; simp only [greenArea, Finset.sum_apply]
  rw [hfun]
  -- `F' = 2 I + ∂ᵤB` pointwise, so `∫ F' = 2 ∫ I + B(1) − B(0)`
  have hk : ∀ k, (∫ u in (0 : ℝ)..1, F' k (t, u)) =
      2 * (∫ u in (0 : ℝ)..1, (partialTime (X k) (t, u) * partialParam (Y k) (t, u) -
          partialTime (Y k) (t, u) * partialParam (X k) (t, u))) + (B k (t, 1) - B k (t, 0)) := by
    intro k
    let Bu : ℝ → ℝ := fun u =>
      partialParam (X k) (t, u) * partialTime (Y k) (t, u) +
        X k (t, u) * partialParam (partialTime (Y k)) (t, u) -
        (partialParam (Y k) (t, u) * partialTime (X k) (t, u) +
          Y k (t, u) * partialParam (partialTime (X k)) (t, u))
    have hBd : ∀ u, HasDerivAt (fun u => B k (t, u)) (Bu u) u := fun u =>
      ((hasDerivAt_partialParam (hX1 k) t u).mul
        (hasDerivAt_partialParam (contDiff_partialTime (hY k)) t u)).sub
        ((hasDerivAt_partialParam (hY1 k) t u).mul
        (hasDerivAt_partialParam (contDiff_partialTime (hX k)) t u))
    have hline : Continuous fun u : ℝ => ((t, u) : ℝ × ℝ) :=
      continuous_const.prodMk continuous_id
    have hBuc : Continuous Bu :=
      ((((continuous_partialParam (hX1 k)).mul (continuous_partialTime (hY1 k))).add
        ((hX1 k).continuous.mul (continuous_partialParam (contDiff_partialTime (hY k))))).sub
        (((continuous_partialParam (hY1 k)).mul (continuous_partialTime (hX1 k))).add
        ((hY1 k).continuous.mul (continuous_partialParam (contDiff_partialTime (hX k)))))).comp
        hline
    have hIc : Continuous fun u : ℝ => partialTime (X k) (t, u) * partialParam (Y k) (t, u) -
        partialTime (Y k) (t, u) * partialParam (X k) (t, u) :=
      (((continuous_partialTime (hX1 k)).mul (continuous_partialParam (hY1 k))).sub
        ((continuous_partialTime (hY1 k)).mul (continuous_partialParam (hX1 k)))).comp hline
    have hFTC : ∫ u in (0 : ℝ)..1, Bu u = B k (t, 1) - B k (t, 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hBd u)
        (hBuc.intervalIntegrable _ _)
    have hpt : ∀ u, F' k (t, u) = 2 * (partialTime (X k) (t, u) * partialParam (Y k) (t, u) -
        partialTime (Y k) (t, u) * partialParam (X k) (t, u)) + Bu u := by
      intro u
      simp only [F', Bu, partialTime_partialParam (hX k), partialTime_partialParam (hY k)]
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add ((hIc.intervalIntegrable _ _).const_mul 2)
      (hBuc.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hFTC]
  -- the boundary terms telescope around the closed boundary
  have hBclose : ∀ k, B k (t, 1) = B (finRotate n k) (t, 0) := by
    intro k
    have hdt : ∀ (f g : ℝ × ℝ → ℝ), ContDiff ℝ 1 f → ContDiff ℝ 1 g →
        (∀ s, f (s, 1) = g (s, 0)) → partialTime f (t, 1) = partialTime g (t, 0) := by
      intro f g hf hg hfg
      have h1 := hasDerivAt_partialTime hf t 1
      have h2 := hasDerivAt_partialTime hg t 0
      have : (fun s => f (s, 1)) = fun s => g (s, 0) := funext hfg
      rw [this] at h1
      exact h1.unique h2
    simp only [B, hcloseX k t, hcloseY k t,
      hdt (X k) (X (finRotate n k)) (hX1 k) (hX1 _) (hcloseX k),
      hdt (Y k) (Y (finRotate n k)) (hY1 k) (hY1 _) (hcloseY k)]
  have htel : ∑ k, B k (t, 1) = ∑ k, B k (t, 0) := by
    simp only [hBclose]
    exact Equiv.sum_comp (finRotate n) (fun k => B k (t, 0))
  refine hsum.congr_deriv ?_
  rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    htel, ← Finset.mul_sum]
  ring

/-- **Reynolds transport in normal-velocity form (MK-08.6).** The Green area changes at
`−∑ₖ ∫₀¹ v ‖∂ᵤγ‖ du = −∮ v ds`, `v` the inward normal velocity of the counter-clockwise boundary. -/
theorem greenArea_hasDerivAt_normal {n : ℕ} (X Y : Fin n → ℝ × ℝ → ℝ)
    (hX : ∀ k, ContDiff ℝ 2 (X k)) (hY : ∀ k, ContDiff ℝ 2 (Y k))
    (hcloseX : ∀ k t, X k (t, 1) = X (finRotate n k) (t, 0))
    (hcloseY : ∀ k t, Y k (t, 1) = Y (finRotate n k) (t, 0)) (t : ℝ) :
    HasDerivAt (greenArea X Y)
      (-∑ k, ∫ u in (0 : ℝ)..1,
        inwardNormalVelocity (X k) (Y k) (t, u) * sideSpeed (X k) (Y k) (t, u)) t := by
  convert greenArea_hasDerivAt X Y hX hY hcloseX hcloseY t using 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [inwardNormalVelocity]
  by_cases hs : sideSpeed (X k) (Y k) (t, u) = 0
  · have h0 : partialParam (X k) (t, u) ^ 2 + partialParam (Y k) (t, u) ^ 2 = 0 := by
      have := Real.sqrt_eq_zero'.1 hs
      linarith [sq_nonneg (partialParam (X k) (t, u)), sq_nonneg (partialParam (Y k) (t, u))]
    have hx : partialParam (X k) (t, u) = 0 := by nlinarith [sq_nonneg (partialParam (Y k) (t, u))]
    have hy : partialParam (Y k) (t, u) = 0 := by nlinarith [sq_nonneg (partialParam (X k) (t, u))]
    simp [hs, hx, hy]
  · rw [div_mul_cancel₀ _ hs]
    ring

/-- **von Neumann–Mullins law for a moving boundary (MK-08.7).** For a grain whose boundary is a
closed counter-clockwise chain of `n` sides, each `C²` in `(t, u)`, with isotropic Herring balance and
exterior angles at the `n` junctions, the parametric Umlaufsatz `∑ₖ ∫₀¹ κ ‖∂ᵤγ‖ du + ∑ ext = 2π` and
curvature-driven motion `v = M γ κ` at time `t`, the Green area of the grain changes at
`(π M γ / 3)(n − 6)`. The area-rate input of MK-08.3 is proved here (MK-08.6). -/
theorem von_neumann_mullins_green (n : ℕ) (M γ : ℝ) (hγ : 0 < γ) (X Y : Fin n → ℝ × ℝ → ℝ)
    (hX : ∀ k, ContDiff ℝ 2 (X k)) (hY : ∀ k, ContDiff ℝ 2 (Y k))
    (hcloseX : ∀ k t, X k (t, 1) = X (finRotate n k) (t, 0))
    (hcloseY : ∀ k t, Y k (t, 1) = Y (finRotate n k) (t, 0)) (t : ℝ)
    (κ : Fin n → ℝ → ℝ) (ext : Fin n → ℝ) (a b c : Fin n → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) (hc : ∀ k, ‖c k‖ = 1)
    (hbal : ∀ k, γ • a k + γ • b k + γ • c k = 0)
    (hext : ∀ k, ext k = π - angle (a k) (b k))
    (hUmlauf : ∑ k, (∫ u in (0 : ℝ)..1, κ k u * sideSpeed (X k) (Y k) (t, u)) + ∑ k, ext k =
      2 * π)
    (hv : ∀ k, ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      inwardNormalVelocity (X k) (Y k) (t, u) = M * γ * κ k u) :
    HasDerivAt (greenArea X Y) (π * M * γ / 3 * (n - 6)) t := by
  have h := greenArea_hasDerivAt_normal X Y hX hY hcloseX hcloseY t
  have hrate := von_neumann_mullins n M γ _ hγ (fun _ => 1)
    (fun k u => κ k u * sideSpeed (X k) (Y k) (t, u))
    (fun k u => inwardNormalVelocity (X k) (Y k) (t, u) * sideSpeed (X k) (Y k) (t, u))
    ext a b c ha hb hc hbal hext hUmlauf (fun k u hu => by rw [hv k u hu]; ring) rfl
  exact h.congr_deriv hrate

end Reynolds

-- ==== appended: R-MK08 (Claude Opus 5.5 medium, 2026-12-26) ====

section Umlauf

open Set

/-- Unit tangent `(∂ᵤX + i ∂ᵤY) / ‖∂ᵤγ‖` of the side `γ = (X, Y)`, as a complex number. -/
noncomputable def unitTangent (X Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ((partialParam X p : ℂ) + (partialParam Y p : ℂ) * Complex.I) / (sideSpeed X Y p : ℂ)

/-- **Transport of the tangent along a side (MK-08.8).** If a complex tangent field `T` on `[0, 1]`
turns at the continuous rate `ω` (Frenet equation `T' = i ω T`), then
`T(1) = exp(i ∫₀¹ ω) T(0)`. -/
theorem tangent_transport (T : ℝ → ℂ) (ω : ℝ → ℝ) (hω : Continuous ω)
    (hT : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt T (Complex.I * (ω u : ℂ) * T u) u) :
    T 1 = Complex.exp (((∫ u in (0 : ℝ)..1, ω u : ℝ) : ℂ) * Complex.I) * T 0 := by
  set Φ : ℝ → ℂ := fun u => ((∫ x in (0 : ℝ)..u, ω x : ℝ) : ℂ) with hΦ
  have hΦd : ∀ u, HasDerivAt Φ (ω u : ℂ) u := fun u =>
    (intervalIntegral.integral_hasDerivAt_right (hω.intervalIntegrable _ _)
      (hω.stronglyMeasurableAtFilter _ _) hω.continuousAt).ofReal_comp
  set g : ℝ → ℂ := fun u => T u * Complex.exp (-(Φ u * Complex.I)) with hg
  have hgd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt g 0 u := by
    intro u hu
    have he := (((hΦd u).mul_const Complex.I).neg).cexp
    convert (hT u hu).mul he using 1
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hgd intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hFTC
  have hg01 : g 1 = g 0 := (sub_eq_zero.1 hFTC.symm)
  simp only [hg, hΦ, intervalIntegral.integral_same, Complex.ofReal_zero, zero_mul, neg_zero,
    Complex.exp_zero, mul_one] at hg01
  calc T 1 = T 1 * Complex.exp (-(((∫ x in (0 : ℝ)..1, ω x : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((∫ u in (0 : ℝ)..1, ω u : ℝ) : ℂ) * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = _ := by rw [hg01, mul_comm]

/-- **Quantized total turning (MK-08.8).** For a closed chain of `n` sides whose tangents `T k`
obey the Frenet equation with continuous turning rates `ω k` on `[0, 1]`, never vanish at the start
of a side, and turn by the signed exterior angle `ext k` at the corner where side `k` meets side
`k + 1` (cyclically), the total turning `∑ₖ ∫₀¹ ω k + ∑ₖ ext k` is an integer multiple of `2π`
(the rotation index). -/
theorem total_turning_eq_two_pi_mul_int {n : ℕ} (T : Fin n → ℝ → ℂ) (ω : Fin n → ℝ → ℝ)
    (ext : Fin n → ℝ) (hω : ∀ k, Continuous (ω k))
    (hT : ∀ k, ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (T k) (Complex.I * (ω k u : ℂ) * T k u) u)
    (hT0 : ∀ k, T k 0 ≠ 0)
    (hcorner : ∀ k, T (finRotate n k) 0 = Complex.exp ((ext k : ℂ) * Complex.I) * T k 1) :
    ∃ m : ℤ, ∑ k, (∫ u in (0 : ℝ)..1, ω k u) + ∑ k, ext k = 2 * π * m := by
  have hstep : ∀ k, T (finRotate n k) 0 =
      Complex.exp ((((∫ u in (0 : ℝ)..1, ω k u) + ext k : ℝ) : ℂ) * Complex.I) * T k 0 := by
    intro k
    rw [hcorner, tangent_transport (T k) (ω k) (hω k) (hT k), ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hprod : ∏ k, T (finRotate n k) 0 = ∏ k, T k 0 :=
    Equiv.prod_comp (finRotate n) (fun k => T k 0)
  simp only [hstep, Finset.prod_mul_distrib, ← Complex.exp_sum] at hprod
  have hP : ∏ k, T k 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hT0 k
  have hexp : Complex.exp (∑ k, ((((∫ u in (0 : ℝ)..1, ω k u) + ext k : ℝ) : ℂ) *
      Complex.I)) = 1 := by
    have := hprod
    rw [← one_mul (∏ k, T k 0)] at this
    · exact mul_right_cancel₀ hP (by simpa using this)
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hexp
  refine ⟨m, ?_⟩
  rw [← Finset.sum_mul] at hm
  have hm' : (((∑ k, ((∫ u in (0 : ℝ)..1, ω k u) + ext k) : ℝ) : ℂ)) = ((2 * π * m : ℝ) : ℂ) := by
    have := mul_right_cancel₀ Complex.I_ne_zero (hm.trans (by ring :
      (m : ℂ) * (2 * π * Complex.I) = (m * (2 * π) : ℂ) * Complex.I))
    push_cast at this ⊢
    rw [this]; ring
  have := Complex.ofReal_injective hm'
  rw [Finset.sum_add_distrib] at this
  exact this

/-- **Rotation index one from a turning bound (MK-08.8).** Under the hypotheses of
`total_turning_eq_two_pi_mul_int`, if the total turning is within `2π` of `2π` then it equals `2π`:
the Umlaufsatz identity follows from quantization and a coarse bound. -/
theorem total_turning_eq_two_pi {n : ℕ} (T : Fin n → ℝ → ℂ) (ω : Fin n → ℝ → ℝ)
    (ext : Fin n → ℝ) (hω : ∀ k, Continuous (ω k))
    (hT : ∀ k, ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (T k) (Complex.I * (ω k u : ℂ) * T k u) u)
    (hT0 : ∀ k, T k 0 ≠ 0)
    (hcorner : ∀ k, T (finRotate n k) 0 = Complex.exp ((ext k : ℂ) * Complex.I) * T k 1)
    (hnear : |∑ k, (∫ u in (0 : ℝ)..1, ω k u) + ∑ k, ext k - 2 * π| < 2 * π) :
    ∑ k, (∫ u in (0 : ℝ)..1, ω k u) + ∑ k, ext k = 2 * π := by
  obtain ⟨m, hm⟩ := total_turning_eq_two_pi_mul_int T ω ext hω hT hT0 hcorner
  rw [hm] at hnear ⊢
  obtain ⟨h1, h2⟩ := abs_lt.1 hnear
  have hπ := Real.pi_pos
  have hm0 : (0 : ℝ) < m := by nlinarith
  have hm2 : (m : ℝ) < 2 := by nlinarith
  have hm1 : m = 1 := by
    have : (0 : ℤ) < m := by exact_mod_cast hm0
    have : m < 2 := by exact_mod_cast hm2
    omega
  simp [hm1]

/-- **von Neumann–Mullins law with the turning step proved (MK-08.9).** As
`von_neumann_mullins_green`, but the Umlaufsatz input is replaced by its geometric content: the unit
tangent of each side obeys the Frenet equation `∂ᵤT = i κ ‖∂ᵤγ‖ T` with continuous curvature `κ`,
the sides are regular at their start, the tangent turns by `ext k` at each junction, and the total
turning is within `2π` of `2π`. The equality `∑ₖ ∫ κ ds + ∑ ext = 2π` is then derived
(MK-08.8), and the Green area changes at `(π M γ / 3)(n − 6)`. -/
theorem von_neumann_mullins_frenet (n : ℕ) (M γ : ℝ) (hγ : 0 < γ) (X Y : Fin n → ℝ × ℝ → ℝ)
    (hX : ∀ k, ContDiff ℝ 2 (X k)) (hY : ∀ k, ContDiff ℝ 2 (Y k))
    (hcloseX : ∀ k t, X k (t, 1) = X (finRotate n k) (t, 0))
    (hcloseY : ∀ k t, Y k (t, 1) = Y (finRotate n k) (t, 0)) (t : ℝ)
    (κ : Fin n → ℝ → ℝ) (hκ : ∀ k, Continuous (κ k)) (ext : Fin n → ℝ)
    (a b c : Fin n → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ k, ‖a k‖ = 1) (hb : ∀ k, ‖b k‖ = 1) (hc : ∀ k, ‖c k‖ = 1)
    (hbal : ∀ k, γ • a k + γ • b k + γ • c k = 0)
    (hext : ∀ k, ext k = π - angle (a k) (b k))
    (hFrenet : ∀ k, ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => unitTangent (X k) (Y k) (t, s))
        (Complex.I * ((κ k u * sideSpeed (X k) (Y k) (t, u) : ℝ) : ℂ) *
          unitTangent (X k) (Y k) (t, u)) u)
    (hreg : ∀ k, sideSpeed (X k) (Y k) (t, 0) ≠ 0)
    (hcorner : ∀ k, unitTangent (X (finRotate n k)) (Y (finRotate n k)) (t, 0) =
      Complex.exp ((ext k : ℂ) * Complex.I) * unitTangent (X k) (Y k) (t, 1))
    (hnear : |∑ k, (∫ u in (0 : ℝ)..1, κ k u * sideSpeed (X k) (Y k) (t, u)) + ∑ k, ext k -
      2 * π| < 2 * π)
    (hv : ∀ k, ∀ u ∈ uIcc (0 : ℝ) 1,
      inwardNormalVelocity (X k) (Y k) (t, u) = M * γ * κ k u) :
    HasDerivAt (greenArea X Y) (π * M * γ / 3 * (n - 6)) t := by
  have hX1 : ∀ k, ContDiff ℝ 1 (X k) := fun k => (hX k).of_le (by norm_num)
  have hY1 : ∀ k, ContDiff ℝ 1 (Y k) := fun k => (hY k).of_le (by norm_num)
  have hline : Continuous fun u : ℝ => ((t, u) : ℝ × ℝ) := continuous_const.prodMk continuous_id
  have hω : ∀ k, Continuous fun u => κ k u * sideSpeed (X k) (Y k) (t, u) := fun k =>
    (hκ k).mul (Real.continuous_sqrt.comp ((((continuous_partialParam (hX1 k)).pow 2).add
      ((continuous_partialParam (hY1 k)).pow 2)).comp hline))
  have hT0 : ∀ k, unitTangent (X k) (Y k) (t, 0) ≠ 0 := by
    intro k
    refine div_ne_zero ?_ (Complex.ofReal_ne_zero.2 (hreg k))
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    exact hreg k (by simp [sideSpeed, hre, him])
  have hUmlauf := total_turning_eq_two_pi (fun k s => unitTangent (X k) (Y k) (t, s))
    (fun k u => κ k u * sideSpeed (X k) (Y k) (t, u)) ext hω hFrenet hT0 hcorner hnear
  exact von_neumann_mullins_green n M γ hγ X Y hX hY hcloseX hcloseY t κ ext a b c ha hb hc hbal
    hext hUmlauf hv

end Umlauf

end Coelestis.Microstructure
