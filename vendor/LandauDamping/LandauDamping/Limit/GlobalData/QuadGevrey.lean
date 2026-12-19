import LandauDamping.Limit.GlobalData.QuadCancel

/-!
# P22 moment-cancellation Layer E, part 4 — a Gevrey envelope for every slot of the two bundles

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §7, items E1–E2 continued.)

`Limit.RegQuadLicence` and `Limit.QuadEstLicence` between them name eight distinct coefficient
fields. Part 1 (`Limit/GlobalData/QuadPairing.lean`) turns a Gevrey envelope on *both* slots of a
pairing into the licence; this module supplies the envelope for each of the eight.

## The one non-obvious step: the streaming symbol costs half the radius

Every object here is built from `Limit.sepsMoment ε a`, which by the landed
`Limit.gevBound_sepsMoment` carries a Gevrey envelope at **every** radius `λ ≥ 0` from nothing but
a *polynomial* order-`0` envelope on the data family — the retained half-Gaussian of `S_ε` pays for
the Gevrey weight (`Limit/Existence/Gevrey/Terms.lean`'s risk R-B1 note). The only thing that does
**not** fit is `Nonlinear.dtSymbol`, which grows like `⟨k,η⟩`. It is absorbed by
`gevBound_bracket_mul`:

    e^{λ⟨X⟩^{s}}·‖μ·ĉ‖ ≤ K·(⟨X⟩e^{−λ⟨X⟩^{s}})·(e^{2λ⟨X⟩^{s}}‖ĉ‖) ≤ K·A(λ,s)·G ,

i.e. an envelope at radius `2λ` becomes one at radius `λ`, with `A = Limit.polyGevAbsorbConst 1 λ s`
the sharp polynomial-absorption constant. Because `sepsMoment`'s radius is free, halving it costs
nothing.

## Why `∃ G, ∀ j` and not `∀ j, ∃ G`

`Limit.gevBound_shearDot_of_support` needs one constant valid at **every** component `j` of the
vector field it shears. `AGENTS.md`'s constants-uniform-by-type rule is not decoration here: with
the binders the other way round the shear lemma does not apply at all. The `j`-uniform constant is
built by dominating the `j`-th drop term by the full sum `Σ_i (β i)·G_i`.

## Interval and regime

Every `d`, every `P` (so `0 < P.sstar ≤ 1` by `P.hs_lo`/`P.hs`/`P.hsstar`, which is what the shear
shift and the Gaussian-versus-Gevrey trade both need), every `ε > 0`, every real `t` — **no sign
condition**, the horizon being taken at `T := |t|` — every potential with `ass:P00-potential` at
`γ_W ≥ 1`, every data family with a polynomial order-`0` envelope.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex` — no displayed equation corresponds to a
declaration here; these are the analytic side conditions `ass:P08-S` supplies silently.

## Main declarations

* `gevBound_bracket_mul` -- a bracket-bounded multiplier costs half the radius.
* `gevBound_dtMul`, `gevBound_dtMoment_uniform` -- `eq:P08-leibniz`'s bracket, enveloped.
* `envBound_zero_of_gevBound` -- the order-`0` polynomial envelope a Gevrey one contains.
* `gevBound_sepsMoment_of_envZero`, `gevBound_shearDot_dtMoment`,
  `gevBound_shearMulCoeff_dtSymbol`, `gevBound_momentDropTerm`,
  `gevBound_sepsMomentTerm_of_gevBound` -- the eight slots.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The polynomial absorption -/

/-- **A multiplier growing at most like the mixed bracket costs half the Gevrey radius:**

    GevBound (2λ) s G ĉ  →  GevBound λ s (K·A(1,λ,s)·G) (μ·ĉ)   whenever ‖μ(k,η)‖ ≤ K⟨k,η⟩ .

The identity is `e^{λ⟨X⟩^{s}} = e^{−λ⟨X⟩^{s}}·e^{2λ⟨X⟩^{s}}`; the first factor absorbs the
bracket by `Analysis.rpow_mul_exp_neg_rpow_le` at exponent `p = 1`, and the second is the input
envelope.

Regime: every `d`, every `λ > 0`, `s > 0`, `K ≥ 0`, every multiplier and datum.
Faithfulness: exact (helper; no source label). -/
theorem gevBound_bracket_mul {lam s G K : ℝ} (hlam : 0 < lam) (hs : 0 < s) (hK : 0 ≤ K)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ)
    (hμ : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖μ k η‖ ≤ K * mixedBracket k η)
    {c : MixedCoeffField d d} (h : GevBound (2 * lam) s G c) :
    GevBound lam s (K * polyGevAbsorbConst 1 lam s * G) (fun k η => μ k η * c k η) := by
  intro k η
  set X : ℝ := mixedBracket k η with hXdef
  have hX0 : (0 : ℝ) ≤ X := mixedBracket_nonneg k η
  have hG0 : (0 : ℝ) ≤ G := h.nonneg
  have hA0 : (0 : ℝ) ≤ polyGevAbsorbConst 1 lam s :=
    polyGevAbsorbConst_nonneg zero_le_one hlam.le hs.le
  have hA : X * Real.exp (-(lam * X ^ s)) ≤ polyGevAbsorbConst 1 lam s := by
    have hraw : X ^ (1 : ℝ) * Real.exp (-(lam * X ^ s))
        ≤ (1 / s / lam) ^ ((1 : ℝ) / s) * Real.exp (-((1 : ℝ) / s)) :=
      Analysis.rpow_mul_exp_neg_rpow_le (p := 1) (lam := lam) (s := s) (u := X)
        zero_le_one hlam hs hX0
    rw [Real.rpow_one] at hraw
    rw [polyGevAbsorbConst]
    exact hraw
  have hid : Real.exp (lam * X ^ s)
      = Real.exp (-(lam * X ^ s)) * Real.exp (2 * lam * X ^ s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hc : Real.exp (2 * lam * X ^ s) * ‖c k η‖ ≤ G := h k η
  have hc0 : (0 : ℝ) ≤ Real.exp (2 * lam * X ^ s) * ‖c k η‖ :=
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hAx0 : (0 : ℝ) ≤ X * Real.exp (-(lam * X ^ s)) :=
    mul_nonneg hX0 (Real.exp_pos _).le
  calc Real.exp (lam * X ^ s) * ‖μ k η * c k η‖
      = Real.exp (lam * X ^ s) * (‖μ k η‖ * ‖c k η‖) := by rw [norm_mul]
    _ ≤ Real.exp (lam * X ^ s) * ((K * X) * ‖c k η‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (hμ k η) (norm_nonneg _)
    _ = K * (X * Real.exp (-(lam * X ^ s)))
          * (Real.exp (2 * lam * X ^ s) * ‖c k η‖) := by rw [hid]; ring
    _ ≤ K * polyGevAbsorbConst 1 lam s * G := by
        refine mul_le_mul ?_ hc hc0 (by positivity)
        exact mul_le_mul_of_nonneg_left hA hK

/-- **The order-`0` polynomial envelope contained in a Gevrey one.** `⟨k,η⟩^{0} = 1`, so
`Limit.GevBound.norm_le` is already the statement. This is the bridge that lets the landed
`Limit.gevBound_sepsMomentTerm` — whose datum hypothesis is `EnvBound 0` — be quoted at a
Gevrey-bounded datum.

Regime: every `d`, every `λ ≥ 0`, every `s`, every datum.
Faithfulness: exact (helper; no source label). -/
theorem envBound_zero_of_gevBound {lam s G : ℝ} (hlam : 0 ≤ lam) {c : MixedCoeffField d d}
    (h : GevBound lam s G c) : EnvBound 0 G c := by
  intro k η
  rw [Real.rpow_zero, one_mul]
  exact h.norm_le hlam k η

/-! ## `eq:P08-leibniz`'s bracket -/

/-- **The streaming multiplication at half the radius.** `gevBound_bracket_mul` at
`μ := Nonlinear.dtSymbol t · · j`, whose bound `‖p_j(k,η)‖ ≤ (1+|t|)⟨k,η⟩` is the landed
`Limit.norm_dtSymbol_le`.

Regime: every `d`, every `λ > 0`, `s > 0`, every real `t`, every component.
Faithfulness: exact (helper; no source label). -/
theorem gevBound_dtMul {lam s G : ℝ} (hlam : 0 < lam) (hs : 0 < s) (t : ℝ)
    {c : MixedCoeffField d d} (h : GevBound (2 * lam) s G c) (j : Fin d) :
    GevBound lam s ((1 + |t|) * polyGevAbsorbConst 1 lam s * G) (dtMul t c j) := by
  have hK0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  exact gevBound_bracket_mul hlam hs hK0
    (fun k η => Nonlinear.dtSymbol t k η j) (fun k η => norm_dtSymbol_le t k η j) h

/-- **`Limit.dtMoment`'s bracket, at a constant uniform in the component `j`.**

    GevBound λ s ((1+|t|)·A·G₂ + Σ_i (β i)·G₁ i) (dtMoment t ŵ β j)   for every j .

The transport half is `gevBound_dtMul`; the drop half is `Limit.GevBound.real_const_mul`. The
`j`-uniformity is bought by dominating the `j`-th drop constant by the whole sum, which is
legitimate because every `G₁ i` is nonnegative (`Limit.GevBound.nonneg`) — and it is *required*,
because `Limit.gevBound_shearDot_of_support` shears all `d` components against one constant.

Regime: every `d`, every `λ > 0`, `s > 0`, every real `t`, every multi-index.
Faithfulness: exact (helper; no source label). -/
theorem gevBound_dtMoment_uniform {lam s G2 : ℝ} (hlam : 0 < lam) (hs : 0 < s) (t : ℝ)
    {G1 : Fin d → ℝ} {w : (Fin d → ℕ) → MixedCoeffField d d} (β : Fin d → ℕ)
    (h2 : GevBound (2 * lam) s G2 (w β))
    (h1 : ∀ i : Fin d, GevBound lam s (G1 i) (w (β - Pi.single i 1))) (j : Fin d) :
    GevBound lam s
      ((1 + |t|) * polyGevAbsorbConst 1 lam s * G2 + ∑ i : Fin d, (β i : ℝ) * G1 i)
      (dtMoment t w β j) := by
  classical
  have hG1nn : ∀ i : Fin d, 0 ≤ (β i : ℝ) * G1 i := fun i =>
    mul_nonneg (Nat.cast_nonneg _) (h1 i).nonneg
  have hdrop : GevBound lam s ((β j : ℝ) * G1 j)
      (fun k η => ((β j : ℕ) : ℂ) * w (β - Pi.single j 1) k η) := by
    have := (h1 j).real_const_mul (a := (β j : ℝ)) (Nat.cast_nonneg _)
    simpa using this
  have hsum : GevBound lam s
      ((1 + |t|) * polyGevAbsorbConst 1 lam s * G2 + (β j : ℝ) * G1 j)
      (fun k η => dtMul t (w β) j k η
        + ((β j : ℕ) : ℂ) * w (β - Pi.single j 1) k η) :=
    (gevBound_dtMul hlam hs t h2 j).add hdrop
  refine GevBound.mono hsum ?_
  have hle : (β j : ℝ) * G1 j ≤ ∑ i : Fin d, (β i : ℝ) * G1 i :=
    Finset.single_le_sum (f := fun i : Fin d => (β i : ℝ) * G1 i)
      (fun i _ => hG1nn i) (Finset.mem_univ j)
  linarith

/-- **A polynomial order-`0` envelope is a Gevrey envelope at radius `0`.** The converse of
`envBound_zero_of_gevBound`, which is what lets `gevBound_sepsMomentTerm_of_gevBound` be quoted at
a datum for which only a sup bound is known.

Regime: every `d`, every `s`, every datum. Faithfulness: exact (helper; no source label). -/
theorem gevBound_zero_of_envBound_zero {s S : ℝ} {c : MixedCoeffField d d}
    (h : EnvBound 0 S c) : GevBound 0 s S c := by
  intro k η
  rw [zero_mul, Real.exp_zero, one_mul]
  exact h.norm_le le_rfl k η

/-- **A shear at a bracket-growing outer multiplier**, at half the radius:

    GevBound (2λ) s G ŷ  →  GevBound λ s (Σ^{gev}_ε(2λ,s,T)·M·K·A(1,λ,s)·G) (E·μ·ŷ)

whenever `‖μ(k,η)_j‖ ≤ K⟨k,η⟩`. This is `gevBound_shearMulCoeff_of_support` and
`gevBound_bracket_mul` at once, and it cannot be obtained by composing them: the multiplier sits at
the **outer** frequency while the shift acts on the datum, so the absorption
`⟨X⟩e^{−λ⟨X⟩^{s}} ≤ A` has to happen *inside* the `ℓ`-sum, against the shifted envelope at radius
`2λ`.

This is the row `eq:P08-Sin`/`eq:P08-Sout`'s **transport** multiplier needs, at every `γ`
including `γ = 0` — where `eq:P08-symbol-pays` is false and only the bracket bound survives.

Interval and regime: `0 < s ≤ 1`, `λ > 0`, `|t| ≤ T`, `M, K ≥ 0`, every `ε > 0`.
Faithfulness: exact (helper; no source label). -/
theorem gevBound_shearMulCoeff_bracket_of_support {ε lam s G M K t T : ℝ} (hε : 0 < ε)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hlam : 0 < lam) (hM0 : 0 ≤ M) (hK0 : 0 ≤ K) (htT : |t| ≤ T)
    (E : LatticeVec d → Fin d → ℂ)
    (hEsupp : ∀ l ∉ regModes (d := d) hε, ∀ j : Fin d, E l j = 0)
    (hM : ∀ (l : LatticeVec d) (j : Fin d), ‖E l j‖ ≤ M)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → Fin d → ℂ)
    (hμ : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      ‖μ k η j‖ ≤ K * mixedBracket k η)
    {y : MixedCoeffField d d} (hy : GevBound (2 * lam) s G y) :
    GevBound lam s
      (shearEnvGevConst d hε (2 * lam) s T * (M * (K * polyGevAbsorbConst 1 lam s * G)))
      (shearMulCoeff t E μ y) := by
  classical
  intro k η
  set X : ℝ := mixedBracket k η with hXdef
  have hX0 : (0 : ℝ) ≤ X := mixedBracket_nonneg k η
  have hG0 : (0 : ℝ) ≤ G := hy.nonneg
  have hA0 : (0 : ℝ) ≤ polyGevAbsorbConst 1 lam s :=
    polyGevAbsorbConst_nonneg zero_le_one hlam.le hs0.le
  have hA : X * Real.exp (-(lam * X ^ s)) ≤ polyGevAbsorbConst 1 lam s := by
    have hraw : X ^ (1 : ℝ) * Real.exp (-(lam * X ^ s))
        ≤ (1 / s / lam) ^ ((1 : ℝ) / s) * Real.exp (-((1 : ℝ) / s)) :=
      Analysis.rpow_mul_exp_neg_rpow_le (p := 1) (lam := lam) (s := s) (u := X)
        zero_le_one hlam hs0 hX0
    rw [Real.rpow_one] at hraw
    rw [polyGevAbsorbConst]
    exact hraw
  have hw0 : (0 : ℝ) ≤ Real.exp (lam * X ^ s) := (Real.exp_pos _).le
  set Csh : ℝ := Real.exp (2 * lam * gevShiftConst d hε s T) with hCshdef
  have hCsh0 : (0 : ℝ) ≤ Csh := (Real.exp_pos _).le
  rw [shearMulCoeff_eq_finsetSum_of_support t (regModes (d := d) hε) E hEsupp μ y k η]
  have hstep1 : Real.exp (lam * X ^ s)
        * ‖∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
            E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
      ≤ ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
          Real.exp (lam * X ^ s)
            * ‖E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖ := by
    have hnorm : ‖∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
          E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
        ≤ ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
            ‖E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖ :=
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l _ => norm_sum_le _ _)
    calc Real.exp (lam * X ^ s)
          * ‖∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
              E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
        ≤ Real.exp (lam * X ^ s)
            * ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
                ‖E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖ :=
          mul_le_mul_of_nonneg_left hnorm hw0
      _ = ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
            Real.exp (lam * X ^ s)
              * ‖E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
  refine le_trans hstep1 ?_
  have hterm : ∀ l ∈ regModes (d := d) hε, ∀ j : Fin d,
      Real.exp (lam * X ^ s)
          * ‖E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
        ≤ M * (K * polyGevAbsorbConst 1 lam s * (Csh * G)) := by
    intro l hl j
    have hshift := gevBound_shear_shift hε hs0.le hs1 (by linarith : (0 : ℝ) ≤ 2 * lam) htT hy hl
      k η
    have hshift0 : (0 : ℝ) ≤ Real.exp (2 * lam * X ^ s)
        * ‖y (k - l) (η - t • latticeToEuclidean l)‖ :=
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hid : Real.exp (lam * X ^ s)
        = Real.exp (-(lam * X ^ s)) * Real.exp (2 * lam * X ^ s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hnorm : Real.exp (lam * X ^ s)
          * ‖E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
        = ‖E l j‖ * (‖μ k η j‖ * (Real.exp (lam * X ^ s)
            * ‖y (k - l) (η - t • latticeToEuclidean l)‖)) := by
      rw [norm_mul, norm_mul]; ring
    rw [hnorm]
    have hmid : ‖μ k η j‖ * (Real.exp (lam * X ^ s)
          * ‖y (k - l) (η - t • latticeToEuclidean l)‖)
        ≤ K * polyGevAbsorbConst 1 lam s * (Csh * G) := by
      have hstep : ‖μ k η j‖ * (Real.exp (lam * X ^ s)
            * ‖y (k - l) (η - t • latticeToEuclidean l)‖)
          ≤ (K * X) * (Real.exp (-(lam * X ^ s))
              * (Real.exp (2 * lam * X ^ s)
                * ‖y (k - l) (η - t • latticeToEuclidean l)‖)) := by
        rw [hid]
        have hrhs0 : (0 : ℝ) ≤ Real.exp (-(lam * X ^ s))
            * (Real.exp (2 * lam * X ^ s)
              * ‖y (k - l) (η - t • latticeToEuclidean l)‖) :=
          mul_nonneg (Real.exp_pos _).le hshift0
        have hlhs : ‖μ k η j‖ ≤ K * X := hμ k η j
        nlinarith [hlhs, hrhs0, norm_nonneg (μ k η j)]
      have hfin : (K * X) * (Real.exp (-(lam * X ^ s))
            * (Real.exp (2 * lam * X ^ s)
              * ‖y (k - l) (η - t • latticeToEuclidean l)‖))
          ≤ K * polyGevAbsorbConst 1 lam s * (Csh * G) := by
        have hleft : K * (X * Real.exp (-(lam * X ^ s)))
            ≤ K * polyGevAbsorbConst 1 lam s := mul_le_mul_of_nonneg_left hA hK0
        have hleft0 : (0 : ℝ) ≤ K * (X * Real.exp (-(lam * X ^ s))) :=
          mul_nonneg hK0 (mul_nonneg hX0 (Real.exp_pos _).le)
        have hprod : (K * X) * (Real.exp (-(lam * X ^ s))
              * (Real.exp (2 * lam * X ^ s)
                * ‖y (k - l) (η - t • latticeToEuclidean l)‖))
            = (K * (X * Real.exp (-(lam * X ^ s))))
              * (Real.exp (2 * lam * X ^ s)
                * ‖y (k - l) (η - t • latticeToEuclidean l)‖) := by ring
        rw [hprod]
        exact mul_le_mul hleft hshift hshift0 (by positivity)
      linarith
    have hmid0 : (0 : ℝ) ≤ ‖μ k η j‖ * (Real.exp (lam * X ^ s)
        * ‖y (k - l) (η - t • latticeToEuclidean l)‖) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg hw0 (norm_nonneg _))
    exact mul_le_mul (hM l j) hmid hmid0 hM0
  refine le_trans (Finset.sum_le_sum fun l hl =>
    Finset.sum_le_sum fun j _ => hterm l hl j) ?_
  have hkey : ∑ _l ∈ regModes (d := d) hε, ∑ _j : Fin d,
        M * (K * polyGevAbsorbConst 1 lam s * (Csh * G))
      = shearEnvGevConst d hε (2 * lam) s T
          * (M * (K * polyGevAbsorbConst 1 lam s * G)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      shearEnvGevConst, hCshdef]
    ring
  rw [hkey]

/-! ## The eight slots -/

/-- **`Limit.sepsMoment` at the Gevrey exponent and an arbitrary radius**, from a polynomial
order-`0` envelope on the data family alone — the landed `Limit.gevBound_sepsMoment` read at
`s := P.sstar`, where `0 < P.sstar < 2` is forced by `P.hs_lo`, `P.hs` and `P.hsstar`.

Regime: every `d`, every `P`, every `ε > 0`, every radius `λ ≥ 0`, every multi-index.
Faithfulness: exact (helper; no source label). -/
theorem gevBound_sepsMoment_of_envZero (P : LDParameters d) {ε lam : ℝ} (hε : 0 < ε)
    (hlam : 0 ≤ lam) {Sb : (Fin d → ℕ) → ℝ} {a : (Fin d → ℕ) → MixedCoeffField d d}
    (henv : ∀ β, EnvBound 0 (Sb β) (a β)) (α : Fin d → ℕ) :
    GevBound lam P.sstar (gevSepsMomentEnv d ε lam P.sstar α Sb) (sepsMoment ε a α) := by
  have hs0 : (0 : ℝ) < P.sstar := by
    have h1 := P.hs_lo
    have h2 := P.hs
    linarith
  have hs2 : P.sstar < 2 := by
    have h := P.hsstar
    linarith
  exact gevBound_sepsMoment hε hlam hs0 hs2 henv α

/-- **One `S_ε` Leibniz summand at a Gevrey-bounded datum.** The landed
`Limit.gevBound_sepsMomentTerm` through `envBound_zero_of_gevBound`.

Regime: every `d`, `P`, `ε > 0`, radius `λ ≥ 0`, every pair of multi-indices, every datum with a
Gevrey envelope at some nonnegative radius.
Faithfulness: exact (helper; no source label). -/
theorem gevBound_sepsMomentTerm_of_gevBound (P : LDParameters d) {ε lam lam' G : ℝ} (hε : 0 < ε)
    (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam') (α γ : Fin d → ℕ) {c : MixedCoeffField d d}
    (h : GevBound lam' P.sstar G c) :
    GevBound lam P.sstar
      (((Nonlinear.multiChoose α γ : ℕ) : ℝ)
        * (Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j))
        * gaussGevConst (ε ^ 2 / 2) lam P.sstar * G)
      (sepsMomentTerm ε α γ c) := by
  have hs0 : (0 : ℝ) < P.sstar := by
    have h1 := P.hs_lo
    have h2 := P.hs
    linarith
  have hs2 : P.sstar < 2 := by
    have hb := P.hsstar
    linarith
  exact gevBound_sepsMomentTerm hε hlam hs0 hs2 α γ (envBound_zero_of_gevBound hlam' h)

/-- **The shear of the regularized field against `Limit.dtMoment`'s bracket**, at the Gevrey
exponent. `Limit.gevBound_shearDot_of_support` at the `j`-uniform constant of
`gevBound_dtMoment_uniform`, with the field row bounded by `C_W·S₀`
(`Limit.norm_fieldCoeff_le_of_envBound`) and supported in `Limit.regModes`.

The horizon is `T := |t|`, so there is **no** sign or size condition on `t`.

Regime: every `d`, `P`, `ε > 0`, radius `λ > 0`, real `t`, `ass:P00-potential` with `γ_W ≥ 1`.
Faithfulness: exact (helper; no source label). -/
theorem gevBound_shearDot_dtMoment (P : LDParameters d) {ε lam C_W gamma S0 G2 : ℝ} (hε : 0 < ε)
    (hlam : 0 < lam) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (t : ℝ) {c : MixedCoeffField d d} (hc0 : EnvBound 0 S0 c)
    {G1 : Fin d → ℝ} {w : (Fin d → ℕ) → MixedCoeffField d d} (β : Fin d → ℕ)
    (h2 : GevBound (2 * lam) P.sstar G2 (w β))
    (h1 : ∀ i : Fin d, GevBound lam P.sstar (G1 i) (w (β - Pi.single i 1))) :
    GevBound lam P.sstar
      (shearEnvGevConst d hε lam P.sstar |t|
        * ((C_W * S0)
          * ((1 + |t|) * polyGevAbsorbConst 1 lam P.sstar * G2
              + ∑ i : Fin d, (β i : ℝ) * G1 i)))
      (shearDot t (fieldCoeff ε W c t) (dtMoment t w β)) := by
  have hs0 : (0 : ℝ) < P.sstar := by
    have ha := P.hs_lo
    have hb := P.hs
    linarith
  have hM0 : (0 : ℝ) ≤ C_W * S0 := mul_nonneg hCW.le hc0.nonneg
  exact gevBound_shearDot_of_support hε hs0.le P.hsstar hlam.le hM0 le_rfl
    (fieldCoeff ε W c t)
    (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j)
    (fun l j => norm_fieldCoeff_le_of_envBound hε le_rfl hCW hgam W hW hc0 t l j)
    (dtMoment t w β) (fun j => gevBound_dtMoment_uniform hlam hs0 t β h2 h1 j)

/-- **The transport half of the Leibniz split**, `Limit.shearMulCoeff` at the streaming symbol.

`Limit.shearMulCoeff_dtSymbol_eq_shearDot_dtMul` turns it into a `Limit.shearDot` of
`Limit.dtMul`, whose envelope is `gevBound_dtMul`. Stated separately from
`gevBound_shearDot_dtMoment` because `Limit.RegQuadLicence`'s `hSplitV` names this object and not
the `dtMoment` one.

Regime: as `gevBound_shearDot_dtMoment`.
Faithfulness: exact (helper; no source label). -/
theorem gevBound_shearMulCoeff_dtSymbol (P : LDParameters d) {ε lam C_W gamma S0 G : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (t : ℝ) {c : MixedCoeffField d d} (hc0 : EnvBound 0 S0 c)
    {y : MixedCoeffField d d} (hy : GevBound (2 * lam) P.sstar G y) :
    GevBound lam P.sstar
      (shearEnvGevConst d hε lam P.sstar |t|
        * ((C_W * S0) * ((1 + |t|) * polyGevAbsorbConst 1 lam P.sstar * G)))
      (shearMulCoeff t (fieldCoeff ε W c t)
        (fun k' η' j => Nonlinear.dtSymbol t k' η' j) y) := by
  have hs0 : (0 : ℝ) < P.sstar := by
    have ha := P.hs_lo
    have hb := P.hs
    linarith
  have hM0 : (0 : ℝ) ≤ C_W * S0 := mul_nonneg hCW.le hc0.nonneg
  have hEq : shearMulCoeff t (fieldCoeff ε W c t)
        (fun k' η' j => Nonlinear.dtSymbol t k' η' j) y
      = shearDot t (fieldCoeff ε W c t) (dtMul t y) := by
    rw [shearMulCoeff_dtSymbol_eq_shearDot_dtMul]
    rfl
  rw [hEq]
  exact gevBound_shearDot_of_support hε hs0.le P.hsstar hlam.le hM0 le_rfl
    (fieldCoeff ε W c t)
    (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j)
    (fun l j => norm_fieldCoeff_le_of_envBound hε le_rfl hCW hgam W hW hc0 t l j)
    (dtMul t y) (fun j => gevBound_dtMul hlam hs0 t hy j)

/-- **The drop half of the Leibniz split**, `Limit.momentDropTerm`. A `Limit.shearMulCoeff` at the
constant multiplier `β_j·δ_{j'j}`, whose norm is exactly `β_j` — so
`gevBound_shearMulCoeff_of_support` applies at `K := β_j` and **no radius is lost**.

Regime: every `d`, `P`, `ε > 0`, radius `λ ≥ 0`, real `t`, `ass:P00-potential` with `γ_W ≥ 1`.
Faithfulness: exact (helper; no source label). -/
theorem gevBound_momentDropTerm (P : LDParameters d) {ε lam C_W gamma S0 G : ℝ} (hε : 0 < ε)
    (hlam : 0 ≤ lam) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (t : ℝ) {c : MixedCoeffField d d} (hc0 : EnvBound 0 S0 c)
    {w : (Fin d → ℕ) → MixedCoeffField d d} (β : Fin d → ℕ) (j : Fin d)
    (hw : GevBound lam P.sstar G (w (β - Pi.single j 1))) :
    GevBound lam P.sstar
      (shearEnvGevConst d hε lam P.sstar |t| * ((C_W * S0) * ((β j : ℝ) * G)))
      (momentDropTerm t (fieldCoeff ε W c t) w β j) := by
  classical
  have hs0 : (0 : ℝ) < P.sstar := by
    have ha := P.hs_lo
    have hb := P.hs
    linarith
  have hM0 : (0 : ℝ) ≤ C_W * S0 := mul_nonneg hCW.le hc0.nonneg
  have hmu : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j' : Fin d),
      ‖(if j' = j then ((β j : ℕ) : ℂ) else 0)‖ ≤ (β j : ℝ) := by
    intro k η j'
    by_cases hj : j' = j
    · rw [if_pos hj, Complex.norm_natCast]
    · rw [if_neg hj, norm_zero]
      exact Nat.cast_nonneg _
  rw [momentDropTerm]
  exact gevBound_shearMulCoeff_of_support hε hs0.le P.hsstar hlam hM0
    (Nat.cast_nonneg _) le_rfl (fieldCoeff ε W c t)
    (fun l hl j'' => fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j'')
    (fun l j'' => norm_fieldCoeff_le_of_envBound hε le_rfl hCW hgam W hW hc0 t l j'')
    (fun _ _ j' => if j' = j then ((β j : ℕ) : ℂ) else 0) hmu hw

end

end Limit

end LandauDamping
