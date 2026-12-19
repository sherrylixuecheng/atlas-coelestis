import LandauDamping.Limit.GlobalData.Envelope
import LandauDamping.Limit.Forcing.Assembly
import LandauDamping.Limit.Profile.Defs
import LandauDamping.Gevrey.Background.Identity
import LandauDamping.Gevrey.Background.Equilibrium.Bounds

/-!
# P22 Layer D item D1, clause `hbg` — `prop:P07-bg-quantified`'s profile block at the solution

`Limit.forcingPre_of_solution`'s sixth standing clause is P07's own hypothesis block: at each time
and each truncated multi-index a **velocity profile** `Φ` carrying `ass:P07-R`'s `Θ⁰`-budget, the
pointwise domination of the background coefficient by `‖Ê(t,k)‖·‖Φ(η − t·k)‖`, and two
measurability/`L²` clauses. `Limit.exists_regProfileSolution_globalData13_unconditional` does not
deliver it — it is the third of the three clauses `MATH-P21-globaldata09-inhabitation` (ii) names —
and this module supplies it, at

    Bg t α := Limit.regBg ε W t (A t 0) (Limit.gradVCoeff f0 α)  ,

which is **the background term of the equation the constructed solution actually satisfies**
(`Limit.regProfileRhs = −regBg − regQuadMoment`, `Limit/Existence/Duhamel.lean`), not a synthesized
object.

## Why the profile is the equilibrium's own velocity-gradient fibre

`f⁰` is spatially homogeneous (`Limit.EquilibriumClass.hf0hom`), so every component of
`Limit.gradVCoeff f0 α` is supported on the zero mode and `Limit.shearDot_of_homogeneous` collapses
the lattice convolution to a single term:

    Bg t α (k, η) = ∑_j Ê_ε(t,k)_j · (∇_v f⁰)^α_j(0, η − t·k) .

Cauchy–Schwarz in the component index (`Background.norm_sum_mul_le`, the *bilinear* dot product,
not Mathlib's conjugating inner product) turns that into exactly P07's domination, with

    Φ_α(ξ) := (Limit.gradVCoeff f0 α · 0)(ξ)  as an element of `EuclideanSpace ℂ (Fin d)` .

## The `Θ⁰`-budget, and the one twist the transcription needs

`Background.thetaAlphaSq_le` (`eq:P07-Theta-alpha`) bounds `Θ_α²` by `((√d + m)Θ⁰)²` for a profile
of the form `Background.phiOf g α`, and `Θ⁰` is `Background.ThetaZero` of the same `g`. The
equilibrium's velocity-gradient fibre is **not** literally `phiOf` of its own fibre family:

    phiOf g α ξ j = i·(ξ_j·g α ξ + α_j·g (α − e_j) ξ) ,
    gradVCoeff f0 α j 0 ξ = i·ξ_j·f⁰_α(0,ξ) + α_j·f⁰_{α−e_j}(0,ξ) ,

and the second summands differ by a factor `i`. The repair is a **twist of the family, not of the
profile**: `Limit.bgProfileFamily f0 α` multiplies every index other than `α` itself by `−i`, so
that `phiOf` of it at `α` is `gradVCoeff f0 α · 0` on the nose (`i·(−i) = 1`), while its modulus is
unchanged index by index. Because `Background.thetaZeroSq` reads only the modulus, the budget
`Θ⁰` is **the same real number** as at the untwisted fibre family — which is why
`Limit.bgThetaZero` can be defined without reference to `α` and can therefore sit outside the
`∀ α` quantifier, as `AGENTS.md`'s constants-uniform-by-type rule requires.

The `α_j = 0` case needs no twist and gets none: `α − e_j` is then `α` itself under truncated `ℕ`
subtraction, and the summand it multiplies carries the coefficient `(α_j : ℂ) = 0`.

## What supplies the budget's finiteness

`Limit.GevData.hf0gev` — a Gevrey envelope on the equilibrium's velocity moments at radius `P.lam1`
and exponent `P.sstar`, which is a **standing datum hypothesis of P22 Layer A** and therefore free
here. `Limit.thetaZeroSq_equilibriumFibre_ne_top` converts it into `Background.thetaAlphaSq_le`'s
`hfin` through `Limit.exists_sq_sobolevGevreyWeight_gevBound_exp_le_order` at the order `σ + 2` and
the fibre `k = 0`, the exponent gap `P.s < P.sstar` doing the work as everywhere in Layers C and D.
`Limit.EquilibriumClass.hG0bd` is **not** enough on its own: it constrains `f̂⁰` and its gradient
only, i.e. the multi-indices `|β| ≤ 1`, while `Θ⁰` is a supremum over `|β| ≤ ⌊m⌋`.

## Interval and regime

`Set.Ici (0 : ℝ)` for the quantified form — that is `Limit.forcingPre_of_solution`'s own interval,
and `t ≥ 0` is used **only** through `lam P t ≤ P.lam1` (`Limit.lam_lt_lam1`), which is what lets
one budget serve every time. The truncated range `MultiIndex.multiIndexLeDeg d ⌊P.m⌋`. Every `d`,
every `ε`, every `W`, every spatially homogeneous equilibrium with measurable fibres and a Gevrey
envelope on its truncated moment range.

## Source

`IntakeTex/P07_background_pedantic.tex`: `prop:P07-bg-quantified` (the estimate whose hypothesis
block this is), `eq:P07-Theta0` (the budget `Θ⁰`), `ass:P07-R` (the profile's `L²` clause);
`IntakeTex/P10_density_volterra_pedantic.tex`, `lem:P10-bg-symbol` (the homogeneous collapse).

## Main declarations

* `equilibriumFibre`, `bgThetaZero`, `bgThetaZero_nonneg` -- the budget and its positivity.
* `bgProfileFamily`, `phiOf_bgProfileFamily` -- the twisted family and the profile identity.
* `thetaZeroSq_equilibriumFibre_ne_top` -- the budget is finite, from the equilibrium's envelope.
* `norm_regBg_le` -- the pointwise domination, `lem:P10-bg-symbol` plus Cauchy–Schwarz.
* `hbg_of_solution` -- `Limit.forcingPre_of_solution`'s `hbg` slot.
-/

namespace LandauDamping

namespace Limit

open Background CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The equilibrium's velocity fibre, and the budget it carries -/

/-- **The equilibrium's velocity fibre family** `β ↦ f⁰_β(0, ·)`.

For a spatially homogeneous `f⁰` this is all of `f⁰`: every other mode vanishes. It is the family
`eq:P07-Theta0`'s `Θ⁰` is a supremum over, in this repository's coefficient spelling. -/
def equilibriumFibre (f0 : (Fin d → ℕ) → MixedCoeffField d d) :
    (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun β ξ => f0 β 0 ξ

/-- **`eq:P07-Theta0`'s budget `Θ⁰`, at the equilibrium's own velocity fibre.**

    Θ⁰ = max_{|β| ≤ ⌊m⌋} (∫ e^{2λ₁⟨ξ⟩^{s}}⟨ξ⟩^{2σ+4}|f⁰_β(0,ξ)|² dξ)^{1/2} .

Bound outside every time and every multi-index, as `Limit.forcingPre_of_solution`'s `Theta0` binder
requires. -/
def bgThetaZero (P : LDParameters d) (f0 : (Fin d → ℕ) → MixedCoeffField d d) : ℝ :=
  ThetaZero (Nat.floor P.m) P.sigma P.lam1 P.s (equilibriumFibre f0)

theorem bgThetaZero_nonneg (P : LDParameters d) (f0 : (Fin d → ℕ) → MixedCoeffField d d) :
    0 ≤ bgThetaZero P f0 :=
  ThetaZero_nonneg _ _ _ _ _

/-! ## The twisted family, and the profile identity -/

/-- **The `−i`-twisted equilibrium fibre family at a fixed multi-index `α`.**

    (bgProfileFamily f⁰ α) β = if β = α then f⁰_β(0,·) else −i·f⁰_β(0,·) .

Its only purpose is `Limit.phiOf_bgProfileFamily`: `Background.phiOf` puts a factor `i` in front of
*both* Leibniz summands, while `Limit.gradVCoeff` puts it in front of the first only, so the
lower-order summand must be pre-multiplied by `−i`. The twist is invisible to
`Background.thetaZeroSq`, which reads only `‖·‖`. -/
def bgProfileFamily (f0 : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) :
    (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun β ξ => if β = α then f0 β 0 ξ else (-Complex.I) * f0 β 0 ξ

/-- At the index it is twisted around, the family is the equilibrium's fibre itself. -/
theorem bgProfileFamily_self (f0 : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) : bgProfileFamily f0 α α ξ = f0 α 0 ξ := by
  simp [bgProfileFamily]

/-- At every other index the family carries the factor `−i`. -/
theorem bgProfileFamily_of_ne (f0 : (Fin d → ℕ) → MixedCoeffField d d) {α β : Fin d → ℕ}
    (h : β ≠ α) (ξ : EuclideanSpace ℝ (Fin d)) :
    bgProfileFamily f0 α β ξ = (-Complex.I) * f0 β 0 ξ := by
  simp [bgProfileFamily, h]

/-- The twist is an isometry index by index: `‖(−i)z‖ = ‖z‖`. -/
theorem norm_bgProfileFamily (f0 : (Fin d → ℕ) → MixedCoeffField d d) (α β : Fin d → ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖bgProfileFamily f0 α β ξ‖ = ‖equilibriumFibre f0 β ξ‖ := by
  classical
  rw [equilibriumFibre]
  by_cases hβ : β = α
  · subst hβ
    rw [bgProfileFamily_self]
  · rw [bgProfileFamily_of_ne f0 hβ, norm_mul, norm_neg, Complex.norm_I, one_mul]

/-- **The profile identity.** `Background.phiOf` of the twisted family, at the very index it is
twisted around, **is** the equilibrium's velocity-gradient fibre:

    phiOf (bgProfileFamily f⁰ α) α ξ j = gradVCoeff f⁰ α j 0 ξ .

Two cases. If `α_j ≥ 1` then `α − e_j ≠ α`, the twist fires, and `i·(−i) = 1` turns `phiOf`'s
outer `i` into the identity on the lower-order summand. If `α_j = 0` then `α − e_j = α` under
truncated `ℕ` subtraction and the twist does **not** fire — which is harmless, because that
summand's coefficient is the cast `(α_j : ℂ) = 0` on both sides.

Regime: every `d`, every `f⁰`, every `α`, `ξ`, `j`. Faithfulness: exact. -/
theorem phiOf_bgProfileFamily (f0 : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    phiOf (bgProfileFamily f0 α) α ξ j = gradVCoeff f0 α j 0 ξ := by
  classical
  rw [phiOf_apply, gradVCoeff_apply]
  by_cases hj : α j = 0
  · -- the lower-order summand is absent on both sides
    have heq : α - Pi.single j (1 : ℕ) = α := by
      funext i
      rw [Pi.sub_apply]
      by_cases hij : i = j
      · subst hij
        rw [Pi.single_eq_same, hj]
      · rw [Pi.single_eq_of_ne hij, Nat.sub_zero]
    rw [heq, bgProfileFamily_self, hj]
    push_cast
    ring
  · -- the twist fires, and `i·(−i) = 1`
    have hne : α - Pi.single j (1 : ℕ) ≠ α := by
      intro hcon
      have hcoord := congrFun hcon j
      rw [Pi.sub_apply, Pi.single_eq_same] at hcoord
      omega
    rw [bgProfileFamily_self, bgProfileFamily_of_ne f0 hne]
    linear_combination
      (-((α j : ℂ) * f0 (α - Pi.single j 1) 0 ξ)) * Complex.I_mul_I

/-- The twist leaves `Background.thetaZeroSq` alone, that functional reading only the modulus. -/
theorem thetaZeroSq_bgProfileFamily (P : LDParameters d)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (α β : Fin d → ℕ) :
    thetaZeroSq P.sigma P.lam1 P.s (bgProfileFamily f0 α β)
      = thetaZeroSq P.sigma P.lam1 P.s (equilibriumFibre f0 β) := by
  rw [thetaZeroSq, thetaZeroSq]
  exact lintegral_congr fun ξ => by rw [norm_bgProfileFamily]

/-- Hence the twisted family's `Θ⁰` **is** `Limit.bgThetaZero`, a constant of the equilibrium
alone. This is what keeps the budget outside the `∀ α` quantifier. -/
theorem ThetaZero_bgProfileFamily (P : LDParameters d)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) :
    ThetaZero (Nat.floor P.m) P.sigma P.lam1 P.s (bgProfileFamily f0 α) = bgThetaZero P f0 := by
  rw [bgThetaZero, ThetaZero, ThetaZero]
  congr 1
  funext β
  rw [thetaZeroSq_bgProfileFamily]

/-! ## The budget is finite, from the equilibrium's Gevrey envelope -/

/-- **`ass:P07-f0`(F0b) at the constructed setting**: the equilibrium's Gevrey envelope at radius
`P.lam1` and exponent `P.sstar` makes `Θ⁰`'s integrand integrable.

    ∫ e^{2λ₁⟨ξ⟩^{P.s}}⟨ξ⟩^{2σ+4}|f⁰_β(0,ξ)|² dξ < ∞ .

The integrand is exactly `Ψ_{σ+2,λ₁,P.s}(0,ξ)²·‖f⁰_β(0,ξ)‖²`, so
`Limit.exists_sq_sobolevGevreyWeight_gevBound_exp_le_order` at the order `σ + 2` and the fibre
`k = 0` dominates it by `K·e^{−(λ₁/2)⟨ξ⟩^{s_*}}`, whose mass is finite by
`Limit.lintegral_ofReal_exp_neg_jbr_rpow_ne_top`. **`P.s < P.sstar` is the whole mechanism** — the
`e^{2λ₁⟨ξ⟩^{P.s}}` on the left is *larger* than the envelope's own weight and is still beaten.

Regime: every `d`, every `P`, every `β`, every equilibrium moment carrying a `P.lam1`-envelope.

Faithfulness: exact. -/
theorem thetaZeroSq_equilibriumFibre_ne_top (P : LDParameters d)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {Gf0 : ℝ} {β : Fin d → ℕ}
    (h : GevBound P.lam1 P.sstar Gf0 (f0 β)) :
    thetaZeroSq P.sigma P.lam1 P.s (equilibriumFibre f0 β) ≠ ⊤ := by
  have hlam1 : (0 : ℝ) < P.lam1 := lt_trans (lam_pos P 0) (lam_zero_lt_lam1 P)
  have hs0 : (0 : ℝ) < P.sstar := by
    have h1 := P.hs_lo
    have h2 := P.hs
    linarith
  obtain ⟨K, hK0, hK⟩ :=
    exists_sq_sobolevGevreyWeight_gevBound_exp_le_order P (r := P.sigma + 2) (mu := P.lam1)
      hlam1.le hlam1 Gf0
  -- the integrand is the squared weight at the zero mode
  have hptw : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Real.exp (2 * P.lam1 * jbr ξ ^ P.s) * jbr ξ ^ (2 * P.sigma + 4)
          * ‖equilibriumFibre f0 β ξ‖ ^ 2
        ≤ K * Real.exp (-(P.lam1 / 2 * jbr ξ ^ P.sstar)) := by
    intro ξ
    have hj : (0 : ℝ) < jbr ξ := jbr_pos ξ
    have hzero : mixedBracket (0 : LatticeVec d) ξ = jbr ξ := mixedBracket_zero_eq_jbr ξ
    have hw : sobolevGevreyWeight (P.sigma + 2) P.lam1 P.s (0 : LatticeVec d) ξ ^ 2
        = Real.exp (2 * P.lam1 * jbr ξ ^ P.s) * jbr ξ ^ (2 * P.sigma + 4) := by
      have hdef : sobolevGevreyWeight (P.sigma + 2) P.lam1 P.s (0 : LatticeVec d) ξ
          = mixedBracket (0 : LatticeVec d) ξ ^ (P.sigma + 2)
            * Real.exp (P.lam1 * mixedBracket (0 : LatticeVec d) ξ ^ P.s) := rfl
      rw [hdef, hzero, mul_pow, ← Real.rpow_natCast (jbr ξ ^ (P.sigma + 2)) 2,
        ← Real.rpow_mul hj.le, sq (Real.exp _), ← Real.exp_add]
      rw [show (P.sigma + 2) * ((2 : ℕ) : ℝ) = 2 * P.sigma + 4 by push_cast; ring,
        show P.lam1 * jbr ξ ^ P.s + P.lam1 * jbr ξ ^ P.s = 2 * P.lam1 * jbr ξ ^ P.s by ring]
      ring
    have hbd := hK (f0 β) h (0 : LatticeVec d) ξ
    rw [hw, hzero] at hbd
    exact hbd
  have hmaj : (∫⁻ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (K * Real.exp (-(P.lam1 / 2 * jbr ξ ^ P.sstar)))) ≠ ⊤ :=
    lintegral_ofReal_exp_neg_jbr_rpow_ne_top (d := d) (C := K) (gap := P.lam1 / 2)
      (s := P.sstar) hK0 (by linarith) hs0
  rw [thetaZeroSq]
  exact ne_top_of_le_ne_top hmaj
    (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (hptw ξ))

/-! ## The pointwise domination -/

/-- **`lem:P10-bg-symbol` plus Cauchy–Schwarz**: the background term of `eq:reg-profile` is
dominated by the field symbol times the equilibrium's velocity-gradient profile,

    ‖Bg(t,α)(k,η)‖ ≤ ‖Ê_ε(t,k)‖ · ‖Φ_α(η − t·k)‖ ,

pointwise in every `(k, η)`, with **no** summability hypothesis: the spatial homogeneity of `f⁰`
collapses the lattice `tsum` to a single term (`Limit.shearDot_of_homogeneous`), and the component
sum is bounded by `Background.norm_sum_mul_le`, the bilinear Cauchy–Schwarz on
`EuclideanSpace ℂ (Fin d)`.

The field on the right is the **regularized** one, `Ê_ε = fieldSymbol W (bareTrace (J_ε a) t)`,
because that is the field `Limit.regBg` is built on — `Limit.fieldCoeff_eq_bareFieldCoeff` is `rfl`.
This is `DEC-P22-regularized-density` cashed in on the P07 side.

Regime: every real `t` (no sign condition), every `ε`, `W`, `a`, `α`, `k`, `η`; the equilibrium's
spatial homogeneity is the only hypothesis. Faithfulness: exact. -/
theorem norm_regBg_le (ε : ℝ) (W : LatticeVec d → ℂ) (t : ℝ) (a : MixedCoeffField d d)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (β : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 β k η = 0)
    (α : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖regBg ε W t a (gradVCoeff f0 α) k η‖
      ≤ ‖fieldSymbol W (bareTrace (Jeps ε a) t) k‖
        * ‖phiOf (bgProfileFamily f0 α) α (η - t • latticeToEuclidean k)‖ := by
  classical
  -- `∇_v f⁰` is supported on the zero mode, componentwise
  have hg : ∀ (j : Fin d) (m : LatticeVec d), m ≠ 0 →
      ∀ ξ : EuclideanSpace ℝ (Fin d), gradVCoeff f0 α j m ξ = 0 := by
    intro j m hm ξ
    rw [gradVCoeff_apply, hf0hom α m hm ξ, hf0hom (α - Pi.single j 1) m hm ξ]
    ring
  have hcollapse : regBg ε W t a (gradVCoeff f0 α) k η
      = ∑ j : Fin d, fieldCoeff ε W a t k j
          * gradVCoeff f0 α j 0 (η - t • latticeToEuclidean k) := by
    rw [regBg]
    exact shearDot_of_homogeneous t (fieldCoeff ε W a t) (gradVCoeff f0 α) hg k η
  -- the field coefficient IS the field symbol at the regularized trace, componentwise
  have hfield : ∀ j : Fin d,
      fieldCoeff ε W a t k j = fieldSymbol W (bareTrace (Jeps ε a) t) k j := by
    intro j
    rw [fieldCoeff_eq_bareFieldCoeff, bareFieldCoeff, fieldSymbol_apply]
  have hprofile : ∀ j : Fin d,
      gradVCoeff f0 α j 0 (η - t • latticeToEuclidean k)
        = phiOf (bgProfileFamily f0 α) α (η - t • latticeToEuclidean k) j := fun j =>
    (phiOf_bgProfileFamily f0 α (η - t • latticeToEuclidean k) j).symm
  rw [hcollapse, Finset.sum_congr rfl fun j _ => by rw [hfield j, hprofile j]]
  exact norm_sum_mul_le (fieldSymbol W (bareTrace (Jeps ε a) t) k)
    (phiOf (bgProfileFamily f0 α) α (η - t • latticeToEuclidean k))

/-! ## Measurability of the background coefficient -/

/-- The background coefficient is a.e.-strongly measurable on the coefficient carrier, from
fibrewise measurability of the equilibrium alone: the mode index is countable, so
`MeasureTheory.measurable_from_prod_countable_right` assembles the per-mode statements, and the
homogeneous collapse makes each mode a **finite** sum of translates of `∇_v f⁰`'s fibres. -/
theorem aestronglyMeasurable_regBg (ε : ℝ) (W : LatticeVec d → ℂ) (t : ℝ)
    (a : MixedCoeffField d d) {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (β : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 β k η = 0)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ)
    (α : Fin d → ℕ) :
    AEStronglyMeasurable (mixedCoeffUncurry (regBg ε W t a (gradVCoeff f0 α)))
      (coeffMeasure d d) := by
  classical
  have hg : ∀ (j : Fin d) (m : LatticeVec d), m ≠ 0 →
      ∀ ξ : EuclideanSpace ℝ (Fin d), gradVCoeff f0 α j m ξ = 0 := by
    intro j m hm ξ
    rw [gradVCoeff_apply, hf0hom α m hm ξ, hf0hom (α - Pi.single j 1) m hm ξ]
    ring
  -- each velocity-gradient fibre is measurable
  have hgrad : ∀ j : Fin d,
      Measurable fun ξ : EuclideanSpace ℝ (Fin d) => gradVCoeff f0 α j 0 ξ := by
    intro j
    have hcoord : Measurable fun ξ : EuclideanSpace ℝ (Fin d) => ((ξ j : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.measurable).comp
        ((continuous_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous).measurable
    have h1 : Measurable fun ξ : EuclideanSpace ℝ (Fin d) =>
        Complex.I * ((ξ j : ℝ) : ℂ) * f0 α 0 ξ :=
      (measurable_const.mul hcoord).mul (hf0meas α)
    have h2 : Measurable fun ξ : EuclideanSpace ℝ (Fin d) =>
        ((α j : ℂ)) * f0 (α - Pi.single j 1) 0 ξ :=
      measurable_const.mul (hf0meas (α - Pi.single j 1))
    exact h1.add h2
  -- the collapse turns each mode into a finite sum of translates
  have hmode : ∀ k : LatticeVec d,
      Measurable fun η : EuclideanSpace ℝ (Fin d) => regBg ε W t a (gradVCoeff f0 α) k η := by
    intro k
    have hrw : (fun η : EuclideanSpace ℝ (Fin d) => regBg ε W t a (gradVCoeff f0 α) k η)
        = fun η : EuclideanSpace ℝ (Fin d) => ∑ j : Fin d, fieldCoeff ε W a t k j
            * gradVCoeff f0 α j 0 (η - t • latticeToEuclidean k) := by
      funext η
      rw [regBg]
      exact shearDot_of_homogeneous t (fieldCoeff ε W a t) (gradVCoeff f0 α) hg k η
    rw [hrw]
    refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
    exact (hgrad j).comp (measurable_id.sub measurable_const)
  exact (measurable_from_prod_countable_right hmode).aestronglyMeasurable

/-! ## The clause -/

/-- **P22 item D1, clause `hbg`** — `Limit.forcingPre_of_solution`'s profile block, at the
constructed solution, with the background field pinned to the equation's own
`Limit.regBg ε W t (A t 0) (Limit.gradVCoeff f0 α)` and the budget pinned to
`Limit.bgThetaZero P f0`.

The five conjuncts, and where each comes from:

1. `Background.thetaAlphaSq_le` at the twisted family `Limit.bgProfileFamily f0 α`, whose `Θ⁰` is
   `Limit.bgThetaZero P f0` (`Limit.ThetaZero_bgProfileFamily`) and whose `hfin` is
   `Limit.thetaZeroSq_equilibriumFibre_ne_top`. **`t ≥ 0` enters here and nowhere else**, through
   `Limit.lam_lt_lam1 : lam P t < P.lam1`;
2. `Limit.aestronglyMeasurable_regBg`;
3. `Limit.norm_regBg_le`, pointwise — hence a fortiori a.e.;
4. the solution's own `Limit.RegProfileSolution.hmeas`;
5. `Background.aestronglyMeasurable_weightedField` together with `hfinE`, through
   `Background.weightedCoeffSq_eq_eLpNorm_weightedField_sq`; this is `ass:P07-R`'s
   "`𝖡 v^α f_ε(t)` is defined" half.

Regime: `Set.Ici (0 : ℝ)` and the truncated multi-index range, which are
`Limit.forcingPre_of_solution`'s own. Every `d`, every `P`, every `ε`, every `W`.

Faithfulness: exact — the conclusion is `Limit.forcingPre_of_solution`'s `hbg` hypothesis with
`Bg`, `b` and `Theta0` instantiated, no clause weakened. -/
theorem hbg_of_solution (P : LDParameters d) {ε : ℝ} (W : LatticeVec d → ℂ)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {Gf0 : ℝ}
    (hf0hom : ∀ (β : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 β k η = 0)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ)
    (hf0gev : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m), GevBound P.lam1 P.sstar Gf0 (f0 β))
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hmeasA : ∀ (t : ℝ) (α : Fin d → ℕ),
      AEStronglyMeasurable (mixedCoeffUncurry (A t α)) (coeffMeasure d d))
    (hfinE : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (A t α)) ≠ ⊤) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∃ Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d),
        thetaAlphaSq P.sigma (lam P t) P.s Φ
            ≤ ENNReal.ofReal
                (((Real.sqrt d + (Nat.floor P.m : ℝ)) * bgThetaZero P f0) ^ 2)
          ∧ AEStronglyMeasurable
              (mixedCoeffUncurry (regBg ε W t (A t 0) (gradVCoeff f0 α))) (coeffMeasure d d)
          ∧ (∀ᵐ p ∂(coeffMeasure d d),
              ‖mixedCoeffUncurry (regBg ε W t (A t 0) (gradVCoeff f0 α)) p‖
                ≤ ‖fieldSymbol W (bareTrace (Jeps ε (A t 0)) t) p.1‖
                  * ‖Φ (p.2 - t • latticeToEuclidean p.1)‖)
          ∧ AEStronglyMeasurable (mixedCoeffUncurry (A t α)) (coeffMeasure d d)
          ∧ MemLp (weightedField P.sigma (lam P t) P.s (mixedCoeffUncurry (A t α))) 2
              (coeffMeasure d d) := by
  classical
  intro t ht α hα
  have ht0 : (0 : ℝ) ≤ t := ht
  have hsig : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  refine ⟨phiOf (bgProfileFamily f0 α) α, ?_, ?_, ?_, hmeasA t α, ?_⟩
  · -- the `Θ⁰` budget, at the twisted family
    have hmeas : ∀ β : Fin d → ℕ,
        AEStronglyMeasurable (bgProfileFamily f0 α β)
          (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      intro β
      by_cases hβ : β = α
      · have hrw : bgProfileFamily f0 α β = fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ := by
          funext ξ
          subst hβ
          exact bgProfileFamily_self f0 β ξ
        rw [hrw]
        exact (hf0meas β).aestronglyMeasurable
      · have hrw : bgProfileFamily f0 α β
            = fun ξ : EuclideanSpace ℝ (Fin d) => (-Complex.I) * f0 β 0 ξ := by
          funext ξ
          exact bgProfileFamily_of_ne f0 hβ ξ
        rw [hrw]
        exact ((hf0meas β).const_mul (-Complex.I)).aestronglyMeasurable
    have hfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
        thetaZeroSq P.sigma P.lam1 P.s (bgProfileFamily f0 α β) ≠ ⊤ := by
      intro β hβ
      rw [thetaZeroSq_bgProfileFamily]
      exact thetaZeroSq_equilibriumFibre_ne_top P (hf0gev β hβ)
    have hle := thetaAlphaSq_le (d := d) (m := Nat.floor P.m) (σ := P.sigma)
      (lam := lam P t) (lam1 := P.lam1) (s := P.s) (g := bgProfileFamily f0 α) (α := α)
      hsig (lam_lt_lam1 P ht0).le hα hmeas hfin
    rwa [ThetaZero_bgProfileFamily] at hle
  · exact aestronglyMeasurable_regBg ε W t (A t 0) hf0hom hf0meas α
  · exact Filter.Eventually.of_forall fun p =>
      norm_regBg_le ε W t (A t 0) hf0hom α p.1 p.2
  · -- `ass:P07-R`'s `L²` half, from the energy clause
    have hne := hfinE t ht α hα
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0),
      lt_top_iff_ne_top]
    intro htop
    rw [weightedCoeffSq_eq_eLpNorm_weightedField_sq P.sigma (lam P t) P.s (hmeasA t α),
      htop] at hne
    simp at hne

end

end Limit

end LandauDamping
