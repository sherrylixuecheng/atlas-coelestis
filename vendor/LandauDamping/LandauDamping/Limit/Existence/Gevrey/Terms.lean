import LandauDamping.Limit.Existence.Gevrey.Envelope
import LandauDamping.Limit.Existence.MomentRhs
import LandauDamping.Limit.Existence.Duhamel
import LandauDamping.Gevrey.Symbols

/-!
# P20b Layer G2, part 2 — the three term estimates at the Gevrey weight

Blueprint items 46–49. `Gevrey/Envelope.lean` builds the predicate `Limit.GevBound` and the two
data classes; this file proves that each of `eq:reg-profile`'s two terms carries a Gevrey envelope,
and assembles them.

## The three mechanisms, and why no Gevrey fixed point is needed

Each term gets its Gevrey decay from a **different** source, and none of them is the solution's own
Gevrey envelope:

* **The shear shift (item 46).** `⟨k,η⟩^{s} ≤ ⟨ℓ, t·ℓ⟩^{s} + ⟨k−ℓ, η−t·ℓ⟩^{s}` for `0 ≤ s ≤ 1`
  (`mixedBracket_rpow_add_le`), so the outer Gevrey weight splits into a factor at the **field's**
  mode and a factor at the sheared datum. The first is a constant because `Π_ε` has finite mode
  support — this is the only place `Π_ε` is used in Part B, and it is why no lattice decay of the
  field is needed.
* **The background term (item 47).** Item 46 at each of the finitely many summands of
  `Limit.shearDot_eq_finsetSum_of_support`; the field factor is bounded by `C_W·S₀` through the
  landed `Limit.norm_fieldCoeff_le_of_envBound`, which consumes Part A's **polynomial** envelope
  only.
* **The quadratic term (items 48, 49).** The regularizer's own Gaussian pays for the Gevrey weight
  and **half of it survives**: `e^{λu^{s}}e^{−μu²} ≤ e^{Γ}e^{−(μ/2)u²}`
  (`GevreyScalarInequalities.exp_gevrey_mul_exp_neg_mul_sq_le`, item 39). The right-hand side of
  this bound carries **no Gevrey input at all** — only Part A's polynomial envelope — which is the
  mechanism that makes Part B affordable.

## Risk R-B1, resolved by a landed lemma rather than by the fallback

The blueprint flagged that `Nonlinear.sepsDerivSymbol`'s landed bound
`|π_γ| ≤ Σ^{(|γ|)}` (`GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one`) has already
**spent** the Gaussian, and budgeted a fallback that splits `γ = 0` from `γ ≠ 0` at a halved
exponent. The fallback is **not needed**: the landed
`GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian`
(`Base/FieldTrace/FiberSobolev/SymbolDeriv/SigmaDeriv.lean:141`) already states the sharper form

    |∂^γ_η σ_ε(k,η)| ≤ κ_γ·ε^{|γ|}·e^{−ε²⟨k,η⟩²/2} ,

with the Gaussian **retained**, at every `γ` including `γ = 0`. `gevBound_sepsMomentTerm` consumes
it directly, so the collapse works uniformly in `γ` and the constant is the `Σ_{γ ≤ α}` shape the
blueprint predicted.

## Interval and regime

Every `d`, every `ε > 0`. The Gevrey radius is any `lam ≥ 0` and the exponent any `0 < s ≤ 1`
(items 46, 47) or `0 < s < 2` (items 48, 49's quadratic half). Time enters **only** through the
absolute hypothesis `|t| ≤ T`, exactly as in Layer I2; **no base time appears in this file.**

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `eq:reg-profile` (`:112`) — its two terms,
at the Gevrey weight on the coefficient carrier.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open GevreyScalarInequalities

noncomputable section

variable {d : ℕ}

/-! ## Item 46 — the shear shift -/

/-- **The shear's Gevrey shift constant at horizon `T`:**

    Λ_ε(s, T) = Σ_{ℓ ∈ supp Π_ε} ⟨ℓ, T·ℓ⟩^{s} .

This *is* the landed `Limit.regModeWeight` at the Gevrey exponent — named separately only because
the blueprint names it, and defined by reuse so the two can never drift. -/
def gevShiftConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (s T : ℝ) : ℝ :=
  regModeWeight (d := d) hε s T

theorem gevShiftConst_def (d : ℕ) {ε : ℝ} (hε : 0 < ε) (s T : ℝ) :
    gevShiftConst d hε s T = regModeWeight (d := d) hε s T := rfl

theorem gevShiftConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) (s T : ℝ) :
    0 ≤ gevShiftConst d hε s T := regModeWeight_nonneg hε s T

/-- One summand of `Limit.regModeWeight` is monotone in the horizon, at nonnegative exponent. The
per-term form of the landed `Limit.regModeWeight_le_of_abs_le`, which states only the sum. -/
theorem mixedBracket_shear_rpow_le_of_abs_le {s t T : ℝ} (hs : 0 ≤ s) (htT : |t| ≤ T)
    (l : LatticeVec d) :
    mixedBracket l (t • latticeToEuclidean l) ^ s
      ≤ mixedBracket l (T • latticeToEuclidean l) ^ s := by
  have hT0 : (0 : ℝ) ≤ T := le_trans (abs_nonneg t) htT
  have hmono : mixedBracket l (t • latticeToEuclidean l)
      ≤ mixedBracket l (T • latticeToEuclidean l) := by
    have hsq : mixedBracket l (t • latticeToEuclidean l) ^ 2
        ≤ mixedBracket l (T • latticeToEuclidean l) ^ 2 := by
      rw [mixedBracket_sq, mixedBracket_sq, norm_smul, norm_smul]
      have hnn : (0 : ℝ) ≤ ‖latticeToEuclidean l‖ := norm_nonneg _
      have habs : ‖t‖ ≤ ‖T‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hT0]
        exact htT
      nlinarith [mul_le_mul_of_nonneg_right habs hnn, mul_nonneg (norm_nonneg t) hnn]
    have h1 : (0 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) := mixedBracket_nonneg _ _
    have h2 : (0 : ℝ) ≤ mixedBracket l (T • latticeToEuclidean l) := mixedBracket_nonneg _ _
    nlinarith [hsq, h1, h2]
  exact Real.rpow_le_rpow (mixedBracket_nonneg _ _) hmono hs

/-- **Blueprint item 46 — the finite-mode-support mechanism, and the only place `Π_ε` is used in
Part B.**

    e^{λ⟨k,η⟩^{s}}·‖u(k−ℓ, η−t·ℓ)‖ ≤ e^{λ·Λ_ε(s,T)}·G    for `ℓ ∈ supp Π_ε`, `|t| ≤ T`.

Three moves. First the additive split of the Gevrey exponent at `k = ℓ + (k−ℓ)`,
`η = t·ℓ + (η−t·ℓ)`, which is the landed `mixedBracket_rpow_add_le` and needs `0 ≤ s ≤ 1`. Then
monotonicity of `⟨ℓ, t·ℓ⟩^{s}` in `|t| ≤ T`. Then `⟨ℓ, T·ℓ⟩^{s} ≤ Λ_ε(s,T)`, because `ℓ` is one
index of a **finite** sum of nonnegative terms — which is the whole role of `Π_ε`'s finite mode
support, and is what makes the shifted Gevrey weight cost a constant rather than a lattice decay.

Interval and regime: `0 ≤ s ≤ 1` (forced by `mixedBracket_rpow_add_le`), `0 ≤ lam`, `|t| ≤ T`,
every mode of `supp Π_ε`.

Faithfulness: exact (helper; no source label). -/
theorem gevBound_shear_shift {ε lam s G t T : ℝ} (hε : 0 < ε) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlam : 0 ≤ lam) (htT : |t| ≤ T) {u : MixedCoeffField d d} (h : GevBound lam s G u)
    {l : LatticeVec d} (hl : l ∈ regModes (d := d) hε) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    Real.exp (lam * mixedBracket k η ^ s) * ‖u (k - l) (η - t • latticeToEuclidean l)‖
      ≤ Real.exp (lam * gevShiftConst d hε s T) * G := by
  classical
  set c : EuclideanSpace ℝ (Fin d) := t • latticeToEuclidean l with hc
  -- the additive split of the Gevrey exponent
  have hsplit : mixedBracket k η ^ s
      ≤ mixedBracket l c ^ s + mixedBracket (k - l) (η - c) ^ s := by
    have hadd := mixedBracket_rpow_add_le (d := d) (n := d) hs0 hs1 l (k - l) c (η - c)
    have hk : l + (k - l) = k := by abel
    have hη : c + (η - c) = η := by abel
    rwa [hk, hη] at hadd
  -- the field-leg weight is one term of a finite sum of nonnegative terms
  have hmono : mixedBracket l c ^ s ≤ mixedBracket l (T • latticeToEuclidean l) ^ s :=
    mixedBracket_shear_rpow_le_of_abs_le hs0 htT l
  have hterm : mixedBracket l (T • latticeToEuclidean l) ^ s ≤ gevShiftConst d hε s T := by
    rw [gevShiftConst_def, regModeWeight]
    exact Finset.single_le_sum
      (f := fun m : LatticeVec d => mixedBracket m (T • latticeToEuclidean m) ^ s)
      (fun m _ => Real.rpow_nonneg (mixedBracket_nonneg _ _) _) hl
  -- assemble the exponent
  have hexp : Real.exp (lam * mixedBracket k η ^ s)
      ≤ Real.exp (lam * gevShiftConst d hε s T)
          * Real.exp (lam * mixedBracket (k - l) (η - c) ^ s) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hchain : mixedBracket k η ^ s
        ≤ gevShiftConst d hε s T + mixedBracket (k - l) (η - c) ^ s := by
      linarith
    nlinarith [hchain, hlam]
  have hG0 : (0 : ℝ) ≤ G := h.nonneg
  have hpos : (0 : ℝ) ≤ Real.exp (lam * gevShiftConst d hε s T) := (Real.exp_pos _).le
  calc Real.exp (lam * mixedBracket k η ^ s) * ‖u (k - l) (η - c)‖
      ≤ (Real.exp (lam * gevShiftConst d hε s T)
            * Real.exp (lam * mixedBracket (k - l) (η - c) ^ s)) * ‖u (k - l) (η - c)‖ :=
        mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
    _ = Real.exp (lam * gevShiftConst d hε s T)
          * (Real.exp (lam * mixedBracket (k - l) (η - c) ^ s) * ‖u (k - l) (η - c)‖) := by ring
    _ ≤ Real.exp (lam * gevShiftConst d hε s T) * G :=
        mul_le_mul_of_nonneg_left (h (k - l) (η - c)) hpos

/-! ## Item 47 — the background term -/

/-- **The shear's Gevrey envelope constant at horizon `T`:**

    Σ^{gev}_ε(λ, s, T) = e^{λ·Λ_ε(s,T)} · #(supp Π_ε) · d .

Finite for exactly the reason `Limit.shearEnvConst` is: `Π_ε` has finite mode support. The
cardinality replaces the polynomial version's `Σ_ℓ ⟨ℓ,T·ℓ⟩^{q0}` because item 46 has already
converted each summand's weight into the *same* constant `e^{λ·Λ_ε(s,T)}`. -/
def shearEnvGevConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (lam s T : ℝ) : ℝ :=
  Real.exp (lam * gevShiftConst d hε s T) * ((regModes (d := d) hε).card : ℝ) * (d : ℝ)

theorem shearEnvGevConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) (lam s T : ℝ) :
    0 ≤ shearEnvGevConst d hε lam s T := by
  have h1 : (0 : ℝ) ≤ Real.exp (lam * gevShiftConst d hε s T) := (Real.exp_pos _).le
  have h2 : (0 : ℝ) ≤ ((regModes (d := d) hε).card : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [shearEnvGevConst]
  positivity

/-- **The shear of a finitely supported field against a Gevrey-bounded family is Gevrey-bounded,
at the same radius and exponent:**

    e^{λ⟨k,η⟩^{s}}‖(E·u)(k,η)‖ ≤ Σ^{gev}_ε(λ,s,T) · M · G .

Structurally the landed `Limit.envBound_shearDot_of_support` at the Gevrey weight:
`Limit.shearDot_eq_finsetSum_of_support` makes the lattice `tsum` a `Finset` sum, the triangle
inequality distributes the weight, and item 46 bounds each summand. -/
theorem gevBound_shearDot_of_support {ε lam s G M t T : ℝ} (hε : 0 < ε) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hlam : 0 ≤ lam) (hM0 : 0 ≤ M) (htT : |t| ≤ T)
    (E : LatticeVec d → Fin d → ℂ)
    (hEsupp : ∀ l ∉ regModes (d := d) hε, ∀ j : Fin d, E l j = 0)
    (hM : ∀ (l : LatticeVec d) (j : Fin d), ‖E l j‖ ≤ M)
    (u : Fin d → MixedCoeffField d d) (hu : ∀ j : Fin d, GevBound lam s G (u j)) :
    GevBound lam s (shearEnvGevConst d hε lam s T * (M * G)) (shearDot t E u) := by
  classical
  intro k η
  have hw0 : (0 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ s) := (Real.exp_pos _).le
  rw [shearDot_eq_finsetSum_of_support t (regModes (d := d) hε) E hEsupp u k η]
  have hstep1 : Real.exp (lam * mixedBracket k η ^ s)
        * ‖∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
            E l j * u j (k - l) (η - t • latticeToEuclidean l)‖
      ≤ ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
          Real.exp (lam * mixedBracket k η ^ s)
            * ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖ := by
    have hnorm : ‖∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
          E l j * u j (k - l) (η - t • latticeToEuclidean l)‖
        ≤ ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
            ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖ := by
      refine le_trans (norm_sum_le _ _) ?_
      exact Finset.sum_le_sum fun l _ => norm_sum_le _ _
    calc Real.exp (lam * mixedBracket k η ^ s)
          * ‖∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
              E l j * u j (k - l) (η - t • latticeToEuclidean l)‖
        ≤ Real.exp (lam * mixedBracket k η ^ s)
            * ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
                ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖ :=
          mul_le_mul_of_nonneg_left hnorm hw0
      _ = ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
            Real.exp (lam * mixedBracket k η ^ s)
              * ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
  refine le_trans hstep1 ?_
  have hterm : ∀ l ∈ regModes (d := d) hε, ∀ j : Fin d,
      Real.exp (lam * mixedBracket k η ^ s)
          * ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖
        ≤ M * (Real.exp (lam * gevShiftConst d hε s T) * G) := by
    intro l hl j
    have hshift := gevBound_shear_shift hε hs0 hs1 hlam htT (hu j) hl k η
    have hnorm : Real.exp (lam * mixedBracket k η ^ s)
          * ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖
        = ‖E l j‖ * (Real.exp (lam * mixedBracket k η ^ s)
            * ‖u j (k - l) (η - t • latticeToEuclidean l)‖) := by
      rw [norm_mul]; ring
    rw [hnorm]
    refine mul_le_mul (hM l j) hshift (mul_nonneg hw0 (norm_nonneg _)) hM0
  have hstep2 : ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
        Real.exp (lam * mixedBracket k η ^ s)
          * ‖E l j * u j (k - l) (η - t • latticeToEuclidean l)‖
      ≤ ∑ _l ∈ regModes (d := d) hε, ∑ _j : Fin d,
          M * (Real.exp (lam * gevShiftConst d hε s T) * G) :=
    Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun j _ => hterm l hl j
  refine le_trans hstep2 ?_
  have hkey : ∑ _l ∈ regModes (d := d) hε, ∑ _j : Fin d,
        M * (Real.exp (lam * gevShiftConst d hε s T) * G)
      = shearEnvGevConst d hε lam s T * (M * G) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      shearEnvGevConst]
    ring
  rw [hkey]

/-- **Blueprint item 47 — `eq:reg-profile`'s background term at the Gevrey weight:**

    e^{λ⟨k,η⟩^{s}}‖(𝓕_ε[c]·g)(k,η)‖ ≤ Σ^{gev}_ε(λ,s,T) · C_W · S · G .

`regBg = shearDot t (fieldCoeff …) g`, so this is `gevBound_shearDot_of_support` with the field
factor bounded by the landed `Limit.norm_fieldCoeff_le_of_envBound`. ⚠ **The field factor consumes
Part A's POLYNOMIAL envelope only** — `h : EnvBound q0 S c` — so the solution's own Gevrey envelope
never enters, which is the reason Part B needs no fixed point.

Interval and regime: `0 ≤ s ≤ 1`, `0 ≤ lam`, `0 ≤ q0`, `|t| ≤ T`, `ass:P00-potential`'s decay on
`W` with `γ ≥ 1`. No base time.

Faithfulness: exact. -/
theorem gevBound_regBg {ε lam s q0 S G C_W gamma t T : ℝ} (hε : 0 < ε) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hlam : 0 ≤ lam) (hq0 : 0 ≤ q0) (htT : |t| ≤ T) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {c : MixedCoeffField d d} (h : EnvBound q0 S c)
    (g : Fin d → MixedCoeffField d d) (hg : ∀ j : Fin d, GevBound lam s G (g j)) :
    GevBound lam s (shearEnvGevConst d hε lam s T * (C_W * S * G)) (regBg ε W t c g) := by
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  have hM0 : (0 : ℝ) ≤ C_W * S := mul_nonneg hCW.le hS0
  rw [regBg]
  exact gevBound_shearDot_of_support hε hs0 hs1 hlam hM0 htT (fieldCoeff ε W c t)
    (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j)
    (fun l j => norm_fieldCoeff_le_of_envBound hε hq0 hCW hgam W hW h t l j) g hg

/-! ## Item 48 — the quadratic term -/

/-- **The Gaussian-versus-Gevrey constant of the regularizer.** -/
def gaussGevConst (mu lam s : ℝ) : ℝ := Real.exp (gevGaussSup lam s mu)

theorem gaussGevConst_pos (mu lam s : ℝ) : 0 < gaussGevConst mu lam s := Real.exp_pos _

theorem gaussGevConst_nonneg (mu lam s : ℝ) : 0 ≤ gaussGevConst mu lam s :=
  (gaussGevConst_pos mu lam s).le

/-- **`S_ε` converts a polynomial envelope of order `0` into a Gevrey envelope**, at every radius
`λ ≥ 0` and every exponent `0 < s < 2`:

    e^{λ⟨k,η⟩^{s}}‖S_ε c(k,η)‖ = e^{λ⟨k,η⟩^{s}}·e^{−ε²⟨k,η⟩²}·‖c(k,η)‖ ≤ Γ(λ,s,ε²)·S .

This is item 39 (`GevreyScalarInequalities.exp_gevrey_mul_exp_neg_mul_sq_le_const`) at
`u = ⟨k,η⟩`, `μ = ε²`. ⚠ **The input is a polynomial envelope and the output is a Gevrey one** —
the whole Gevrey decay is manufactured by the regularizer, which is why Part B needs no Gevrey
fixed point and why nothing here survives the limit `ε → 0`. -/
theorem gevBound_Seps {ε lam s S : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (hs0 : 0 < s) (hs2 : s < 2)
    {c : MixedCoeffField d d} (h : EnvBound 0 S c) :
    GevBound lam s (gaussGevConst (ε ^ 2) lam s * S) (Seps ε c) := by
  intro k η
  have hcS : ‖c k η‖ ≤ S := h.norm_le le_rfl k η
  have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
  have hsig : sepsSymbol ε k η = Real.exp (-(ε ^ 2 * mixedBracket k η ^ 2)) := by
    rw [sepsSymbol_def]
    congr 1
    ring
  have hgauss : Real.exp (lam * mixedBracket k η ^ s)
        * Real.exp (-(ε ^ 2 * mixedBracket k η ^ 2))
      ≤ gaussGevConst (ε ^ 2) lam s :=
    exp_gevrey_mul_exp_neg_mul_sq_le_const hlam hs0 hs2 hε2 (mixedBracket_nonneg k η)
  have hnorm : ‖Seps ε c k η‖ = sepsSymbol ε k η * ‖c k η‖ := by
    rw [Seps_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sepsSymbol_nonneg ε k η)]
  rw [hnorm, hsig]
  calc Real.exp (lam * mixedBracket k η ^ s)
        * (Real.exp (-(ε ^ 2 * mixedBracket k η ^ 2)) * ‖c k η‖)
      = (Real.exp (lam * mixedBracket k η ^ s)
          * Real.exp (-(ε ^ 2 * mixedBracket k η ^ 2))) * ‖c k η‖ := by ring
    _ ≤ gaussGevConst (ε ^ 2) lam s * ‖c k η‖ :=
        mul_le_mul_of_nonneg_right hgauss (norm_nonneg _)
    _ ≤ gaussGevConst (ε ^ 2) lam s * S :=
        mul_le_mul_of_nonneg_left hcS (gaussGevConst_nonneg _ _ _)

/-- **Blueprint item 48 — `eq:reg-profile`'s quadratic term at the Gevrey weight:**

    e^{λ⟨k,η⟩^{s}}‖S_ε(𝓕_ε[c]·𝒟ₜ S_ε c)(k,η)‖
      ≤ Γ(λ,s,ε²) · Σ_ε(0,T) · C_W · S · (1+T) · ε⁻¹ · S .

**The mechanism that makes Part B cheap.** `regQuad = S_ε(shear)`, and the *inner* shear carries
Part A's order-`0` polynomial envelope (`Limit.envBound_shearDot_of_support` with
`Limit.norm_fieldCoeff_le_of_envBound` and `Limit.envBound_dtMul_Seps`); the outer `S_ε` then turns
that into a Gevrey envelope by `gevBound_Seps`. **No Gevrey hypothesis appears anywhere on the
right-hand side.**

⚠ Note the order-`0` slot: `Limit.envBound_Seps` (the landed polynomial route) *spends* the
Gaussian to keep the order, so it cannot be composed with this; the decomposition into the inner
shear plus one `gevBound_Seps` is the point.

Interval and regime: `0 < s < 2` (item 39's window), `0 ≤ lam`, `0 ≤ q0`, `|t| ≤ T`,
`ass:P00-potential`'s decay with `γ ≥ 1`. No base time.

Faithfulness: exact. -/
theorem gevBound_regQuad {ε lam s q0 S C_W gamma t T : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hs0 : 0 < s) (hs2 : s < 2) (hq0 : 0 ≤ q0) (htT : |t| ≤ T) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {c : MixedCoeffField d d} (h : EnvBound q0 S c) :
    GevBound lam s
      (gaussGevConst (ε ^ 2) lam s
        * (shearEnvConst d hε 0 T * (C_W * S * ((1 + T) * ε⁻¹ * S)))) (regQuad ε W t c) := by
  have hT0 : (0 : ℝ) ≤ T := le_trans (abs_nonneg t) htT
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  have h0 : EnvBound 0 S c := h.mono_order hq0
  have hM0 : (0 : ℝ) ≤ C_W * S := mul_nonneg hCW.le hS0
  have hSu0 : (0 : ℝ) ≤ (1 + T) * ε⁻¹ * S := by
    have hε' : (0 : ℝ) ≤ ε⁻¹ := by positivity
    have ht1 : (0 : ℝ) ≤ 1 + T := by linarith
    positivity
  have hbase : EnvBound 0 (shearEnvConst d hε 0 T * (C_W * S * ((1 + T) * ε⁻¹ * S)))
      (shearDot t (fieldCoeff ε W c t) (dtMul t (Seps ε c))) :=
    envBound_shearDot_of_support hε le_rfl hM0 hSu0 htT (fieldCoeff ε W c t)
      (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j)
      (fun l j => norm_fieldCoeff_le_of_envBound hε le_rfl hCW hgam W hW h0 t l j)
      (dtMul t (Seps ε c)) (fun j => envBound_dtMul_Seps hε htT h0 j)
  rw [regQuad]
  exact gevBound_Seps hε hlam hs0 hs2 hbase

/-! ## Item 49, part 1 — the equilibrium gradient at a reduced radius -/

/-- **The equilibrium's velocity gradient carries a Gevrey envelope at any strictly smaller
radius** — the Gevrey counterpart of the landed `Limit.envBound_gradVCoeff` (`eq:P07-leibniz` in
the envelope).

`gradVCoeff f⁰ α j = i·η_j·f̂⁰_α + α_j·f̂⁰_{α−e_j}` carries one degree-one factor `η_j`, and
`|η_j| ≤ ⟨k,η⟩`. The polynomial version pays for it with **one extra order** of the bracket; the
Gevrey version has no orders to spend, so it pays with a **strictly smaller radius** instead:

    e^{λ'u^{s}}·u·‖f⁰_α‖ ≤ G·u·e^{−(λ−λ')u^{s}} ≤ G·((1/s)/(λ−λ'))^{1/s}e^{−1/s} ,

by the landed `Analysis.rpow_mul_exp_neg_rpow_le` at `p = 1`. This is the item-6 mechanism
translated, and it is the reason a Gevrey conclusion about the right-hand side sits at a radius
below the datum's `λ₁`.

Interval and regime: `lam' < lam`, `0 < s`, every multi-index and every component. **No sign
condition on `lam'`** — the estimate needs only the gap `lam − lam' > 0`.

Faithfulness: exact (helper; the labelled statement is item 47's, which consumes this). -/
theorem gevBound_gradVCoeff {lam lam' s G : ℝ} (hlt : lam' < lam) (hs : 0 < s)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (α : Fin d → ℕ) (j : Fin d)
    (hα : GevBound lam s G (f0 α)) (hα' : GevBound lam s G (f0 (α - Pi.single j 1))) :
    GevBound lam' s
      (((1 / s / (lam - lam')) ^ (1 / s) * Real.exp (-(1 / s)) + ((α j : ℕ) : ℝ)) * G)
      (gradVCoeff f0 α j) := by
  intro k η
  have hu0 : (0 : ℝ) ≤ mixedBracket k η := mixedBracket_nonneg k η
  have hG0 : (0 : ℝ) ≤ G := hα.nonneg
  have hd0 : (0 : ℝ) < lam - lam' := by linarith
  have hw : (0 : ℝ) ≤ Real.exp (lam' * mixedBracket k η ^ s) := (Real.exp_pos _).le
  have hgain := Analysis.rpow_mul_exp_neg_rpow_le (p := 1) (lam := lam - lam') (s := s)
    (u := mixedBracket k η) zero_le_one hd0 hs hu0
  rw [Real.rpow_one] at hgain
  have hcomb : Real.exp (lam' * mixedBracket k η ^ s)
      * Real.exp (-(lam * mixedBracket k η ^ s))
      = Real.exp (-((lam - lam') * mixedBracket k η ^ s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  -- the degree-one summand, paid by the radius gap
  have hcoord : ‖((η j : ℝ) : ℂ)‖ ≤ mixedBracket k η := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hh := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ) η j
    rw [Real.norm_eq_abs] at hh
    exact le_trans hh (norm_le_mixedBracket k η)
  have hfa : ‖f0 α k η‖ ≤ G * Real.exp (-(lam * mixedBracket k η ^ s)) := hα.norm_le_exp_neg k η
  have hA : Real.exp (lam' * mixedBracket k η ^ s)
        * ‖Complex.I * ((η j : ℝ) : ℂ) * f0 α k η‖
      ≤ ((1 / s / (lam - lam')) ^ (1 / s) * Real.exp (-(1 / s))) * G := by
    have hnormA : ‖Complex.I * ((η j : ℝ) : ℂ) * f0 α k η‖
        = ‖((η j : ℝ) : ℂ)‖ * ‖f0 α k η‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    rw [hnormA]
    calc Real.exp (lam' * mixedBracket k η ^ s) * (‖((η j : ℝ) : ℂ)‖ * ‖f0 α k η‖)
        ≤ Real.exp (lam' * mixedBracket k η ^ s)
            * (mixedBracket k η * (G * Real.exp (-(lam * mixedBracket k η ^ s)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hw
          exact mul_le_mul hcoord hfa (norm_nonneg _) hu0
      _ = G * (mixedBracket k η * Real.exp (-((lam - lam') * mixedBracket k η ^ s))) := by
          rw [← hcomb]; ring
      _ ≤ G * ((1 / s / (lam - lam')) ^ (1 / s) * Real.exp (-(1 / s))) :=
          mul_le_mul_of_nonneg_left hgain hG0
      _ = ((1 / s / (lam - lam')) ^ (1 / s) * Real.exp (-(1 / s))) * G := by ring
  -- the lower-order summand, paid by radius monotonicity alone
  have hexp' : Real.exp (lam' * mixedBracket k η ^ s)
      ≤ Real.exp (lam * mixedBracket k η ^ s) := by
    refine Real.exp_le_exp.mpr ?_
    have hr : (0 : ℝ) ≤ mixedBracket k η ^ s := Real.rpow_nonneg hu0 s
    nlinarith [hr, hlt]
  have hB : Real.exp (lam' * mixedBracket k η ^ s)
        * ‖((α j : ℕ) : ℂ) * f0 (α - Pi.single j 1) k η‖
      ≤ ((α j : ℕ) : ℝ) * G := by
    have hnormB : ‖((α j : ℕ) : ℂ) * f0 (α - Pi.single j 1) k η‖
        = ((α j : ℕ) : ℝ) * ‖f0 (α - Pi.single j 1) k η‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [hnormB]
    calc Real.exp (lam' * mixedBracket k η ^ s)
          * (((α j : ℕ) : ℝ) * ‖f0 (α - Pi.single j 1) k η‖)
        = ((α j : ℕ) : ℝ) * (Real.exp (lam' * mixedBracket k η ^ s)
            * ‖f0 (α - Pi.single j 1) k η‖) := by ring
      _ ≤ ((α j : ℕ) : ℝ) * (Real.exp (lam * mixedBracket k η ^ s)
            * ‖f0 (α - Pi.single j 1) k η‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right hexp' (norm_nonneg _)
      _ ≤ ((α j : ℕ) : ℝ) * G := mul_le_mul_of_nonneg_left (hα' k η) (Nat.cast_nonneg _)
  rw [gradVCoeff_apply]
  have hsum := envBound_add_aux (w := Real.exp (lam' * mixedBracket k η ^ s)) hw le_rfl le_rfl hA hB
  calc Real.exp (lam' * mixedBracket k η ^ s)
        * ‖Complex.I * ((η j : ℝ) : ℂ) * f0 α k η
            + ((α j : ℕ) : ℂ) * f0 (α - Pi.single j 1) k η‖
      ≤ ((1 / s / (lam - lam')) ^ (1 / s) * Real.exp (-(1 / s))) * G
          + ((α j : ℕ) : ℝ) * G := hsum
    _ = ((1 / s / (lam - lam')) ^ (1 / s) * Real.exp (-(1 / s)) + ((α j : ℕ) : ℝ)) * G := by
        ring

/-! ## Item 49, part 2 — the outer `S_ε` Leibniz sum at the Gevrey weight -/

/-- **The Gevrey Leibniz constant of `Limit.sepsMoment`:**

    Λ^{gev}(α, S) = Σ_{γ ≤ α} C(α,γ)·(κ_γ ε^{|γ|})·Γ(λ,s,ε²/2)·S(α−γ) .

The Gevrey twin of the landed `Limit.sepsMomentEnv`. Two differences, both from the fact that the
**retained half-Gaussian** is what pays here: the symbol constant is `κ_γ·ε^{|γ|}` (the Hermite
supremum times the derivative's own `ε` power) rather than the `ε`-free `Σ^{(|γ|)}`, and the whole
sum carries one factor `Γ(λ, s, ε²/2)` for the Gevrey weight. -/
def gevSepsMomentEnv (d : ℕ) (ε lam s : ℝ) (α : Fin d → ℕ) (S : (Fin d → ℕ) → ℝ) : ℝ :=
  ∑ γ ∈ Finset.Iic α,
    ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
      * (Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j))
      * gaussGevConst (ε ^ 2 / 2) lam s * S (α - γ)

/-- **One Leibniz term of `Limit.sepsMoment`, at the Gevrey weight — and the resolution of risk
R-B1.**

    e^{λ⟨k,η⟩^{s}}‖C(α,γ)(−i)^{|γ|}π_γ·c(k,η)‖ ≤ C(α,γ)·(κ_γ ε^{|γ|})·Γ(λ,s,ε²/2)·S .

The input is the landed `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian`, which
keeps the Gaussian:

    |π_γ(k,η)| ≤ κ_γ·ε^{|γ|}·e^{−ε²⟨k,η⟩²/2} ,

**at every `γ`, including `γ = 0`** — so the blueprint's `γ = 0` / `γ ≠ 0` fallback split is not
needed. Item 39 at `μ = ε²/2` then trades that retained half-Gaussian for the Gevrey weight. The
data factor is only Part A's order-`0` polynomial envelope. -/
theorem gevBound_sepsMomentTerm {ε lam s S : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (hs0 : 0 < s)
    (hs2 : s < 2) (α γ : Fin d → ℕ) {c : MixedCoeffField d d} (h : EnvBound 0 S c) :
    GevBound lam s
      (((Nonlinear.multiChoose α γ : ℕ) : ℝ)
        * (Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j))
        * gaussGevConst (ε ^ 2 / 2) lam s * S)
      (sepsMomentTerm ε α γ c) := by
  intro k η
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  have hcS : ‖c k η‖ ≤ S := h.norm_le le_rfl k η
  have hMC : (0 : ℝ) ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j) := by
    have h1 : (0 : ℝ) ≤ Hermite.hermiteSupConst γ := Hermite.hermiteSupConst_nonneg γ
    have h2 : (0 : ℝ) ≤ ε ^ (∑ j, γ j) := by positivity
    positivity
  have hε2 : (0 : ℝ) < ε ^ 2 / 2 := by positivity
  have hsym : |Nonlinear.sepsDerivSymbol ε γ k η|
      ≤ Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j)
          * Real.exp (-(ε ^ 2) * mixedBracket k η ^ 2 / 2) := by
    rw [Nonlinear.sepsDerivSymbol_apply]
    exact GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian γ hε k η
  have hEq : Real.exp (-(ε ^ 2) * mixedBracket k η ^ 2 / 2)
      = Real.exp (-(ε ^ 2 / 2 * mixedBracket k η ^ 2)) := by
    congr 1
    ring
  rw [hEq] at hsym
  have hgauss : Real.exp (lam * mixedBracket k η ^ s)
        * Real.exp (-(ε ^ 2 / 2 * mixedBracket k η ^ 2))
      ≤ gaussGevConst (ε ^ 2 / 2) lam s :=
    exp_gevrey_mul_exp_neg_mul_sq_le_const hlam hs0 hs2 hε2 (mixedBracket_nonneg k η)
  -- the symbol leg, with the Gevrey weight already absorbed
  have hleg : Real.exp (lam * mixedBracket k η ^ s) * |Nonlinear.sepsDerivSymbol ε γ k η|
      ≤ (Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j)) * gaussGevConst (ε ^ 2 / 2) lam s := by
    have h1 : Real.exp (lam * mixedBracket k η ^ s) * |Nonlinear.sepsDerivSymbol ε γ k η|
        ≤ Real.exp (lam * mixedBracket k η ^ s)
            * ((Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j))
                * Real.exp (-(ε ^ 2 / 2 * mixedBracket k η ^ 2))) :=
      mul_le_mul_of_nonneg_left hsym (Real.exp_pos _).le
    have h2 : Real.exp (lam * mixedBracket k η ^ s)
          * ((Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j))
              * Real.exp (-(ε ^ 2 / 2 * mixedBracket k η ^ 2)))
        = (Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j))
            * (Real.exp (lam * mixedBracket k η ^ s)
              * Real.exp (-(ε ^ 2 / 2 * mixedBracket k η ^ 2))) := by ring
    have h3 : (Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j))
          * (Real.exp (lam * mixedBracket k η ^ s)
            * Real.exp (-(ε ^ 2 / 2 * mixedBracket k η ^ 2)))
        ≤ (Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j)) * gaussGevConst (ε ^ 2 / 2) lam s :=
      mul_le_mul_of_nonneg_left hgauss hK0
    linarith
  have hnorm : ‖sepsMomentTerm ε α γ c k η‖
      = ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
          * |Nonlinear.sepsDerivSymbol ε γ k η| * ‖c k η‖ := by
    simp only [sepsMomentTerm, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  have hprod0 : (0 : ℝ) ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
      * (Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j)) * gaussGevConst (ε ^ 2 / 2) lam s := by
    have h4 : (0 : ℝ) ≤ gaussGevConst (ε ^ 2 / 2) lam s := gaussGevConst_nonneg _ _ _
    positivity
  rw [hnorm]
  calc Real.exp (lam * mixedBracket k η ^ s)
        * (((Nonlinear.multiChoose α γ : ℕ) : ℝ)
            * |Nonlinear.sepsDerivSymbol ε γ k η| * ‖c k η‖)
      = ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
          * (Real.exp (lam * mixedBracket k η ^ s) * |Nonlinear.sepsDerivSymbol ε γ k η|)
          * ‖c k η‖ := by ring
    _ ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
          * ((Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j))
              * gaussGevConst (ε ^ 2 / 2) lam s) * ‖c k η‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleg hMC) (norm_nonneg _)
    _ ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
          * ((Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j))
              * gaussGevConst (ε ^ 2 / 2) lam s) * S := by
        refine mul_le_mul_of_nonneg_left hcS ?_
        have h4 : (0 : ℝ) ≤ gaussGevConst (ε ^ 2 / 2) lam s := gaussGevConst_nonneg _ _ _
        positivity
    _ = ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
          * (Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j))
          * gaussGevConst (ε ^ 2 / 2) lam s * S := by ring

/-- **`S_ε`'s moment family at the Gevrey weight, from a polynomial budget of order `0`.**

The `Finset.Iic α` triangle inequality (`Limit.gevBound_finsetSum`) over
`gevBound_sepsMomentTerm`, on the definitional expansion
`Limit.sepsMoment_eq_finsetSum_term`. -/
theorem gevBound_sepsMoment {ε lam s : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (hs0 : 0 < s)
    (hs2 : s < 2) {S : (Fin d → ℕ) → ℝ} {b : (Fin d → ℕ) → MixedCoeffField d d}
    (hb : ∀ β, EnvBound 0 (S β) (b β)) (α : Fin d → ℕ) :
    GevBound lam s (gevSepsMomentEnv d ε lam s α S) (sepsMoment ε b α) := by
  classical
  have hterm : ∀ γ ∈ Finset.Iic α, GevBound lam s
      (((Nonlinear.multiChoose α γ : ℕ) : ℝ)
        * (Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j))
        * gaussGevConst (ε ^ 2 / 2) lam s * S (α - γ))
      (sepsMomentTerm ε α γ (b (α - γ))) :=
    fun γ _ => gevBound_sepsMomentTerm hε hlam hs0 hs2 α γ (hb (α - γ))
  have hsum := gevBound_finsetSum (Finset.Iic α) hterm
  rw [gevSepsMomentEnv, sepsMoment_eq_finsetSum_term]
  exact hsum

/-- **The quadratic term at every velocity moment, at the Gevrey weight.**

The Gevrey twin of the landed `Limit.envBound_regQuadMoment`, and the same four-step composition
read outside in, with **only the outermost step changed**: the inner shear against `𝒟ₜ S_ε`'s
moment family keeps Part A's *polynomial* envelope at order `0`
(`Limit.envBound_shearDot_of_support` + `Limit.envBound_dtMoment_sepsMoment_lower`), and the outer
`S_ε` Leibniz sum converts it to a Gevrey envelope by `gevBound_sepsMoment`.

That is why the outer Gaussian must be **retained** rather than spent: it is present in every
summand of `Limit.sepsMoment` (each `Nonlinear.sepsDerivSymbol` is a Hermite polynomial times
`sepsSymbol`), so the collapse works at every order.

Interval and regime: `0 < s < 2`, `0 ≤ lam`, `0 ≤ q0`, `|t| ≤ T`, `ass:P00-potential` with
`γ ≥ 1`. No base time. -/
theorem gevBound_regQuadMoment {ε lam s q0 S0 t T C_W gamma : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hs0 : 0 < s) (hs2 : s < 2) (hq0 : 0 ≤ q0) (htT : |t| ≤ T) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {S R : (Fin d → ℕ) → ℝ} {b : (Fin d → ℕ) → MixedCoeffField d d}
    (hb : ∀ β, EnvBound q0 (S β) (b β)) (hb0 : EnvBound q0 S0 (b 0))
    (hR0 : ∀ γ, 0 ≤ R γ)
    (hR : ∀ (γ : Fin d → ℕ) (i : Fin d), γ i ≠ 0 → sepsMomentEnv d (γ - Pi.single i 1) S ≤ R γ)
    (α : Fin d → ℕ) :
    GevBound lam s
      (gevSepsMomentEnv d ε lam s α
        (fun β => shearEnvConst d hε 0 T * (C_W * S0 * dtSepsMomentEnv d T ε β S (R β))))
      (regQuadMoment ε W t b α) := by
  classical
  have hT0 : (0 : ℝ) ≤ T := le_trans (abs_nonneg t) htT
  have hS0' : (0 : ℝ) ≤ S0 := hb0.nonneg
  have hSnn : ∀ γ : Fin d → ℕ, 0 ≤ S γ := fun γ => (hb γ).nonneg
  have hM0 : (0 : ℝ) ≤ C_W * S0 := mul_nonneg hCW.le hS0'
  have hb' : ∀ β, EnvBound 0 (S β) (b β) := fun β => (hb β).mono_order hq0
  have hb0' : EnvBound 0 S0 (b 0) := hb0.mono_order hq0
  have hfam : ∀ β : Fin d → ℕ,
      EnvBound 0 (shearEnvConst d hε 0 T * (C_W * S0 * dtSepsMomentEnv d T ε β S (R β)))
        (shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β)) := by
    intro β
    refine envBound_shearDot_of_support hε le_rfl hM0
      (dtSepsMomentEnv_nonneg d hε hT0 β hSnn (hR0 β)) htT (fieldCoeff ε W (b 0) t)
      (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W (b 0) t hl j)
      (fun l j => norm_fieldCoeff_le_of_envBound hε le_rfl hCW hgam W hW hb0' t l j)
      (dtMoment t (sepsMoment ε b) β) fun j => ?_
    exact envBound_dtMoment_sepsMoment_lower hε htT hb' β j (hR0 β) (fun i hi => hR β i hi)
  rw [regQuadMoment]
  exact gevBound_sepsMoment hε hlam hs0 hs2 hfam α

/-! ## Item 49, part 3 — the whole right-hand side -/

/-- **A two-term Gevrey combination**, the shape both assemblies below need: the vector field is a
*difference of negatives*, `−A − B`, so the triangle inequality is `‖−A − B‖ ≤ ‖A‖ + ‖B‖`. Stated
abstractly so the elaborator never sees the two constant expressions at once — the same
performance measure the landed `Limit.envBound_add_aux` records. -/
theorem gevBound_neg_sub_aux {w K1 K2 : ℝ} (hw : 0 ≤ w) {z1 z2 : ℂ}
    (h1 : w * ‖z1‖ ≤ K1) (h2 : w * ‖z2‖ ≤ K2) : w * ‖-z1 - z2‖ ≤ K1 + K2 := by
  have hnorm : ‖-z1 - z2‖ ≤ ‖z1‖ + ‖z2‖ := by
    have h := norm_sub_le (-z1) z2
    rwa [norm_neg] at h
  have hstep : w * ‖-z1 - z2‖ ≤ w * (‖z1‖ + ‖z2‖) := mul_le_mul_of_nonneg_left hnorm hw
  have hdist : w * (‖z1‖ + ‖z2‖) = w * ‖z1‖ + w * ‖z2‖ := by ring
  linarith

/-- **Blueprint item 49, `α = 0` — `eq:reg-profile`'s vector field at the Gevrey weight:**

    e^{λ⟨k,η⟩^{s}}‖R_ε[f⁰](t,c)_0(k,η)‖
      ≤ Σ^{gev}_ε(λ,s,T)·C_W·S·G  +  Γ(λ,s,ε²)·Σ_ε(0,T)·C_W·S·(1+T)ε⁻¹·S .

The triangle inequality on the two terms, with item 47 on the background term and item 48 on the
quadratic one. ⚠ **Both terms consume Part A's polynomial envelope `h` for the solution**; the only
Gevrey input is `hg`, the equilibrium's velocity gradient, which is fixed data. That is §0.6b's
mechanism in one statement: the right-hand side's Gevrey envelope does not depend on the
solution's, so no Gevrey fixed point is needed.

`hg` is a hypothesis rather than a consequence of `Limit.GevData` because the gradient carries one
degree-one factor `η_j` that must be paid for; `gevBound_gradVCoeff` supplies it at a strictly
smaller radius.

Interval and regime: `0 < s ≤ 1`, `0 ≤ lam`, `0 ≤ q0`, `|t| ≤ T`, `ass:P00-potential` with
`γ ≥ 1`. No base time.

Faithfulness: exact. -/
theorem gevBound_regProfileRhsZero {ε lam s q0 S G C_W gamma t T : ℝ} (hε : 0 < ε)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hlam : 0 ≤ lam) (hq0 : 0 ≤ q0) (htT : |t| ≤ T)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {c : MixedCoeffField d d} (h : EnvBound q0 S c)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hg : ∀ j : Fin d, GevBound lam s G (gradVCoeff f0 0 j)) :
    GevBound lam s
      (shearEnvGevConst d hε lam s T * (C_W * S * G)
        + gaussGevConst (ε ^ 2) lam s
            * (shearEnvConst d hε 0 T * (C_W * S * ((1 + T) * ε⁻¹ * S))))
      (regProfileRhsZero ε W f0 t c) := by
  have hbg := gevBound_regBg hε hs0.le hs1 hlam hq0 htT hCW hgam W hW h (gradVCoeff f0 0) hg
  have hquad := gevBound_regQuad hε hlam hs0 (by linarith : s < 2) hq0 htT hCW hgam W hW h
  intro k η
  rw [regProfileRhsZero_apply]
  exact gevBound_neg_sub_aux (Real.exp_pos _).le (hbg k η) (hquad k η)

/-- **Blueprint item 49, every order — `eq:reg-profile`'s vector field at the Gevrey weight.**

The `α = 0` statement with `gradVCoeff f⁰ 0` replaced by `gradVCoeff f⁰ α` and `regQuad` by
`regQuadMoment`; the two assembling estimates are item 47 (unchanged — it is already general in the
sheared family) and `gevBound_regQuadMoment`.

The **zeroth** moment's polynomial envelope `S0` is what both terms see, because the field factor
`𝓕_ε[b_0]` reads the family only through `b 0` — the same linearity the landed
`Limit.rhsMomentEnvConst` records.

Interval and regime: `0 < s ≤ 1`, `0 ≤ lam`, `0 ≤ q0`, `|t| ≤ T`, `ass:P00-potential` with
`γ ≥ 1`. No base time, and no restriction on `α`: the truncated range enters only through whoever
supplies `hg`.

Faithfulness: exact. -/
theorem gevBound_regProfileRhs {ε lam s q0 S0 G C_W gamma t T : ℝ} (hε : 0 < ε)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hlam : 0 ≤ lam) (hq0 : 0 ≤ q0) (htT : |t| ≤ T)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {S R : (Fin d → ℕ) → ℝ} {b : (Fin d → ℕ) → MixedCoeffField d d}
    (hb : ∀ β, EnvBound q0 (S β) (b β)) (hb0 : EnvBound q0 S0 (b 0))
    (hR0 : ∀ γ, 0 ≤ R γ)
    (hR : ∀ (γ : Fin d → ℕ) (i : Fin d), γ i ≠ 0 → sepsMomentEnv d (γ - Pi.single i 1) S ≤ R γ)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (α : Fin d → ℕ)
    (hg : ∀ j : Fin d, GevBound lam s G (gradVCoeff f0 α j)) :
    GevBound lam s
      (shearEnvGevConst d hε lam s T * (C_W * S0 * G)
        + gevSepsMomentEnv d ε lam s α
            (fun β => shearEnvConst d hε 0 T * (C_W * S0 * dtSepsMomentEnv d T ε β S (R β))))
      (regProfileRhs ε W f0 t b α) := by
  have hbg := gevBound_regBg hε hs0.le hs1 hlam hq0 htT hCW hgam W hW hb0
    (gradVCoeff f0 α) hg
  have hquad := gevBound_regQuadMoment hε hlam hs0 (by linarith : s < 2) hq0 htT hCW hgam W hW
    hb hb0 hR0 hR α
  intro k η
  rw [regProfileRhs_apply]
  exact gevBound_neg_sub_aux (Real.exp_pos _).le (hbg k η) (hquad k η)

end

end Limit

end LandauDamping
