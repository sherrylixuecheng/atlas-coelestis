/-
# The per-`ℓ` integrand bound of the pointwise majorant — P12 item 20, Steps 6 and 7's factor

`lem:P12-majorant`'s proof reaches, at each fixed `(τ, ξ, ℓ)`, a single real factor that carries all
of the `(t,τ,k,ℓ)` dependence and exactly one power of `‖w‖`:

    reactionKer(t,τ,k,ℓ,w)
      = (⟨t⟩^b/⟨τ⟩^b)·[ |k·ℓ|/|ℓ|²·(t−τ) + ‖w‖/|ℓ| ]·e^{−c_*λ(τ)⟨M'⟩^s}·e^{−θ₀Δ(t,τ)⟨K⟩^s}.

The bracketed amplitude is `eq:P12-prefactor`'s (Step 6, `Density.prefactor_le`); the two
exponentials are what Steps 2–5 (`Density.majorant_core`) leave behind. This file defines that
factor and proves the **per-`ℓ` bound** `enorm_summand_HL_le`, which is Step 6 composed with
Steps 2–5, `FieldTrace.sepsSymbol_le_one` and `Density.le_Phisharp`.

Nothing here mentions either kernel: recognising `reactionKer` as `Sch^{θ₀}_{c_*} + ‖w‖·Rem` is
Step 7, and it lives in `Reaction/Majorant.lean` beside `eq:P12-Rem` itself
(`Density.reactionKer_eq`). Keeping the two apart is what lets the amplitude split of
`eq:P12-prefactor` be stated once, on plain `LatticeVec`, in the shape the `ℓ`-sum of
`def:P12-THL` meets it in.

## Correction C6 is the one hypothesis, and P11's prefactor route is not reused

`hW` is `|Ŵ(ℓ)| ≤ C_W'|ℓ|^{-2}` (`eq:P12-HW`), strictly stronger than P11's `eq:P11-HW`; it is
named and explicit. ⚠ `rem:P12-prefactor-alt`: `Density.norm_sub_smul_le_two_mul` (P11's
`‖ξ−τk‖ ≤ 2⟨L⟩⟨M⟩`) must **not** be substituted for `Density.prefactor_le` here — on the `HL` region
it is strictly worse near the diagonal and yields an unbounded row sum.

## Regime

`0 ≤ τ ≤ t` and `ℓ ≠ 0` (the amplitude divides by `|ℓ|`). Off the `HL` region the summand is `0` and
the bound is trivial; the indicator is discarded only *after* Step 4, because the region is exactly
what `Density.transfer_HL` consumes.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Reaction.MajorantSteps

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## The collected `(t,τ,k,ℓ,w)` factor -/

/-- **The `(t,τ,k,ℓ,w)` factor of `eq:P12-majorant`'s Step 7**, before it is recognised as a sum of
two kernels:

`(⟨t⟩^b/⟨τ⟩^b)·[ |k·ℓ|/|ℓ|²·(t−τ) + ‖w‖/|ℓ| ]·e^{−c_*λ(τ)⟨M'⟩^s}·e^{−θ₀Δ(t,τ)⟨K⟩^s}`,

with `⟨M'⟩ = ⟨k−ℓ, kt−ℓτ⟩` and `⟨K⟩ = ⟨k,kt⟩` of `eq:P12-KLM`. The bracketed amplitude is exactly
`eq:P12-prefactor`'s (`Density.prefactor_le`); everything else is the pair of exponentials Step 5
leaves behind. Stated on plain `LatticeVec`, which is the shape the `ℓ`-sum of `def:P12-THL` meets
it in; `reactionKer_eq` moves it to the `SchurTest.Lat` shape the two kernels live on. -/
noncomputable def reactionKer (P : LDParameters d) (t tau : ℝ) (k l : LatticeVec d)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (jbr t ^ P.b / jbr tau ^ P.b)
    * (|∑ i : Fin d, (k i : ℝ) * (l i : ℝ)| / latticeNorm l ^ 2 * (t - tau)
        + ‖w‖ / latticeNorm l)
    * Real.exp (-(cstar P.s * lam P tau)
        * mixedBracket (k - l) (t • latticeToEuclidean k - tau • latticeToEuclidean l) ^ P.s)
    * Real.exp (-(thetazero P.s * (lam P tau - lam P t))
        * mixedBracket k (t • latticeToEuclidean k) ^ P.s)

/-- Nonnegativity of the collected factor on its support `0 ≤ τ ≤ t`. -/
theorem reactionKer_nonneg (P : LDParameters d) {t tau : ℝ} (hle : tau ≤ t)
    (k : LatticeVec d) {l : LatticeVec d} (hl : l ≠ 0) (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ reactionKer P t tau k l w := by
  have hl0 : (0 : ℝ) < latticeNorm l := latticeNorm_pos hl
  rw [reactionKer]
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (Real.exp_pos _).le) (Real.exp_pos _).le
  · exact div_nonneg (Real.rpow_nonneg (jbr_pos t).le _) (Real.rpow_nonneg (jbr_pos tau).le _)
  · exact add_nonneg
      (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (by linarith))
      (div_nonneg (norm_nonneg _) hl0.le)

/-! ## Step 6 — the per-`ℓ` integrand bound -/

/-- **The per-`ℓ` integrand bound of `lem:P12-majorant`.**

At fixed `(τ, ξ, ℓ)` with `0 ≤ τ ≤ t` and `w = kt − ξ`, the weighted modulus of `eq:P12-THL`'s
`ℓ`-summand is bounded by

`C₁ · e^{μ_*⟨w⟩^s}⟨w⟩^σ · reactionKer(t,τ,k,ℓ,w) · ϱ(τ,ℓ) · Φ^♯(τ,k−ℓ)`,

with `C₁ = 2^{σ/2}(3/2)^σC_W'` of `eq:P12-C1`.

Everything the source's Steps 1–6 do at a fixed `ℓ` meets here: `majorant_core` (Steps 2–5),
`Density.prefactor_le` (Step 6, `eq:P12-prefactor`, at correction C6's hypothesis `hW`),
`FieldTrace.sepsSymbol_le_one` and `Density.le_Phisharp`.

Inside the complement of `HL` the summand is `0` and the bound is trivial — which is why the
indicator is discarded only *after* Step 4 (`eq:P12-step4`): the region is what `transfer_HL`
consumes, and nothing later needs it. -/
theorem enorm_summand_HL_le (P : LDParameters d) {C_W' : ℝ}
    (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (hW : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l ^ 2 * ‖W l‖ ≤ C_W')
    (A : ℝ → FieldTrace.MixedCoeffField d d) (eps : ℝ)
    {t tau : ℝ} (h0 : 0 ≤ tau) (hle : tau ≤ t) (k : LatticeVec d)
    (l : {l : LatticeVec d // l ≠ 0}) (xi : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k)
        * ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | HLregion k l.1 tau p}
              (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
            * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                (fieldSymbol W (rho tau) l.1)
            * ((FieldTrace.sepsSymbol eps (k - l.1)
                (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
            * A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ
      ≤ ENNReal.ofReal (2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma * C_W')
          * ENNReal.ofReal (Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0
                * jbr (t • latticeToEuclidean k - xi) ^ P.s)
              * jbr (t • latticeToEuclidean k - xi) ^ P.sigma)
          * ENNReal.ofReal (reactionKer P t tau k l.1 (t • latticeToEuclidean k - xi))
          * (varrho P rho tau l.1 * Phisharp P A tau (k - l.1)) := by
  classical
  by_cases hHL : HLregion k l.1 tau xi
  swap
  · rw [Set.indicator_of_notMem (by simpa using hHL)]
    simp
  rw [Set.indicator_of_mem (by simpa using hHL)]
  simp only [Pi.one_apply, one_mul]
  have hfold : t • latticeToEuclidean k - (t • latticeToEuclidean k - xi) = xi := by abel
  have hHL' : HLregion k l.1 tau (t • latticeToEuclidean k - (t • latticeToEuclidean k - xi)) := by
    rw [hfold]; exact hHL
  have hcore := majorant_core P h0 hle k l.1 (t • latticeToEuclidean k - xi) hHL'
  rw [hfold] at hcore
  have hALeq : symbolA P tau l.1 (tau • latticeToEuclidean l.1) = streamSymbolA P tau l.1 := rfl
  rw [hALeq] at hcore
  have hl0 : (0 : ℝ) < latticeNorm l.1 := latticeNorm_pos l.2
  have hCW0 : (0 : ℝ) ≤ C_W' :=
    le_trans (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (hW l.1 l.2)
  have hjtau : (0 : ℝ) < jbr tau ^ P.b := Real.rpow_pos_of_pos (jbr_pos tau) _
  have hjt : (0 : ℝ) < jbr t ^ P.b := Real.rpow_pos_of_pos (jbr_pos t) _
  have hdd : jbr t ^ P.b / jbr tau ^ P.b * jbr tau ^ P.b = jbr t ^ P.b :=
    div_mul_cancel₀ _ hjtau.ne'
  -- the amplitude of `eq:P12-prefactor`
  have hQ0 : (0 : ℝ) ≤ |∑ i : Fin d, (k i : ℝ) * (l.1 i : ℝ)| / latticeNorm l.1 ^ 2 * (t - tau)
      + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l.1 :=
    add_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (by linarith))
      (div_nonneg (norm_nonneg _) hl0.le)
  -- Step 6
  have hpair : ‖cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
        (fieldSymbol W (rho tau) l.1)‖
      ≤ C_W' * (|∑ i : Fin d, (k i : ℝ) * (l.1 i : ℝ)| / latticeNorm l.1 ^ 2 * (t - tau)
          + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l.1) * ‖rho tau l.1‖ := by
    rw [norm_cdot_smul_I_cvec]
    exact prefactor_le W (rho tau) hW l.2 hle xi
  have hseps : FieldTrace.sepsSymbol eps (k - l.1) (xi - tau • latticeToEuclidean l.1) ≤ 1 :=
    FieldTrace.sepsSymbol_le_one _ _ _
  have hseps0 : (0 : ℝ)
      ≤ FieldTrace.sepsSymbol eps (k - l.1) (xi - tau • latticeToEuclidean l.1) :=
    FieldTrace.sepsSymbol_nonneg _ _ _
  -- collapse the `enorm` of the product of the three complex factors into a real product
  have henorm : ‖cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
          (fieldSymbol W (rho tau) l.1)
        * ((FieldTrace.sepsSymbol eps (k - l.1) (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
        * A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ
      ≤ ENNReal.ofReal ((C_W'
            * (|∑ i : Fin d, (k i : ℝ) * (l.1 i : ℝ)| / latticeNorm l.1 ^ 2 * (t - tau)
                + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l.1) * ‖rho tau l.1‖)
          * ‖A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖) := by
    rw [← ofReal_norm_eq_enorm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hseps0]
    have hstep : ‖cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
            (fieldSymbol W (rho tau) l.1)‖
          * FieldTrace.sepsSymbol eps (k - l.1) (xi - tau • latticeToEuclidean l.1)
        ≤ (C_W' * (|∑ i : Fin d, (k i : ℝ) * (l.1 i : ℝ)| / latticeNorm l.1 ^ 2 * (t - tau)
              + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l.1) * ‖rho tau l.1‖) * 1 := by
      refine mul_le_mul hpair hseps hseps0 ?_
      exact mul_nonneg (mul_nonneg hCW0 hQ0) (norm_nonneg _)
    rw [mul_one] at hstep
    exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
  -- the real chain: `majorant_core` times the amplitude and the two moduli
  have hfac0 : (0 : ℝ) ≤ jbr t ^ P.b
      * (C_W' * (|∑ i : Fin d, (k i : ℝ) * (l.1 i : ℝ)| / latticeNorm l.1 ^ 2 * (t - tau)
          + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l.1) * ‖rho tau l.1‖
        * ‖A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖) :=
    mul_nonneg hjt.le (mul_nonneg (mul_nonneg (mul_nonneg hCW0 hQ0) (norm_nonneg _))
      (norm_nonneg _))
  have hreal : (jbr t ^ P.b * streamSymbolA P t k)
        * ((C_W' * (|∑ i : Fin d, (k i : ℝ) * (l.1 i : ℝ)| / latticeNorm l.1 ^ 2 * (t - tau)
              + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l.1) * ‖rho tau l.1‖)
            * ‖A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖)
      ≤ 2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma * C_W'
          * (Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0
                * jbr (t • latticeToEuclidean k - xi) ^ P.s)
              * jbr (t • latticeToEuclidean k - xi) ^ P.sigma)
          * reactionKer P t tau k l.1 (t • latticeToEuclidean k - xi)
          * ((jbr tau ^ P.b * streamSymbolA P tau l.1 * ‖rho tau l.1‖)
              * (symbolB P tau (k - l.1) (xi - tau • latticeToEuclidean l.1)
                  * ‖A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖)) := by
    -- the collect identity of Step 7, on bare scalars: `(⟨t⟩^b/⟨τ⟩^b)·⟨τ⟩^b = ⟨t⟩^b`
    have hid : ∀ c2 c32 cw jt jtau dd q rr aa ew al e1 e2 bm : ℝ, dd * jtau = jt →
        (c2 * c32 * ew * (al * e1 * e2) * bm) * (jt * (cw * q * rr * aa))
          = c2 * c32 * cw * ew * (dd * q * e1 * e2)
              * ((jtau * al * rr) * (bm * aa)) := by
      intro c2 c32 cw jt jtau dd q rr aa ew al e1 e2 bm hne
      subst hne
      ring
    have hmul := mul_le_mul_of_nonneg_right hcore hfac0
    calc (jbr t ^ P.b * streamSymbolA P t k)
          * ((C_W' * (|∑ i : Fin d, (k i : ℝ) * (l.1 i : ℝ)| / latticeNorm l.1 ^ 2 * (t - tau)
                + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l.1) * ‖rho tau l.1‖)
              * ‖A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖)
        = streamSymbolA P t k
            * (jbr t ^ P.b
              * (C_W' * (|∑ i : Fin d, (k i : ℝ) * (l.1 i : ℝ)| / latticeNorm l.1 ^ 2 * (t - tau)
                  + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l.1) * ‖rho tau l.1‖
                * ‖A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖)) := by ring
      _ ≤ _ := hmul
      _ = _ := by
          rw [reactionKer]
          exact hid _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdd
  -- lift to `[0,∞]` and finish with `le_Phisharp`
  have hC1 : (0 : ℝ) ≤ 2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma * C_W' := by
    have h1 : (0 : ℝ) < 2 ^ (P.sigma / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : (0 : ℝ) < (3 / 2 : ℝ) ^ P.sigma := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hEw : (0 : ℝ) ≤ Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0
      * jbr (t • latticeToEuclidean k - xi) ^ P.s)
      * jbr (t • latticeToEuclidean k - xi) ^ P.sigma :=
    mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (jbr_pos (t • latticeToEuclidean k - xi)).le _)
  have hKer0 : (0 : ℝ) ≤ reactionKer P t tau k l.1 (t • latticeToEuclidean k - xi) :=
    reactionKer_nonneg P hle k l.2 _
  have hvar0 : (0 : ℝ) ≤ jbr tau ^ P.b * streamSymbolA P tau l.1 * ‖rho tau l.1‖ :=
    mul_nonneg (mul_nonneg hjtau.le (streamSymbolA_pos P tau l.1).le) (norm_nonneg _)
  have hB0 : (0 : ℝ) ≤ symbolB P tau (k - l.1) (xi - tau • latticeToEuclidean l.1)
      * ‖A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ :=
    mul_nonneg (symbolB_pos P tau _ _).le (norm_nonneg _)
  calc ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k)
        * ‖cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
              (fieldSymbol W (rho tau) l.1)
            * ((FieldTrace.sepsSymbol eps (k - l.1)
                (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
            * A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ
      ≤ ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k)
          * ENNReal.ofReal ((C_W'
                * (|∑ i : Fin d, (k i : ℝ) * (l.1 i : ℝ)| / latticeNorm l.1 ^ 2 * (t - tau)
                    + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l.1) * ‖rho tau l.1‖)
              * ‖A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖) := by gcongr
    _ = ENNReal.ofReal ((jbr t ^ P.b * streamSymbolA P t k)
          * ((C_W' * (|∑ i : Fin d, (k i : ℝ) * (l.1 i : ℝ)| / latticeNorm l.1 ^ 2 * (t - tau)
                + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l.1) * ‖rho tau l.1‖)
              * ‖A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hjt.le (streamSymbolA_pos P t k).le)]
    _ ≤ ENNReal.ofReal (2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma * C_W'
          * (Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0
                * jbr (t • latticeToEuclidean k - xi) ^ P.s)
              * jbr (t • latticeToEuclidean k - xi) ^ P.sigma)
          * reactionKer P t tau k l.1 (t • latticeToEuclidean k - xi)
          * ((jbr tau ^ P.b * streamSymbolA P tau l.1 * ‖rho tau l.1‖)
              * (symbolB P tau (k - l.1) (xi - tau • latticeToEuclidean l.1)
                  * ‖A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖))) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma * C_W')
          * ENNReal.ofReal (Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0
                * jbr (t • latticeToEuclidean k - xi) ^ P.s)
              * jbr (t • latticeToEuclidean k - xi) ^ P.sigma)
          * ENNReal.ofReal (reactionKer P t tau k l.1 (t • latticeToEuclidean k - xi))
          * (ENNReal.ofReal (jbr tau ^ P.b * streamSymbolA P tau l.1 * ‖rho tau l.1‖)
              * ENNReal.ofReal (symbolB P tau (k - l.1) (xi - tau • latticeToEuclidean l.1)
                  * ‖A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC1 hEw) hKer0),
          ENNReal.ofReal_mul (mul_nonneg hC1 hEw),
          ENNReal.ofReal_mul hC1, ENNReal.ofReal_mul hvar0]
    _ ≤ _ := by
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        exact le_Phisharp P A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)

end LandauDamping.Density
