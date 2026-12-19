/-
# Layer D.1 — the row supremum of the remainder kernel (`lem:P12-rem-row`)

Packet P12 (`IntakeTex/P12_density_reaction_kernel_pedantic.tex`), `sec:P12-remainder` D.1, item 22.

The source proves `eq:P12-rem-row` from the pointwise majorant `eq:P12-rowbase` by a template,
`eq:P12-rowtemplate`: on any `I ⊆ [0,t]`,

    ∑_{ℓ≠0} ∫_I Rem(t,τ,k,ℓ) dτ ≤ (sup_{τ∈I} ⟨t⟩^b⟨τ⟩^{-b}e^{-θ₀Δ⟨K⟩^s}) · W_* · S₁,

and then bounds the bracket on each of three time windows.  Here the three windows are collapsed
into a single **uniform** bound on `remPre` (`exists_remPre_bound`) — the three cases are exactly
the source's, but they are discharged inside one scalar lemma rather than by splitting the
`τ`-integral, which is legitimate because the row's `τ`-integral is closed by the drift window and
not by the gain.  The template then applies once, on the whole of `[0,∞)`.

The three cases, in `exists_remPre_bound`:

* `0 ≤ t ≤ 1` and `t > 1, τ ∈ [t/2,t]` — the two **near** windows, both `⟨t⟩ ≤ 2⟨τ⟩` with the gain
  discarded, jointly `Reaction/Remainder/Split.lean`'s `remPre_le_near`;
* `t > 1, τ ∈ [0,t/2)` — the **far** window, where the gain is spent: `timegap_far_of_t` gives
  `Δ ≥ c₂⟨t⟩^{-a}`, `⟨K⟩ ≥ ⟨t⟩` gives `θ₀Δ⟨K⟩^s ≥ θ₀c₂⟨t⟩^{s−a}`, and `s > a` makes
  `⟨t⟩^b e^{-θ₀c₂⟨t⟩^{s−a}}` bounded (`Echo.pow_mul_exp_neg_rpow_bounded`).  This is the source's
  `M₁`, and it is the **only** place `a < s` enters the row bound.

## The hypothesis ledger (`rem:P12-rem-ledger`)

`|ℓ| ≥ 1`: the window bound and `1/|ℓ| ≤ 1`.  `|k| ≥ 1`: `⟨K⟩ ≥ ⟨t⟩`.  `λ` nonincreasing: only
through `Δ ≥ 0`.  `λ_∞ > 0`: `lem:P12-driftsplit`, and only there.  `s ≤ 1`: the half-bracket
inequality, and the lattice tail.  **`s > a`: `M₁`, and nothing else — the sharper
`eq:P12-athreshold` is not used here**, which is why this file carries `has : P.a < P.s` and not
Echo's `P.a < (3s−1)/2`.  `b > 6`: not used beyond `b ≥ 0`.  `σ`, `ε`, `T`: not used at all.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Reaction.Remainder.Split

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## The three time cases, as one bound on `remPre` -/

/-- **`eq:P12-rowtemplate`'s bracket, bounded uniformly.**  There is a constant `M ≥ 0` with

`(⟨t⟩^b/⟨τ⟩^b)·e^{−θ₀Δ(t,τ)⟨k,kt⟩^s} ≤ M`  for all `0 ≤ τ ≤ t` and all `k ≠ 0`.

The three windows of `lem:P12-rem-row` are the three branches of this proof: the two near windows
give `2^b` (`remPre_le_near`), and the far window `t > 1, 2τ < t` gives the source's `M₁`.

`M` depends only on `(s, a, b, δ, λ_∞)` through `θ₀` and `c₂`; in particular it is independent of
`t`, `τ` and the mode `k`, which is what `eq:P12-rowtemplate` needs. -/
theorem exists_remPre_bound (P : LDParameters d) (has : P.a < P.s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t tau : ℝ, 0 ≤ tau → tau ≤ t → ∀ k : SchurTest.Lat d,
      remPre P t tau k ≤ M := by
  obtain ⟨M1, hM10, hM1⟩ := Echo.pow_mul_exp_neg_rpow_bounded
    (show (0 : ℝ) ≤ P.b by linarith [P.hb]) (show (0 : ℝ) < P.s - P.a by linarith)
    (mul_pos (thetazero_pos P.s) (remC2_pos P))
  have htwo : (0 : ℝ) ≤ (2 : ℝ) ^ P.b := Real.rpow_nonneg (by norm_num) _
  refine ⟨max ((2 : ℝ) ^ P.b) M1, le_trans htwo (le_max_left _ _), ?_⟩
  intro t tau h0 hle k
  by_cases hnear : t ≤ 1 ∨ t ≤ 2 * tau
  · exact le_trans (remPre_le_near P h0 hle hnear k) (le_max_left _ _)
  · obtain ⟨hn1, hn2⟩ := not_or.mp hnear
    have ht1 : (1 : ℝ) ≤ t := (not_le.mp hn1).le
    have ht2 : 2 * tau ≤ t := (not_le.mp hn2).le
    refine le_trans ?_ (le_max_right _ _)
    have hgap := timegap_far_of_t P ht1 h0 ht2
    have hK : jbr t ≤ mixedBracket k.val (Echo.modeVel t k) := by
      simpa only [Echo.modeVel] using CylinderFourier.jbr_le_mixedBracket_onLine t k.property
    have hKs : jbr t ^ P.s ≤ mixedBracket k.val (Echo.modeVel t k) ^ P.s :=
      Real.rpow_le_rpow (jbr_pos t).le hK (s_pos P).le
    have hexp : jbr t ^ (-P.a) * jbr t ^ P.s = jbr t ^ (P.s - P.a) := by
      rw [← Real.rpow_add (jbr_pos t)]
      congr 1
      ring
    have hmul : remC2 P * jbr t ^ (P.s - P.a)
        ≤ (lam P tau - lam P t) * mixedBracket k.val (Echo.modeVel t k) ^ P.s := by
      rw [← hexp, ← mul_assoc]
      exact mul_le_mul hgap hKs (Real.rpow_nonneg (jbr_pos t).le _) (gain_nonneg P h0 hle)
    have hth : 0 < thetazero P.s := thetazero_pos P.s
    have hgainbd : Real.exp (-(thetazero P.s * (lam P tau - lam P t))
          * mixedBracket k.val (Echo.modeVel t k) ^ P.s)
        ≤ Real.exp (-(thetazero P.s * remC2 P) * jbr t ^ (P.s - P.a)) := by
      refine Real.exp_le_exp.mpr ?_
      linarith [mul_le_mul_of_nonneg_left hmul hth.le]
    have hratio : jbr t ^ P.b / jbr tau ^ P.b ≤ jbr t ^ P.b :=
      div_le_self (Real.rpow_nonneg (jbr_pos t).le _) (one_le_jbr_rpow_b P tau)
    rw [remPre]
    exact le_trans
      (mul_le_mul hratio hgainbd (Real.exp_pos _).le (Real.rpow_nonneg (jbr_pos t).le _))
      (hM1 (jbr t) (one_le_jbr t))

/-! ## Item 22 — `lem:P12-rem-row` -/

/-- **`lem:P12-rem-row` (`eq:P12-rem-row`) — P12 item 22.**  A single constant `A ≥ 0` bounds the
Schur row mass of the remainder kernel uniformly in *every* real time `t` and every mode `k ≠ 0`:

`∑_{ℓ≠0} ∫_{[0,∞)} Rem(t,τ,k,ℓ) dτ ≤ A`.

**Proof, the source's `eq:P12-rowtemplate`.**  Start from `eq:P12-rowbase`
(`RemK_le_remPre_mul`): on the support, `Rem ≤ remPre·|ℓ|^{-1}·e^{−β_*|k−ℓ|^s}·e^{−β_*‖kt−ℓτ‖^s}`.
Bound `remPre` by the uniform `M` of `exists_remPre_bound` (the three time cases); integrate the
last factor over **all** of `ℝ` — enlarging the domain only increases a nonnegative integral — by
the drift window `CylinderFourier.exists_driftWindowConst`, which gives `W_*/|ℓ|`; absorb
`|ℓ|^{-1}·W_*/|ℓ| ≤ W_*` using `|ℓ| ≥ 1`; and sum the remaining Gevrey lattice tail over `ℓ` after
the reindexing `ℓ ↦ k−ℓ`, which is an injection into `ℤ^d`, giving `S₁ = echoLatConstD`.

At `t < 0` the mass is `0`: every `τ` in the integration domain `Set.Ici 0` fails the kernel's
guard `τ ≤ t`.  (Unlike `Echo.Sch`, `RemK` carries the `0 ≤ τ` guard in its own definition, so no
`SchC`-style wrapper is needed here; see `Reaction/Majorant.lean`'s header.)

The constant is existential: the source's `A_R = W_*S₁(2^{b/2}+2^b+M₁)` of `eq:P12-rem-row` is not
computed, only its existence and its uniformity in `(t,k)`. -/
theorem exists_rowBound_RemK (P : LDParameters d) (hd : 0 < d) (has : P.a < P.s) :
    ∃ A : ℝ, 0 ≤ A ∧ SchurTest.RowBound (RemK P P.s (cstar P.s) (thetazero P.s)) A := by
  obtain ⟨M, hM0, hM⟩ := exists_remPre_bound P has
  obtain ⟨W, hW0, hW⟩ :=
    CylinderFourier.exists_driftWindowConst (d := d) hd (betastar_pos P) (s_pos P)
  have hS0 : (0 : ℝ) ≤ Echo.echoLatConstD (d := d) (betastar P) P.s :=
    Echo.echoLatConstD_nonneg _ _
  -- The drift window, restated in the `Echo.modeVel` spelling the kernel uses.
  have hwin : ∀ (t : ℝ) (k l : SchurTest.Lat d),
      (∫⁻ tau : ℝ, ENNReal.ofReal
          (Real.exp (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s)))
        ≤ ENNReal.ofReal (W / latticeNorm l.val) := by
    intro t k l
    simpa only [Echo.modeVel] using hW k.val l.val l.property t
  refine ⟨M * W * Echo.echoLatConstD (d := d) (betastar P) P.s,
    mul_nonneg (mul_nonneg hM0 hW0) hS0, ?_⟩
  intro t k
  rcases le_or_gt 0 t with ht | ht
  swap
  · -- `t < 0`: the kernel vanishes on the whole integration domain `[0,∞)`.
    have hfib : ∀ l : SchurTest.Lat d,
        (∫⁻ tau in Set.Ici (0 : ℝ),
          SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l) = 0 := by
      intro l
      refine setLIntegral_eq_zero measurableSet_Ici (fun tau _ => ?_)
      exact kernelE_RemK_eq_zero P (fun h => absurd (le_trans h.1 h.2) (not_le.mpr ht)) k l
    have hzero : SchurTest.rowSum (RemK P P.s (cstar P.s) (thetazero P.s)) t k = 0 := by
      rw [SchurTest.rowSum]
      simp only [hfib, tsum_zero]
    rw [hzero]
    exact zero_le
  · -- `0 ≤ t`: the template, once, on the whole of `[0,∞)`.
    have hb : ∀ l : SchurTest.Lat d,
        (∫⁻ tau in Set.Ici (0 : ℝ),
            SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l)
          ≤ ENNReal.ofReal
              (M * W * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) := by
      intro l
      have hn1 : (1 : ℝ) ≤ latticeNorm l.val := one_le_latticeNorm l.property
      have hnpos : (0 : ℝ) < latticeNorm l.val := by linarith
      have hi0 : (0 : ℝ) ≤ (latticeNorm l.val)⁻¹ := inv_nonneg.mpr hnpos.le
      have hninv : (latticeNorm l.val)⁻¹ ≤ 1 := by
        have h := (div_le_one hnpos).mpr hn1
        rwa [one_div] at h
      have hCl0 : (0 : ℝ) ≤ M * (latticeNorm l.val)⁻¹
          * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s) :=
        mul_nonneg (mul_nonneg hM0 hi0) (Real.exp_pos _).le
      -- Pointwise: `eq:P12-rowbase` with `remPre ≤ M`, then the constant factored out.
      have hpt : ∀ tau ∈ Set.Ici (0 : ℝ),
          SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l
            ≤ ENNReal.ofReal (M * (latticeNorm l.val)⁻¹
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
              * ENNReal.ofReal
                  (Real.exp (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s)) := by
        intro tau htau
        have h0 : (0 : ℝ) ≤ tau := htau
        change ENNReal.ofReal (RemK P P.s (cstar P.s) (thetazero P.s) t tau k l) ≤ _
        rw [← ENNReal.ofReal_mul hCl0]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_or_gt tau t with hlet | hgt
        · have h1 := RemK_le_remPre_mul P h0 hlet k l
          have h2 := hM t tau h0 hlet k
          have hnn : (0 : ℝ) ≤ (latticeNorm l.val)⁻¹
              * (Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)
                * Real.exp (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s)) :=
            mul_nonneg hi0 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          refine le_trans (le_trans h1 (mul_le_mul_of_nonneg_right h2 hnn)) (le_of_eq ?_)
          ring
        · rw [RemK, if_neg (fun h => absurd h.2 (not_le.mpr hgt))]
          exact mul_nonneg hCl0 (Real.exp_pos _).le
      calc (∫⁻ tau in Set.Ici (0 : ℝ),
              SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l)
          ≤ ∫⁻ tau in Set.Ici (0 : ℝ),
              ENNReal.ofReal (M * (latticeNorm l.val)⁻¹
                  * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
                * ENNReal.ofReal (Real.exp
                    (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s)) :=
            lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ici).mpr
              (Filter.Eventually.of_forall hpt))
        _ = ENNReal.ofReal (M * (latticeNorm l.val)⁻¹
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
              * ∫⁻ tau in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp
                  (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (M * (latticeNorm l.val)⁻¹
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
              * ∫⁻ tau : ℝ, ENNReal.ofReal (Real.exp
                  (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s)) :=
            mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)
        _ ≤ ENNReal.ofReal (M * (latticeNorm l.val)⁻¹
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
              * ENNReal.ofReal (W / latticeNorm l.val) :=
            mul_le_mul' le_rfl (hwin t k l)
        _ = ENNReal.ofReal ((M * (latticeNorm l.val)⁻¹
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
              * (W / latticeNorm l.val)) := (ENNReal.ofReal_mul hCl0).symm
        _ ≤ ENNReal.ofReal
              (M * W * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hWn : (0 : ℝ) ≤ W * (latticeNorm l.val)⁻¹ := mul_nonneg hW0 hi0
            have hkey : (latticeNorm l.val)⁻¹ * (W / latticeNorm l.val) ≤ W := by
              rw [div_eq_mul_inv]
              calc (latticeNorm l.val)⁻¹ * (W * (latticeNorm l.val)⁻¹)
                  ≤ 1 * (W * (latticeNorm l.val)⁻¹) := mul_le_mul_of_nonneg_right hninv hWn
                _ = W * (latticeNorm l.val)⁻¹ := one_mul _
                _ ≤ W * 1 := mul_le_mul_of_nonneg_left hninv hW0
                _ = W := mul_one W
            have hME : (0 : ℝ) ≤ M
                * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s) :=
              mul_nonneg hM0 (Real.exp_pos _).le
            calc (M * (latticeNorm l.val)⁻¹
                    * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
                  * (W / latticeNorm l.val)
                = (M * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s))
                    * ((latticeNorm l.val)⁻¹ * (W / latticeNorm l.val)) := by ring
              _ ≤ (M * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) * W :=
                  mul_le_mul_of_nonneg_left hkey hME
              _ = M * W * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s) := by ring
    have hsum : Summable (fun l : SchurTest.Lat d =>
        M * W * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) :=
      (summable_exp_neg_latticeNorm_comp (betastar_pos P) (s_pos P) (s_le_one P)
        (injective_sub_right k.val)).mul_left (M * W)
    rw [SchurTest.rowSum]
    calc (∑' l : SchurTest.Lat d, ∫⁻ tau in Set.Ici (0 : ℝ),
            SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l)
        ≤ ∑' l : SchurTest.Lat d, ENNReal.ofReal
            (M * W * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) :=
          ENNReal.tsum_le_tsum hb
      _ = ENNReal.ofReal (∑' l : SchurTest.Lat d,
            M * W * Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun l => mul_nonneg (mul_nonneg hM0 hW0) (Real.exp_pos _).le) hsum).symm
      _ ≤ ENNReal.ofReal (M * W * Echo.echoLatConstD (d := d) (betastar P) P.s) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left
            (tsum_exp_neg_latticeNorm_comp_le (betastar_pos P) (s_pos P) (s_le_one P)
              (injective_sub_right k.val)) (mul_nonneg hM0 hW0)

end LandauDamping.Density
