import Mathlib
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.SigmaDeriv
import LandauDamping.Gevrey.Nonlinear.Regions

/-!
# P08 slice 3b — `eq:P08-symbol-pays`: one `η`-derivative of `σ_ε` pays for all of `𝒟ₜ`

The single P08-owned consequence of `lem:P08-sigma-deriv`. The symbol bound itself is
`GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le` in
`Base/FieldTrace/FiberSobolev/SymbolDeriv/SigmaDeriv.lean`, where it belongs: it is a statement
about `FieldTrace.sepsSymbol`, an object the P04 field-trace layer owns. What is stated **here** is
the one place where the gain is cashed against a P08 object, namely the profile-derivative loss
`|η − t·k| ≤ jbr t · ⟨k,η⟩` of `lem:P08-Dt`, whose `jbr` is an `LDParameters`-free but
Landau-damping-specific quantity of `LandauDamping/Parameters.lean` and whose bound is
`Nonlinear/Regions.lean`'s.

    |∂^β_η σ_ε(k,η)| · |η − t·k| ≤ Σ^{(|β|)} ⟨t⟩       (|β| ≥ 1)

**This is the whole reason the velocity-weight mismatch terms of P08 are harmless**: the single
bracket gained from *one* `η`-derivative of `σ_ε` pays for the *entire* loss of `𝒟ₜ`, at the price
of one `⟨t⟩` and with **no `ε`**. The residue is `⟨X⟩^{1−|β|} ≤ 1`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-symbol-pays`, consuming
`eq:P08-sigma-deriv` and `lem:P08-Dt`.
-/

namespace LandauDamping.Nonlinear

open CylinderFourier CoordSobolev FieldTrace GaussianSymbol

variable {d : ℕ}

/-- **`eq:P08-symbol-pays`.**

    |∂^β_η σ_ε(k,η)| · |η − t·k| ≤ Σ^{(|β|)} ⟨t⟩       (|β| ≥ 1)

**This is the whole reason the velocity-weight mismatch terms of P08 are harmless**: the single
bracket gained from *one* `η`-derivative of `σ_ε` pays for the *entire* loss of the profile
derivative `𝒟ₜ`, at the price of one `⟨t⟩` and with **no `ε`**. The two inputs are
`eq:P08-sigma-deriv` (gain `⟨X⟩^{−|β|}`) and `lem:P08-Dt` (loss `|η−tk| ≤ ⟨t⟩⟨X⟩`), and the residue
is `⟨X⟩^{1−|β|} ≤ 1`.

`hβ : β ≠ 0` is **not decoration**: at `β = 0` the left-hand side grows like `⟨k,η⟩` while the right
is constant in `(k,η)`, so the statement is false there. It is exactly the hypothesis
`⟨X⟩^{1−|β|} ≤ 1` needs. -/
theorem abs_euclidCoordDerivFamily_sepsSymbol_mul_norm_sub_smul_le (β : Fin d → ℕ) (hβ : β ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    |euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
        * ‖η - t • latticeToEuclidean k‖
      ≤ SigmaConst d (∑ j, β j) * jbr t := by
  set n : ℕ := ∑ j, β j with hn
  set R : ℝ := mixedBracket k η with hR
  have hR1 : 1 ≤ R := one_le_mixedBracket k η
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  -- `β ≠ 0` forces `|β| ≥ 1`
  have hn1 : 1 ≤ n := by
    rcases Function.ne_iff.mp hβ with ⟨j, hj⟩
    have hj1 : 1 ≤ β j := Nat.one_le_iff_ne_zero.mpr (by simpa using hj)
    calc 1 ≤ β j := hj1
      _ ≤ ∑ i, β i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  -- the residual power `R^{1-n} ≤ 1`
  have hres : R ^ (-(n : ℝ)) * R ≤ 1 := by
    have hsum : R ^ (1 - (n : ℝ)) = R ^ (-(n : ℝ)) * R := by
      have h1 : R ^ (1 - (n : ℝ)) = R ^ (-(n : ℝ)) * R ^ (1 : ℝ) := by
        rw [← Real.rpow_add hR0]
        congr 1
        ring
      rw [h1, Real.rpow_one]
    have hle : (1 : ℝ) - (n : ℝ) ≤ 0 := by
      have hcast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    rw [← hsum]
    exact Real.rpow_le_one_of_one_le_of_nonpos hR1 hle
  have hSig : (0 : ℝ) ≤ SigmaConst d n := SigmaConst_nonneg d n
  have hrp0 : (0 : ℝ) ≤ R ^ (-(n : ℝ)) := Real.rpow_nonneg hR0.le _
  have hjbr : (0 : ℝ) ≤ jbr t := (jbr_pos t).le
  have hnorm : ‖η - t • latticeToEuclidean k‖ ≤ jbr t * R :=
    norm_sub_smul_le_jbr_mul_mixedBracket t k η
  have hsym : |euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
      ≤ SigmaConst d n * R ^ (-(n : ℝ)) :=
    abs_euclidCoordDerivFamily_sepsSymbol_le β hε k η
  have hsym0 : (0 : ℝ)
      ≤ |euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η| :=
    abs_nonneg _
  calc |euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
        * ‖η - t • latticeToEuclidean k‖
      ≤ (SigmaConst d n * R ^ (-(n : ℝ))) * (jbr t * R) := by
        exact mul_le_mul hsym hnorm (norm_nonneg _) (mul_nonneg hSig hrp0)
    _ = SigmaConst d n * jbr t * (R ^ (-(n : ℝ)) * R) := by ring
    _ ≤ SigmaConst d n * jbr t * 1 :=
        mul_le_mul_of_nonneg_left hres (mul_nonneg hSig hjbr)
    _ = SigmaConst d n * jbr t := mul_one _

end LandauDamping.Nonlinear
