import LandauDamping.Gevrey.Commutator.FieldComparison
import LandauDamping.Gevrey.Symbols
import LandauDamping.Base.FieldTrace.Defs

/-!
# Gevrey commutator -- the repository bridge (M004)

The abstract deliverables live in two different worlds: `Symbol`/`Core` on
`EuclideanSpace ℝ (Fin n)` for a generic `n`, and `FieldComparison` over abstract lattice symbols.
This module connects both to the repository's concrete objects, as **additive corollaries only** --
no abstract statement is altered and nothing is redefined.

Three bridges:

* **(a) the mixed embedding.** `(k, η) : LatticeVec d × EuclideanSpace ℝ (Fin d)` embeds into
  `EuclideanSpace ℝ (Fin (2*d))` by concatenation, and its norm realizes `mixedBracket`
  (`jbr_mixedEmbed`), hence its E-symbol realizes `symbolB` (`symbolBE_mixedEmbed`). The embedding
  is additive, which is what lets the commutator geometry transport.
* **(b) the `symbolB` commutator corollaries.** `Core`'s estimate instantiated at the P03
  commutator geometry `X = (k,η)`, `Y = (k−ℓ, η−tℓ)`, `Z = (ℓ, tℓ)` -- first as
  `lem:B-core` in repository terms, then in the **absorbed** form that is `lem:B-comm`.
* **(c) the field specialization.** `FieldComparison`'s abstract `Efield` at `ρ̂ = densityTrace`
  *is* the repository `fieldCoeff`, so B4 specializes to the concrete density trace.

## This is where `n = d` is imposed, and where the quarantine is consumed

`Symbol` and `Core` are generic in `n` with no lattice slot. **Bridge (a) is the point at which
`n = 2*d`** -- the embedding target is `EuclideanSpace ℝ (Fin (2*d))`, because a mixed frequency
carries `d` lattice coordinates and `d` velocity-frequency ones. Bridge (c) then imposes `n = d`
on the velocity side, inherited from `densityTrace`. Keeping both confined to this module is what
let the previous three carry no welding at all.

Bridge (c) is also the **only** place in Stage 4 that touches
`LandauDamping/Base/FieldTrace/Defs.lean`, the ε-regularizer chain quarantined in slice 1. Exactly
two declarations here use it -- `Efield_densityTrace_eq` and
`mixedBracket_onLine_mul_norm_fieldCoeff_le` -- which is what the recon predicted and what made
the deferral fork cheap to offer.

## Migration notes

* `X d` is `EuclideanSpace ℝ (Fin d)`; `etaFreqSq η` is `‖η‖ ^ 2`; `latticeFreqSq k` is
  `latticeNorm k ^ 2`; `latticeVecToX` is `latticeToEuclidean`.
* `norm_mixedEmbed_sq` therefore reads `‖embed (k,η)‖² = |k|² + ‖η‖²`, and its proof reindexes the
  `Fin (2*d)` sum through the equivalence and closes the two halves with `latticeNorm_sq` and the
  `EuclideanSpace` norm expansion rather than the source's two `*FreqSq` unfoldings.
* `jbr_mixedEmbed` needs one extra `add_assoc`-style step the source did not: the base's
  `mixedBracket` is `√(1 + |k|² + ‖η‖²)` with the sum left-associated, while the embedding supplies
  `1 + (|k|² + ‖η‖²)`.
* `MixedCoeffField` is the slice-1 spelling from `LandauDamping.Base.FieldTrace.Defs`, which
  collapsed the source's two duplicate names.

## Provenance

Migrated from `PDE/Asymptotics/LandauDamping/GevreyCommutator.lean` lines 705-960 at TestProject
tag `phase4-reference` -- the last of four pieces. All 12 declarations carried over under their own
names, in source order; statements verbatim modulo the re-typings above.
-/

namespace LandauDamping

open CylinderFourier PeriodicBox

variable {d : ℕ}

/-! ## (a) The mixed embedding -/

/-- **M004(a) coordinate reindexing.** `Fin d ⊕ Fin d ≃ Fin (2*d)`, the left summand going to the
lattice slot and the right to the velocity-frequency slot. -/
def mixedEmbedEquiv (d : ℕ) : (Fin d ⊕ Fin d) ≃ Fin (2 * d) :=
  finSumFinEquiv.trans (finCongr (two_mul d).symm)

/-- **M004(a) embedding.** The mixed frequency `(k, η)` as a vector in
`EuclideanSpace ℝ (Fin (2*d))`, concatenating the real-cast lattice part and the velocity-frequency
part.

**This is where `n = 2*d` enters the development.** Everything in `Symbol`/`Core` is generic in `n`;
the mixed frequency is what fixes it, carrying `d` lattice coordinates and `d` velocity ones. -/
noncomputable def mixedEmbed (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (2 * d)) :=
  WithLp.toLp 2 (fun i : Fin (2 * d) =>
    Sum.elim (fun j : Fin d => (k j : ℝ)) (fun j : Fin d => η j) ((mixedEmbedEquiv d).symm i))

theorem mixedEmbed_apply (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (i : Fin (2 * d)) :
    mixedEmbed k η i
      = Sum.elim (fun j : Fin d => (k j : ℝ)) (fun j : Fin d => η j)
          ((mixedEmbedEquiv d).symm i) :=
  rfl

theorem mixedEmbed_ofLp (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (i : Fin (2 * d)) :
    (mixedEmbed k η).ofLp i
      = Sum.elim (fun j : Fin d => (k j : ℝ)) (fun j : Fin d => η j)
          ((mixedEmbedEquiv d).symm i) :=
  rfl

/-- **M004(a) norm identity.** `‖embed (k,η)‖² = |k|² + ‖η‖²`.

`EuclideanSpace.norm_eq` reduces to `∑ i, ‖embed i‖²`; each coordinate is real so `‖·‖² = (·)²`;
reindexing the `Fin (2*d)` sum through `mixedEmbedEquiv` splits it via `Sum.elim` into the lattice
sum (`latticeNorm_sq`) and the velocity-frequency sum (the `EuclideanSpace` norm expansion).

Regime: every `k` and `η`, no hypotheses. -/
theorem norm_mixedEmbed_sq (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖mixedEmbed k η‖ ^ 2 = latticeNorm k ^ 2 + ‖η‖ ^ 2 := by
  have hη : ‖η‖ ^ 2 = ∑ j : Fin d, (η j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have h : ∀ i : Fin (2 * d), ‖mixedEmbed k η i‖ ^ 2
      = (Sum.elim (fun j : Fin d => (k j : ℝ)) (fun j : Fin d => η j)
          ((mixedEmbedEquiv d).symm i)) ^ 2 := by
    intro i; rw [mixedEmbed_apply, Real.norm_eq_abs, sq_abs]
  simp_rw [h]
  rw [Equiv.sum_comp (mixedEmbedEquiv d).symm
        (fun x => (Sum.elim (fun j : Fin d => (k j : ℝ)) (fun j : Fin d => η j) x) ^ 2),
      Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [latticeNorm_sq, hη]

/-- **M004(a) additivity.** `embed (k₁+k₂, η₁+η₂) = embed (k₁,η₁) + embed (k₂,η₂)`.

This is what makes the commutator geometry transport: the estimate in `Core` is stated for
`X = Y + Z`, and additivity is how a lattice-side decomposition becomes one. -/
theorem mixedEmbed_add (k₁ k₂ : LatticeVec d) (η₁ η₂ : EuclideanSpace ℝ (Fin d)) :
    mixedEmbed (k₁ + k₂) (η₁ + η₂) = mixedEmbed k₁ η₁ + mixedEmbed k₂ η₂ := by
  ext i
  rcases h : (mixedEmbedEquiv d).symm i with a | b <;>
    simp only [mixedEmbed_ofLp, PiLp.add_apply, h, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      Int.cast_add]

/-- **M004(a) bracket bridge.** `jbr (embed k η) = mixedBracket k η` -- the generic `L²` Japanese
bracket on the embedded pair *is* the repository mixed bracket.

The extra step over the source: the base's `mixedBracket` is `√(1 + |k|² + ‖η‖²)` with the sum
left-associated, while `norm_mixedEmbed_sq` supplies `1 + (|k|² + ‖η‖²)`. -/
theorem jbr_mixedEmbed (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    jbr (mixedEmbed k η) = mixedBracket k η := by
  simp only [jbr, mixedBracket, norm_mixedEmbed_sq]
  congr 1
  ring

/-- **M004(a) symbol bridge.** `symbolBE (lam P t) P.s P.sigma (embed k η) = symbolB P t k η`.

This is the primary handle by which the repository reads `Core`'s estimate: unfold `symbolBE`,
rewrite the bracket bridge, and match `symbolB_eq`'s closed form. -/
theorem symbolBE_mixedEmbed (P : LDParameters d) (t : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    symbolBE (lam P t) P.s P.sigma (mixedEmbed k η) = symbolB P t k η := by
  simp only [symbolBE, jbr_mixedEmbed]
  rw [symbolB_eq]

/-! ## (b) The `symbolB` commutator corollaries -/

/-- **M004(b) `lem:B-core` in repository terms.** `Core`'s estimate transported to `symbolB` at the
commutator geometry `X = (k,η)`, `Y = (k−ℓ, η−t·ℓ)`, `Z = (ℓ, t·ℓ)`, the phase shift using the
on-line convention `t • latticeToEuclidean ℓ`.

Every factor is phrased with `mixedBracket` and `symbolB` through the (a) bridges, and **no new
constant appears**: `C_{s,σ} = profileDerivConst P.s P.sigma`, `c₀ = P.s·8^{P.s−1}`.

Regime: the support hypothesis `⟨Z⟩ ≤ (1/8)⟨Y⟩`; the parameter side-conditions `0 ≤ λ(t)`,
`0 < s < 1`, `0 ≤ σ` are **derived** from the `LDParameters` hierarchy rather than assumed --
`0 < s` from `hs_lo`, `s < 1` from `hs`/`hsstar`, `0 ≤ σ` from `hsigma`/`hb`/`hd`, and
`0 ≤ λ(t)` from the radius's definition with `hlam2`/`hlam2inf`/`hdelta`. -/
theorem abs_symbolB_sub_commutator_le (P : LDParameters d) (t : ℝ)
    (k ℓ : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (hZ : mixedBracket ℓ (t • latticeToEuclidean ℓ)
        ≤ (1 / 8) * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)) :
    |symbolB P t k η - symbolB P t (k - ℓ) (η - t • latticeToEuclidean ℓ)|
      ≤ profileDerivConst P.s P.sigma * mixedBracket ℓ (t • latticeToEuclidean ℓ)
          * (lam P t / mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (1 - P.s)
             + 1 / mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ))
          * Real.exp ((P.s * (8 : ℝ) ^ (P.s - 1)) * lam P t
              * mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ P.s)
          * symbolB P t (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  have hs0 : 0 < P.s := by linarith [P.hs_lo]
  have hs1 : P.s < 1 := lt_of_lt_of_le P.hs P.hsstar
  have hσ : 0 ≤ P.sigma := by
    have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast P.hd
    linarith [P.hsigma, P.hb, hd]
  have hlam0 : 0 ≤ lam P t := (lam_pos P t).le
  have hX : mixedEmbed k η
      = mixedEmbed (k - ℓ) (η - t • latticeToEuclidean ℓ)
        + mixedEmbed ℓ (t • latticeToEuclidean ℓ) := by
    rw [← mixedEmbed_add]
    congr 1 <;> abel
  have hZbr : jbr (mixedEmbed ℓ (t • latticeToEuclidean ℓ))
      ≤ (1 / 8) * jbr (mixedEmbed (k - ℓ) (η - t • latticeToEuclidean ℓ)) := by
    rw [jbr_mixedEmbed, jbr_mixedEmbed]; exact hZ
  have hcore := symbolBE_commutator_core (lam P t) P.s P.sigma
    (mixedEmbed (k - ℓ) (η - t • latticeToEuclidean ℓ))
    (mixedEmbed ℓ (t • latticeToEuclidean ℓ))
    (mixedEmbed k η) hlam0 hs0 hs1 hσ hX hZbr
  simp only [symbolBE_mixedEmbed, jbr_mixedEmbed] at hcore
  exact hcore

/-- **M004(b) the absorbed form -- this is `lem:B-comm`.** For a fixed rate `c ∈ (c₀, 1)` with
`c₀ = s·8^{s−1}`, the `⟨Z⟩` prefactor of the core estimate is absorbed into the exponential, at the
cost of raising the exponent constant from `c₀` to `c` and of a finite constant `C_β`:

`|B(t;k,η) − B(t;Y)| ≤ C_{s,σ}·C_β·(λ/⟨Y⟩^{1−s} + 1/⟨Y⟩)·exp(cλ⟨Z⟩ˢ)·B(t;Y)`.

Route: the only change from the core estimate is the trailing factor. Since `⟨Z⟩ ≥ 1`, the base's
`self_le_const_mul_exp_rpow` gives `⟨Z⟩ ≤ C_β·exp(β⟨Z⟩ˢ)` for `β = (c−c₀)·λ_∞ > 0`; the
`λ_∞`-dependence is threaded honestly through `lamInf_lt_lam` (`λ_∞ ≤ λ(t)`), upgrading
`β⟨Z⟩ˢ` to `(c−c₀)λ(t)⟨Z⟩ˢ`, and the split `cλ(t) = (c−c₀)λ(t) + c₀λ(t)` closes it.

Regime: the same support hypothesis, plus `c₀ < c < 1`. **The result is `λ_∞`-dependent** -- `C_β`
is existentially quantified and depends on `(c, s, λ_∞)`, which is exactly the packet's grading of
this statement as the weaker, constant-hiding form. `c < 1` is the source-required subcritical
regime, keeping the absorbed rate below the free `λ`-growth. -/
theorem abs_symbolB_sub_commutator_absorbed_le (P : LDParameters d) (t : ℝ)
    (k ℓ : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) {c : ℝ}
    (hc0 : P.s * (8 : ℝ) ^ (P.s - 1) < c) (hc1 : c < 1)
    (hZ : mixedBracket ℓ (t • latticeToEuclidean ℓ)
        ≤ (1 / 8) * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)) :
    ∃ Cβ : ℝ, 0 < Cβ ∧
      |symbolB P t k η - symbolB P t (k - ℓ) (η - t • latticeToEuclidean ℓ)|
        ≤ profileDerivConst P.s P.sigma * Cβ
            * (lam P t / mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (1 - P.s)
               + 1 / mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ))
            * Real.exp (c * lam P t * mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ P.s)
            * symbolB P t (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  have hs0 : 0 < P.s := by linarith [P.hs_lo]
  have hσ : 0 ≤ P.sigma := by
    have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast P.hd
    linarith [P.hsigma, P.hb, hd]
  have hlamInf_pos : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hlam0 : 0 ≤ lam P t := (lt_trans hlamInf_pos (lamInf_lt_lam P t)).le
  have hlamInf_le : P.lamInf ≤ lam P t := (lamInf_lt_lam P t).le
  have hA : 0 ≤ profileDerivConst P.s P.sigma := by
    unfold profileDerivConst
    have hmax : (0 : ℝ) ≤ max P.s (P.sigma + 1) :=
      le_trans (by linarith) (le_max_right P.s (P.sigma + 1))
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) hmax
  have hZ1 : 1 ≤ mixedBracket ℓ (t • latticeToEuclidean ℓ) := one_le_mixedBracket_onLine t ℓ
  have hYpos : 0 < mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) :=
    mixedBracket_pos (k - ℓ) (η - t • latticeToEuclidean ℓ)
  have hBpos : 0 < symbolB P t (k - ℓ) (η - t • latticeToEuclidean ℓ) :=
    symbolB_pos P t (k - ℓ) (η - t • latticeToEuclidean ℓ)
  -- The core commutator bound.
  have hcore := abs_symbolB_sub_commutator_le P t k ℓ η hZ
  -- Abbreviate the long repeated subterms.
  set Y := mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) with hYset
  set Z := mixedBracket ℓ (t • latticeToEuclidean ℓ) with hZset
  set L := lam P t with hLset
  set A := profileDerivConst P.s P.sigma with hAset
  set poly := L / Y ^ (1 - P.s) + 1 / Y with hpolyset
  set B := symbolB P t (k - ℓ) (η - t • latticeToEuclidean ℓ) with hBset
  -- The scalar absorption constant, for `β = (c − c₀)·λ_∞`.
  obtain ⟨Cβ, hCβpos, hCβ⟩ :=
    GevreyScalarInequalities.self_le_const_mul_exp_rpow
      (mul_pos (show (0 : ℝ) < c - P.s * (8 : ℝ) ^ (P.s - 1) by linarith) hlamInf_pos) hs0
  refine ⟨Cβ, hCβpos, le_trans hcore ?_⟩
  have hZs : 0 ≤ Z ^ P.s := Real.rpow_nonneg (by linarith) _
  -- The load-bearing scalar absorption of the `⟨Z⟩` prefactor into the exponential.
  have key : Z * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * L * Z ^ P.s)
      ≤ Cβ * Real.exp (c * L * Z ^ P.s) := by
    have hstep : Z ≤ Cβ * Real.exp ((c - P.s * (8 : ℝ) ^ (P.s - 1)) * P.lamInf * Z ^ P.s) :=
      hCβ Z hZ1
    calc Z * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * L * Z ^ P.s)
        ≤ (Cβ * Real.exp ((c - P.s * (8 : ℝ) ^ (P.s - 1)) * P.lamInf * Z ^ P.s))
            * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * L * Z ^ P.s) :=
          mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
      _ = Cβ * Real.exp ((c - P.s * (8 : ℝ) ^ (P.s - 1)) * P.lamInf * Z ^ P.s
              + P.s * (8 : ℝ) ^ (P.s - 1) * L * Z ^ P.s) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ Cβ * Real.exp (c * L * Z ^ P.s) := by
          apply mul_le_mul_of_nonneg_left _ hCβpos.le
          apply Real.exp_le_exp.mpr
          have hmono : (c - P.s * (8 : ℝ) ^ (P.s - 1)) * P.lamInf * Z ^ P.s
              ≤ (c - P.s * (8 : ℝ) ^ (P.s - 1)) * L * Z ^ P.s :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlamInf_le (by linarith)) hZs
          have hid : c * L * Z ^ P.s
              = (c - P.s * (8 : ℝ) ^ (P.s - 1)) * L * Z ^ P.s
                + P.s * (8 : ℝ) ^ (P.s - 1) * L * Z ^ P.s := by ring
          rw [hid]; linarith [hmono]
  -- Nonnegativity of the untouched product.
  have hpoly_nn : 0 ≤ poly := by
    rw [hpolyset]
    exact add_nonneg (div_nonneg hlam0 (Real.rpow_nonneg hYpos.le _))
      (one_div_nonneg.mpr hYpos.le)
  have hABpoly : 0 ≤ A * poly * B := mul_nonneg (mul_nonneg hA hpoly_nn) hBpos.le
  -- Fold `key` back through the untouched factors.
  calc A * Z * poly * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * L * Z ^ P.s) * B
      = (A * poly * B) * (Z * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * L * Z ^ P.s)) := by ring
    _ ≤ (A * poly * B) * (Cβ * Real.exp (c * L * Z ^ P.s)) :=
        mul_le_mul_of_nonneg_left key hABpoly
    _ = A * Cβ * poly * Real.exp (c * L * Z ^ P.s) * B := by ring

/-! ## (c) The field specialization -- the only consumer of the slice-1 quarantine -/

/-- **M004(c) field bridge.** At `ρ̂ = densityTrace ε a t` the abstract field vector *is* the
repository field Fourier coefficient: `Efield W (densityTrace ε a t) k = fieldCoeff ε W a t k`,
realized in `EuclideanSpace ℂ (Fin d)`. Definitional -- `rfl`.

That this is `rfl` is the payoff of `FieldComparison`'s abstract `ρ̂`: the two objects were written
to coincide, so the bridge costs nothing. -/
theorem Efield_densityTrace_eq (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : FieldTrace.MixedCoeffField d d) (t : ℝ) (k : LatticeVec d) :
    Efield W (FieldTrace.densityTrace ε a t) k
      = WithLp.toLp 2 (FieldTrace.fieldCoeff ε W a t k) :=
  rfl

/-- **M004(c) the `fieldCoeff`-specialized B4 corollary.** B4 at the repository density trace: under
`(H_W)` on `Ŵ`, for `t ≥ 0` and `k ≠ 0`,

`⟨k,kt⟩·‖Ê_ε(t,k)‖ ≤ √2·C_W·⟨t⟩·‖ρ̂_ε(t,k)‖`.

A one-line specialization of `mixedBracket_onLine_mul_norm_Efield_le` -- no new mathematics, which
is the point of the firewall: the abstract estimate never needed the ε-regularizer.

Regime: as the abstract form. Note the bound is on the field *coefficient*, and says nothing about
the field itself -- `FieldTrace.field` is deliberately not migrated. -/
theorem mixedBracket_onLine_mul_norm_fieldCoeff_le (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : FieldTrace.MixedCoeffField d d) {C_W : ℝ}
    (hHW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * (latticeNorm k ^ 2)⁻¹)
    {t : ℝ} (ht : 0 ≤ t) {k : LatticeVec d} (hk : k ≠ 0) :
    mixedBracket k (t • latticeToEuclidean k) * ‖Efield W (FieldTrace.densityTrace ε a t) k‖
      ≤ Real.sqrt 2 * C_W * jbr (t : ℝ) * ‖FieldTrace.densityTrace ε a t k‖ :=
  mixedBracket_onLine_mul_norm_Efield_le W (FieldTrace.densityTrace ε a t) hHW ht hk

end LandauDamping
