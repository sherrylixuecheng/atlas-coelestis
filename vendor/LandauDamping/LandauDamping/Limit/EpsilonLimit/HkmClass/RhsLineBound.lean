import LandauDamping.Limit.EpsilonLimit.HkmClass.RhsLineDeriv

/-!
# R9 — a crude sup bound on `eq:unreg-profile`'s right-hand side at a retained moment

`HkmClass/EquationDeriv.lean` commutes `∂_t` with `∂_{η_i}` by a **second-order Taylor estimate**
in the velocity frequency, and the only analytic input that estimate needs is a bound on the
right-hand side two moments higher, uniform over the horizon and over a bounded set of velocity
frequencies.

This module supplies it, and deliberately supplies the *crude* bound rather than a Gevrey one.
`JointRegularity/RhsDecay.lean` already proves the sharp `e^{−λ′⟨k,η⟩^s}` estimate at `α = 0`, but
the sharp estimate costs the shear-split bookkeeping twice over and is generalized to a nonzero
moment only at real expense — while the Taylor step needs no decay at all, only finiteness on a
compact set.  The two inputs are exactly the two majorants `HkmClass/RhsLineDeriv.lean` already
asks for: the field's `ℓ¹` mass and a sup bound on the retained moments.

## What is *not* claimed

Nothing uniform in `k`: the bound below grows with `‖η − t·k‖`, and the consumer fixes `k` before
using it.  Nothing about decay: this is a boundedness statement, and it is stated separately from
`RhsDecay.lean`'s so that the two are not mistaken for one another.

Interval and regime: every real time `t`, every lattice mode, every velocity frequency, every
retained index `β` with `|β| ≤ N`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox Set

noncomputable section

variable {d : ℕ}

/-! ## The background multiplier, bounded from a sup bound on the equilibrium moments -/

/-- `‖(∇_v f̂⁰)_β,j(0, ζ)‖ ≤ (‖ζ‖ + |β|)·C_{f⁰}` from a sup bound on the two retained equilibrium
moments the bracket reads. -/
theorem norm_gradVCoeff_le_of_sup {N : ℕ} {Cf0 : ℝ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0bd : ∀ γ : Fin d → ℕ, (∑ x, γ x) ≤ N →
      ∀ ζ : EuclideanSpace ℝ (Fin d), ‖f0 γ 0 ζ‖ ≤ Cf0)
    {β : Fin d → ℕ} (hβ : (∑ x, β x) ≤ N) (j : Fin d) (ζ : EuclideanSpace ℝ (Fin d)) :
    ‖gradVCoeff f0 β j 0 ζ‖ ≤ (‖ζ‖ + ((∑ x, β x : ℕ) : ℝ)) * Cf0 := by
  classical
  have hCf0 : (0 : ℝ) ≤ Cf0 := le_trans (norm_nonneg _) (hf0bd 0 (by simp) 0)
  have hsub : (∑ x, (β - Pi.single j 1 : Fin d → ℕ) x) ≤ N :=
    le_trans (Finset.sum_le_sum fun x _ => Nat.sub_le _ _) hβ
  have hcoord : |(ζ j : ℝ)| ≤ ‖ζ‖ := abs_coord_le_norm ζ j
  have hcoef : ((β j : ℕ) : ℝ) ≤ ((∑ x, β x : ℕ) : ℝ) :=
    Nat.cast_le.mpr (multiIndex_apply_le_sum β j)
  rw [gradVCoeff_apply]
  refine le_trans (norm_add_le _ _) ?_
  have h1 : ‖Complex.I * ((ζ j : ℝ) : ℂ) * f0 β 0 ζ‖ ≤ ‖ζ‖ * Cf0 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hcoord (hf0bd β hβ ζ) (norm_nonneg _) (norm_nonneg _)
  have h2 : ‖((β j : ℕ) : ℂ) * f0 (β - Pi.single j 1) 0 ζ‖ ≤ ((∑ x, β x : ℕ) : ℝ) * Cf0 := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul hcoef (hf0bd _ hsub ζ) (norm_nonneg _) (Nat.cast_nonneg _)
  have hexpand : (‖ζ‖ + ((∑ x, β x : ℕ) : ℝ)) * Cf0
      = ‖ζ‖ * Cf0 + ((∑ x, β x : ℕ) : ℝ) * Cf0 := by ring
  rw [hexpand]
  linarith

/-! ## The right-hand side -/

/-- **The crude sup bound on `eq:unreg-profile`'s right-hand side at a retained moment.**

    ‖R[f⁰, a]_β(k, η)‖ ≤ K·((‖η − t·k‖ + |β|)·C_{f⁰} + (‖η − t·k‖ + |β|)·C_a) ,

with `K` the field's `ℓ¹` mass on the lattice, `C_a` a sup bound on the retained moments and
`C_{f⁰}` a sup bound on the retained equilibrium moments.

The background term costs only one `ℓ`-slot (the homogeneous collapse leaves `ℓ = k`), which is why
both summands carry the same `K`. -/
theorem norm_unregProfileRhs_le_of_sup {N : ℕ} {t CA Cf0 Ksum : ℝ} {W : LatticeVec d → ℂ}
    {f0 A : (Fin d → ℕ) → MixedCoeffField d d}
    (hEsum : Summable fun l : LatticeVec d =>
      ∑ j : Fin d, ‖bareFieldCoeff W (A 0) t l j‖)
    (hKsum : (∑' l : LatticeVec d, ∑ j : Fin d, ‖bareFieldCoeff W (A 0) t l j‖) ≤ Ksum)
    (hCA : 0 ≤ CA)
    (hAbd : ∀ γ : Fin d → ℕ, (∑ x, γ x) ≤ N → ∀ (m : LatticeVec d)
      (ζ : EuclideanSpace ℝ (Fin d)), ‖A γ m ζ‖ ≤ CA)
    (hf0hom : ∀ (γ : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ ζ : EuclideanSpace ℝ (Fin d), f0 γ m ζ = 0)
    (hf0bd : ∀ γ : Fin d → ℕ, (∑ x, γ x) ≤ N →
      ∀ ζ : EuclideanSpace ℝ (Fin d), ‖f0 γ 0 ζ‖ ≤ Cf0)
    {β : Fin d → ℕ} (hβ : (∑ x, β x) ≤ N) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖unregProfileRhs W f0 t A β k η‖
      ≤ Ksum * ((‖η - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
              + ((∑ x, β x : ℕ) : ℝ)) * Cf0
            + (‖η - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
              + ((∑ x, β x : ℕ) : ℝ)) * CA) := by
  classical
  set E : LatticeVec d → Fin d → ℂ := bareFieldCoeff W (A 0) t with hE
  set Lk : EuclideanSpace ℝ (Fin d) := latticeToEuclidean k with hLk
  set Bs : ℝ := ‖η - t • Lk‖ + ((∑ x, β x : ℕ) : ℝ) with hBs
  have hCf0 : (0 : ℝ) ≤ Cf0 := le_trans (norm_nonneg _) (hf0bd 0 (by simp) 0)
  have hBs0 : (0 : ℝ) ≤ Bs := by
    rw [hBs]
    have h1 : (0 : ℝ) ≤ ‖η - t • Lk‖ := norm_nonneg _
    have h2 : (0 : ℝ) ≤ ((∑ x, β x : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hKnonneg : (0 : ℝ) ≤ Ksum :=
    le_trans (tsum_nonneg fun l => Finset.sum_nonneg fun j _ => norm_nonneg _) hKsum
  -- the background term
  have hbgcollapse : shearDot t E (gradVCoeff f0 β) k η
      = ∑ j : Fin d, E k j * gradVCoeff f0 β j 0 (η - t • Lk) := by
    simpa only [hLk] using shearDot_gradVCoeff_of_homogeneous hf0hom t E β k η
  have hEk : (∑ j : Fin d, ‖E k j‖) ≤ Ksum := by
    refine le_trans ?_ hKsum
    have hpart := hEsum.sum_le_tsum {k}
      (fun l' _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
    simpa using hpart
  have hbg : ‖shearDot t E (gradVCoeff f0 β) k η‖ ≤ Ksum * (Bs * Cf0) := by
    rw [hbgcollapse]
    have hterm : ∀ j : Fin d, ‖E k j * gradVCoeff f0 β j 0 (η - t • Lk)‖
        ≤ ‖E k j‖ * (Bs * Cf0) := by
      intro j
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact norm_gradVCoeff_le_of_sup hf0bd hβ j (η - t • Lk)
    calc ‖∑ j : Fin d, E k j * gradVCoeff f0 β j 0 (η - t • Lk)‖
        ≤ ∑ j : Fin d, ‖E k j * gradVCoeff f0 β j 0 (η - t • Lk)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖E k j‖ * (Bs * Cf0) := Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin d, ‖E k j‖) * (Bs * Cf0) := by rw [Finset.sum_mul]
      _ ≤ Ksum * (Bs * Cf0) :=
          mul_le_mul_of_nonneg_right hEk (mul_nonneg hBs0 hCf0)
  -- the quadratic term
  have hqbd : ∀ l : LatticeVec d, ‖shearTerm t E (dtMoment t A β) k η l‖
      ≤ (∑ j : Fin d, ‖E l j‖) * (Bs * CA) := by
    intro l
    simpa only [hBs, hLk] using norm_shearTerm_dtMoment_le hAbd hCA hβ k l η
  have hqsummable : Summable fun l : LatticeVec d => ‖shearTerm t E (dtMoment t A β) k η l‖ :=
    Summable.of_nonneg_of_le (fun l => norm_nonneg _) hqbd (hEsum.mul_right _)
  have hquad : ‖shearDot t E (dtMoment t A β) k η‖ ≤ Ksum * (Bs * CA) := by
    have h1 : ‖shearDot t E (dtMoment t A β) k η‖
        ≤ ∑' l : LatticeVec d, ‖shearTerm t E (dtMoment t A β) k η l‖ := by
      rw [shearDot_eq_tsum_shearTerm]
      exact norm_tsum_le_tsum_norm hqsummable
    have h2 : (∑' l : LatticeVec d, ‖shearTerm t E (dtMoment t A β) k η l‖)
        ≤ ∑' l : LatticeVec d, (∑ j : Fin d, ‖E l j‖) * (Bs * CA) :=
      hqsummable.tsum_le_tsum hqbd (hEsum.mul_right _)
    have h3 : (∑' l : LatticeVec d, (∑ j : Fin d, ‖E l j‖) * (Bs * CA))
        = (∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖) * (Bs * CA) := by
      rw [tsum_mul_right]
    have h4 : (∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖) * (Bs * CA) ≤ Ksum * (Bs * CA) :=
      mul_le_mul_of_nonneg_right hKsum (mul_nonneg hBs0 hCA)
    rw [h3] at h2
    linarith
  -- assemble
  have hsplit : unregProfileRhs W f0 t A β k η
      = -(shearDot t E (gradVCoeff f0 β) k η) - shearDot t E (dtMoment t A β) k η := by
    rw [unregProfileRhs_apply, unregQuad, ← hE]
  rw [hsplit]
  calc ‖-(shearDot t E (gradVCoeff f0 β) k η) - shearDot t E (dtMoment t A β) k η‖
      ≤ ‖-(shearDot t E (gradVCoeff f0 β) k η)‖ + ‖shearDot t E (dtMoment t A β) k η‖ :=
        norm_sub_le _ _
    _ = ‖shearDot t E (gradVCoeff f0 β) k η‖ + ‖shearDot t E (dtMoment t A β) k η‖ := by
        rw [norm_neg]
    _ ≤ Ksum * (Bs * Cf0) + Ksum * (Bs * CA) := add_le_add hbg hquad
    _ = Ksum * (Bs * Cf0 + Bs * CA) := by ring

end

end Limit

end LandauDamping
