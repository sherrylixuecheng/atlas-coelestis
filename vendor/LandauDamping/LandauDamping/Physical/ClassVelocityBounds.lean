import LandauDamping.Physical.VelocityCommutator

/-!
# The `L¹` bound on **every** derivative of a moment

`Physical/ClassL1Bounds.lean` bounds `∫‖∂(v^β u)‖` (one velocity derivative, through the `m = 1`
commutator) and `∫‖∂_x^m(v^β u)‖` (any number of *position* derivatives, where the velocity
weight commutes on the nose).  Neither covers what an *iterated velocity* Fourier multiplier
needs: the joint `L¹` norm of `∂^m(v^β u)` at an arbitrary order `m ≤ K`, in arbitrary
directions, including mixed ones.

`Physical/VelocityCommutator.lean` supplies the missing `L²` half at every order.  This module
turns it into the `L¹` statement, by the one Cauchy–Schwarz `Physical/ClassL1Core.lean` states
once:

    ∫‖∂^m(v^β u)‖ ≤ ‖⟨v⟩^{-s}‖_{L²} · ‖⟨v⟩^{s}‖∂^m(v^β u)‖‖_{L²} ,   s := L - |β| ,

whose right factor is exactly the commutator module's conclusion after the `d + 1`-piece
domination `Limit.velocityBracket_pow_mul_norm_le`.

**Why it is stated at `iteratedFDeriv`.**  Every composition of `m` directional derivatives —
`∂_{v_i}∂_{v_j}^l`, `∂_{x_i}^a∂_{v_j}^b`, anything — is pointwise dominated by
`‖iteratedFDeriv ℝ m (v^β u)‖` (`Physical/PureDeriv.lean`).  So a single statement at the full
Fréchet derivative discharges the whole family of integrability side conditions that the iterated
multipliers ask for, and no shape bookkeeping propagates downstream.

## Main declarations

* `Limit.velocityBracket_pow_le_one_add_coordPow` — the weight `⟨v⟩^s`, dominated by the
  `d + 1` pure coordinate powers.  (`Limit.velocityBracket_pow_mul_norm_le` at the constant
  function `1`; it is *that* lemma, read without an amplitude.)
* `Limit.exists_bound_eLpNorm_velocityBracket_pow_mul_norm_iteratedFDeriv` — the weighted `L²`
  bound, constant **before** `u`.
* `Limit.exists_bound_integral_norm_iteratedFDeriv_physMoment` — **the deliverable**, the `L¹`
  bound with the constant before `u`.
* `Limit.integrable_norm_iteratedFDeriv_physMoment` /
  `Limit.integrable_iteratedFDeriv_physMoment` — the bare integrability the multipliers consume.

## Regime

Every `d`, `K`, `L`; every `m ≤ K` and `β` with `|β| ≤ L` and the slack `d < 2(L - |β|)`.  That
slack is the same one `Physical/MomentIntegrability.lean` already prices, and it is what the
`L`-floor `Limit.physClassFloorL` buys.

## Fidelity

Helpers throughout; no source label, hence no `alignment:` row.  Register entry:
`MATH-R10-velocity-moment-commutator`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The weight, without an amplitude -/

/-- **The velocity weight, dominated by the `d + 1` pure coordinate powers.**

    ⟨v⟩^s ≤ physMomentDomConst d s · (1 + ∑_j |v_j|^s) .

`Limit.velocityBracket_pow_mul_norm_le` read at the constant function `1`, where the `d + 1`
moment norms are `1` and `|v_j|^s`.

Regime: every `d`, `s`, `p`.  Unconditional. -/
theorem velocityBracket_pow_le_one_add_coordPow (s : ℕ)
    (p : X d × EuclideanSpace ℝ (Fin d)) :
    (velocityBracket p.2 ^ s : ℝ)
      ≤ physMomentDomConst d s * (1 + ∑ j : Fin d, |p.2 j| ^ s) := by
  classical
  have hbase := velocityBracket_pow_mul_norm_le (d := d) s (fun _ _ => (1 : ℂ)) p
  have h0 : ‖physMoment (0 : Fin d → ℕ) (fun _ _ => (1 : ℂ)) p‖ = 1 := by
    rw [physMoment_zero]
    simp
  have hj : ∀ j : Fin d,
      ‖physMoment (Pi.single j s) (fun _ _ => (1 : ℂ)) p‖ = |p.2 j| ^ s := by
    intro j
    rw [physMoment_apply, velMonomial_pi_single, mul_one, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
  rw [h0] at hbase
  rw [Finset.sum_congr rfl (fun j _ => hj j)] at hbase
  simpa using hbase

/-! ## The weighted `L²` bound -/

/-- **The weighted `L²` bound on a derivative of a moment, at every order.**

    ‖⟨v⟩^{s}‖∂^m(v^β u)‖‖_{L²} ≤ C(d,K,L,s,m,β) · ‖u‖_{H^K_L} ,

with the constant bound **before** `u`.  The `d + 1` pieces are
`Limit.velocityBracket_pow_le_one_add_coordPow`'s, and each is an instance of
`Limit.exists_bound_coordPow_mul_norm_iteratedFDeriv`.

Regime: every `d`, `K`, `L`, `s`, `m ≤ K`, `β` with `|β| + s ≤ L`. -/
theorem exists_bound_eLpNorm_velocityBracket_pow_mul_norm_iteratedFDeriv
    (K L s m : ℕ) (β : Fin d → ℕ) (hm : m ≤ K) (hβs : (∑ x, β x) + s ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X d → EuclideanSpace ℝ (Fin d) → ℂ, MemPhysHkEll K L u →
      MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (velocityBracket p.2 ^ s : ℝ) * ‖iteratedFDeriv ℝ m (physMoment β u) p‖) 2
          (physProdMeasure d)
        ∧ (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            (velocityBracket p.2 ^ s : ℝ) * ‖iteratedFDeriv ℝ m (physMoment β u) p‖) 2
            (physProdMeasure d)).toReal ≤ C * physHkEllNorm K L u := by
  classical
  have hall : ∀ i : Fin d, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : X d → EuclideanSpace ℝ (Fin d) → ℂ, MemPhysHkEll K L u →
        MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            |p.2 i| ^ s * ‖iteratedFDeriv ℝ m (physMoment β u) p‖) 2 (physProdMeasure d)
          ∧ (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
              |p.2 i| ^ s * ‖iteratedFDeriv ℝ m (physMoment β u) p‖) 2
              (physProdMeasure d)).toReal ≤ C * physHkEllNorm K L u :=
    fun i => exists_bound_coordPow_mul_norm_iteratedFDeriv K L i s m β hm hβs
  choose Cc hCc0 hCc using hall
  refine ⟨physMomentDomConst d s * ((d : ℝ) + 1) * (1 + ∑ i : Fin d, Cc i), ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ physMomentDomConst d s := physMomentDomConst_nonneg d s
    have h2 : (0 : ℝ) ≤ ∑ i : Fin d, Cc i := Finset.sum_nonneg fun i _ => hCc0 i
    positivity
  intro u hu
  have hβL : (∑ x, β x) ≤ L := by omega
  -- the `d + 1` pieces
  have hP0 : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖iteratedFDeriv ℝ m (physMoment β u) p‖) 2 (physProdMeasure d) :=
    (hu.memLp (mem_multiIndexLeDeg.mpr hβL) hm).norm
  have hPi : ∀ i : Fin d, MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      |p.2 i| ^ s * ‖iteratedFDeriv ℝ m (physMoment β u) p‖) 2 (physProdMeasure d) :=
    fun i => (hCc i u hu).1
  -- the pointwise domination
  have hdom : ∀ p : X d × EuclideanSpace ℝ (Fin d),
      ‖(velocityBracket p.2 ^ s : ℝ) * ‖iteratedFDeriv ℝ m (physMoment β u) p‖‖
        ≤ physMomentDomConst d s
          * (‖‖iteratedFDeriv ℝ m (physMoment β u) p‖‖
            + ∑ i : Fin d, ‖|p.2 i| ^ s * ‖iteratedFDeriv ℝ m (physMoment β u) p‖‖) := by
    intro p
    set A : ℝ := ‖iteratedFDeriv ℝ m (physMoment β u) p‖ with hA
    have hA0 : (0 : ℝ) ≤ A := norm_nonneg _
    have hw0 : (0 : ℝ) ≤ (velocityBracket p.2 ^ s : ℝ) :=
      pow_nonneg (velocityBracket_pos p.2).le s
    have hnorm1 : ‖(velocityBracket p.2 ^ s : ℝ) * A‖ = (velocityBracket p.2 ^ s : ℝ) * A :=
      Real.norm_of_nonneg (mul_nonneg hw0 hA0)
    have hnorm2 : ‖A‖ = A := Real.norm_of_nonneg hA0
    have hnorm3 : ∀ i : Fin d, ‖|p.2 i| ^ s * A‖ = |p.2 i| ^ s * A := fun i =>
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) s) hA0)
    rw [hnorm1, hnorm2, Finset.sum_congr rfl (fun i _ => hnorm3 i)]
    have hbracket := velocityBracket_pow_le_one_add_coordPow (d := d) s p
    calc (velocityBracket p.2 ^ s : ℝ) * A
        ≤ (physMomentDomConst d s * (1 + ∑ j : Fin d, |p.2 j| ^ s)) * A :=
          mul_le_mul_of_nonneg_right hbracket hA0
      _ = physMomentDomConst d s * (A + ∑ i : Fin d, |p.2 i| ^ s * A) := by
          rw [← Finset.sum_mul]
          ring
  -- the common bound `B`
  set B : ℝ := (1 + ∑ i : Fin d, Cc i) * physHkEllNorm K L u with hB
  have hN0 : (0 : ℝ) ≤ physHkEllNorm K L u := physHkEllNorm_nonneg K L u
  have hCcsum0 : (0 : ℝ) ≤ ∑ i : Fin d, Cc i := Finset.sum_nonneg fun i _ => hCc0 i
  have h0B : (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖iteratedFDeriv ℝ m (physMoment β u) p‖) 2 (physProdMeasure d)).toReal ≤ B := by
    rw [eLpNorm_norm _ (hu.memLp (mem_multiIndexLeDeg.mpr hβL) hm).aestronglyMeasurable, hB]
    have hle := eLpNorm_le_physHkEllNorm hu (mem_multiIndexLeDeg.mpr hβL) hm
    nlinarith [hN0, hCcsum0, hle]
  have hiB : ∀ i : Fin d, (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      |p.2 i| ^ s * ‖iteratedFDeriv ℝ m (physMoment β u) p‖) 2
      (physProdMeasure d)).toReal ≤ B := by
    intro i
    refine (hCc i u hu).2.trans ?_
    rw [hB]
    have hle : Cc i ≤ 1 + ∑ j : Fin d, Cc j := by
      have hsingle : Cc i ≤ ∑ j : Fin d, Cc j :=
        Finset.single_le_sum (f := fun j : Fin d => Cc j) (fun j _ => hCc0 j)
          (Finset.mem_univ i)
      linarith
    exact mul_le_mul_of_nonneg_right hle hN0
  have hmain := toReal_eLpNorm_le_of_pieces (d := d)
    (G := fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ) * ‖iteratedFDeriv ℝ m (physMoment β u) p‖)
    (P0 := fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖iteratedFDeriv ℝ m (physMoment β u) p‖)
    (P := fun (i : Fin d) (p : X d × EuclideanSpace ℝ (Fin d)) =>
      |p.2 i| ^ s * ‖iteratedFDeriv ℝ m (physMoment β u) p‖)
    (B := B) (physMomentDomConst_nonneg d s) hP0 hPi hdom h0B hiB
  have hmemG : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ) * ‖iteratedFDeriv ℝ m (physMoment β u) p‖) 2
      (physProdMeasure d) := by
    have hpieces : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        physMomentDomConst d s * (‖‖iteratedFDeriv ℝ m (physMoment β u) p‖‖
          + ∑ i : Fin d, ‖|p.2 i| ^ s * ‖iteratedFDeriv ℝ m (physMoment β u) p‖‖)) 2
        (physProdMeasure d) :=
      ((hP0.norm.add (memLp_finsetSum (Finset.univ : Finset (Fin d))
        fun i _ => (hPi i).norm)).const_mul (physMomentDomConst d s))
    have hcont : AEStronglyMeasurable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (velocityBracket p.2 ^ s : ℝ) * ‖iteratedFDeriv ℝ m (physMoment β u) p‖)
        (physProdMeasure d) := by
      have h1 : Continuous fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (velocityBracket p.2 ^ s : ℝ) :=
        (continuous_velocityBracket.comp continuous_snd).pow s
      have h2 : Continuous fun p : X d × EuclideanSpace ℝ (Fin d) =>
          ‖iteratedFDeriv ℝ m (physMoment β u) p‖ :=
        ((contDiff_physMoment β hu.contDiff).continuous_iteratedFDeriv
          (by exact_mod_cast hm)).norm
      exact (h1.mul h2).aestronglyMeasurable
    refine MemLp.of_le hpieces hcont (Filter.Eventually.of_forall fun p => ?_)
    refine (hdom p).trans (le_abs_self _ |>.trans (le_of_eq (Real.norm_eq_abs _).symm))
  refine ⟨hmemG, ?_⟩
  refine hmain.trans (le_of_eq ?_)
  rw [hB]
  ring

/-! ## The `L¹` bound -/

/-- Integrability of a nonnegative function from the weighted `L²` bound — the `Integrable` half
of `Limit.integral_le_velWeightNorm_mul`, which that lemma establishes internally and does not
return. -/
theorem integrable_of_memLp_velocityBracket_pow_mul {s : ℕ} (hslack : d < 2 * s)
    {g : X d × EuclideanSpace ℝ (Fin d) → ℝ}
    (hgw : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ) * g p) 2 (physProdMeasure d)) :
    Integrable g (physProdMeasure d) := by
  have hw : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ)⁻¹) 2 (physProdMeasure d) :=
    memLp_velocityBracket_neg_pow d hslack
  have hcancel : ∀ p : X d × EuclideanSpace ℝ (Fin d),
      (velocityBracket p.2 ^ s : ℝ)⁻¹ * ((velocityBracket p.2 ^ s : ℝ) * g p) = g p := by
    intro p
    have hB0 : (0 : ℝ) < velocityBracket p.2 := velocityBracket_pos p.2
    rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hB0 s).ne', one_mul]
  have hmul : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ)⁻¹ * ((velocityBracket p.2 ^ s : ℝ) * g p)) 1
      (physProdMeasure d) := MemLp.fun_mul hw hgw
  exact (memLp_one_iff_integrable.mp hmul).congr (Filter.Eventually.of_forall hcancel)

/-- **The `L¹` bound on a derivative of a moment, at every order.**

    ∫‖∂^m(v^β u)‖ ≤ C(d,K,L,m,β) · ‖u‖_{H^K_L} ,

with the constant bound **before** `u`.  Together with
`Limit.norm_iteratedVelocityDeriv_le` / `Limit.norm_iteratedPositionDeriv_le` this dominates the
`L¹` norm of *every* composition of `m` directional derivatives of the moment.

Regime: every `d`, `K`, `L`, `m ≤ K`, `β` with `|β| ≤ L` and `d < 2(L − |β|)`. -/
theorem exists_bound_integral_norm_iteratedFDeriv_physMoment (K L m : ℕ) (hm : m ≤ K)
    (β : Fin d → ℕ) (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X d → EuclideanSpace ℝ (Fin d) → ℂ, MemPhysHkEll K L u →
      Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          ‖iteratedFDeriv ℝ m (physMoment β u) p‖) (physProdMeasure d)
        ∧ (∫ p, ‖iteratedFDeriv ℝ m (physMoment β u) p‖ ∂(physProdMeasure d))
            ≤ C * physHkEllNorm K L u := by
  classical
  set s : ℕ := L - ∑ i, β i with hs
  have hslack' : d < 2 * s := by rw [hs]; exact hslack
  have hβs : (∑ x, β x) + s ≤ L := by rw [hs]; omega
  obtain ⟨C, hC0, hC⟩ := exists_bound_eLpNorm_velocityBracket_pow_mul_norm_iteratedFDeriv
    (d := d) K L s m β hm hβs
  refine ⟨velWeightNorm d s * C, mul_nonneg (velWeightNorm_nonneg d s) hC0, fun u hu => ?_⟩
  obtain ⟨hgw, hgb⟩ := hC u hu
  have hint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖iteratedFDeriv ℝ m (physMoment β u) p‖) (physProdMeasure d) :=
    integrable_of_memLp_velocityBracket_pow_mul hslack' hgw
  refine ⟨hint, ?_⟩
  have hcs := integral_le_velWeightNorm_mul (d := d) (s := s) hslack'
    (g := fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖iteratedFDeriv ℝ m (physMoment β u) p‖)
    (fun p => norm_nonneg _) hint.aestronglyMeasurable hgw
  refine hcs.trans ?_
  have hw0 : (0 : ℝ) ≤ velWeightNorm d s := velWeightNorm_nonneg d s
  have := mul_le_mul_of_nonneg_left hgb hw0
  calc velWeightNorm d s * (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (velocityBracket p.2 ^ s : ℝ) * ‖iteratedFDeriv ℝ m (physMoment β u) p‖) 2
          (physProdMeasure d)).toReal
      ≤ velWeightNorm d s * (C * physHkEllNorm K L u) := this
    _ = velWeightNorm d s * C * physHkEllNorm K L u := by ring

/-- The bare integrability of `‖∂^m(v^β u)‖`, which is what the Fourier multipliers consume. -/
theorem integrable_norm_iteratedFDeriv_physMoment {K L m : ℕ} (hm : m ≤ K)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i)) :
    Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖iteratedFDeriv ℝ m (physMoment β u) p‖) (physProdMeasure d) := by
  obtain ⟨_, _, hC⟩ := exists_bound_integral_norm_iteratedFDeriv_physMoment (d := d) K L m hm β
    hβ hslack
  exact (hC u hu).1

end

end Limit

end LandauDamping
