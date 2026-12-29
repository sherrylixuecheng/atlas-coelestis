import Coelestis.QuantumFieldTheory.GoldstoneLongitudinalWardBudget

/-!
# QF-11 · Goldstone Ward control on a finite periodic current lattice

A periodic link shift and a unit-modulus Fourier character give an exact
discrete divergence symbol. The local continuity identity is imposed on site
transition amplitudes, with a defect supported on a specified subset. The
continuum Ward residual is controlled by the discrete symbol's consistency
error and the fraction of defect sites times their local norm envelope.

In a single plane-wave sector the temporal current is coherent. The local
longitudinal flux is assumed to obey a pointwise transition-amplitude bound
by the temporal density. Fourier averaging then contracts the longitudinal
amplitudes and gives the required squared-current strength bound. Under the
remaining Goldstone pairing and field moment hypotheses, the small residual
gives a positive-energy null atom in a subsequential joint spectrum.

The pointwise flux inequality is a constitutive assumption on the current
matrix elements. Local continuity alone does not imply it. The construction
does not identify the limit with a relativistic vacuum state or a particle
pole. For the relativistic conservation argument see Goldstone, Salam and
Weinberg, Phys. Rev. 127, 965–970 (1962), §III, DOI 10.1103/PhysRev.127.965.

Catalogue parent: QF-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped NNReal Topology

namespace Coelestis.QuantumFieldTheory

local notation "Momentum" => EuclideanSpace ℝ (Fin 3)

/-- Normalized Fourier average for a character on a finite volume. -/
noncomputable def goldstonePeriodicFourier {X : Type*} [Fintype X]
    (w f : X → ℂ) : ℂ :=
  (Fintype.card X : ℂ)⁻¹ * ∑ x, w x * f x

/-- Reindexing the forward link by its inverse gives the exact lattice
divergence symbol in a character sector. -/
theorem goldstone_periodic_current_fourier_divergence {X : Type*} [Fintype X]
    (T : Equiv.Perm X) (w J : X → ℂ) (c ζ : ℂ)
    (hPhase : ∀ x, w (T.symm x) = ζ * w x) :
    goldstonePeriodicFourier w (fun x => c * (J (T x) - J x)) =
      (c * (ζ - 1)) * goldstonePeriodicFourier w J := by
  have hShift : (∑ x, w x * J (T x)) = ζ * ∑ x, w x * J x := by
    calc
      _ = ∑ x, w (T.symm x) * J x := by
        rw [← Equiv.sum_comp T (fun x => w (T.symm x) * J x)]
        simp
      _ = _ := by
        simp_rw [hPhase, mul_assoc]
        rw [Finset.mul_sum]
  unfold goldstonePeriodicFourier
  have hDiff : (∑ x, w x * (c * (J (T x) - J x))) =
      c * ((∑ x, w x * J (T x)) - ∑ x, w x * J x) := by
    simp_rw [mul_left_comm _ c, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hDiff, hShift]
  ring

private theorem goldstone_periodic_fourier_norm_le {X : Type*} [Fintype X]
    (w f : X → ℂ) (B : Finset X) (L : ℝ)
    (hUnit : ∀ x, ‖w x‖ = 1) (hSupported : ∀ x, x ∉ B → f x = 0)
    (hBound : ∀ x ∈ B, ‖f x‖ ≤ L) :
    ‖goldstonePeriodicFourier w f‖ ≤ ((B.card : ℝ) / Fintype.card X) * L := by
  classical
  have hSum : (∑ x : X, ‖f x‖) = ∑ x ∈ B, ‖f x‖ := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by simp [hSupported x hx])
  calc
    _ = (Fintype.card X : ℝ)⁻¹ * ‖∑ x, w x * f x‖ := by
      rw [goldstonePeriodicFourier, norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ (Fintype.card X : ℝ)⁻¹ * (∑ x, ‖w x * f x‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (Fintype.card X : ℝ)⁻¹ * (∑ x ∈ B, ‖f x‖) := by
      simp_rw [norm_mul, hUnit, one_mul]
      rw [hSum]
    _ ≤ (Fintype.card X : ℝ)⁻¹ * ∑ _x ∈ B, L :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hBound) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      ring

private theorem goldstone_periodic_fourier_of_coherent {X : Type*} [Fintype X] [Nonempty X]
    (w f : X → ℂ) (q : ℂ) (h : ∀ x, w x * f x = q) :
    goldstonePeriodicFourier w f = q := by
  have hCard : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [goldstonePeriodicFourier]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hCard,
    one_mul]

private theorem goldstone_periodic_fourier_add {X : Type*} [Fintype X] (w f g : X → ℂ) :
    goldstonePeriodicFourier w (fun x => f x + g x) =
      goldstonePeriodicFourier w f + goldstonePeriodicFourier w g := by
  simp [goldstonePeriodicFourier, mul_add, Finset.sum_add_distrib]

private theorem goldstone_periodic_fourier_mul {X : Type*} [Fintype X] (w f : X → ℂ)
    (d : ℂ) : goldstonePeriodicFourier w (fun x => d * f x) =
      d * goldstonePeriodicFourier w f := by
  unfold goldstonePeriodicFourier
  simp_rw [mul_left_comm _ d, ← Finset.mul_sum]
  ring

/-- Local current continuity with a shrinking defect region, a consistent
lattice symbol, and a contractive longitudinal flux yields a positive-energy
null atom in a nonzero momentum sector. -/
theorem goldstone_null_atom_of_periodic_current
    {ι X : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    (p : ℕ → Momentum) (pLimit : Momentum) (hp : Tendsto p atTop (𝓝 pLimit)) (hp0 : pLimit ≠ 0)
    (ε : ∀ n, ι n → ℝ≥0) (q a : ∀ n, ι n → ℂ)
    (T : ∀ n, Equiv.Perm (X n)) (w : ∀ n, X n → ℂ) (c ζ : ℕ → ℂ)
    (density flux defect : ∀ n, ι n → X n → ℂ)
    (boundary : ∀ n, Finset (X n)) (η : ∀ n, ι n → ℝ) {b K M C D : ℝ}
    (hb : 0 < b) (hK : 0 < K) (hExcess : ∀ n i, 0 < ε n i)
    (hPair : ∀ᶠ n in atTop, b ≤ ‖∑ i, q n i * a n i‖)
    (hCharge : ∀ᶠ n in atTop, (∑ i, ‖q n i‖ ^ 2) ≤ K)
    (hField : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hFieldMoment : ∀ᶠ n in atTop, (∑ i, (ε n i : ℝ) * ‖a n i‖ ^ 2) ≤ C)
    (hUnit : ∀ n x, ‖w n x‖ = 1)
    (hPhase : ∀ n x, w n ((T n).symm x) = ζ n * w n x)
    (hCoherent : ∀ n i x, w n x * density n i x = q n i)
    (hFlux : ∀ n i x, ‖flux n i x‖ ≤ ‖density n i x‖)
    (hLocal : ∀ n i x, (((ε n i : ℝ) + ‖p n‖ : ℝ) : ℂ) * density n i x =
      c n * (flux n i (T n x) - flux n i x) + defect n i x)
    (hSupported : ∀ n i x, x ∉ boundary n → defect n i x = 0)
    (hDefect : ∀ n i x, x ∈ boundary n → ‖defect n i x‖ ≤ η n i)
    (hEnvelope : ∀ᶠ n in atTop, (∑ i, (η n i) ^ 2) ≤ D)
    (hThin : Tendsto (fun n => ((boundary n).card : ℝ) / Fintype.card (X n)) atTop (𝓝 0))
    (hSymbol : Tendsto (fun n => ‖c n * (ζ n - 1) - (‖p n‖ : ℂ)‖) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (ν : FiniteMeasure (ℝ × Momentum)), StrictMono φ ∧
      (∀ f : BoundedContinuousFunction (ℝ × Momentum) ℝ, Tendsto
        (fun n => ∑ i, ‖a (φ n) i‖ ^ 2 *
          f ((ε (φ n) i : ℝ) + ‖p (φ n)‖, p (φ n)))
        atTop (𝓝 (∫ z, f z ∂(ν : Measure (ℝ × Momentum))))) ∧
      (ν : Measure (ℝ × Momentum)).real
          {z | 0 < z.1 ∧ z.1 ^ 2 - ‖z.2‖ ^ 2 = 0} =
        (ν : Measure (ℝ × Momentum)).real {(‖pLimit‖, pLimit)} ∧
      b ^ 2 / K ≤ (ν : Measure (ℝ × Momentum)).real {(‖pLimit‖, pLimit)} := by
  classical
  let j (n : ℕ) (i : ι n) : ℂ := goldstonePeriodicFourier (w n) (flux n i)
  let R (n : ℕ) (i : ι n) : ℂ :=
    (c n * (ζ n - 1) - (‖p n‖ : ℂ)) * j n i + goldstonePeriodicFourier (w n) (defect n i)
  have hLong (n : ℕ) (i : ι n) : ‖j n i‖ ≤ ‖q n i‖ := by
    have hDensityNorm (x : X n) : ‖density n i x‖ = ‖q n i‖ := by
      simpa only [norm_mul, hUnit n x, one_mul] using congrArg norm (hCoherent n i x)
    have hCard : (Fintype.card (X n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h := goldstone_periodic_fourier_norm_le (w n) (flux n i) Finset.univ ‖q n i‖
      (hUnit n) (fun x hx => (hx (Finset.mem_univ x)).elim)
      (fun x _ => (hFlux n i x).trans_eq (hDensityNorm x))
    simpa [j, div_self hCard] using h
  have hWard (n : ℕ) (i : ι n) :
      (((ε n i : ℝ) + ‖p n‖ : ℝ) : ℂ) * q n i = (‖p n‖ : ℂ) * j n i + R n i := by
    have h := congrArg (goldstonePeriodicFourier (w n)) (funext (hLocal n i))
    rw [goldstone_periodic_fourier_mul,
      goldstone_periodic_fourier_of_coherent _ _ _ (hCoherent n i),
      goldstone_periodic_fourier_add,
      goldstone_periodic_current_fourier_divergence (T n) (w n) (flux n i)
        (c n) (ζ n) (hPhase n)] at h
    rw [h]
    dsimp [R, j]
    ring
  have hStrength : Tendsto (fun n => max 0 ((∑ i, ‖j n i‖ ^ 2) - ∑ i, ‖q n i‖ ^ 2))
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr
    intro n
    symm
    apply max_eq_left
    apply sub_nonpos.mpr
    apply Finset.sum_le_sum
    intro i _
    exact pow_le_pow_left₀ (norm_nonneg _) (hLong n i) 2
  let α (n : ℕ) : ℝ := (boundary n).card / (Fintype.card (X n) : ℝ)
  let δ (n : ℕ) : ℝ := ‖c n * (ζ n - 1) - (‖p n‖ : ℂ)‖
  have hDecay : Tendsto (fun n => 2 * ((δ n) ^ 2 * K + (α n) ^ 2 * D)) atTop (𝓝 0) := by
    have hd : Tendsto δ atTop (𝓝 0) := hSymbol
    have ha : Tendsto α atTop (𝓝 0) := hThin
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero, mul_zero] using
      Filter.Tendsto.const_mul 2 (((hd.pow 2).mul_const K).add ((ha.pow 2).mul_const D))
  have hResidual : Tendsto (fun n => ∑ i, ‖R n i‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ?_ hDecay
    filter_upwards [hCharge, hEnvelope] with n hq hη
    calc
      _ ≤ ∑ i, 2 * ((δ n) ^ 2 * ‖q n i‖ ^ 2 + (α n) ^ 2 * (η n i) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        have hDef := goldstone_periodic_fourier_norm_le (w n) (defect n i) (boundary n)
          (η n i) (hUnit n) (hSupported n i) (hDefect n i)
        have hNorm : ‖R n i‖ ≤ δ n * ‖q n i‖ + α n * η n i := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hLong n i) (norm_nonneg _)) hDef
        have hSq := (sq_le_sq₀ (norm_nonneg (R n i)) ((norm_nonneg (R n i)).trans hNorm)).2 hNorm
        nlinarith only [hSq, sq_nonneg (δ n * ‖q n i‖ - α n * η n i)]
      _ = 2 * ((δ n) ^ 2 * (∑ i, ‖q n i‖ ^ 2) + (α n) ^ 2 * ∑ i, (η n i) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hq (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hη (sq_nonneg _))) (by norm_num)
  exact goldstone_nonzero_null_atom_of_longitudinal_ward_budget p pLimit hp hp0 ε q j R a
    hb hK hExcess hPair hCharge hField hFieldMoment hWard hStrength hResidual

end Coelestis.QuantumFieldTheory
