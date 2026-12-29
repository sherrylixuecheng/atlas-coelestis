import Mathlib
import Coelestis.CondensedMatter.BetheAnsatzEigenvector

/-!
# Periodic one-magnon Bethe wave (CD-44)

Use the one-spin-flip coordinate Hamiltonian of the periodic spin-1/2 XXX
chain, with the fully polarized energy subtracted and exchange coupling (J).
The coordinate is an integer lift of a site on a ring of length (L>0).
The root condition (z^L=1) makes the plane wave periodic. The two adjacent
coordinate shifts multiply the wave by (z) and (z^{-1}).
The reduction from the full spin Hamiltonian and the completeness of the plane
waves are in the appended CD-44 restore section; the scattering of two or more
magnons is CD-56.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- The shifted XXX coordinate Hamiltonian on the one-magnon sector. -/
noncomputable def xxxOneMagnon (J : ℝ) (ψ : ℤ → ℂ) (x : ℤ) : ℂ :=
  (J : ℂ) / 2 * (ψ (x - 1) + ψ (x + 1) - 2 * ψ x)

/-- A nonzero periodic plane wave and its exact shifted energy. -/
theorem xxxOneMagnon_periodic_eigenpair (L : ℕ) (hL : 0 < L) (J : ℝ)
    (z : ℂ) (hRoot : z ^ L = 1) :
    Function.Periodic (fun x : ℤ => z ^ x) (L : ℤ) ∧
      (fun x : ℤ => z ^ x) 0 = 1 ∧
      ∀ x : ℤ, xxxOneMagnon J (fun y => z ^ y) x =
        ((J : ℂ) / 2 * (z⁻¹ + z - 2)) * z ^ x := by
  have hz : z ≠ 0 := by
    intro hz
    rw [hz, zero_pow hL.ne'] at hRoot
    exact zero_ne_one hRoot
  refine ⟨?_, zpow_zero z, ?_⟩
  · intro x
    change z ^ (x + (L : ℤ)) = z ^ x
    rw [zpow_add₀ hz, zpow_natCast, hRoot, mul_one]
  · intro x
    rw [xxxOneMagnon, show x - 1 = x + (-1) by omega,
      zpow_add₀ hz, zpow_add₀ hz, zpow_neg, zpow_one]
    ring

/-! ### CD-44 restore (appended 2026-12-25, Claude Opus 5.5 medium): spin eigenvectors and completeness

The one-magnon spin state of the plane wave `z^x` is the sector state (CD-56) of the coordinate
amplitude `y ↦ z^{y₀}`: its coefficient at the configuration with one down spin at site `x` is
`z^x`, and it vanishes off the one-magnon sector. The sector reduction CD-56.1 at `m = 0`, with
winding invariance from `z^L = 1`, turns the periodic spin-1/2 XXX exchange into the
coordinate operator of `xxxOneMagnon_periodic_eigenpair`; hence each root of `z^L = 1` gives an
eigenvector of the spin Hamiltonian (polarized energy subtracted) with energy
`(J/2)(z⁻¹ + z − 2)`. For `ω = e^{2πi/L}` the `L` plane waves `z = ωᵏ`, `k = 0, …, L−1`, span
the one-magnon sector (discrete Fourier inversion) and are linearly independent, so they form a
basis of it. Multi-magnon scattering is CD-56.
-/

/-- The spin state of the one-magnon plane wave `z^x` on the ring `Fin L`. -/
noncomputable def xxxOneMagnonState (L : ℕ) (z : ℂ) : (Fin L → Bool) → ℂ :=
  xxxSectorState (L := L) (m := 1) (fun y => z ^ (y 0))

/-- The primitive `L`-th root of unity `ω = e^{2πi/L}`. -/
noncomputable def xxxRingRoot (L : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / L)

/-- The plane-wave state at the single spin flip at site `x` is `z^x`. -/
theorem xxxOneMagnonState_singleFlip {L : ℕ} (z : ℂ) (x : Fin L) :
    xxxOneMagnonState L z (xxxSingleFlip x) = z ^ ((x : ℕ) : ℤ) := by
  unfold xxxOneMagnonState
  rw [xxx_sector_state_chart _ _ (fun _ => ((x : ℕ) : ℤ))
    (fun a b hab => absurd hab (by fin_cases a; fin_cases b; decide))
    (fun _ => Nat.cast_nonneg _) (fun _ => by exact_mod_cast x.isLt)]
  intro i
  simp only [xxxSingleFlip, decide_eq_true_eq, exists_const, Nat.cast_inj]
  exact ⟨fun h => by rw [h], fun h => Fin.ext h.symm⟩

/-- The plane-wave state vanishes off the one-magnon sector. -/
theorem xxxOneMagnonState_off_sector {L : ℕ} (z : ℂ) (s : Fin L → Bool)
    (hs : (xxxDownSites s).card ≠ 1) : xxxOneMagnonState L z s = 0 := by
  unfold xxxOneMagnonState xxxSectorState
  simp [hs]

/-- A configuration with exactly one down spin is a single flip. -/
private lemma xxx_eq_singleFlip_of_card {L : ℕ} (s : Fin L → Bool)
    (hs : (xxxDownSites s).card = 1) : ∃ x, s = xxxSingleFlip x := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs
  refine ⟨x, funext fun i => ?_⟩
  have hi : s i = true ↔ i = x := by
    have h := Finset.ext_iff.mp hx i
    simpa [xxxDownSites] using h
  unfold xxxSingleFlip
  by_cases h : i = x
  · subst h
    simp [hi]
  · simp only [h, decide_false]
    exact Bool.eq_false_iff.mpr fun h' => h (hi.mp h')

/-- CD-44 composed with CD-56.1: every root of `z^L = 1` gives a nonzero eigenvector of the
periodic spin-1/2 XXX exchange (polarized energy subtracted) in the one-magnon sector, with
energy `(J/2)(z⁻¹ + z − 2)`. -/
theorem xxxOneMagnon_spin_eigenvector (L : ℕ) (hL : 0 < L) (J : ℝ) (z : ℂ) (hRoot : z ^ L = 1) :
    (∀ s : Fin L → Bool, xxxPeriodicExchange (finRotate L) J (xxxOneMagnonState L z) s =
      ((J : ℂ) / 2 * (z⁻¹ + z - 2)) * xxxOneMagnonState L z s) ∧
    xxxOneMagnonState L z (xxxSingleFlip ⟨0, hL⟩) = 1 := by
  classical
  have hz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hL.ne'] at hRoot
    exact zero_ne_one hRoot
  refine ⟨fun s => ?_, by rw [xxxOneMagnonState_singleFlip]; simp⟩
  set F : (Fin (0 + 1) → ℤ) → ℂ := fun y => z ^ (y 0) with hF
  have hWind : ∀ y, F y = F (betheWoundCoordinates L y) := by
    intro y
    simp only [hF, betheWoundCoordinates, Fin.last_zero, Function.update_self]
    rw [zpow_add₀ hz, zpow_natCast, hRoot, mul_one]
  by_cases hCard : (xxxDownSites s).card = 0 + 1
  · have hstate : xxxOneMagnonState L z s = F (xxxOrderedSites s hCard) := by
      unfold xxxOneMagnonState xxxSectorState
      simp [hCard]
      rfl
    have hS := xxx_periodic_exchange_sector J F hWind s hCard
    rw [show xxxSectorState F = xxxOneMagnonState L z from rfl] at hS
    rw [hS, hstate]
    set x := xxxOrderedSites s hCard
    have hcontacts : betheLineContacts x = ∅ := by
      ext ⟨a, b⟩
      simp [betheLineContacts, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    have hline : betheLineHamiltonian F x =
        z ^ (x 0 - 1) + z ^ (x 0 + 1) - 2 * z ^ (x 0) := by
      simp only [betheLineHamiltonian, hcontacts, Finset.sum_empty, sub_zero,
        Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hF, Function.update_self]
      rw [show x 0 + -1 = x 0 - 1 by ring]
      ring
    have hseam : betheRingSeam L F x = 0 := by
      unfold betheRingSeam
      split_ifs with h
      · have hL1 : (L : ℤ) = 1 := by simp only [Fin.last_zero] at h; omega
        have hz1 : z = 1 := by
          have : L = 1 := by exact_mod_cast hL1
          rw [this, pow_one] at hRoot
          exact hRoot
        simp [hF, hz1]
        norm_num
      · rfl
    have hcoord := (xxxOneMagnon_periodic_eigenpair L hL J z hRoot).2.2 (x 0)
    unfold xxxOneMagnon at hcoord
    unfold betheRingHamiltonian
    rw [hline, hseam, sub_zero]
    simp only [hF]
    linear_combination hcoord
  · have h0 : ∀ t : Fin L → Bool, (xxxDownSites t).card = (xxxDownSites s).card →
        xxxOneMagnonState L z t = 0 := fun t ht =>
      xxxOneMagnonState_off_sector z t (by rw [ht]; exact hCard)
    unfold xxxPeriodicExchange
    rw [h0 s rfl]
    simp [h0 _ (xxx_down_sites_swap_card s _ _)]

/-- Discrete Fourier orthogonality on the ring: `∑_c (ω^c)^a ((ω^c)^b)⁻¹ = L δ_{ab}`. -/
private lemma xxx_ring_root_orthogonality (L : ℕ) (hL : 0 < L) (a b : Fin L) :
    ∑ c : Fin L, (xxxRingRoot L ^ (c : ℕ)) ^ (a : ℕ) * ((xxxRingRoot L ^ (c : ℕ)) ^ (b : ℕ))⁻¹ =
      if a = b then (L : ℂ) else 0 := by
  have hprim : IsPrimitiveRoot (xxxRingRoot L) L := Complex.isPrimitiveRoot_exp L hL.ne'
  set ω := xxxRingRoot L
  have hω : ω ≠ 0 := hprim.ne_zero hL.ne'
  set ζ := ω ^ (a : ℕ) * (ω ^ (b : ℕ))⁻¹ with hζ
  have hterm : ∀ c : Fin L,
      (ω ^ (c : ℕ)) ^ (a : ℕ) * ((ω ^ (c : ℕ)) ^ (b : ℕ))⁻¹ = ζ ^ (c : ℕ) := by
    intro c
    rw [hζ, mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (c : ℕ) a,
      mul_comm (c : ℕ) b]
  rw [Finset.sum_congr rfl fun c _ => hterm c, Fin.sum_univ_eq_sum_range (fun c => ζ ^ c) L]
  split_ifs with hab
  · have : ζ = 1 := by rw [hζ, hab, mul_inv_cancel₀ (pow_ne_zero _ hω)]
    simp [this]
  · have hne : ζ ≠ 1 := by
      intro h1
      rw [hζ, mul_inv_eq_one₀ (pow_ne_zero _ hω)] at h1
      exact hab (Fin.ext (hprim.pow_inj a.isLt b.isLt h1))
    have hpow : ζ ^ L = 1 := by
      rw [hζ, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (a : ℕ), mul_comm (b : ℕ),
        pow_mul, pow_mul, hprim.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

/-- Completeness: every coefficient function supported on the one-magnon sector is the discrete
Fourier superposition of the `L` plane-wave states `z = ωᵏ`. -/
theorem xxxOneMagnon_fourier_complete (L : ℕ) (hL : 0 < L) (Φ : (Fin L → Bool) → ℂ)
    (hΦ : ∀ s, (xxxDownSites s).card ≠ 1 → Φ s = 0) :
    Φ = ∑ k : Fin L, ((L : ℂ)⁻¹ * ∑ y : Fin L,
        Φ (xxxSingleFlip y) * ((xxxRingRoot L ^ (k : ℕ)) ^ (y : ℕ))⁻¹) •
      xxxOneMagnonState L (xxxRingRoot L ^ (k : ℕ)) := by
  funext s
  rw [Finset.sum_apply]
  by_cases hs : (xxxDownSites s).card = 1
  · obtain ⟨x, rfl⟩ := xxx_eq_singleFlip_of_card s hs
    simp only [Pi.smul_apply, smul_eq_mul, xxxOneMagnonState_singleFlip, zpow_natCast]
    have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    calc Φ (xxxSingleFlip x)
        = (L : ℂ)⁻¹ * ∑ y : Fin L, Φ (xxxSingleFlip y) * (if x = y then (L : ℂ) else 0) := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          field_simp
      _ = (L : ℂ)⁻¹ * ∑ y : Fin L, Φ (xxxSingleFlip y) * ∑ k : Fin L,
            (xxxRingRoot L ^ (k : ℕ)) ^ (x : ℕ) * ((xxxRingRoot L ^ (k : ℕ)) ^ (y : ℕ))⁻¹ := by
          simp only [xxx_ring_root_orthogonality L hL]
      _ = _ := by
          rw [Finset.mul_sum]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
          ring
  · rw [hΦ s hs]
    simp [xxxOneMagnonState_off_sector _ s hs]

/-- The `L` plane-wave states are linearly independent; with completeness they form a basis of
the one-magnon sector. -/
theorem xxxOneMagnon_fourier_linearIndependent (L : ℕ) (hL : 0 < L) :
    LinearIndependent ℂ (fun k : Fin L => xxxOneMagnonState L (xxxRingRoot L ^ (k : ℕ))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hx : ∀ x : Fin L, ∑ k : Fin L, g k * (xxxRingRoot L ^ (k : ℕ)) ^ (x : ℕ) = 0 := by
    intro x
    have := congrFun hg (xxxSingleFlip x)
    simpa [Finset.sum_apply, xxxOneMagnonState_singleFlip] using this
  have hsum : ∑ x : Fin L, (∑ k : Fin L, g k * (xxxRingRoot L ^ (k : ℕ)) ^ (x : ℕ)) *
      ((xxxRingRoot L ^ (j : ℕ)) ^ (x : ℕ))⁻¹ = 0 := by
    simp [hx]
  have hcomm : ∀ (k x : Fin L), (xxxRingRoot L ^ (k : ℕ)) ^ (x : ℕ) =
      (xxxRingRoot L ^ (x : ℕ)) ^ (k : ℕ) := by
    intro k x
    rw [← pow_mul, ← pow_mul, mul_comm]
  have horth : ∀ k : Fin L, ∑ x : Fin L, (xxxRingRoot L ^ (k : ℕ)) ^ (x : ℕ) *
      ((xxxRingRoot L ^ (j : ℕ)) ^ (x : ℕ))⁻¹ = if k = j then (L : ℂ) else 0 := by
    intro k
    rw [← xxx_ring_root_orthogonality L hL k j]
    exact Finset.sum_congr rfl fun x _ => by rw [hcomm k x, hcomm j x]
  simp only [Finset.sum_mul, mul_assoc] at hsum
  rw [Finset.sum_comm] at hsum
  simp only [← Finset.mul_sum, horth, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hsum
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  exact (mul_eq_zero.mp hsum).resolve_right hL0

end Coelestis.CondensedMatter
