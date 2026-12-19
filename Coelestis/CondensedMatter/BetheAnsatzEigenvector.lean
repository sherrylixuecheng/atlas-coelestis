import Coelestis.CondensedMatter.BetheLineHamiltonian
import Coelestis.CondensedMatter.BetheManyMagnonWinding
import Coelestis.CondensedMatter.BetheOneMagnonReduction

/-!
# CD-04 · Bethe ansatz eigenvectors of the periodic spin-1/2 XXX chain

Setting: the ring `Fin L` of `L` spin-1/2 sites with the shifted isotropic exchange
`xxxPeriodicExchange (finRotate L) J`, i.e. `H = (J/2) Σᵢ (P_{i,i+1} - 1)` acting on coefficient
functions of Boolean spin configurations (`true` = down spin), with the fully polarized energy
subtracted (drafts `BetheOneMagnonReduction`). The `m + 1`-magnon sector consists of the
configurations with `m + 1` down spins; a coordinate amplitude `F : (Fin (m+1) → ℤ) → ℂ` defines
the state `xxxSectorState F`, whose coefficient at a configuration in the sector is `F` at the
ordered down-spin coordinates `0 ≤ x₀ < ⋯ < x_m < L` (and `0` outside the sector).
Version: finite periodic chain, coordinate Bethe ansatz with the product amplitudes
`betheScatteringAmplitude` of the drafts (sign of the permutation times ordered pair numerators
`N(a, b) = 1 + ab - 2a`), quasi-momenta as nonzero complex numbers `zⱼ` (`zⱼ = e^{ikⱼ}`).

What this module proves:
* (i) `xxx_periodic_exchange_sector`: for every `m`, on a configuration with `m + 1` down spins
  and for a winding-invariant amplitude (`F y = F (betheWoundCoordinates L y)`), the spin
  Hamiltonian equals `J/2` times `betheRingHamiltonian L F x`: the drafts' line coordinate operator
  `betheLineHamiltonian` (bulk hopping minus both blocked hops of every adjacent pair) minus the
  blocked hops of the seam pair `x_m = L - 1, x₀ = 0` (`betheRingSeam`). Magnons hopping across the
  seam are re-expressed in the ordered chart by the winding relation.
* (ii) `bethe_amplitude_winding_iff`: for the product amplitudes the drafts' winding hypothesis
  `c σ = c (finRotate.trans σ) · z(σ 0)^L` is equivalent to the multiplicative Bethe equations
  `z_j^L ∏_{k≠j} (−N(z_k, z_j)) = ∏_{k≠j} N(z_j, z_k)` when no pair numerator vanishes; the
  direction equations ⇒ winding needs no such hypothesis
  (`bethe_amplitude_winding_of_equations`). `bethe_equations_mul_iff` rewrites them as
  `z_j^L = ∏_{k≠j} S(z_j, z_k)` with `S(a, b) = −N(a, b)/N(b, a)`.
* Headline `bethe_ansatz_periodic_eigenvector`: if all `zⱼ ≠ 0` and the multiplicative Bethe
  equations hold, the sector state of the Bethe wave satisfies `H Ψ = (J/2) Σⱼ (zⱼ + zⱼ⁻¹ − 2) Ψ`
  on every configuration; `bethe_ansatz_periodic_eigenvector_of_bethe_equations` is the same with
  the scattering-phase form of the Bethe equations and nonvanishing pair numerators.

Assumptions: `zⱼ ≠ 0`; the Bethe equations (multiplicative form, or the quotient form together
with `N(zⱼ, z_k) ≠ 0` for `j ≠ k`). At least one magnon (`m + 1` slots); `L` arbitrary.

Proof sketch: (i) a bond flips only when its two spins differ; reindex the right hops by the
down sites and the left hops by the down sites shifted by the rotation; a free hop gives the
amplitude at `x ± eⱼ` (with a change of chart through the winding relation at the seam), and a
blocked hop is exactly a draft contact or the seam contact. (ii) Split the ordered pair product
off the first slot of `σ` and off the last slot of `finRotate.trans σ`; `sign finRotate = (−1)^m`.
Headline: the draft `bethe_line_hamiltonian_wave` gives the line operator, the seam term vanishes by
the draft contact relation in the wound chart, and the draft winding theorem supplies `hWind`.

Not covered: that the state is nonzero (it vanishes e.g. when two `zⱼ` coincide; the test file
exhibits nonzero cases), existence of solutions of the Bethe equations, completeness of the
Bethe states, real momenta / string solutions, and the thermodynamic limit.
Catalogue id: CD-04. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- Two-magnon scattering phase `S(a, b) = −N(a, b)/N(b, a)` with `N = bethePairNumerator`. -/
noncomputable def betheScatteringPhase (a b : ℂ) : ℂ :=
  -(bethePairNumerator a b / bethePairNumerator b a)

/-- Bethe equations without denominators:
`z_j^L ∏_{k≠j} (−N(z_k, z_j)) = ∏_{k≠j} N(z_j, z_k)` for every magnon `j`. -/
def betheEquationsMul {m : ℕ} (L : ℕ) (z : Fin m → ℂ) : Prop :=
  ∀ j, z j ^ L * ∏ k ∈ Finset.univ.erase j, (-bethePairNumerator (z k) (z j)) =
    ∏ k ∈ Finset.univ.erase j, bethePairNumerator (z j) (z k)

/-- Bethe equations `z_j^L = ∏_{k≠j} S(z_j, z_k)` for every magnon `j`. -/
def betheEquations {m : ℕ} (L : ℕ) (z : Fin m → ℂ) : Prop :=
  ∀ j, z j ^ L = ∏ k ∈ Finset.univ.erase j, betheScatteringPhase (z j) (z k)

theorem bethe_ordered_pairs_prod {m : ℕ} (a : Fin m → ℂ) :
    ∏ p ∈ betheOrderedPairs m, bethePairNumerator (a p.1) (a p.2) =
      ∏ p : Fin m, ∏ q : Fin m, if p < q then bethePairNumerator (a p) (a q) else 1 := by
  rw [betheOrderedPairs, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]

theorem bethe_ordered_pairs_prod_first {m : ℕ} (a : Fin (m + 1) → ℂ) :
    ∏ p ∈ betheOrderedPairs (m + 1), bethePairNumerator (a p.1) (a p.2) =
      (∏ q : Fin m, bethePairNumerator (a 0) (a q.succ)) *
        ∏ p ∈ betheOrderedPairs m, bethePairNumerator (a p.1.succ) (a p.2.succ) := by
  rw [bethe_ordered_pairs_prod, bethe_ordered_pairs_prod (fun k => a k.succ)]
  simp [Fin.prod_univ_succ, Fin.succ_pos, Fin.succ_lt_succ_iff]

theorem bethe_ordered_pairs_prod_last {m : ℕ} (a : Fin (m + 1) → ℂ) :
    ∏ p ∈ betheOrderedPairs (m + 1), bethePairNumerator (a p.1) (a p.2) =
      (∏ p ∈ betheOrderedPairs m, bethePairNumerator (a p.1.castSucc) (a p.2.castSucc)) *
        ∏ q : Fin m, bethePairNumerator (a q.castSucc) (a (Fin.last m)) := by
  rw [bethe_ordered_pairs_prod, bethe_ordered_pairs_prod (fun k => a k.castSucc)]
  have hlast : ∀ i : Fin m, ¬ Fin.last m < i.castSucc := fun i =>
    not_lt.mpr (Fin.castSucc_lt_last i).le
  simp [hlast, Fin.prod_univ_castSucc, Fin.castSucc_lt_last, Fin.castSucc_lt_castSucc_iff,
    Finset.prod_mul_distrib]

theorem bethe_finRotate_castSucc {m : ℕ} (q : Fin m) :
    finRotate (m + 1) q.castSucc = q.succ := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last q).ne]
  simp

theorem bethe_prod_erase_perm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (g : Fin (m + 1) → ℂ) :
    ∏ k ∈ Finset.univ.erase (σ 0), g k = ∏ q : Fin m, g (σ q.succ) := by
  symm
  refine Finset.prod_nbij (fun q => σ q.succ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q _
    simp [Fin.succ_ne_zero]
  · intro p _ q _ h
    exact Fin.succ_injective _ (σ.injective h)
  · intro k hk
    have hk0 : σ.symm k ≠ 0 := by
      intro h
      apply (Finset.mem_erase.mp hk).1
      rw [← h, Equiv.apply_symm_apply]
    refine ⟨(σ.symm k).pred hk0, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    simp

/-- The amplitude at σ factorizes off the first slot. -/
theorem bethe_amplitude_first {m : ℕ} (z : Fin (m + 1) → ℂ) (σ : Equiv.Perm (Fin (m + 1))) :
    betheScatteringAmplitude z σ =
      ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) *
        ((∏ q : Fin m, bethePairNumerator (z (σ 0)) (z (σ q.succ))) *
          ∏ p ∈ betheOrderedPairs m,
            bethePairNumerator (z (σ p.1.succ)) (z (σ p.2.succ))) := by
  unfold betheScatteringAmplitude
  rw [bethe_ordered_pairs_prod_first (fun k => z (σ k))]

theorem bethe_amplitude_rotated {m : ℕ} (z : Fin (m + 1) → ℂ) (σ : Equiv.Perm (Fin (m + 1))) :
    betheScatteringAmplitude z ((finRotate (m + 1)).trans σ) =
      (-1) ^ m * ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) *
        ((∏ p ∈ betheOrderedPairs m,
            bethePairNumerator (z (σ p.1.succ)) (z (σ p.2.succ))) *
          ∏ q : Fin m, bethePairNumerator (z (σ q.succ)) (z (σ 0))) := by
  unfold betheScatteringAmplitude
  rw [bethe_ordered_pairs_prod_last (fun k => z ((finRotate (m + 1)).trans σ k)),
    Equiv.Perm.sign_trans, sign_finRotate]
  simp only [Equiv.trans_apply, bethe_finRotate_castSucc, finRotate_last, Nat.add_sub_cancel]
  push_cast
  ring


/-- (ii, ⇐) The multiplicative Bethe equations give the drafts' winding relation for the product
amplitudes, with no nonvanishing assumption. -/
theorem bethe_amplitude_winding_of_equations {m : ℕ} (L : ℕ) (z : Fin (m + 1) → ℂ)
    (hBetheEq : betheEquationsMul L z) (σ : Equiv.Perm (Fin (m + 1))) :
    betheScatteringAmplitude z σ =
      betheScatteringAmplitude z ((finRotate (m + 1)).trans σ) * z (σ 0) ^ L := by
  have h := hBetheEq (σ 0)
  rw [bethe_prod_erase_perm σ (fun k => -bethePairNumerator (z k) (z (σ 0))),
    bethe_prod_erase_perm σ (fun k => bethePairNumerator (z (σ 0)) (z k)), Finset.prod_neg,
    Finset.card_univ, Fintype.card_fin] at h
  rw [bethe_amplitude_first, bethe_amplitude_rotated]
  linear_combination (-(((↑(Equiv.Perm.sign σ) : ℤ) : ℂ)) *
    ∏ p ∈ betheOrderedPairs m, bethePairNumerator (z (σ p.1.succ)) (z (σ p.2.succ))) * h

/-- (ii, ⇒) The winding relation gives the Bethe equations when no pair numerator vanishes. -/
theorem bethe_equations_of_amplitude_winding {m : ℕ} (L : ℕ) (z : Fin (m + 1) → ℂ)
    (hN : ∀ j k, j ≠ k → bethePairNumerator (z j) (z k) ≠ 0)
    (hWind : ∀ σ : Equiv.Perm (Fin (m + 1)), betheScatteringAmplitude z σ =
      betheScatteringAmplitude z ((finRotate (m + 1)).trans σ) * z (σ 0) ^ L) :
    betheEquationsMul L z := by
  intro j
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
  have hσ : σ 0 = j := Equiv.swap_apply_left 0 j
  have h := hWind σ
  rw [bethe_amplitude_first, bethe_amplitude_rotated] at h
  have hQ : (∏ p ∈ betheOrderedPairs m,
      bethePairNumerator (z (σ p.1.succ)) (z (σ p.2.succ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    apply hN
    intro he
    exact hlt.ne (Fin.succ_injective _ (σ.injective he))
  have hsign : ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  have h' : (∏ q : Fin m, bethePairNumerator (z (σ 0)) (z (σ q.succ))) =
      (-1) ^ m * (∏ q : Fin m, bethePairNumerator (z (σ q.succ)) (z (σ 0))) * z (σ 0) ^ L := by
    apply mul_left_cancel₀ (mul_ne_zero hsign hQ)
    linear_combination h
  rw [← hσ, bethe_prod_erase_perm σ (fun k => -bethePairNumerator (z k) (z (σ 0))),
    bethe_prod_erase_perm σ (fun k => bethePairNumerator (z (σ 0)) (z k)), Finset.prod_neg,
    Finset.card_univ, Fintype.card_fin, h']
  ring

/-- (ii) For the product amplitudes the drafts' winding hypothesis is equivalent to the
multiplicative Bethe equations when no pair numerator vanishes. -/
theorem bethe_amplitude_winding_iff {m : ℕ} (L : ℕ) (z : Fin (m + 1) → ℂ)
    (hN : ∀ j k, j ≠ k → bethePairNumerator (z j) (z k) ≠ 0) :
    (∀ σ : Equiv.Perm (Fin (m + 1)), betheScatteringAmplitude z σ =
      betheScatteringAmplitude z ((finRotate (m + 1)).trans σ) * z (σ 0) ^ L) ↔
      betheEquationsMul L z :=
  ⟨bethe_equations_of_amplitude_winding L z hN, bethe_amplitude_winding_of_equations L z⟩

/-- With nonvanishing pair numerators the two forms of the Bethe equations agree. -/
theorem bethe_equations_mul_iff {m : ℕ} (L : ℕ) (z : Fin m → ℂ)
    (hN : ∀ j k, j ≠ k → bethePairNumerator (z j) (z k) ≠ 0) :
    betheEquationsMul L z ↔ betheEquations L z := by
  refine forall_congr' fun j => ?_
  have hD : (∏ k ∈ Finset.univ.erase j, (-bethePairNumerator (z k) (z j))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    exact neg_ne_zero.mpr (hN k j (Finset.ne_of_mem_erase hk))
  have hS : (∏ k ∈ Finset.univ.erase j, betheScatteringPhase (z j) (z k)) =
      (∏ k ∈ Finset.univ.erase j, bethePairNumerator (z j) (z k)) /
        ∏ k ∈ Finset.univ.erase j, (-bethePairNumerator (z k) (z j)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [betheScatteringPhase, div_neg]
  rw [hS, eq_div_iff hD]


/-! ### Spin-basis sector and ordered charts -/

/-- Down-spin sites of a Boolean configuration on the ring `Fin L`. -/
def xxxDownSites {L : ℕ} (s : Fin L → Bool) : Finset (Fin L) :=
  Finset.univ.filter fun i => s i = true

/-- Ordered integer coordinates `0 ≤ x₀ < ⋯ < x_{m-1} < L` of the down spins. -/
noncomputable def xxxOrderedSites {L m : ℕ} (s : Fin L → Bool)
    (hCard : (xxxDownSites s).card = m) : Fin m → ℤ :=
  fun k => (((xxxDownSites s).orderEmbOfFin hCard k : Fin L) : ℕ)

/-- Spin coefficients of a coordinate amplitude: `F` at the ordered down-spin coordinates on
the sector with `m` down spins, zero elsewhere. -/
noncomputable def xxxSectorState {L m : ℕ} (F : (Fin m → ℤ) → ℂ) (s : Fin L → Bool) : ℂ :=
  if hCard : (xxxDownSites s).card = m then F (xxxOrderedSites s hCard) else 0

/-- The sector state at a configuration equals `F` at any strictly increasing chart of its
down sites in `[0, L)`. -/
theorem xxx_sector_state_chart {L m : ℕ} (F : (Fin m → ℤ) → ℂ) (s : Fin L → Bool)
    (v : Fin m → ℤ) (hMono : StrictMono v) (hNonneg : ∀ k, 0 ≤ v k) (hLt : ∀ k, v k < L)
    (hSites : ∀ i : Fin L, s i = true ↔ ∃ k, v k = ((i : ℕ) : ℤ)) :
    xxxSectorState F s = F v := by
  classical
  let f : Fin m → Fin L := fun k => ⟨(v k).toNat, by have := hNonneg k; have := hLt k; omega⟩
  have hfv : ∀ k, (((f k : Fin L) : ℕ) : ℤ) = v k := fun k => by
    have := hNonneg k
    simp [f, this]
  have hf : StrictMono f := by
    intro a b hab
    have h1 := hMono hab
    have h2 := hfv a
    have h3 := hfv b
    change ((f a : ℕ)) < f b
    omega
  have hD : xxxDownSites s = Finset.univ.image f := by
    ext i
    simp only [xxxDownSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      hSites]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, Fin.ext (by have := hfv k; omega)⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, (hfv k).symm⟩
  have hCard : (xxxDownSites s).card = m := by
    rw [hD, Finset.card_image_of_injective _ hf.injective]
    simp
  have hemb : f = (xxxDownSites s).orderEmbOfFin hCard :=
    Finset.orderEmbOfFin_unique hCard
      (fun k => by rw [hD]; exact Finset.mem_image_of_mem f (Finset.mem_univ k)) hf
  simp only [xxxSectorState, hCard, ↓reduceDIte]
  congr 1
  funext k
  rw [xxxOrderedSites, ← hemb, hfv]

theorem xxx_ordered_sites_spec {L m : ℕ} (s : Fin L → Bool)
    (hCard : (xxxDownSites s).card = m) :
    StrictMono (xxxOrderedSites s hCard) ∧ (∀ k, 0 ≤ xxxOrderedSites s hCard k) ∧
      (∀ k, xxxOrderedSites s hCard k < L) ∧
      ∀ i : Fin L, s i = true ↔ ∃ k, xxxOrderedSites s hCard k = ((i : ℕ) : ℤ) := by
  refine ⟨?_, fun k => by simp [xxxOrderedSites], fun k => by simp [xxxOrderedSites], ?_⟩
  · intro a b hab
    have := ((xxxDownSites s).orderEmbOfFin hCard).strictMono hab
    simp only [xxxOrderedSites, Nat.cast_lt]
    exact this
  · intro i
    have hr := Finset.range_orderEmbOfFin (xxxDownSites s) hCard
    have hi : s i = true ↔ i ∈ Set.range ((xxxDownSites s).orderEmbOfFin hCard) := by
      rw [hr]
      simp [xxxDownSites]
    rw [hi, Set.mem_range]
    simp only [xxxOrderedSites, Nat.cast_inj, Fin.val_inj]

theorem xxx_swap_eq_self {L : ℕ} (s : Fin L → Bool) (a b : Fin L) (hSame : s a = s b) :
    s ∘ Equiv.swap a b = s := by
  funext i
  simp only [Function.comp_apply]
  rcases eq_or_ne i a with rfl | hia
  · simp [hSame]
  rcases eq_or_ne i b with rfl | hib
  · simp [hSame]
  rw [Equiv.swap_apply_of_ne_of_ne hia hib]

theorem xxx_swap_chart {L m : ℕ} (s : Fin L → Bool) (x : Fin m → ℤ)
    (hInj : Function.Injective x)
    (hSites : ∀ i : Fin L, s i = true ↔ ∃ k, x k = ((i : ℕ) : ℤ)) (j : Fin m) (a b : Fin L)
    (ha : x j = ((a : ℕ) : ℤ)) (hb : s b = false) (i : Fin L) :
    (s ∘ Equiv.swap a b) i = true ↔
      ∃ k, Function.update x j ((b : ℕ) : ℤ) k = ((i : ℕ) : ℤ) := by
  have hsa : s a = true := (hSites a).mpr ⟨j, ha⟩
  have hab : a ≠ b := by
    intro h
    rw [h, hb] at hsa
    exact Bool.false_ne_true hsa
  have hbx : ∀ k, x k ≠ ((b : ℕ) : ℤ) := by
    intro k hk
    have := (hSites b).mpr ⟨k, hk⟩
    rw [hb] at this
    exact Bool.false_ne_true this
  simp only [Function.comp_apply]
  rcases eq_or_ne i a with rfl | hia
  · rw [Equiv.swap_apply_left, hb]
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro k hk
    rcases eq_or_ne k j with rfl | hkj
    · rw [Function.update_self] at hk
      exact hab (Fin.ext (by exact_mod_cast hk.symm))
    · rw [Function.update_of_ne hkj] at hk
      exact hkj (hInj (hk.trans ha.symm))
  rcases eq_or_ne i b with rfl | hib
  · rw [Equiv.swap_apply_right, hsa]
    simp only [true_iff]
    exact ⟨j, Function.update_self _ _ _⟩
  rw [Equiv.swap_apply_of_ne_of_ne hia hib, hSites]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rcases eq_or_ne k j with rfl | hkj
    · exact absurd (Fin.ext (by exact_mod_cast hk.symm.trans ha)) hia
    · rw [Function.update_of_ne hkj, hk]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rcases eq_or_ne k j with rfl | hkj
    · rw [Function.update_self] at hk
      exact absurd (Fin.ext (by exact_mod_cast hk.symm)) hib
    · rwa [Function.update_of_ne hkj] at hk


theorem bethe_finRotate_eq_zero_iff {m : ℕ} (k : Fin (m + 1)) :
    finRotate (m + 1) k = 0 ↔ k = Fin.last m := by
  constructor
  · intro h
    by_contra hk
    have := coe_finRotate_of_ne_last hk
    rw [h] at this
    simp at this
  · rintro rfl
    exact finRotate_last

theorem bethe_finRotate_symm_zero {m : ℕ} : (finRotate (m + 1)).symm 0 = Fin.last m := by
  rw [Equiv.symm_apply_eq]
  exact finRotate_last.symm

/-- A free right neighbour: the moved configuration has coordinates `x + e_j`, after the
change of chart at the seam when the magnon crosses from site `L - 1` to site `0`. -/
theorem xxx_sector_move_right {L m : ℕ} (F : (Fin (m + 1) → ℤ) → ℂ)
    (hWind : ∀ y, F y = F (betheWoundCoordinates L y)) (s : Fin L → Bool)
    (x : Fin (m + 1) → ℤ) (hMono : StrictMono x) (hNonneg : ∀ k, 0 ≤ x k)
    (hLt : ∀ k, x k < L)
    (hSites : ∀ i : Fin L, s i = true ↔ ∃ k, x k = ((i : ℕ) : ℤ)) (j : Fin (m + 1))
    (a b : Fin L) (ha : x j = ((a : ℕ) : ℤ))
    (hb : ((b : ℕ) : ℤ) = if x j + 1 = L then 0 else x j + 1) (hFree : s b = false) :
    xxxSectorState F (s ∘ Equiv.swap a b) = F (Function.update x j (x j + 1)) := by
  have hbx : ∀ k, x k ≠ ((b : ℕ) : ℤ) := by
    intro k hk
    have := (hSites b).mpr ⟨k, hk⟩
    rw [hFree] at this
    exact Bool.false_ne_true this
  have hchart := xxx_swap_chart s x hMono.injective hSites j a b ha hFree
  by_cases hw : x j + 1 = L
  · simp only [hw, ↓reduceIte] at hb
    have hj : j = Fin.last m := by
      by_contra hne
      have h1 := hMono (Fin.lt_last_iff_ne_last.mpr hne)
      have h2 := hLt (Fin.last m)
      omega
    subst hj
    set ρ := finRotate (m + 1) with hρ
    set y := Function.update x (Fin.last m) ((b : ℕ) : ℤ) with hy
    set v := y ∘ ρ.symm with hv
    have hv0 : v 0 = 0 := by
      change y (ρ.symm 0) = 0
      rw [hρ, bethe_finRotate_symm_zero]
      simp [y, hb]
    have hvk : ∀ k, k ≠ 0 → v k = x (ρ.symm k) ∧ ((ρ.symm k : Fin (m + 1)) : ℕ) = k - 1 := by
      intro k hk
      have hne : ρ.symm k ≠ Fin.last m := by
        intro h
        apply hk
        rw [Equiv.symm_apply_eq] at h
        rw [h, hρ, finRotate_last]
      exact ⟨by simp [v, y, Function.update_of_ne hne], coe_finRotate_symm_of_ne_zero hk⟩
    have hvMono : StrictMono v := by
      intro a' b' hab
      have hb0 : b' ≠ 0 := by
        intro h
        rw [h] at hab
        exact absurd hab (Fin.not_lt_zero a')
      obtain ⟨hvb, -⟩ := hvk b' hb0
      by_cases ha0 : a' = 0
      · rw [ha0, hv0, hvb]
        have h1 := hNonneg (ρ.symm b')
        have h2 := hbx (ρ.symm b')
        rw [hb] at h2
        omega
      · obtain ⟨hva, hia⟩ := hvk a' ha0
        obtain ⟨-, hib⟩ := hvk b' hb0
        rw [hva, hvb]
        apply hMono
        rw [Fin.lt_def] at hab ⊢
        have : (a' : ℕ) ≠ 0 := fun h => ha0 (Fin.ext h)
        omega
    have hyb : ∀ k, 0 ≤ y k ∧ y k < L := by
      intro k
      simp only [y, Function.update_apply]
      split_ifs
      · have := hLt (Fin.last m)
        omega
      · exact ⟨hNonneg k, hLt k⟩
    have hvSites : ∀ i : Fin L, (s ∘ Equiv.swap a b) i = true ↔ ∃ k, v k = ((i : ℕ) : ℤ) := by
      intro i
      rw [hchart]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨ρ k, by simp [v, hk]⟩
      · rintro ⟨k, hk⟩
        exact ⟨ρ.symm k, hk⟩
    rw [xxx_sector_state_chart F _ v hvMono (fun k => (hyb _).1) (fun k => (hyb _).2) hvSites,
      hWind v]
    congr 1
    unfold betheWoundCoordinates
    have hvρ : v ∘ ρ = y := by
      funext k
      simp [v]
    rw [← hρ, hvρ, hv0, hw, zero_add]
    simp [y]
  · simp only [hw, ↓reduceIte] at hb
    rw [hb] at hchart
    have hvMono : StrictMono (Function.update x j (x j + 1)) := by
      intro a' b' hab
      simp only [Function.update_apply]
      split_ifs with h1 h2 h2
      · subst h1; subst h2; exact absurd hab (lt_irrefl _)
      · subst h1
        have := hMono hab
        have := hbx b'
        rw [hb] at this
        omega
      · subst h2
        have := hMono hab
        omega
      · exact hMono hab
    have hjL := hLt j
    refine xxx_sector_state_chart F _ _ hvMono (fun k => ?_) (fun k => ?_) hchart
    · simp only [Function.update_apply]
      split_ifs
      · have := hNonneg j; omega
      · exact hNonneg k
    · simp only [Function.update_apply]
      split_ifs
      · omega
      · exact hLt k


/-- A free left neighbour: the moved configuration has coordinates `x - e_j`, after the
change of chart at the seam when the magnon crosses from site `0` to site `L - 1`. -/
theorem xxx_sector_move_left {L m : ℕ} (F : (Fin (m + 1) → ℤ) → ℂ)
    (hWind : ∀ y, F y = F (betheWoundCoordinates L y)) (s : Fin L → Bool)
    (x : Fin (m + 1) → ℤ) (hMono : StrictMono x) (hNonneg : ∀ k, 0 ≤ x k)
    (hLt : ∀ k, x k < L)
    (hSites : ∀ i : Fin L, s i = true ↔ ∃ k, x k = ((i : ℕ) : ℤ)) (j : Fin (m + 1))
    (a b : Fin L) (ha : x j = ((a : ℕ) : ℤ))
    (hb : ((b : ℕ) : ℤ) = if x j = 0 then (L : ℤ) - 1 else x j - 1) (hFree : s b = false) :
    xxxSectorState F (s ∘ Equiv.swap b a) = F (Function.update x j (x j + -1)) := by
  rw [Equiv.swap_comm]
  have hbx : ∀ k, x k ≠ ((b : ℕ) : ℤ) := by
    intro k hk
    have := (hSites b).mpr ⟨k, hk⟩
    rw [hFree] at this
    exact Bool.false_ne_true this
  have hchart := xxx_swap_chart s x hMono.injective hSites j a b ha hFree
  by_cases hw : x j = 0
  · simp only [hw, ↓reduceIte] at hb
    have hj : j = 0 := by
      by_contra hne
      have h1 := hMono (Fin.pos_iff_ne_zero.mpr hne)
      have h2 := hNonneg 0
      omega
    subst hj
    set ρ := finRotate (m + 1) with hρ
    set y := Function.update x 0 ((b : ℕ) : ℤ) with hy
    set v := y ∘ ρ with hv
    have hvlast : v (Fin.last m) = (L : ℤ) - 1 := by
      change y (ρ (Fin.last m)) = _
      rw [hρ, finRotate_last]
      simp [y, hb]
    have hvk : ∀ k, k ≠ Fin.last m → v k = x (ρ k) ∧ ((ρ k : Fin (m + 1)) : ℕ) = k + 1 := by
      intro k hk
      have hne : ρ k ≠ 0 := fun h => hk ((bethe_finRotate_eq_zero_iff k).mp h)
      exact ⟨by simp [v, y, Function.update_of_ne hne], coe_finRotate_of_ne_last hk⟩
    have hvMono : StrictMono v := by
      intro a' b' hab
      have ha' : a' ≠ Fin.last m := Fin.lt_last_iff_ne_last.mp (lt_of_lt_of_le hab (Fin.le_last _))
      obtain ⟨hva, hia⟩ := hvk a' ha'
      by_cases hbl : b' = Fin.last m
      · rw [hbl, hvlast, hva]
        have h1 := hLt (ρ a')
        have h2 := hbx (ρ a')
        rw [hb] at h2
        omega
      · obtain ⟨hvb, hib⟩ := hvk b' hbl
        rw [hva, hvb]
        apply hMono
        rw [Fin.lt_def] at hab ⊢
        omega
    have hyb : ∀ k, 0 ≤ y k ∧ y k < L := by
      intro k
      have := hLt 0
      simp only [y, Function.update_apply]
      split_ifs
      · omega
      · exact ⟨hNonneg k, hLt k⟩
    have hvSites : ∀ i : Fin L, (s ∘ Equiv.swap a b) i = true ↔ ∃ k, v k = ((i : ℕ) : ℤ) := by
      intro i
      rw [hchart]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨ρ.symm k, by simp [v, hk]⟩
      · rintro ⟨k, hk⟩
        exact ⟨ρ k, hk⟩
    rw [xxx_sector_state_chart F _ v hvMono (fun k => (hyb _).1) (fun k => (hyb _).2) hvSites,
      hWind (Function.update x 0 (x 0 + -1))]
    congr 1
    funext k
    unfold betheWoundCoordinates
    rw [← hρ]
    by_cases hk : k = Fin.last m
    · rw [hk, Function.update_self, hvlast]
      simp [hw]
      ring
    · rw [Function.update_of_ne hk, (hvk k hk).1]
      have hne : ρ k ≠ 0 := fun h => hk ((bethe_finRotate_eq_zero_iff k).mp h)
      simp [Function.update_of_ne hne]
  · simp only [hw, ↓reduceIte] at hb
    rw [hb] at hchart
    have hvMono : StrictMono (Function.update x j (x j - 1)) := by
      intro a' b' hab
      simp only [Function.update_apply]
      split_ifs with h1 h2 h2
      · subst h1; subst h2; exact absurd hab (lt_irrefl _)
      · subst h1
        have := hMono hab
        omega
      · subst h2
        have := hMono hab
        have := hbx a'
        rw [hb] at this
        omega
      · exact hMono hab
    have hj0 := hNonneg j
    have hjL := hLt j
    rw [show x j + -1 = x j - 1 by ring]
    refine xxx_sector_state_chart F _ _ hvMono (fun k => ?_) (fun k => ?_) hchart
    · simp only [Function.update_apply]
      split_ifs
      · omega
      · exact hNonneg k
    · simp only [Function.update_apply]
      split_ifs
      · omega
      · exact hLt k


/-- The seam contact of the ring: magnons on sites `L - 1` and `0` cannot hop across the seam. -/
noncomputable def betheRingSeam {m : ℕ} (L : ℕ) (F : (Fin (m + 1) → ℤ) → ℂ)
    (x : Fin (m + 1) → ℤ) : ℂ :=
  if x (Fin.last m) + 1 = x 0 + L then
    F (Function.update x (Fin.last m) (x (Fin.last m) + 1)) +
      F (Function.update x 0 (x 0 + -1)) - 2 * F x
  else 0

/-- The drafts' line coordinate operator with the seam contact of the ring removed. -/
noncomputable def betheRingHamiltonian {m : ℕ} (L : ℕ) (F : (Fin (m + 1) → ℤ) → ℂ)
    (x : Fin (m + 1) → ℤ) : ℂ :=
  betheLineHamiltonian F x - betheRingSeam L F x

/-- The ring coordinate operator counts exactly the unblocked hops on the ring. -/
theorem bethe_ring_hamiltonian_free_moves {m : ℕ} (L : ℕ) (F : (Fin (m + 1) → ℤ) → ℂ)
    (x : Fin (m + 1) → ℤ) (hMono : StrictMono x) (hNonneg : ∀ k, 0 ≤ x k)
    (hLt : ∀ k, x k < L) :
    betheRingHamiltonian L F x =
      ∑ j, ((if ∃ k, x k = (if x j + 1 = L then 0 else x j + 1) then 0
              else F (Function.update x j (x j + 1)) - F x) +
            (if ∃ k, x k = (if x j = 0 then (L : ℤ) - 1 else x j - 1) then 0
              else F (Function.update x j (x j + -1)) - F x)) := by
  classical
  set Gp : Fin (m + 1) → ℂ := fun j => F (Function.update x j (x j + 1)) - F x with hGp
  set Gm : Fin (m + 1) → ℂ := fun j => F (Function.update x j (x j + -1)) - F x with hGm
  set seam : Prop := x (Fin.last m) + 1 = x 0 + L with hseamdef
  let intR : Fin (m + 1) → Prop := fun j => ∃ k : Fin (m + 1), (k : ℕ) = j + 1 ∧ x k = x j + 1
  let intL : Fin (m + 1) → Prop := fun j => ∃ k : Fin (m + 1), (k : ℕ) + 1 = j ∧ x j = x k + 1
  have hlt := fun a b : Fin (m + 1) => hMono.lt_iff_lt (a := a) (b := b)
  have hle := fun a b : Fin (m + 1) => hMono.le_iff_le (a := a) (b := b)
  have hseam : seam ↔ x (Fin.last m) = L - 1 ∧ x 0 = 0 := by
    have h1 := hLt (Fin.last m)
    have h2 := hNonneg 0
    constructor
    · intro h
      change x (Fin.last m) + 1 = x 0 + L at h
      omega
    · rintro ⟨h3, h4⟩
      change x (Fin.last m) + 1 = x 0 + L
      omega
  -- no magnon strictly between two consecutive slots
  have hnext : ∀ j k : Fin (m + 1), x k = x j + 1 → (k : ℕ) = j + 1 := by
    intro j k hk
    have hjk : j < k := (hlt j k).mp (by omega)
    rw [Fin.lt_def] at hjk
    by_contra hne
    let k' : Fin (m + 1) := ⟨j + 1, by omega⟩
    have h1 := (hlt j k').mpr (by rw [Fin.lt_def]; simp [k'])
    have h2 := (hlt k' k).mpr (by rw [Fin.lt_def]; simp [k']; omega)
    omega
  have hR : ∀ j, (∃ k, x k = (if x j + 1 = L then 0 else x j + 1)) ↔
      intR j ∨ (j = Fin.last m ∧ seam) := by
    intro j
    by_cases hw : x j + 1 = L
    · simp only [hw, ↓reduceIte]
      have hj : j = Fin.last m := by
        by_contra hne
        have h1 := hMono (Fin.lt_last_iff_ne_last.mpr hne)
        have h2 := hLt (Fin.last m)
        omega
      subst hj
      rw [hseam]
      constructor
      · rintro ⟨k, hk⟩
        right
        have h1 := (hle 0 k).mpr (Fin.zero_le k)
        have h2 := hNonneg 0
        exact ⟨rfl, by omega, by omega⟩
      · rintro (⟨k, -, hk⟩ | ⟨-, -, h0⟩)
        · have := hLt k
          omega
        · exact ⟨0, h0⟩
    · simp only [hw, ↓reduceIte]
      constructor
      · rintro ⟨k, hk⟩
        exact Or.inl ⟨k, hnext j k hk, hk⟩
      · rintro (⟨k, -, hk⟩ | ⟨rfl, hs⟩)
        · exact ⟨k, hk⟩
        · rw [hseam] at hs
          omega
  have hL : ∀ j, (∃ k, x k = (if x j = 0 then (L : ℤ) - 1 else x j - 1)) ↔
      intL j ∨ (j = 0 ∧ seam) := by
    intro j
    by_cases hw : x j = 0
    · simp only [hw, ↓reduceIte]
      have hj : j = 0 := by
        by_contra hne
        have h1 := hMono (Fin.pos_iff_ne_zero.mpr hne)
        have h2 := hNonneg 0
        omega
      subst hj
      rw [hseam]
      constructor
      · rintro ⟨k, hk⟩
        right
        have h1 := (hle k (Fin.last m)).mpr (Fin.le_last k)
        have h2 := hLt (Fin.last m)
        exact ⟨rfl, by omega, hw⟩
      · rintro (⟨k, -, hk⟩ | ⟨-, hl, -⟩)
        · have := hNonneg k
          omega
        · exact ⟨Fin.last m, hl⟩
    · simp only [hw, ↓reduceIte]
      constructor
      · rintro ⟨k, hk⟩
        exact Or.inl ⟨k, by have := hnext k j (by omega); omega, by omega⟩
      · rintro (⟨k, -, hk⟩ | ⟨rfl, hs⟩)
        · exact ⟨k, by omega⟩
        · rw [hseam] at hs
          omega
  have hexR : ∀ j, intR j → ¬ (j = Fin.last m ∧ seam) := by
    rintro j ⟨k, hk, -⟩ ⟨rfl, -⟩
    have := k.isLt
    simp at hk
    omega
  have hexL : ∀ j, intL j → ¬ (j = 0 ∧ seam) := by
    rintro j ⟨k, hk, -⟩ ⟨rfl, -⟩
    simp at hk
  have hpR : ∀ j, (if ∃ k, x k = (if x j + 1 = L then 0 else x j + 1) then 0 else Gp j) =
      Gp j - (if intR j then Gp j else 0) - (if j = Fin.last m ∧ seam then Gp j else 0) := by
    intro j
    by_cases h1 : intR j
    · rw [ite_eq_left ((hR j).mpr (Or.inl h1)), ite_eq_left h1, ite_eq_right (hexR j h1)]
      ring
    · by_cases h2 : j = Fin.last m ∧ seam
      · rw [ite_eq_left ((hR j).mpr (Or.inr h2)), ite_eq_right h1, ite_eq_left h2]
        ring
      · rw [ite_eq_right (fun h => ((hR j).mp h).elim h1 h2), ite_eq_right h1, ite_eq_right h2]
        ring
  have hpL : ∀ j, (if ∃ k, x k = (if x j = 0 then (L : ℤ) - 1 else x j - 1) then 0 else Gm j) =
      Gm j - (if intL j then Gm j else 0) - (if j = 0 ∧ seam then Gm j else 0) := by
    intro j
    by_cases h1 : intL j
    · rw [ite_eq_left ((hL j).mpr (Or.inl h1)), ite_eq_left h1, ite_eq_right (hexL j h1)]
      ring
    · by_cases h2 : j = 0 ∧ seam
      · rw [ite_eq_left ((hL j).mpr (Or.inr h2)), ite_eq_right h1, ite_eq_left h2]
        ring
      · rw [ite_eq_right (fun h => ((hL j).mp h).elim h1 h2), ite_eq_right h1, ite_eq_right h2]
        ring
  have hC1 : ∑ p ∈ betheLineContacts x, Gp p.1 = ∑ j, if intR j then Gp j else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, h1.symm, h2⟩
    · intro p hp q hq he
      have hp' := (Finset.mem_filter.mp hp).2.1
      have hq' := (Finset.mem_filter.mp hq).2.1
      refine Prod.ext he (Fin.ext ?_)
      rw [he] at hp'
      omega
    · intro j hj
      obtain ⟨k, hk, hx⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm, hx⟩, rfl⟩
  have hC2 : ∑ p ∈ betheLineContacts x, Gm p.2 = ∑ j, if intL j then Gm j else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, h1, h2⟩
    · intro p hp q hq he
      have hp' := (Finset.mem_filter.mp hp).2.1
      have hq' := (Finset.mem_filter.mp hq).2.1
      refine Prod.ext (Fin.ext ?_) he
      rw [he] at hp'
      omega
    · intro j hj
      obtain ⟨k, hk, hx⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨(k, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hx⟩, rfl⟩
  have hSR : (∑ j : Fin (m + 1), if j = Fin.last m ∧ seam then Gp j else 0) =
      if seam then Gp (Fin.last m) else 0 := by
    by_cases hs : seam <;> simp [hs]
  have hSL : (∑ j : Fin (m + 1), if j = 0 ∧ seam then Gm j else 0) =
      if seam then Gm 0 else 0 := by
    by_cases hs : seam <;> simp [hs]
  have e1 : (∑ j, (F (Function.update x j (x j + 1)) + F (Function.update x j (x j + -1)) -
      2 * F x)) = ∑ j, Gp j + ∑ j, Gm j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [hGp, hGm]; ring
  have e2 : (∑ p ∈ betheLineContacts x, (F (Function.update x p.1 (x p.1 + 1)) +
      F (Function.update x p.2 (x p.2 + -1)) - 2 * F x)) =
      (∑ j, if intR j then Gp j else 0) + ∑ j, if intL j then Gm j else 0 := by
    rw [← hC1, ← hC2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by simp only [hGp, hGm]; ring
  have e3 : betheRingSeam L F x = (if seam then Gp (Fin.last m) else 0) +
      (if seam then Gm 0 else 0) := by
    unfold betheRingSeam
    by_cases hs : seam
    · rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs]
      simp only [hGp, hGm]
      ring
    · rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs, add_zero]
  change _ = ∑ j, ((if ∃ k, x k = (if x j + 1 = L then 0 else x j + 1) then 0 else Gp j) +
    (if ∃ k, x k = (if x j = 0 then (L : ℤ) - 1 else x j - 1) then 0 else Gm j))
  simp only [hpR, hpL, Finset.sum_add_distrib, Finset.sum_sub_distrib, hSR, hSL]
  unfold betheRingHamiltonian betheLineHamiltonian
  rw [e1, e2, e3]
  ring


theorem xxx_finRotate_val {n : ℕ} (i : Fin (n + 1)) :
    (((finRotate (n + 1) i : Fin (n + 1)) : ℕ) : ℤ) =
      if ((i : ℕ) : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) then 0 else ((i : ℕ) : ℤ) + 1 := by
  rw [coe_finRotate]
  have hi := i.isLt
  by_cases h : i = Fin.last n
  · have : (i : ℕ) = n := by rw [h]; rfl
    simp [h]
  · have : (i : ℕ) ≠ n := fun e => h (Fin.ext e)
    rw [ite_eq_right h, ite_eq_right (by push_cast; omega)]
    push_cast
    rfl

theorem xxx_finRotate_symm_val {n : ℕ} (i : Fin (n + 1)) :
    ((((finRotate (n + 1)).symm i : Fin (n + 1)) : ℕ) : ℤ) =
      if ((i : ℕ) : ℤ) = 0 then ((n + 1 : ℕ) : ℤ) - 1 else ((i : ℕ) : ℤ) - 1 := by
  by_cases h : i = 0
  · subst h
    rw [bethe_finRotate_symm_zero]
    simp
  · have h' : (i : ℕ) ≠ 0 := fun e => h (Fin.ext e)
    rw [coe_finRotate_symm_of_ne_zero h, ite_eq_right (by omega)]
    omega

/-- (i) Reduction of the periodic spin-1/2 XXX exchange to the coordinate operator: on a
configuration with `m + 1` down spins, the spin Hamiltonian acting on the coefficients of a
winding-invariant coordinate amplitude is `J/2` times the drafts' line operator with the seam
contact removed, evaluated at the ordered down-spin coordinates. -/
theorem xxx_periodic_exchange_sector {L m : ℕ} (J : ℝ) (F : (Fin (m + 1) → ℤ) → ℂ)
    (hWind : ∀ y, F y = F (betheWoundCoordinates L y)) (s : Fin L → Bool)
    (hCard : (xxxDownSites s).card = m + 1) :
    xxxPeriodicExchange (finRotate L) J (xxxSectorState F) s =
      (J : ℂ) / 2 * betheRingHamiltonian L F (xxxOrderedSites s hCard) := by
  classical
  obtain ⟨hMono, hNonneg, hLt, hSites⟩ := xxx_ordered_sites_spec s hCard
  have hL : 0 < L := by
    have := hLt 0
    have := hNonneg 0
    omega
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  set x := xxxOrderedSites s hCard with hx
  set f := (xxxDownSites s).orderEmbOfFin hCard with hf
  set ρ := finRotate (n + 1) with hρ
  set Φ := xxxSectorState (L := n + 1) F with hΦdef
  have hΦ : Φ s = F x := by
    simp only [hΦdef, xxxSectorState, hCard, ↓reduceDIte]
    rfl
  have hxf : ∀ k, x k = (((f k : Fin (n + 1)) : ℕ) : ℤ) := fun k => rfl
  have hsumD : ∀ g : Fin (n + 1) → ℂ, (∑ i, if s i = true then g i else 0) = ∑ j, g (f j) := by
    intro g
    rw [← Finset.sum_filter]
    have hD := Finset.image_orderEmbOfFin_univ (xxxDownSites s) hCard
    calc (∑ i ∈ Finset.univ.filter (fun i => s i = true), g i)
        = ∑ i ∈ Finset.univ.image f, g i := by rw [hD]; rfl
      _ = ∑ j, g (f j) := Finset.sum_image (fun a _ b _ h => f.injective h)
  have hsplit : ∀ i, Φ (s ∘ Equiv.swap i (ρ i)) - Φ s =
      (if s i = true then (if s (ρ i) = true then 0 else Φ (s ∘ Equiv.swap i (ρ i)) - Φ s)
        else 0) +
      (if s (ρ i) = true then (if s i = true then 0 else Φ (s ∘ Equiv.swap i (ρ i)) - Φ s)
        else 0) := by
    intro i
    cases h1 : s i <;> cases h2 : s (ρ i) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
    · rw [xxx_swap_eq_self s _ _ (by rw [h1, h2]), sub_self]
    · rw [xxx_swap_eq_self s _ _ (by rw [h1, h2]), sub_self]
  unfold xxxPeriodicExchange
  congr 1
  rw [bethe_ring_hamiltonian_free_moves (n + 1) F x hMono hNonneg hLt,
    Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib, hsumD]
  rw [← Equiv.sum_comp ρ.symm]
  simp only [Equiv.apply_symm_apply]
  rw [hsumD, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  · have hcond : s (ρ (f j)) = true ↔
        ∃ k, x k = (if x j + 1 = ((n + 1 : ℕ) : ℤ) then 0 else x j + 1) := by
      rw [hSites, hρ, xxx_finRotate_val, ← hxf]
    by_cases hc : s (ρ (f j)) = true
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mpr h)), hΦ]
      congr 1
      exact xxx_sector_move_right F hWind s x hMono hNonneg hLt hSites j (f j) (ρ (f j)) rfl
          (by rw [hρ, xxx_finRotate_val]; rfl) (Bool.eq_false_iff.mpr hc)
  · have hcond : s (ρ.symm (f j)) = true ↔
        ∃ k, x k = (if x j = 0 then ((n + 1 : ℕ) : ℤ) - 1 else x j - 1) := by
      rw [hSites, hρ, xxx_finRotate_symm_val, ← hxf]
    by_cases hc : s (ρ.symm (f j)) = true
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mpr h)), hΦ]
      congr 1
      exact xxx_sector_move_left F hWind s x hMono hNonneg hLt hSites j (f j) (ρ.symm (f j)) rfl
          (by rw [hρ, xxx_finRotate_symm_val]; rfl) (Bool.eq_false_iff.mpr hc)


theorem bethe_wound_apply {m : ℕ} (L : ℕ) (y : Fin (m + 1) → ℤ) (k : Fin (m + 1)) :
    betheWoundCoordinates L y k =
      if k = Fin.last m then y 0 + L else y (finRotate (m + 1) k) := by
  unfold betheWoundCoordinates
  rw [Function.update_apply]
  rfl

theorem bethe_finRotate_eq_last_iff {m : ℕ} (k : Fin (m + 2)) :
    finRotate (m + 2) k = Fin.last (m + 1) ↔ (k : ℕ) = m := by
  rw [Fin.ext_iff, coe_finRotate, Fin.val_last]
  have := k.isLt
  split_ifs with h
  · simp [h]
  · have : (k : ℕ) ≠ m + 1 := fun e => h (Fin.ext e)
    omega

/-- At the seam contact the winding relation and the contact relation of the product
amplitudes make the removed seam hops cancel. -/
theorem bethe_ring_seam_wave {m : ℕ} (L : ℕ) (z : Fin (m + 1) → ℂ) (hz : ∀ i, z i ≠ 0)
    (hWind : ∀ y, betheBulkWave z (betheScatteringAmplitude z) y =
      betheBulkWave z (betheScatteringAmplitude z) (betheWoundCoordinates L y))
    (x : Fin (m + 1) → ℤ) :
    betheRingSeam L (betheBulkWave z (betheScatteringAmplitude z)) x = 0 := by
  set F := betheBulkWave z (betheScatteringAmplitude z) with hF
  unfold betheRingSeam
  split_ifs with hs
  swap
  · rfl
  cases m with
  | zero =>
    simp only [Fin.last_zero] at hs ⊢
    have hL : (L : ℤ) = 1 := by omega
    have h1 : betheWoundCoordinates L x = Function.update x 0 (x 0 + 1) := by
      funext k
      rw [Fin.fin_one_eq_zero k, bethe_wound_apply]
      simp [hL]
    have h2 : betheWoundCoordinates L (Function.update x 0 (x 0 + -1)) = x := by
      funext k
      rw [Fin.fin_one_eq_zero k, bethe_wound_apply]
      simp [hL]
    have e1 := hWind x
    have e2 := hWind (Function.update x 0 (x 0 + -1))
    rw [h1] at e1
    rw [h2] at e2
    rw [← e1, e2]
    ring
  | succ m' =>
    set ρ := finRotate (m' + 2) with hρ
    set i : Fin (m' + 2) := Fin.castSucc (Fin.last m') with hi
    set j : Fin (m' + 2) := Fin.last (m' + 1) with hj
    have hiv : (i : ℕ) = m' := by simp [i]
    have hij : (i : ℕ) + 1 = j := by simp [i, j]
    have hine : i ≠ j := fun h => by rw [h] at hij; omega
    have hρi : ρ i = j := (bethe_finRotate_eq_last_iff i).mpr hiv
    have hρ0 : ∀ k, ρ k = 0 ↔ k = j := bethe_finRotate_eq_zero_iff
    have hρj : ∀ k, ρ k = j ↔ k = i := fun k => by
      rw [bethe_finRotate_eq_last_iff, Fin.ext_iff, hiv]
    have hj0 : (0 : Fin (m' + 2)) ≠ j := by
      intro h
      have := congrArg Fin.val h
      simp [j] at this
    set w := betheWoundCoordinates L (Function.update x 0 (x 0 + -1)) with hw
    have hwk : ∀ k, k ≠ j → w k = x (ρ k) := by
      intro k hk
      rw [hw, bethe_wound_apply, ite_eq_right hk,
        Function.update_of_ne (fun h => hk ((hρ0 k).mp h))]
    have hwj : w j = x 0 + -1 + L := by
      rw [hw, bethe_wound_apply, ite_eq_left rfl, Function.update_self]
    have hwi : w i = x j := by rw [hwk i hine, hρi]
    have hcontact := bethe_scattering_wave_contact z hz w i j hij (by rw [hwi, hwj]; omega)
    have hA : Function.update w j (w j + 1) = betheWoundCoordinates L x := by
      funext k
      rw [bethe_wound_apply, Function.update_apply]
      by_cases hk : k = j
      · rw [ite_eq_left hk, ite_eq_left hk, hwj]
        ring
      · rw [ite_eq_right hk, ite_eq_right hk, hwk k hk]
    have hB : Function.update (Function.update w j (w j + 1)) i (w i + 1) =
        betheWoundCoordinates L (Function.update x j (x j + 1)) := by
      funext k
      rw [bethe_wound_apply, Function.update_apply, Function.update_apply]
      by_cases hki : k = i
      · subst hki
        rw [ite_eq_left rfl, ite_eq_right hine, hρi, Function.update_self, hwi]
      · rw [ite_eq_right hki]
        by_cases hk : k = j
        · rw [ite_eq_left hk, ite_eq_left hk, hwj, Function.update_of_ne hj0]
          ring
        · rw [ite_eq_right hk, ite_eq_right hk, hwk k hk,
            Function.update_of_ne (fun h => hki ((hρj k).mp h))]
    have e1 := hWind x
    have e2 := hWind (Function.update x j (x j + 1))
    rw [← hA] at e1
    rw [← hB] at e2
    have e3 : F (Function.update x 0 (x 0 + -1)) = F w := hWind _
    rw [e1, e2, e3]
    linear_combination hcontact

theorem xxx_down_sites_swap_card {L : ℕ} (s : Fin L → Bool) (a b : Fin L) :
    (xxxDownSites (s ∘ Equiv.swap a b)).card = (xxxDownSites s).card := by
  have h : xxxDownSites (s ∘ Equiv.swap a b) =
      (xxxDownSites s).map (Equiv.swap a b).symm.toEmbedding := by
    ext i
    simp [xxxDownSites, Finset.mem_map_equiv]
  rw [h, Finset.card_map]

/-- Headline (CD-04): a coordinate Bethe wave with the product scattering amplitudes, whose
nonzero quasi-momenta satisfy the multiplicative Bethe equations, is an eigenvector of the
periodic spin-1/2 XXX exchange with eigenvalue `(J/2) Σⱼ (zⱼ + zⱼ⁻¹ - 2)` (the polarized
energy subtracted). -/
theorem bethe_ansatz_periodic_eigenvector {m : ℕ} (L : ℕ) (J : ℝ) (z : Fin (m + 1) → ℂ)
    (hz : ∀ i, z i ≠ 0) (hBetheEq : betheEquationsMul L z) (s : Fin L → Bool) :
    xxxPeriodicExchange (finRotate L) J
        (xxxSectorState (betheBulkWave z (betheScatteringAmplitude z))) s =
      (J : ℂ) / 2 * (∑ j, (z j + (z j)⁻¹ - 2)) *
        xxxSectorState (betheBulkWave z (betheScatteringAmplitude z)) s := by
  classical
  set F := betheBulkWave z (betheScatteringAmplitude z) with hF
  have hWind : ∀ y, F y = F (betheWoundCoordinates L y) := fun y =>
    bethe_many_magnon_winding L z hz _ (bethe_amplitude_winding_of_equations L z hBetheEq) y
  by_cases hCard : (xxxDownSites s).card = m + 1
  · rw [xxx_periodic_exchange_sector J F hWind s hCard]
    unfold betheRingHamiltonian
    rw [bethe_line_hamiltonian_wave z hz, bethe_ring_seam_wave L z hz hWind]
    simp only [xxxSectorState, hCard, ↓reduceDIte]
    ring
  · have h0 : ∀ t : Fin L → Bool, (xxxDownSites t).card = (xxxDownSites s).card →
        xxxSectorState F t = 0 := by
      intro t ht
      simp only [xxxSectorState, ht, hCard, ↓reduceDIte]
    unfold xxxPeriodicExchange
    rw [h0 s rfl]
    simp [h0 _ (xxx_down_sites_swap_card s _ _)]

/-- The same eigenvector statement with the Bethe equations in the scattering-phase form
`z_j^L = ∏_{k ≠ j} S(z_j, z_k)`, assuming no pair numerator vanishes. -/
theorem bethe_ansatz_periodic_eigenvector_of_bethe_equations {m : ℕ} (L : ℕ) (J : ℝ)
    (z : Fin (m + 1) → ℂ) (hz : ∀ i, z i ≠ 0)
    (hN : ∀ j k, j ≠ k → bethePairNumerator (z j) (z k) ≠ 0)
    (hBethe : betheEquations L z) (s : Fin L → Bool) :
    xxxPeriodicExchange (finRotate L) J
        (xxxSectorState (betheBulkWave z (betheScatteringAmplitude z))) s =
      (J : ℂ) / 2 * (∑ j, (z j + (z j)⁻¹ - 2)) *
        xxxSectorState (betheBulkWave z (betheScatteringAmplitude z)) s :=
  bethe_ansatz_periodic_eigenvector L J z hz ((bethe_equations_mul_iff L z hN).mpr hBethe) s

end Coelestis.CondensedMatter
