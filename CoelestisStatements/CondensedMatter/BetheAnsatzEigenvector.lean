import CoelestisStatements.CondensedMatter.BetheLineHamiltonian
import CoelestisStatements.CondensedMatter.BetheManyMagnonWinding
import CoelestisStatements.CondensedMatter.BetheOneMagnonReduction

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
  sorry

theorem bethe_ordered_pairs_prod_first {m : ℕ} (a : Fin (m + 1) → ℂ) :
    ∏ p ∈ betheOrderedPairs (m + 1), bethePairNumerator (a p.1) (a p.2) =
      (∏ q : Fin m, bethePairNumerator (a 0) (a q.succ)) *
        ∏ p ∈ betheOrderedPairs m, bethePairNumerator (a p.1.succ) (a p.2.succ) := by
  sorry

theorem bethe_ordered_pairs_prod_last {m : ℕ} (a : Fin (m + 1) → ℂ) :
    ∏ p ∈ betheOrderedPairs (m + 1), bethePairNumerator (a p.1) (a p.2) =
      (∏ p ∈ betheOrderedPairs m, bethePairNumerator (a p.1.castSucc) (a p.2.castSucc)) *
        ∏ q : Fin m, bethePairNumerator (a q.castSucc) (a (Fin.last m)) := by
  sorry

theorem bethe_finRotate_castSucc {m : ℕ} (q : Fin m) :
    finRotate (m + 1) q.castSucc = q.succ := by
  sorry

theorem bethe_prod_erase_perm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (g : Fin (m + 1) → ℂ) :
    ∏ k ∈ Finset.univ.erase (σ 0), g k = ∏ q : Fin m, g (σ q.succ) := by
  sorry

/-- The amplitude at σ factorizes off the first slot. -/
theorem bethe_amplitude_first {m : ℕ} (z : Fin (m + 1) → ℂ) (σ : Equiv.Perm (Fin (m + 1))) :
    betheScatteringAmplitude z σ =
      ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) *
        ((∏ q : Fin m, bethePairNumerator (z (σ 0)) (z (σ q.succ))) *
          ∏ p ∈ betheOrderedPairs m,
            bethePairNumerator (z (σ p.1.succ)) (z (σ p.2.succ))) := by
  sorry

theorem bethe_amplitude_rotated {m : ℕ} (z : Fin (m + 1) → ℂ) (σ : Equiv.Perm (Fin (m + 1))) :
    betheScatteringAmplitude z ((finRotate (m + 1)).trans σ) =
      (-1) ^ m * ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) *
        ((∏ p ∈ betheOrderedPairs m,
            bethePairNumerator (z (σ p.1.succ)) (z (σ p.2.succ))) *
          ∏ q : Fin m, bethePairNumerator (z (σ q.succ)) (z (σ 0))) := by
  sorry

/-- (ii, ⇐) The multiplicative Bethe equations give the drafts' winding relation for the product
amplitudes, with no nonvanishing assumption. -/
theorem bethe_amplitude_winding_of_equations {m : ℕ} (L : ℕ) (z : Fin (m + 1) → ℂ)
    (hBetheEq : betheEquationsMul L z) (σ : Equiv.Perm (Fin (m + 1))) :
    betheScatteringAmplitude z σ =
      betheScatteringAmplitude z ((finRotate (m + 1)).trans σ) * z (σ 0) ^ L := by
  sorry

/-- (ii, ⇒) The winding relation gives the Bethe equations when no pair numerator vanishes. -/
theorem bethe_equations_of_amplitude_winding {m : ℕ} (L : ℕ) (z : Fin (m + 1) → ℂ)
    (hN : ∀ j k, j ≠ k → bethePairNumerator (z j) (z k) ≠ 0)
    (hWind : ∀ σ : Equiv.Perm (Fin (m + 1)), betheScatteringAmplitude z σ =
      betheScatteringAmplitude z ((finRotate (m + 1)).trans σ) * z (σ 0) ^ L) :
    betheEquationsMul L z := by
  sorry

/-- (ii) For the product amplitudes the drafts' winding hypothesis is equivalent to the
multiplicative Bethe equations when no pair numerator vanishes. -/
theorem bethe_amplitude_winding_iff {m : ℕ} (L : ℕ) (z : Fin (m + 1) → ℂ)
    (hN : ∀ j k, j ≠ k → bethePairNumerator (z j) (z k) ≠ 0) :
    (∀ σ : Equiv.Perm (Fin (m + 1)), betheScatteringAmplitude z σ =
      betheScatteringAmplitude z ((finRotate (m + 1)).trans σ) * z (σ 0) ^ L) ↔
      betheEquationsMul L z := by
  sorry

/-- With nonvanishing pair numerators the two forms of the Bethe equations agree. -/
theorem bethe_equations_mul_iff {m : ℕ} (L : ℕ) (z : Fin m → ℂ)
    (hN : ∀ j k, j ≠ k → bethePairNumerator (z j) (z k) ≠ 0) :
    betheEquationsMul L z ↔ betheEquations L z := by
  sorry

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
  sorry

theorem xxx_ordered_sites_spec {L m : ℕ} (s : Fin L → Bool)
    (hCard : (xxxDownSites s).card = m) :
    StrictMono (xxxOrderedSites s hCard) ∧ (∀ k, 0 ≤ xxxOrderedSites s hCard k) ∧
      (∀ k, xxxOrderedSites s hCard k < L) ∧
      ∀ i : Fin L, s i = true ↔ ∃ k, xxxOrderedSites s hCard k = ((i : ℕ) : ℤ) := by
  sorry

theorem xxx_swap_eq_self {L : ℕ} (s : Fin L → Bool) (a b : Fin L) (hSame : s a = s b) :
    s ∘ Equiv.swap a b = s := by
  sorry

theorem xxx_swap_chart {L m : ℕ} (s : Fin L → Bool) (x : Fin m → ℤ)
    (hInj : Function.Injective x)
    (hSites : ∀ i : Fin L, s i = true ↔ ∃ k, x k = ((i : ℕ) : ℤ)) (j : Fin m) (a b : Fin L)
    (ha : x j = ((a : ℕ) : ℤ)) (hb : s b = false) (i : Fin L) :
    (s ∘ Equiv.swap a b) i = true ↔
      ∃ k, Function.update x j ((b : ℕ) : ℤ) k = ((i : ℕ) : ℤ) := by
  sorry

theorem bethe_finRotate_eq_zero_iff {m : ℕ} (k : Fin (m + 1)) :
    finRotate (m + 1) k = 0 ↔ k = Fin.last m := by
  sorry

theorem bethe_finRotate_symm_zero {m : ℕ} : (finRotate (m + 1)).symm 0 = Fin.last m := by
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem xxx_finRotate_val {n : ℕ} (i : Fin (n + 1)) :
    (((finRotate (n + 1) i : Fin (n + 1)) : ℕ) : ℤ) =
      if ((i : ℕ) : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) then 0 else ((i : ℕ) : ℤ) + 1 := by
  sorry

theorem xxx_finRotate_symm_val {n : ℕ} (i : Fin (n + 1)) :
    ((((finRotate (n + 1)).symm i : Fin (n + 1)) : ℕ) : ℤ) =
      if ((i : ℕ) : ℤ) = 0 then ((n + 1 : ℕ) : ℤ) - 1 else ((i : ℕ) : ℤ) - 1 := by
  sorry

/-- (i) Reduction of the periodic spin-1/2 XXX exchange to the coordinate operator: on a
configuration with `m + 1` down spins, the spin Hamiltonian acting on the coefficients of a
winding-invariant coordinate amplitude is `J/2` times the drafts' line operator with the seam
contact removed, evaluated at the ordered down-spin coordinates. -/
theorem xxx_periodic_exchange_sector {L m : ℕ} (J : ℝ) (F : (Fin (m + 1) → ℤ) → ℂ)
    (hWind : ∀ y, F y = F (betheWoundCoordinates L y)) (s : Fin L → Bool)
    (hCard : (xxxDownSites s).card = m + 1) :
    xxxPeriodicExchange (finRotate L) J (xxxSectorState F) s =
      (J : ℂ) / 2 * betheRingHamiltonian L F (xxxOrderedSites s hCard) := by
  sorry

theorem bethe_wound_apply {m : ℕ} (L : ℕ) (y : Fin (m + 1) → ℤ) (k : Fin (m + 1)) :
    betheWoundCoordinates L y k =
      if k = Fin.last m then y 0 + L else y (finRotate (m + 1) k) := by
  sorry

theorem bethe_finRotate_eq_last_iff {m : ℕ} (k : Fin (m + 2)) :
    finRotate (m + 2) k = Fin.last (m + 1) ↔ (k : ℕ) = m := by
  sorry

/-- At the seam contact the winding relation and the contact relation of the product
amplitudes make the removed seam hops cancel. -/
theorem bethe_ring_seam_wave {m : ℕ} (L : ℕ) (z : Fin (m + 1) → ℂ) (hz : ∀ i, z i ≠ 0)
    (hWind : ∀ y, betheBulkWave z (betheScatteringAmplitude z) y =
      betheBulkWave z (betheScatteringAmplitude z) (betheWoundCoordinates L y))
    (x : Fin (m + 1) → ℤ) :
    betheRingSeam L (betheBulkWave z (betheScatteringAmplitude z)) x = 0 := by
  sorry

theorem xxx_down_sites_swap_card {L : ℕ} (s : Fin L → Bool) (a b : Fin L) :
    (xxxDownSites (s ∘ Equiv.swap a b)).card = (xxxDownSites s).card := by
  sorry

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
  sorry

/-- The same eigenvector statement with the Bethe equations in the scattering-phase form
`z_j^L = ∏_{k ≠ j} S(z_j, z_k)`, assuming no pair numerator vanishes. -/
theorem bethe_ansatz_periodic_eigenvector_of_bethe_equations {m : ℕ} (L : ℕ) (J : ℝ)
    (z : Fin (m + 1) → ℂ) (hz : ∀ i, z i ≠ 0)
    (hN : ∀ j k, j ≠ k → bethePairNumerator (z j) (z k) ≠ 0)
    (hBethe : betheEquations L z) (s : Fin L → Bool) :
    xxxPeriodicExchange (finRotate L) J
        (xxxSectorState (betheBulkWave z (betheScatteringAmplitude z))) s =
      (J : ℂ) / 2 * (∑ j, (z j + (z j)⁻¹ - 2)) *
        xxxSectorState (betheBulkWave z (betheScatteringAmplitude z)) s := by
  sorry

end Coelestis.CondensedMatter
