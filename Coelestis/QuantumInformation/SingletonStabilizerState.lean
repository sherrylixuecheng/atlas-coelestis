import CertBounds.Singleton

/-!
# QI-108 · Singleton bound for the pure distance of stabilizer states

For zero logical qudits the imported degenerate logical distance is vacuous.
Use instead the minimum weight of nonzero stabilizer vectors. If that pure
distance is at least d, the stabilizer intersects the local Pauli subspace
on any d−1 sites trivially. The rank of the direct sum fits inside the full
Pauli space and gives 2(d−1)≤n.
-/

namespace Coelestis.QuantumInformation

open CertBounds CertBounds.Spec Module

/-- The quantum Singleton ceiling for a pure additive stabilizer state. -/
theorem singleton_stabilizer_state {p m n d : ℕ} [Fact p.Prime] (hm : 0 < m) (hn : 0 < n)
    (C : AdditiveStabilizerCode p m n 0)
    (hpure : ∀ v ∈ C.S, v ≠ 0 → d ≤ wt v) :
    2 * (d - 1) ≤ n := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  let k := min (d - 1) n
  obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := k) (by dsimp [k]; simp)
  have hbot : C.S ⊓ loc p m X = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro v hv
    have hvS : v ∈ C.S := hv.1
    have hvX : v ∈ loc p m X := hv.2
    change v = 0
    by_contra hne
    have hsmall := wt_le_card hvX
    rw [hX] at hsmall
    have hdk := hpure v hvS hne
    dsimp [k] at hsmall
    omega
  have hdim : finrank (ZMod p) (Pauli p m n) = 2 * m * n := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
    ring
  have hr := Submodule.finrank_sup_add_finrank_inf_eq C.S (loc p m X)
  rw [hbot, finrank_bot, add_zero, C.rank, Nat.sub_zero] at hr
  have hTop := Submodule.finrank_mono (le_top : C.S ⊔ loc p m X ≤ ⊤)
  rw [finrank_top, hr, hdim] at hTop
  have hLocal := finrank_loc_ge (p := p) (m := m) X
  rw [hX] at hLocal
  have hl : m * (2 * k) ≤ m * n := by
    nlinarith [show 2 * m * n = m * n + m * n by ring]
  have hkn := Nat.le_of_mul_le_mul_left hl hm
  change 2 * min (d - 1) n ≤ n at hkn
  by_cases hdn : d - 1 ≤ n
  · simpa [min_eq_left hdn] using hkn
  · rw [min_eq_right (by omega)] at hkn
    omega

end Coelestis.QuantumInformation
