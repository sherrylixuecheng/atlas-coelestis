import QM.ManyBody.SCF.OptimalDamping

/-!
# MF-12 · A Roothaan two-cycle for a repulsive interaction

Four spin orbitals `0 = 1↑, 1 = 1↓, 2 = 2↑, 3 = 2↓`, two electrons, zero one-body matrix, and the
on-site repulsion `U > 0` between the two spin orbitals of one site. The interaction is diagonal,
nonnegative and exchange symmetric. The two projectors with a doubly occupied site exchange under
exact Roothaan steps: the Fock matrix of each is `U` on its own site and zero on the other.
Hence nonconvergence of the Roothaan iteration does not require an attractive interaction.

For a diagonal interaction with vanishing `V_{aa,aa}` and a diagonal density, only the direct
terms of the Fock matrix survive (`fockMat_diagonal`).

Catalogue: MF-12 (complements MF-12.2). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.MeanField

open Matrix Set Filter QM.ManyBody
open scoped Topology ComplexOrder

/-- The site carrying each of the four spin orbitals. -/
def spinOrbitalSite : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- On-site repulsion weights in the product basis. -/
noncomputable def onsiteWeight (U : ℝ) (p : Fin 4 × Fin 4) : ℂ :=
  if p.1 ≠ p.2 ∧ spinOrbitalSite p.1 = spinOrbitalSite p.2 then (U : ℂ) else 0

/-- The projector in which site `x` is doubly occupied. -/
def doublyOccupied (x : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal (fun j => if spinOrbitalSite j = x then 1 else 0)

private theorem onsiteWeight_symm (U : ℝ) (i j : Fin 4) :
    onsiteWeight U (i, j) = onsiteWeight U (j, i) := by
  simp only [onsiteWeight, ne_eq, eq_comm]

private theorem onsiteWeight_self (U : ℝ) (i : Fin 4) : onsiteWeight U (i, i) = 0 := by
  simp [onsiteWeight]

/-- Fock matrix of a diagonal density for a symmetric diagonal interaction without self terms. -/
theorem fockMat_diagonal {M : ℕ} (w : Fin M × Fin M → ℂ) (hSymm : ∀ i j, w (i, j) = w (j, i))
    (hSelf : ∀ i, w (i, i) = 0) (d : Fin M → ℂ) :
    fockMat 0 (Matrix.diagonal w) (Matrix.diagonal d) =
      Matrix.diagonal (fun a => ∑ i, w (i, a) * d i) := by
  ext a b
  have hInner : ∀ i, ∑ k, (Matrix.diagonal w (i, a) (k, b) + Matrix.diagonal w (a, i) (b, k) -
      Matrix.diagonal w (i, a) (b, k) - Matrix.diagonal w (a, i) (k, b)) *
        Matrix.diagonal d i k =
      (Matrix.diagonal w (i, a) (i, b) + Matrix.diagonal w (a, i) (b, i) -
        Matrix.diagonal w (i, a) (b, i) - Matrix.diagonal w (a, i) (i, b)) * d i := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [Matrix.diagonal_apply_eq d i]
    · intro k _ hk
      rw [Matrix.diagonal_apply_ne d (Ne.symm hk), mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hFock : fockMat 0 (Matrix.diagonal w) (Matrix.diagonal d) a b =
      2⁻¹ * ∑ i, (Matrix.diagonal w (i, a) (i, b) + Matrix.diagonal w (a, i) (b, i) -
        Matrix.diagonal w (i, a) (b, i) - Matrix.diagonal w (a, i) (i, b)) * d i := by
    simp only [fockMat, Matrix.of_apply, Matrix.zero_apply, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hInner i
  rw [hFock]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hia : i = a
    · subst hia
      simp [hSelf]
    · have h1 : (i, a) ≠ (a, i) := fun h => hia (congrArg Prod.fst h)
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ h1,
        Matrix.diagonal_apply_ne _ (Ne.symm h1), hSymm a i]
      ring
  · rw [Matrix.diagonal_apply_ne _ hab]
    have hzero : ∀ i, (Matrix.diagonal w (i, a) (i, b) + Matrix.diagonal w (a, i) (b, i) -
        Matrix.diagonal w (i, a) (b, i) - Matrix.diagonal w (a, i) (i, b)) * d i = 0 := by
      intro i
      have h1 : (i, a) ≠ (i, b) := fun h => hab (congrArg Prod.snd h)
      have h2 : (a, i) ≠ (b, i) := fun h => hab (congrArg Prod.fst h)
      have h3 : (i, a) ≠ (b, i) := fun h =>
        hab ((congrArg Prod.snd h).trans (congrArg Prod.fst h))
      have h4 : (a, i) ≠ (i, b) := fun h =>
        hab ((congrArg Prod.fst h).trans (congrArg Prod.snd h))
      rw [Matrix.diagonal_apply_ne _ h1, Matrix.diagonal_apply_ne _ h2,
        Matrix.diagonal_apply_ne _ h3, Matrix.diagonal_apply_ne _ h4]
      ring
    rw [Finset.sum_eq_zero fun i _ => hzero i, mul_zero]

/-- The Fock energy at a doubly occupied site is `U` times the population of that site. -/
theorem onsite_fockPairing (U : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℂ) :
    fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied 0) Q =
        U * ((Q 0 0).re + (Q 1 1).re) ∧
      fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied 1) Q =
        U * ((Q 2 2).re + (Q 3 3).re) := by
  constructor <;>
  · rw [fockPairing, doublyOccupied,
      fockMat_diagonal _ (onsiteWeight_symm U) (onsiteWeight_self U)]
    simp [Fin.sum_univ_four, Matrix.diagonal_apply, onsiteWeight, spinOrbitalSite]
    ring

private theorem doublyOccupied_posSemidef (x : Fin 2) : (doublyOccupied x).PosSemidef := by
  rw [doublyOccupied, posSemidef_diagonal_iff]
  intro j
  split <;> simp

private theorem doublyOccupied_admissible (x : Fin 2) :
    doublyOccupied x ∈ hfDensitySet 4 2 := by
  have hc : 1 - doublyOccupied x = doublyOccupied (1 - x) := by
    ext j k
    fin_cases x <;> fin_cases j <;> fin_cases k <;>
      norm_num [doublyOccupied, spinOrbitalSite, Matrix.sub_apply, Matrix.one_apply,
        Matrix.diagonal_apply]
  change (doublyOccupied x).PosSemidef ∧ (1 - doublyOccupied x).PosSemidef ∧
    (doublyOccupied x).trace = ((2 : ℕ) : ℂ)
  refine ⟨doublyOccupied_posSemidef x, hc ▸ doublyOccupied_posSemidef (1 - x), ?_⟩
  fin_cases x <;>
    norm_num [doublyOccupied, spinOrbitalSite, Matrix.trace, Fin.sum_univ_four]

private theorem doublyOccupied_projector (x : Fin 2) :
    doublyOccupied x * doublyOccupied x = doublyOccupied x := by
  rw [doublyOccupied, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  split <;> simp

private theorem doublyOccupied_step {U : ℝ} (hU : 0 < U) (x : Fin 2) :
    IsMinOn (fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied x))
        (hfDensitySet 4 2) (doublyOccupied (1 - x)) ∧
      fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied x)
          (doublyOccupied (1 - x)) <
        fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied x)
          (doublyOccupied x) := by
  have hdiag : ∀ Q ∈ hfDensitySet 4 2, ∀ j : Fin 4, 0 ≤ (Q j j).re := fun Q hQ j =>
    (Complex.nonneg_iff.mp (hQ.1.diag_nonneg)).1
  fin_cases x
  · change IsMinOn (fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied 0))
        (hfDensitySet 4 2) (doublyOccupied 1) ∧
      fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied 0) (doublyOccupied 1) <
        fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied 0) (doublyOccupied 0)
    have h1 : fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied 0)
        (doublyOccupied 1) = 0 := by
      rw [(onsite_fockPairing U _).1]
      simp [doublyOccupied, spinOrbitalSite]
    have h0 : fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied 0)
        (doublyOccupied 0) = U * 2 := by
      rw [(onsite_fockPairing U _).1]
      norm_num [doublyOccupied, spinOrbitalSite]
    refine ⟨isMinOn_iff.mpr fun Q hQ => ?_, by rw [h1, h0]; linarith⟩
    rw [h1, (onsite_fockPairing U Q).1]
    exact mul_nonneg hU.le (add_nonneg (hdiag Q hQ 0) (hdiag Q hQ 1))
  · change IsMinOn (fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied 1))
        (hfDensitySet 4 2) (doublyOccupied 0) ∧
      fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied 1) (doublyOccupied 0) <
        fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied 1) (doublyOccupied 1)
    have h1 : fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied 1)
        (doublyOccupied 0) = 0 := by
      rw [(onsite_fockPairing U _).2]
      simp [doublyOccupied, spinOrbitalSite]
    have h0 : fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (doublyOccupied 1)
        (doublyOccupied 1) = U * 2 := by
      rw [(onsite_fockPairing U _).2]
      norm_num [doublyOccupied, spinOrbitalSite]
    refine ⟨isMinOn_iff.mpr fun Q hQ => ?_, by rw [h1, h0]; linarith⟩
    rw [h1, (onsite_fockPairing U Q).2]
    exact mul_nonneg hU.le (add_nonneg (hdiag Q hQ 2) (hdiag Q hQ 3))

/-- **Repulsive Roothaan two-cycle.** For every `U > 0` there is an alternating sequence of
admissible projectors, each an exact Roothaan step from the previous one with a strictly lower
Fock energy than staying put, that has no limit. -/
theorem roothaan_repulsive_two_cycle {U : ℝ} (hU : 0 < U) :
    ∃ D : ℕ → Matrix (Fin 4) (Fin 4) ℂ, D 0 ≠ D 1 ∧ (∀ k, D (k + 2) = D k) ∧
      (¬ ∃ A, Tendsto D atTop (𝓝 A)) ∧
      ∀ k, D k ∈ hfDensitySet 4 2 ∧ D k * D k = D k ∧
        IsMinOn (fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (D k))
          (hfDensitySet 4 2) (D (k + 1)) ∧
        fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (D k) (D (k + 1)) <
          fockPairing 0 (Matrix.diagonal (onsiteWeight U)) (D k) (D k) := by
  let D : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun k => doublyOccupied (if k % 2 = 0 then 0 else 1)
  have hne : doublyOccupied 0 ≠ doublyOccupied 1 := by
    intro h
    have h' := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 0 0) h
    norm_num [doublyOccupied, spinOrbitalSite] at h'
  have he (k : ℕ) : D (2 * k) = doublyOccupied 0 := by
    dsimp [D]
    simp [show (2 * k) % 2 = 0 by omega]
  have ho (k : ℕ) : D (2 * k + 1) = doublyOccupied 1 := by
    dsimp [D]
    simp [show (2 * k + 1) % 2 = 1 by omega]
  refine ⟨D, by simpa [D] using hne, ?_, ?_, ?_⟩
  · intro k
    dsimp [D]
    rw [show (k + 2) % 2 = k % 2 by omega]
  · rintro ⟨A, hA⟩
    have hEven : StrictMono (fun k : ℕ => 2 * k) := by
      intro a b hab
      change 2 * a < 2 * b
      omega
    have hOdd : StrictMono (fun k : ℕ => 2 * k + 1) := by
      intro a b hab
      change 2 * a + 1 < 2 * b + 1
      omega
    have h0 : Tendsto (fun _ : ℕ => doublyOccupied 0) atTop (𝓝 A) := by
      have h := hA.comp hEven.tendsto_atTop
      change Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 A) at h
      simpa only [he] using h
    have h1 : Tendsto (fun _ : ℕ => doublyOccupied 1) atTop (𝓝 A) := by
      have h := hA.comp hOdd.tendsto_atTop
      change Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 A) at h
      simpa only [ho] using h
    exact hne ((tendsto_nhds_unique tendsto_const_nhds h0).trans
      (tendsto_nhds_unique tendsto_const_nhds h1).symm)
  · intro k
    by_cases h : k % 2 = 0
    · have h0 : D k = doublyOccupied 0 := by simp [D, h]
      have h1 : D (k + 1) = doublyOccupied 1 := by
        simp [D, show (k + 1) % 2 = 1 by omega]
      rw [h0, h1]
      exact ⟨doublyOccupied_admissible 0, doublyOccupied_projector 0, doublyOccupied_step hU 0⟩
    · have h0 : D k = doublyOccupied 1 := by simp [D, h]
      have h1 : D (k + 1) = doublyOccupied 0 := by
        simp [D, show (k + 1) % 2 = 0 by omega]
      rw [h0, h1]
      exact ⟨doublyOccupied_admissible 1, doublyOccupied_projector 1, doublyOccupied_step hU 1⟩

end Coelestis.MeanField
