import Coelestis.Intermolecular.SAPT

/-!
# Tests for IM-06 · Symmetry-adapted perturbation theory

1. **The hypotheses can hold together.** A one-state example satisfies the hypotheses of the
   exact symmetrized energy formula, and a linear polarization function `Φ₀ + λ Φ₁` satisfies
   those of the first- and second-order statements.
2. **Known answer: direct minus exchange.** Two electrons in two orbitals (orbital `0` on
   monomer A, orbital `1` on monomer B), with the QM-13 antisymmetrizer. For the product state
   `Φ₀ = |0 1⟩`, `𝒜 Φ₀ = (|0 1⟩ − |1 0⟩)/2` and `⟨Φ₀|𝒜 Φ₀⟩ = 1/2`. For an arbitrary matrix
   `V` on two-electron configurations, the direct matrix element is `J = V(01, 01)`, the exchange
   matrix element is `K = V(01, 10)`, and the first-order SRS energy is `J − K`. When `V` is the
   physical Coulomb interaction, these are the usual Coulomb and exchange integrals.
-/

namespace Coelestis.Intermolecular.SAPTTest

open Matrix

/-! ### Test 1: non-vacuity -/

/-- The hypotheses of `symmetrized_energy_exact` hold together (one state, `H₀ = 0`, `V = 1`,
`𝒜 = 1`, `E₀ = 0`, `E = 1`), and the formula returns `E − E₀ = 1`. -/
example : (1 : ℂ) - ((0 : ℝ) : ℂ) =
    star ![(1 : ℂ)] ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ
      ![1])) / star ![(1 : ℂ)] ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ ![1]) :=
  symmetrized_energy_exact 0 1 1 ![1] ![1] 0 1 (by simp [IsHermitian])
    (by simp) (by simp) (by simp) (by simp [dotProduct])

/-- A linear polarization function satisfies the hypotheses of IM-06.4 and IM-06.5. -/
example (Φ₀ Φ₁ : Fin 2 → ℂ) : HasDerivAt (fun t : ℝ ↦ Φ₀ + t • Φ₁) Φ₁ 0 ∧
    ContinuousAt (fun t : ℝ ↦ Φ₀ + t • Φ₁) 0 ∧ (fun t : ℝ ↦ Φ₀ + t • Φ₁) 0 = Φ₀ := by
  have h : HasDerivAt (fun t : ℝ ↦ Φ₀ + t • Φ₁) Φ₁ 0 := by
    have := (hasDerivAt_id (0 : ℝ)).smul_const Φ₁ |>.const_add Φ₀
    simpa using this
  exact ⟨h, h.continuousAt, by simp⟩

/-! ### Test 2: two electrons, Coulomb minus exchange -/

/-- Electron 1 in orbital 0 (monomer A), electron 2 in orbital 1 (monomer B). -/
private def x₀ : Fin 2 → Fin 2 := ![0, 1]

/-- The exchanged configuration. -/
private def x₁ : Fin 2 → Fin 2 := ![1, 0]

/-- The product state `Φ₀ = |0 1⟩`. -/
private noncomputable def Φ₀ : (Fin 2 → Fin 2) → ℂ := Pi.single x₀ 1

private theorem perm_univ : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

private theorem comp_swap (x : Fin 2 → Fin 2) : x ∘ Equiv.swap 0 1 = ![x 1, x 0] := by
  funext i; fin_cases i <;> rfl

/-- `𝒜 Φ₀ = (|0 1⟩ − |1 0⟩)/2`. -/
private theorem anti_Φ₀ :
    antisymmetrizerMatrix (Fin 2) 2 *ᵥ Φ₀ = (1 / 2 : ℂ) • (Pi.single x₀ 1 - Pi.single x₁ 1) := by
  rw [antisymmetrizerMatrix, LinearMap.toMatrix'_mulVec, QM.ManyBody.anti_apply, perm_univ]
  funext z
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, QM.ManyBody.permL_apply,
    Equiv.Perm.sign_one, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), Function.comp_id,
    Equiv.Perm.coe_one, comp_swap, Φ₀, Pi.single_apply, Nat.factorial, smul_eq_mul]
  have hx : ∀ z : Fin 2 → Fin 2, (![z 1, z 0] = x₀ ↔ z = x₁) := by
    intro z; constructor
    · intro h; funext i; fin_cases i
      · exact congrFun h 1
      · exact congrFun h 0
    · rintro rfl; decide
  simp only [hx]
  push_cast
  split_ifs <;> ring

private theorem overlap_Φ₀ : exchangeOverlap (antisymmetrizerMatrix (Fin 2) 2) Φ₀ = 1 / 2 := by
  rw [exchangeOverlap, anti_Φ₀]
  simp [Φ₀, dotProduct, Pi.single_apply, x₀, x₁]

/-- For an arbitrary interaction matrix, `E_pol⁽¹⁾ = J`, `E_exch⁽¹⁾ = −K`, `E⁽¹⁾ = J − K`,
where `J` and `K` are the direct and exchange matrix elements. -/
private theorem direct_minus_exchange (V : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    polarizationEnergy1 V Φ₀ = V x₀ x₀ ∧
      exchangeEnergy1 V (antisymmetrizerMatrix (Fin 2) 2) Φ₀ = -V x₀ x₁ ∧
      srsEnergy1 V (antisymmetrizerMatrix (Fin 2) 2) Φ₀ = V x₀ x₀ - V x₀ x₁ := by
  have hPol : polarizationEnergy1 V Φ₀ = V x₀ x₀ := by
    rw [polarizationEnergy1, Φ₀, mulVec_single_one]
    simp [dotProduct, Pi.single_apply]
  have hNum : star Φ₀ ⬝ᵥ (V *ᵥ (antisymmetrizerMatrix (Fin 2) 2 *ᵥ Φ₀)) =
      (1 / 2 : ℂ) * (V x₀ x₀ - V x₀ x₁) := by
    rw [anti_Φ₀, mulVec_smul, mulVec_sub, mulVec_single_one, mulVec_single_one]
    simp [Φ₀, dotProduct, Pi.single_apply]
  refine ⟨hPol, ?_, ?_⟩
  · rw [exchangeEnergy1, hNum, hPol, overlap_Φ₀]; ring
  · rw [srsEnergy1, hNum, overlap_Φ₀]; ring

end Coelestis.Intermolecular.SAPTTest
