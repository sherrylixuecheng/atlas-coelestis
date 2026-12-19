import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

set_option autoImplicit false

/-!
# SM-101 · Equilibrium constant from molecular partition functions (proof)

Proofs of the statements in `CoelestisStatements/StatMech/MolecularEquilibriumConstant.lean`,
under the same names. The model is the one described there: finitely many internal levels per
species, `qᵢ = V τᵢ zᵢ` with a positive translational factor `τᵢ`, Maxwell–Boltzmann counting
`Z = ∏ᵢ (qᵢ e^{−βE₀ᵢ})^{Nᵢ}/Nᵢ!`, and `μᵢ = E₀ᵢ − β⁻¹ log (qᵢ/Nᵢ)`. Catalogue id SM-101
(proposed).

**Proof sketch.** Since `(n+1)! = (n+1) n!`, the ratio `Z(n+1)/Z(n)` is `q e^{−βE₀}/(n+1)`.
Taking `−β⁻¹ log` gives the exact chemical potential with no Stirling approximation. In the
mixture only the `i`-th summand of the free energy changes. For mass action, both sides of the
product identity are positive, so they agree exactly when their logarithms do. Expanding
`log ∏ (Nᵢ/V)^{νᵢ} = ∑ νᵢ log Nᵢ − ∑ νᵢ log V` and the same for `qᵢ` turns the identity into
`β ∑ νᵢ E₀ᵢ = ∑ νᵢ log qᵢ − ∑ νᵢ log Nᵢ`, which is `β` times `∑ νᵢ μᵢ = 0`. Finally
`qᵢ/V = τᵢ zᵢ`.
-/

namespace Coelestis.StatMech

open scoped BigOperators

variable {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, Fintype (L i)]

/-- Internal partition function `zᵢ = ∑ₗ exp(−β εᵢ(ℓ))` of species `i`, with its finitely many
internal levels `εᵢ(ℓ)` measured from the species' own reference energy `E₀ᵢ`. -/
noncomputable def internalPartition (β : ℝ) (ε : ∀ i, L i → ℝ) (i : ι) : ℝ :=
  ∑ l, Real.exp (-β * ε i l)

/-- Molecular partition function `qᵢ = V τᵢ zᵢ`: a translational factor proportional to the
volume (`τᵢ > 0`, for instance `Λᵢ⁻³`, supplied as data) times the internal partition function.
Energies are measured from `E₀ᵢ`. -/
noncomputable def molecularPartition (β V : ℝ) (τ : ι → ℝ) (ε : ∀ i, L i → ℝ) (i : ι) : ℝ :=
  V * τ i * internalPartition β ε i

/-- Chemical potential of an ideal species, `μ = E₀ − β⁻¹ log (q / N)`. -/
noncomputable def idealChemicalPotential (β E0 q N : ℝ) : ℝ :=
  E0 - β⁻¹ * Real.log (q / N)

/-- Canonical Helmholtz free energy of `n` indistinguishable independent molecules with
Maxwell–Boltzmann counting, `Z = (q e^{−βE₀})ⁿ / n!`, so `F = n E₀ − β⁻¹ log (qⁿ / n!)`. -/
noncomputable def idealSpeciesFreeEnergy (β E0 q : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * E0 - β⁻¹ * Real.log (q ^ n / (n.factorial : ℝ))

/-- Free energy of the ideal mixture: the canonical partition function factorizes over species. -/
noncomputable def idealMixtureFreeEnergy (β : ℝ) (E0 q : ι → ℝ) (n : ι → ℕ) : ℝ :=
  ∑ i, idealSpeciesFreeEnergy β (E0 i) (q i) (n i)

/-- Chemical equilibrium `∑ᵢ νᵢ μᵢ = 0` of the reaction with stoichiometric numbers `νᵢ`
(negative for reactants, positive for products) in the finite-level ideal mixture with
populations `Nᵢ` in volume `V`. -/
def chemicalEquilibrium (β V : ℝ) (τ : ι → ℝ) (ε : ∀ i, L i → ℝ) (E0 : ι → ℝ) (ν : ι → ℤ)
    (N : ι → ℝ) : Prop :=
  ∑ i, (ν i : ℝ) * idealChemicalPotential β (E0 i) (molecularPartition β V τ ε i) (N i) = 0

/-- Concentration equilibrium constant `K = ∏ᵢ (τᵢ zᵢ)^{νᵢ} · exp(−β ΔE₀)`,
`ΔE₀ = ∑ᵢ νᵢ E₀ᵢ`. It does not depend on the volume. -/
noncomputable def equilibriumConstant (β : ℝ) (τ : ι → ℝ) (ε : ∀ i, L i → ℝ) (E0 : ι → ℝ)
    (ν : ι → ℤ) : ℝ :=
  (∏ i, (τ i * internalPartition β ε i) ^ ν i) * Real.exp (-β * ∑ i, (ν i : ℝ) * E0 i)

/-- **Exact chemical potential (no Stirling).** Adding one molecule to `n` changes the canonical
free energy by `E₀ − β⁻¹ log (q/(n+1))`. -/
theorem idealSpeciesFreeEnergy_succ_sub (β E0 : ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    idealSpeciesFreeEnergy β E0 q (n + 1) - idealSpeciesFreeEnergy β E0 q n =
      idealChemicalPotential β E0 q ((n + 1 : ℕ) : ℝ) := by
  have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hfac' : (((n + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n + 1))
  have hsucc : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  unfold idealSpeciesFreeEnergy idealChemicalPotential
  rw [Real.log_div (pow_ne_zero _ hq.ne') hfac', Real.log_div (pow_ne_zero _ hq.ne') hfac,
    Real.log_div hq.ne' hsucc, Real.log_pow, Real.log_pow, Nat.factorial_succ, Nat.cast_mul,
    Real.log_mul hsucc hfac]
  push_cast
  ring

/-- In the ideal mixture, the chemical potential of species `i` is the same exact finite
difference: the other species do not contribute. -/
theorem idealMixtureFreeEnergy_update_succ_sub [DecidableEq ι] (β : ℝ) (E0 : ι → ℝ)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) (n : ι → ℕ) (i : ι) :
    idealMixtureFreeEnergy β E0 q (Function.update n i (n i + 1)) -
        idealMixtureFreeEnergy β E0 q n =
      idealChemicalPotential β (E0 i) (q i) ((n i + 1 : ℕ) : ℝ) := by
  unfold idealMixtureFreeEnergy
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp only [Function.update_self]
    exact idealSpeciesFreeEnergy_succ_sub β (E0 i) (hq i) (n i)
  · intro j _ hj
    simp only [Function.update_of_ne hj, sub_self]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **Law of mass action from chemical potentials.** For positive molecular partition
functions `qᵢ` and populations `Nᵢ`, `∑ᵢ νᵢ μᵢ = 0` holds exactly when
`∏ᵢ (Nᵢ/V)^{νᵢ} = ∏ᵢ (qᵢ/V)^{νᵢ} · exp(−β ∑ᵢ νᵢ E₀ᵢ)`. -/
theorem massAction_iff_chemicalEquilibrium {β V : ℝ} {E0 q N : ι → ℝ} (ν : ι → ℤ)
    (hβ : 0 < β) (hV : 0 < V) (hq : ∀ i, 0 < q i) (hN : ∀ i, 0 < N i) :
    ∑ i, (ν i : ℝ) * idealChemicalPotential β (E0 i) (q i) (N i) = 0 ↔
      ∏ i, (N i / V) ^ ν i =
        (∏ i, (q i / V) ^ ν i) * Real.exp (-β * ∑ i, (ν i : ℝ) * E0 i) := by
  have hLpos : 0 < ∏ i, (N i / V) ^ ν i :=
    Finset.prod_pos fun i _ => zpow_pos (div_pos (hN i) hV) _
  have hQpos : 0 < ∏ i, (q i / V) ^ ν i :=
    Finset.prod_pos fun i _ => zpow_pos (div_pos (hq i) hV) _
  have hRpos : 0 < (∏ i, (q i / V) ^ ν i) * Real.exp (-β * ∑ i, (ν i : ℝ) * E0 i) :=
    mul_pos hQpos (Real.exp_pos _)
  have hlogL : Real.log (∏ i, (N i / V) ^ ν i) =
      ∑ i, (ν i : ℝ) * Real.log (N i) - ∑ i, (ν i : ℝ) * Real.log V := by
    have hterm : ∀ i ∈ (Finset.univ : Finset ι), Real.log ((N i / V) ^ ν i) =
        (ν i : ℝ) * Real.log (N i) - (ν i : ℝ) * Real.log V := by
      intro i _
      rw [Real.log_zpow, Real.log_div (hN i).ne' hV.ne']
      ring
    rw [Real.log_prod fun i _ => (zpow_pos (div_pos (hN i) hV) _).ne',
      Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hlogR : Real.log ((∏ i, (q i / V) ^ ν i) * Real.exp (-β * ∑ i, (ν i : ℝ) * E0 i)) =
      ∑ i, (ν i : ℝ) * Real.log (q i) - ∑ i, (ν i : ℝ) * Real.log V -
        β * ∑ i, (ν i : ℝ) * E0 i := by
    have hterm : ∀ i ∈ (Finset.univ : Finset ι), Real.log ((q i / V) ^ ν i) =
        (ν i : ℝ) * Real.log (q i) - (ν i : ℝ) * Real.log V := by
      intro i _
      rw [Real.log_zpow, Real.log_div (hq i).ne' hV.ne']
      ring
    rw [Real.log_mul hQpos.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_prod fun i _ => (zpow_pos (div_pos (hq i) hV) _).ne',
      Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    ring
  have hμ : ∑ i, (ν i : ℝ) * idealChemicalPotential β (E0 i) (q i) (N i) =
      ∑ i, (ν i : ℝ) * E0 i -
        β⁻¹ * (∑ i, (ν i : ℝ) * Real.log (q i) - ∑ i, (ν i : ℝ) * Real.log (N i)) := by
    have hterm : ∀ i ∈ (Finset.univ : Finset ι),
        (ν i : ℝ) * idealChemicalPotential β (E0 i) (q i) (N i) =
          (ν i : ℝ) * E0 i -
            β⁻¹ * ((ν i : ℝ) * Real.log (q i) - (ν i : ℝ) * Real.log (N i)) := by
      intro i _
      rw [idealChemicalPotential, Real.log_div (hq i).ne' (hN i).ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
  rw [← Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr hLpos) (Set.mem_Ioi.mpr hRpos), hlogL,
    hlogR, hμ]
  set E := ∑ i, (ν i : ℝ) * E0 i
  set a := ∑ i, (ν i : ℝ) * Real.log (q i)
  set c := ∑ i, (ν i : ℝ) * Real.log (N i)
  set d := ∑ i, (ν i : ℝ) * Real.log V
  have key : β * (E - β⁻¹ * (a - c)) = β * E - (a - c) := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  constructor
  · intro h
    have h2 : β * E - (a - c) = 0 := by rw [← key, h, mul_zero]
    linarith
  · intro h
    have h2 : β * (E - β⁻¹ * (a - c)) = 0 := by rw [key]; linarith
    rcases mul_eq_zero.1 h2 with h0 | h0
    · exact absurd h0 hβ.ne'
    · exact h0

/-- `qᵢ / V = τᵢ zᵢ` does not depend on the volume. -/
theorem molecularPartition_div_volume {β V : ℝ} (hV : 0 < V) (τ : ι → ℝ)
    (ε : ∀ i, L i → ℝ) (i : ι) :
    molecularPartition β V τ ε i / V = τ i * internalPartition β ε i := by
  rw [molecularPartition, mul_assoc, mul_div_cancel_left₀ _ hV.ne']

/-- **Equilibrium constant from molecular partition functions.** In the finite-level ideal
mixture, chemical equilibrium holds exactly when `∏ᵢ (Nᵢ/V)^{νᵢ}` equals the
volume-independent constant `K = ∏ᵢ (τᵢ zᵢ)^{νᵢ} exp(−β ΔE₀)`. -/
theorem chemicalEquilibrium_iff_massAction [∀ i, Nonempty (L i)] {β V : ℝ} {τ : ι → ℝ}
    {ε : ∀ i, L i → ℝ} {E0 N : ι → ℝ} (ν : ι → ℤ) (hβ : 0 < β) (hV : 0 < V)
    (hTrans : ∀ i, 0 < τ i) (hN : ∀ i, 0 < N i) :
    chemicalEquilibrium β V τ ε E0 ν N ↔
      ∏ i, (N i / V) ^ ν i = equilibriumConstant β τ ε E0 ν := by
  have hq : ∀ i, 0 < molecularPartition β V τ ε i := fun i =>
    mul_pos (mul_pos hV (hTrans i))
      (Finset.sum_pos (fun l _ => Real.exp_pos _) Finset.univ_nonempty)
  have hprod : ∏ i, (molecularPartition β V τ ε i / V) ^ ν i =
      ∏ i, (τ i * internalPartition β ε i) ^ ν i :=
    Finset.prod_congr rfl fun i _ => by rw [molecularPartition_div_volume hV]
  rw [chemicalEquilibrium, massAction_iff_chemicalEquilibrium ν hβ hV hq hN, hprod,
    equilibriumConstant]

end Coelestis.StatMech
