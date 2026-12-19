import Mathlib

/-!
# SM-102 · Bose–Einstein and Fermi–Dirac occupations

A finite set of single-particle levels `k : Fin n` with real energies `ε k` is in contact with a
particle and heat reservoir at inverse temperature `β` and chemical potential `μ` (grand
canonical ensemble of noninteracting particles). A many-particle configuration is an occupation
vector `ν`; its energy is `E(ν) = ∑ₖ εₖ νₖ`, its particle number `N(ν) = ∑ₖ νₖ` and its grand
canonical weight `exp(-β (E(ν) - μ N(ν)))`. Write `xₖ = exp(-β (εₖ - μ))`.

* **Fermions** (`ν : Fin n → Fin 2`, occupations 0 or 1): for every real `β, μ`,
  `Ξ_F = ∏ₖ (1 + xₖ)` and `⟨nₖ⟩ = 1 / (exp(β (εₖ - μ)) + 1)`, and
  `∂ log Ξ_F / ∂εₖ = -β ⟨nₖ⟩`.
* **Bosons** (`ν : Fin n → ℕ`): for `β > 0` the weights over `ℕⁿ` are summable iff `μ < εₖ` for
  every level. Under that hypothesis `Ξ_B = ∏ₖ (1 - xₖ)⁻¹`,
  `⟨nₖ⟩ = 1 / (exp(β (εₖ - μ)) - 1)` and `∂ log Ξ_B / ∂εₖ = -β ⟨nₖ⟩`.

`⟨nₖ⟩` is defined as the weighted sum of `νₖ` divided by the grand partition function (an
infinite sum `tsum` for bosons). The derivative statements vary one level energy `εₖ` with all
others fixed (`Function.update`).

Proof sketch (in `Coelestis.StatMech.BoseFermiOccupation`). The weight factorizes as `∏ₖ xₖ^{νₖ}`. For fermions, `Fintype.prod_sum` turns the
sum over `{0,1}ⁿ` into `∏ₖ (1 + xₖ)`; inserting the factor `νₖ` replaces the `k`-th factor by
`xₖ`. For bosons, each factor is a geometric series (`∑ m xᵐ = (1-x)⁻¹`, `∑ m m xᵐ = x/(1-x)²`);
the product of nonnegative summable families over `ℕⁿ` is summed by induction on `n` through
`ENNReal` (argument adapted from `vendor/NativeFockThermal`, `Native.Fock.hasSum_pi_prod`, MIT,
D. Englund). Summability forces `xₖ < 1` by restricting to configurations `Pi.single k m`.
`log Ξ` is a sum of one-level terms, so its partial derivative is the derivative of
`log (1 + xₖ)` or `-log (1 - xₖ)`.

Not covered: interacting particles, degenerate levels given as multiplicities (they can be listed
as separate levels), infinitely many levels, continuum densities of states, the thermodynamic
limit and Bose–Einstein condensation, and `β ≤ 0`. Catalogue id: SM-102.
-/

namespace Coelestis.StatMech

open scoped ENNReal

variable {n : ℕ}

/-- Total energy `∑ₖ εₖ νₖ` of an occupation vector. -/
def occEnergy (ε : Fin n → ℝ) (ν : Fin n → ℕ) : ℝ := ∑ k, ε k * (ν k : ℝ)

/-- Total particle number `∑ₖ νₖ` of an occupation vector. -/
def occNumber (ν : Fin n → ℕ) : ℝ := ∑ k, (ν k : ℝ)

/-- Grand canonical weight `exp(-β (E(ν) - μ N(ν)))`. -/
noncomputable def grandWeight (β μ : ℝ) (ε : Fin n → ℝ) (ν : Fin n → ℕ) : ℝ :=
  Real.exp (-β * (occEnergy ε ν - μ * occNumber ν))

/-- One-level fugacity factor `exp(-β (e - μ))`. -/
noncomputable def boltz (β μ e : ℝ) : ℝ := Real.exp (-β * (e - μ))

/-- Fermi–Dirac occupation `1 / (exp(β (e - μ)) + 1)`. -/
noncomputable def fermiDirac (β μ e : ℝ) : ℝ := 1 / (Real.exp (β * (e - μ)) + 1)

/-- Bose–Einstein occupation `1 / (exp(β (e - μ)) - 1)`. -/
noncomputable def boseEinstein (β μ e : ℝ) : ℝ := 1 / (Real.exp (β * (e - μ)) - 1)

/-- Fermionic grand partition function: sum over occupations in `{0,1}ⁿ`. -/
noncomputable def fermiXi (β μ : ℝ) (ε : Fin n → ℝ) : ℝ :=
  ∑ ν : Fin n → Fin 2, grandWeight β μ ε (fun j => (ν j : ℕ))

/-- Fermionic mean occupation of level `k`. -/
noncomputable def fermiMeanOcc (β μ : ℝ) (ε : Fin n → ℝ) (k : Fin n) : ℝ :=
  (∑ ν : Fin n → Fin 2, ((ν k : ℕ) : ℝ) * grandWeight β μ ε (fun j => (ν j : ℕ))) /
    fermiXi β μ ε

/-- Bosonic grand partition function: infinite sum over occupations in `ℕⁿ`. -/
noncomputable def boseXi (β μ : ℝ) (ε : Fin n → ℝ) : ℝ :=
  ∑' ν : Fin n → ℕ, grandWeight β μ ε ν

/-- Bosonic mean occupation of level `k`. -/
noncomputable def boseMeanOcc (β μ : ℝ) (ε : Fin n → ℝ) (k : Fin n) : ℝ :=
  (∑' ν : Fin n → ℕ, (ν k : ℝ) * grandWeight β μ ε ν) / boseXi β μ ε

variable {β μ : ℝ} {ε : Fin n → ℝ}

theorem fermiXi_eq_prod : fermiXi β μ ε = ∏ k, (1 + boltz β μ (ε k)) := by
  sorry

theorem fermi_meanOcc_eq (k : Fin n) :
    fermiMeanOcc β μ ε k = fermiDirac β μ (ε k) := by
  sorry

theorem fermi_hasDerivAt_logXi (k : Fin n) :
    HasDerivAt (fun t => Real.log (fermiXi β μ (Function.update ε k t)))
      (-β * fermiDirac β μ (ε k)) (ε k) := by
  sorry

theorem bose_summable_iff (hβ : 0 < β) :
    Summable (fun ν : Fin n → ℕ => grandWeight β μ ε ν) ↔ ∀ k, μ < ε k := by
  sorry

theorem boseXi_eq_prod (hβ : 0 < β) (hμ : ∀ k, μ < ε k) :
    boseXi β μ ε = ∏ k, (1 - boltz β μ (ε k))⁻¹ := by
  sorry

theorem bose_meanOcc_eq (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : Fin n) :
    boseMeanOcc β μ ε k = boseEinstein β μ (ε k) := by
  sorry

theorem bose_hasDerivAt_logXi (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : Fin n) :
    HasDerivAt (fun t => Real.log (boseXi β μ (Function.update ε k t)))
      (-β * boseEinstein β μ (ε k)) (ε k) := by
  sorry

theorem boltz_pos (β μ e : ℝ) : 0 < boltz β μ e := by
  sorry

/-- Proof auxiliary · Boltzmann factor is the reciprocal of the positive-exponent factor. -/
theorem boltz_mul_exp (β μ e : ℝ) : boltz β μ e * Real.exp (β * (e - μ)) = 1 := by
  sorry

/-- Proof auxiliary · Boltzmann factor is below one above the chemical potential at positive inverse temperature. -/
theorem boltz_lt_one (hβ : 0 < β) {e : ℝ} (hμ : μ < e) : boltz β μ e < 1 := by
  sorry

/-- Proof auxiliary · Fermi–Dirac occupation in terms of the Boltzmann factor. -/
theorem boltz_div_one_add_boltz (β μ e : ℝ) :
    boltz β μ e / (1 + boltz β μ e) = fermiDirac β μ e := by
  sorry

/-- Proof auxiliary · Bose–Einstein occupation in terms of the Boltzmann factor. -/
theorem boltz_div_one_sub_boltz (hβ : 0 < β) {e : ℝ} (hμ : μ < e) :
    boltz β μ e / (1 - boltz β μ e) = boseEinstein β μ e := by
  sorry

/-- Grand-canonical weight factors over modes. -/
theorem grandWeight_eq_prod (ν : Fin n → ℕ) :
    grandWeight β μ ε ν = ∏ k, boltz β μ (ε k) ^ ν k := by
  sorry

/-- Proof auxiliary · Occupation-weighted grand-canonical weight factors over modes. -/
theorem prod_occ_weight (k : Fin n) (ν : Fin n → ℕ) :
    (ν k : ℝ) * grandWeight β μ ε ν =
      ∏ j, (if j = k then (ν j : ℝ) else 1) * boltz β μ (ε j) ^ ν j := by
  sorry

/-- Proof auxiliary · Finite product splits off one distinguished factor. -/
theorem prod_ite_split (k : Fin n) (A B : Fin n → ℝ) :
    ∏ j, (if j = k then A j else B j) = A k * ∏ j ∈ Finset.univ.erase k, B j := by
  sorry

/-- Formalization result · Fermionic occupation numerator factors over modes. -/
theorem fermi_numerator_eq (k : Fin n) :
    ∑ ν : Fin n → Fin 2, ((ν k : ℕ) : ℝ) * grandWeight β μ ε (fun j => (ν j : ℕ)) =
      ∏ j, (if j = k then boltz β μ (ε j) else 1 + boltz β μ (ε j)) := by
  sorry

/-- Formalization result · Factorization of nonnegative extended-real occupation sums. -/
theorem tsum_occ_prod_ennreal (n : ℕ) (w : Fin n → ℕ → ℝ≥0∞) :
    (∑' ν : Fin n → ℕ, ∏ j, w j (ν j)) = ∏ j, ∑' m, w j m := by
  sorry

/-- Formalization result · Factorization of summable nonnegative real occupation weights. -/
theorem hasSum_occ_prod (f : Fin n → ℕ → ℝ) (s : Fin n → ℝ)
    (hf0 : ∀ j m, 0 ≤ f j m) (hf : ∀ j, HasSum (f j) (s j)) :
    HasSum (fun ν : Fin n → ℕ => ∏ j, f j (ν j)) (∏ j, s j) := by
  sorry

/-- Formalization result · Convergence and product formula for the bosonic partition sum. -/
theorem bose_hasSum (hβ : 0 < β) (hμ : ∀ k, μ < ε k) :
    HasSum (fun ν : Fin n → ℕ => grandWeight β μ ε ν) (∏ k, (1 - boltz β μ (ε k))⁻¹) := by
  sorry

/-- Formalization result · Convergence and product formula for the bosonic occupation numerator. -/
theorem bose_numerator_hasSum (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : Fin n) :
    HasSum (fun ν : Fin n → ℕ => (ν k : ℝ) * grandWeight β μ ε ν)
      (∏ j, if j = k then boltz β μ (ε j) / (1 - boltz β μ (ε j)) ^ 2
        else (1 - boltz β μ (ε j))⁻¹) := by
  sorry

end Coelestis.StatMech
