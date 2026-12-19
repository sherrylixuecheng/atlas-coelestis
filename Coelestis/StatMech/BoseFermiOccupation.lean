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

Proof sketch. The weight factorizes as `∏ₖ xₖ^{νₖ}`. For fermions, `Fintype.prod_sum` turns the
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

/-! ## One-level algebra -/

theorem boltz_pos (β μ e : ℝ) : 0 < boltz β μ e := Real.exp_pos _

theorem boltz_mul_exp (β μ e : ℝ) : boltz β μ e * Real.exp (β * (e - μ)) = 1 := by
  rw [boltz, ← Real.exp_add, show -β * (e - μ) + β * (e - μ) = 0 by ring, Real.exp_zero]

theorem boltz_lt_one (hβ : 0 < β) {e : ℝ} (hμ : μ < e) : boltz β μ e < 1 := by
  have h : 0 < β * (e - μ) := mul_pos hβ (sub_pos.mpr hμ)
  exact Real.exp_lt_one_iff.mpr (by linarith)

theorem boltz_div_one_add_boltz (β μ e : ℝ) :
    boltz β μ e / (1 + boltz β μ e) = fermiDirac β μ e := by
  have hx := boltz_mul_exp β μ e
  have hpos := boltz_pos β μ e
  have hE : 0 < Real.exp (β * (e - μ)) := Real.exp_pos _
  rw [fermiDirac, div_eq_div_iff (add_pos one_pos hpos).ne' (add_pos hE one_pos).ne']
  linear_combination hx

theorem boltz_div_one_sub_boltz (hβ : 0 < β) {e : ℝ} (hμ : μ < e) :
    boltz β μ e / (1 - boltz β μ e) = boseEinstein β μ e := by
  have hx := boltz_mul_exp β μ e
  have hpos := boltz_pos β μ e
  have hx1 := boltz_lt_one hβ hμ
  have hE1 : 1 < Real.exp (β * (e - μ)) := by
    by_contra hle
    push_neg at hle
    have := mul_le_mul_of_nonneg_left hle hpos.le
    rw [mul_one] at this
    linarith
  rw [boseEinstein, div_eq_div_iff (sub_pos.mpr hx1).ne' (sub_pos.mpr hE1).ne']
  linear_combination hx

/-! ## Factorization of the weight -/

theorem grandWeight_eq_prod (ν : Fin n → ℕ) :
    grandWeight β μ ε ν = ∏ k, boltz β μ (ε k) ^ ν k := by
  have hsum : -β * (occEnergy ε ν - μ * occNumber ν) =
      ∑ k, (ν k : ℝ) * (-β * (ε k - μ)) := by
    unfold occEnergy occNumber
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [grandWeight, hsum, Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [boltz, Real.exp_natCast_mul]

theorem prod_occ_weight (k : Fin n) (ν : Fin n → ℕ) :
    (ν k : ℝ) * grandWeight β μ ε ν =
      ∏ j, (if j = k then (ν j : ℝ) else 1) * boltz β μ (ε j) ^ ν j := by
  rw [grandWeight_eq_prod, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

theorem prod_ite_split (k : Fin n) (A B : Fin n → ℝ) :
    ∏ j, (if j = k then A j else B j) = A k * ∏ j ∈ Finset.univ.erase k, B j := by
  calc ∏ j, (if j = k then A j else B j)
      = (if k = k then A k else B k) *
          ∏ j ∈ Finset.univ.erase k, (if j = k then A j else B j) :=
        (Finset.mul_prod_erase Finset.univ (fun j => if j = k then A j else B j)
          (Finset.mem_univ k)).symm
    _ = A k * ∏ j ∈ Finset.univ.erase k, B j := by
        rw [if_pos rfl, Finset.prod_congr rfl
          (fun j (hj : j ∈ Finset.univ.erase k) =>
            (if_neg (Finset.ne_of_mem_erase hj) : (if j = k then A j else B j) = B j))]

/-! ## Fermions -/

theorem fermiXi_eq_prod : fermiXi β μ ε = ∏ k, (1 + boltz β μ (ε k)) := by
  have h : ∀ k, 1 + boltz β μ (ε k) = ∑ j : Fin 2, boltz β μ (ε k) ^ (j : ℕ) := by
    intro k
    simp [Fin.sum_univ_two]
  rw [fermiXi, Finset.prod_congr rfl fun k _ => h k, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun ν _ => grandWeight_eq_prod (fun j => (ν j : ℕ))

theorem fermi_numerator_eq (k : Fin n) :
    ∑ ν : Fin n → Fin 2, ((ν k : ℕ) : ℝ) * grandWeight β μ ε (fun j => (ν j : ℕ)) =
      ∏ j, (if j = k then boltz β μ (ε j) else 1 + boltz β μ (ε j)) := by
  have hsum : ∀ j, (if j = k then boltz β μ (ε j) else 1 + boltz β μ (ε j)) =
      ∑ b : Fin 2, (if j = k then ((b : ℕ) : ℝ) else 1) * boltz β μ (ε j) ^ (b : ℕ) := by
    intro j
    by_cases hj : j = k
    · simp [hj, Fin.sum_univ_two]
    · simp [hj, Fin.sum_univ_two]
  rw [Finset.prod_congr rfl fun j _ => hsum j, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun ν _ => prod_occ_weight k (fun j => (ν j : ℕ))

/-- Fermi–Dirac distribution: the grand canonical mean occupation of level `k`. -/
theorem fermi_meanOcc_eq (k : Fin n) :
    fermiMeanOcc β μ ε k = fermiDirac β μ (ε k) := by
  have hP : 0 < ∏ j ∈ Finset.univ.erase k, (1 + boltz β μ (ε j)) :=
    Finset.prod_pos fun j _ => add_pos one_pos (boltz_pos β μ (ε j))
  have hnum : ∏ j, (if j = k then boltz β μ (ε j) else 1 + boltz β μ (ε j)) =
      boltz β μ (ε k) * ∏ j ∈ Finset.univ.erase k, (1 + boltz β μ (ε j)) :=
    prod_ite_split k (fun j => boltz β μ (ε j)) (fun j => 1 + boltz β μ (ε j))
  have hden : ∏ j, (1 + boltz β μ (ε j)) =
      (1 + boltz β μ (ε k)) * ∏ j ∈ Finset.univ.erase k, (1 + boltz β μ (ε j)) :=
    (Finset.mul_prod_erase _ (fun j => 1 + boltz β μ (ε j)) (Finset.mem_univ k)).symm
  rw [fermiMeanOcc, fermi_numerator_eq, fermiXi_eq_prod, hnum, hden,
    mul_div_mul_right _ _ hP.ne', boltz_div_one_add_boltz]

/-- `⟨nₖ⟩ = -(1/β) ∂ log Ξ_F / ∂εₖ`, stated as `∂ log Ξ_F / ∂εₖ = -β ⟨nₖ⟩`. -/
theorem fermi_hasDerivAt_logXi (k : Fin n) :
    HasDerivAt (fun t => Real.log (fermiXi β μ (Function.update ε k t)))
      (-β * fermiDirac β μ (ε k)) (ε k) := by
  have hform : (fun t => Real.log (fermiXi β μ (Function.update ε k t))) =
      fun t => Real.log (1 + boltz β μ t) +
        ∑ j ∈ Finset.univ.erase k, Real.log (1 + boltz β μ (ε j)) := by
    funext t
    rw [fermiXi_eq_prod, Real.log_prod (s := Finset.univ)
        (f := fun j => 1 + boltz β μ (Function.update ε k t j))
        (fun j _ => (add_pos one_pos (boltz_pos β μ _)).ne'),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h1 : HasDerivAt (fun t => -β * (t - μ)) (-β * 1) (ε k) :=
    ((hasDerivAt_id' (ε k)).sub_const μ).const_mul (-β)
  have h2 : HasDerivAt (fun t => boltz β μ t) (boltz β μ (ε k) * (-β * 1)) (ε k) := h1.exp
  have h3 := (h2.const_add 1).log (add_pos one_pos (boltz_pos β μ (ε k))).ne'
  rw [hform]
  refine (h3.add_const _).congr_deriv ?_
  show boltz β μ (ε k) * (-β * 1) / (1 + boltz β μ (ε k)) = -β * fermiDirac β μ (ε k)
  rw [← boltz_div_one_add_boltz]
  ring

/-! ## Bosons -/

theorem tsum_occ_prod_ennreal (n : ℕ) (w : Fin n → ℕ → ℝ≥0∞) :
    (∑' ν : Fin n → ℕ, ∏ j, w j (ν j)) = ∏ j, ∑' m, w j m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, ih (fun j => w j.succ), ENNReal.tsum_mul_right]

theorem hasSum_occ_prod (f : Fin n → ℕ → ℝ) (s : Fin n → ℝ)
    (hf0 : ∀ j m, 0 ≤ f j m) (hf : ∀ j, HasSum (f j) (s j)) :
    HasSum (fun ν : Fin n → ℕ => ∏ j, f j (ν j)) (∏ j, s j) := by
  have hs0 (j : Fin n) : 0 ≤ s j := (hf j).nonneg (hf0 j)
  have ht : (∑' ν : Fin n → ℕ, ENNReal.ofReal (∏ j, f j (ν j))) =
      ENNReal.ofReal (∏ j, s j) := by
    simp only [ENNReal.ofReal_prod_of_nonneg (fun _ _ => hf0 _ _)]
    rw [tsum_occ_prod_ennreal n (fun j m => ENNReal.ofReal (f j m)),
      ENNReal.ofReal_prod_of_nonneg (fun j _ => hs0 j)]
    congr 1; funext j
    rw [← ENNReal.ofReal_tsum_of_nonneg (hf0 j) (hf j).summable, (hf j).tsum_eq]
  have hfin : (∑' ν : Fin n → ℕ, ENNReal.ofReal (∏ j, f j (ν j))) ≠ ⊤ := by
    rw [ht]; exact ENNReal.ofReal_ne_top
  have hh := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), ht,
    ENNReal.toReal_ofReal (Finset.prod_nonneg (fun j _ => hs0 j))] at hh
  simpa only [ENNReal.toReal_ofReal (Finset.prod_nonneg (fun _ _ => hf0 _ _))] using hh

theorem bose_hasSum (hβ : 0 < β) (hμ : ∀ k, μ < ε k) :
    HasSum (fun ν : Fin n → ℕ => grandWeight β μ ε ν) (∏ k, (1 - boltz β μ (ε k))⁻¹) := by
  have h := hasSum_occ_prod (fun k m => boltz β μ (ε k) ^ m)
    (fun k => (1 - boltz β μ (ε k))⁻¹)
    (fun k m => pow_nonneg (boltz_pos β μ (ε k)).le m)
    (fun k => hasSum_geometric_of_lt_one (boltz_pos β μ (ε k)).le (boltz_lt_one hβ (hμ k)))
  rw [show (fun ν : Fin n → ℕ => grandWeight β μ ε ν) =
      fun ν => ∏ k, boltz β μ (ε k) ^ ν k from funext grandWeight_eq_prod]
  exact h

/-- For `β > 0` the bosonic grand canonical sum over `ℕⁿ` converges iff `μ < εₖ` for all `k`. -/
theorem bose_summable_iff (hβ : 0 < β) :
    Summable (fun ν : Fin n → ℕ => grandWeight β μ ε ν) ↔ ∀ k, μ < ε k := by
  constructor
  · intro hs k
    have hinj : Function.Injective (fun m : ℕ => (Pi.single k m : Fin n → ℕ)) :=
      fun _ _ h => by simpa only [Pi.single_eq_same] using congrFun h k
    have h1 : Summable (fun m : ℕ => boltz β μ (ε k) ^ m) := by
      have h0 := hs.comp_injective hinj
      convert h0 using 1
      funext m
      show _ = grandWeight β μ ε (Pi.single k m)
      rw [grandWeight_eq_prod, Fintype.prod_eq_single k]
      · rw [Pi.single_eq_same]
      · intro j hj
        rw [Pi.single_eq_of_ne hj, pow_zero]
    have h3 : boltz β μ (ε k) < 1 := by
      have := summable_geometric_iff_norm_lt_one.mp h1
      rwa [Real.norm_of_nonneg (boltz_pos β μ (ε k)).le] at this
    have h4 : -β * (ε k - μ) < 0 := Real.exp_lt_one_iff.mp h3
    by_contra hle
    push_neg at hle
    nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr hle)]
  · intro hμ
    exact (bose_hasSum hβ hμ).summable

theorem boseXi_eq_prod (hβ : 0 < β) (hμ : ∀ k, μ < ε k) :
    boseXi β μ ε = ∏ k, (1 - boltz β μ (ε k))⁻¹ :=
  (bose_hasSum hβ hμ).tsum_eq

theorem bose_numerator_hasSum (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : Fin n) :
    HasSum (fun ν : Fin n → ℕ => (ν k : ℝ) * grandWeight β μ ε ν)
      (∏ j, if j = k then boltz β μ (ε j) / (1 - boltz β μ (ε j)) ^ 2
        else (1 - boltz β μ (ε j))⁻¹) := by
  have hf : ∀ j, HasSum (fun m : ℕ => (if j = k then (m : ℝ) else 1) * boltz β μ (ε j) ^ m)
      (if j = k then boltz β μ (ε j) / (1 - boltz β μ (ε j)) ^ 2
        else (1 - boltz β μ (ε j))⁻¹) := by
    intro j
    have hx0 : 0 ≤ boltz β μ (ε j) := (boltz_pos β μ (ε j)).le
    have hx1 : boltz β μ (ε j) < 1 := boltz_lt_one hβ (hμ j)
    by_cases hj : j = k
    · simp only [if_pos hj]
      exact hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hx0])
    · simp only [if_neg hj, one_mul]
      exact hasSum_geometric_of_lt_one hx0 hx1
  have h := hasSum_occ_prod
    (fun j m => (if j = k then (m : ℝ) else 1) * boltz β μ (ε j) ^ m)
    (fun j => if j = k then boltz β μ (ε j) / (1 - boltz β μ (ε j)) ^ 2
      else (1 - boltz β μ (ε j))⁻¹)
    (by
      intro j m
      exact mul_nonneg (by split_ifs <;> positivity) (pow_nonneg (boltz_pos β μ (ε j)).le m))
    hf
  rw [show (fun ν : Fin n → ℕ => (ν k : ℝ) * grandWeight β μ ε ν) =
      fun ν => ∏ j, (if j = k then (ν j : ℝ) else 1) * boltz β μ (ε j) ^ ν j from
    funext fun ν => prod_occ_weight k ν]
  exact h

/-- Bose–Einstein distribution: the grand canonical mean occupation of level `k`. -/
theorem bose_meanOcc_eq (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : Fin n) :
    boseMeanOcc β μ ε k = boseEinstein β μ (ε k) := by
  have hx1 : boltz β μ (ε k) < 1 := boltz_lt_one hβ (hμ k)
  have h1 : 1 - boltz β μ (ε k) ≠ 0 := (sub_pos.mpr hx1).ne'
  have hP : 0 < ∏ j ∈ Finset.univ.erase k, (1 - boltz β μ (ε j))⁻¹ :=
    Finset.prod_pos fun j _ => inv_pos.mpr (sub_pos.mpr (boltz_lt_one hβ (hμ j)))
  have hnum : (∏ j, if j = k then boltz β μ (ε j) / (1 - boltz β μ (ε j)) ^ 2
        else (1 - boltz β μ (ε j))⁻¹) =
      boltz β μ (ε k) / (1 - boltz β μ (ε k)) ^ 2 *
        ∏ j ∈ Finset.univ.erase k, (1 - boltz β μ (ε j))⁻¹ :=
    prod_ite_split k (fun j => boltz β μ (ε j) / (1 - boltz β μ (ε j)) ^ 2)
      (fun j => (1 - boltz β μ (ε j))⁻¹)
  have hden : ∏ j, (1 - boltz β μ (ε j))⁻¹ =
      (1 - boltz β μ (ε k))⁻¹ * ∏ j ∈ Finset.univ.erase k, (1 - boltz β μ (ε j))⁻¹ :=
    (Finset.mul_prod_erase _ (fun j => (1 - boltz β μ (ε j))⁻¹) (Finset.mem_univ k)).symm
  rw [boseMeanOcc, (bose_numerator_hasSum hβ hμ k).tsum_eq, boseXi_eq_prod hβ hμ, hnum, hden,
    mul_div_mul_right _ _ hP.ne', ← boltz_div_one_sub_boltz hβ (hμ k),
    div_inv_eq_mul, div_mul_eq_mul_div, pow_two, mul_div_mul_right _ _ h1]

/-- `⟨nₖ⟩ = -(1/β) ∂ log Ξ_B / ∂εₖ`, stated as `∂ log Ξ_B / ∂εₖ = -β ⟨nₖ⟩`. -/
theorem bose_hasDerivAt_logXi (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : Fin n) :
    HasDerivAt (fun t => Real.log (boseXi β μ (Function.update ε k t)))
      (-β * boseEinstein β μ (ε k)) (ε k) := by
  have hform : ∀ t, μ < t → Real.log (boseXi β μ (Function.update ε k t)) =
      -Real.log (1 - boltz β μ t) +
        ∑ j ∈ Finset.univ.erase k, Real.log (1 - boltz β μ (ε j))⁻¹ := by
    intro t ht
    have hμ' : ∀ j, μ < Function.update ε k t j := by
      intro j
      by_cases hj : j = k
      · rw [hj, Function.update_self]; exact ht
      · rw [Function.update_of_ne hj]; exact hμ j
    rw [boseXi_eq_prod hβ hμ', Real.log_prod (s := Finset.univ)
        (f := fun j => (1 - boltz β μ (Function.update ε k t j))⁻¹)
        (fun j _ => (inv_pos.mpr (sub_pos.mpr (boltz_lt_one hβ (hμ' j)))).ne'),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
      Real.log_inv]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h1 : HasDerivAt (fun t => -β * (t - μ)) (-β * 1) (ε k) :=
    ((hasDerivAt_id' (ε k)).sub_const μ).const_mul (-β)
  have h2 : HasDerivAt (fun t => boltz β μ t) (boltz β μ (ε k) * (-β * 1)) (ε k) := h1.exp
  have hx1 : boltz β μ (ε k) < 1 := boltz_lt_one hβ (hμ k)
  have h3 := (((h2.const_sub 1).log (sub_pos.mpr hx1).ne').neg).add_const
    (∑ j ∈ Finset.univ.erase k, Real.log (1 - boltz β μ (ε j))⁻¹)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
  · show -(-(boltz β μ (ε k) * (-β * 1)) / (1 - boltz β μ (ε k))) =
      -β * boseEinstein β μ (ε k)
    rw [← boltz_div_one_sub_boltz hβ (hμ k)]
    ring
  · filter_upwards [Ioi_mem_nhds (hμ k)] with t ht
    exact hform t ht

end Coelestis.StatMech
