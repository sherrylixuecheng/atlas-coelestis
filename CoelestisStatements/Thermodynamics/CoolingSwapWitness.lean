import CoelestisStatements.Thermodynamics.CoolingPowerBathFamily

/-!
# TH-35 · A cooling permutation protocol that satisfies the eventual radiation time law

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4.
Locators use the continuous arXiv v4 numbering: energy conservation and the work cap
(arXiv v4 eqs. (4)–(5)), the time law (arXiv v4 eq. (14), Suppl. eq. (60)).

The round-6 instance `mo_radiation_witness_hypotheses` used the identity protocol, which does not
cool. This module replaces it by a protocol that does.

**Protocol.** On the six-level witness system (ground `{0}`, five excited levels at energy `1`,
initially Gibbs at temperature `1`) coupled to the round-6 power-law bath at `β = 1`, the protocol
`moCoolSwap` is the permutation matrix of one transposition `|1, b₀⟩ ↔ |0, b_K⟩`: an excited
system level with the bath in its lowest level `b₀` (energy `0`) is exchanged with the ground
level and the bath in the level `b_K`, `K = ⌈e^{S(1)}⌉₊ + 1` (`moCoolLevel`). The bath level
`b_K` has energy `1 < E_K ≤ t`, so the transition costs work `E_K - 1 ≤ t - 1 = w` in one
direction and releases work in the other: the round-2 work cap holds with `w = t - 1`.

**Results.**
* `mo_final_excited_swap`: for any transposition `a ↔ b` with `a` excited and `b` in the ground
  space, the final excited population is the initial one minus `p(a)` plus `p(b)`.
* `mo_witness_temp_spec`: if `0 < p` is below the initial Gibbs value `5e^{-1}/(1+5e^{-1})`, then
  `T' = 1/ln(5(1-p)/p)` (`moWitnessTemp`) lies in `(0,1)` and its Gibbs excited population is `p`.
* `mo_radiation_cooling_witness`: for every `D ≥ 1` there is `t₁ ≥ 4` such that for every
  `t ≥ t₁` the swap protocol is doubly stochastic, satisfies the work cap with `w = t - 1`, lowers
  the excited population strictly below its initial Gibbs value, so `0 < T' < 1` (strictly below
  the initial temperature `1`), and the round-4 eventual radiation time law applies to it:
  `1/(2 (2ℓ/ℓ)^{D+1}) · t^{-(2D+1)} ≤ T'`. The other hypotheses are those of round 6.

Proof sketch. `y = swap a b x ⟺ x = swap a b y`, so the final population at `y` is `p(swap y)`;
on the excited set only `y = a` changes. `p(b) < p(a)` because `λ₀/λ₁ = e` and `E_K > 1`.
The level `K` exists below the cutoff because `e^{S(1)} + 2 ≤ e^{S(t)} ≤ e^{V²}` for `t ≥ 4`
(`S(t) ≥ 2 S(1)`, `e^{S(1)} ≥ 2`).

Not shown: tightness. One transposition removes only `p(a) - p(b) ≤ λ₁/Z_B` of excited
population, so `T'` stays close to `1` while the lower bound decays like `t^{-(2D+1)}`.
Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset
namespace Coelestis.Thermodynamics

section SwapProtocol

/-- Permutation matrix of the transposition `a ↔ b`: `P y x = 1` iff `y = swap a b x`. -/
def moSwapMatrix {α : Type*} [DecidableEq α] (a b : α) : Matrix α α ℝ :=
  fun y x => if y = Equiv.swap a b x then 1 else 0

theorem mo_swap_eq_iff {α : Type*} [DecidableEq α] (a b x y : α) :
    y = Equiv.swap a b x ↔ x = Equiv.swap a b y := by
  sorry

/-- The transposition matrix is doubly stochastic. -/
theorem mo_swap_matrix_stochastic {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    (∀ y x, 0 ≤ moSwapMatrix a b y x) ∧ (∀ y, ∑ x, moSwapMatrix a b y x = 1) ∧
      (∀ x, ∑ y, moSwapMatrix a b y x = 1) := by
  sorry

/-- Applying the transposition to a population vector: `∑ₓ f x P y x = f (swap a b y)`. -/
theorem mo_swap_matrix_apply {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) (a b y : α) :
    ∑ x, f x * moSwapMatrix a b y x = f (Equiv.swap a b y) := by
  sorry

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- Final excited population under a transposition, as a sum of permuted initial populations. -/
theorem mo_final_excited_swap_eq_sum (β : ℝ) (lam : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (a b : σ × ι) :
    moFinalExcited β lam E G (moSwapMatrix a b) =
      ∑ y ∈ univ.filter (fun y : σ × ι => y.1 ∉ G), moInitial β lam E (Equiv.swap a b y) := by
  sorry

/-- A transposition of an excited level `a` with a ground level `b` changes the excited
population by `p(b) - p(a)`. -/
theorem mo_final_excited_swap (β : ℝ) (lam : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    {a b : σ × ι} (ha : a.1 ∉ G) (hb : b.1 ∈ G) :
    moFinalExcited β lam E G (moSwapMatrix a b) =
      moFinalExcited β lam E G 1 - moInitial β lam E a + moInitial β lam E b := by
  sorry

/-- With positive populations and a nonempty excited set, the final excited population under a
transposition is positive. -/
theorem mo_final_excited_swap_pos [Nonempty ι] {β : ℝ} {lam : σ → ℝ} (E : ι → ℝ)
    {G : Finset σ} (a b : σ × ι) (hlam : ∀ s, 0 < lam s) {s₀ : σ} (hs₀ : s₀ ∉ G) (b₀ : ι) :
    0 < moFinalExcited β lam E G (moSwapMatrix a b) := by
  sorry

end SwapProtocol

section CoolingWitness

/-- Bath level used by the cooling swap: `K = ⌈e^{S(1)}⌉₊ + 1`, clamped to the cutoff `n`. -/
noncomputable def moCoolLevel (α V ν : ℝ) (n : ℕ) : Fin (n + 1) :=
  ⟨min (⌈Real.exp (moPowerEntropy α V ν 1)⌉₊ + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Cooling protocol on the witness: the transposition `|1, b₀⟩ ↔ |0, b_K⟩`. -/
noncomputable def moCoolSwap (α V ν : ℝ) (n : ℕ) :
    Matrix (Fin 6 × Fin (n + 1)) (Fin 6 × Fin (n + 1)) ℝ :=
  moSwapMatrix ((1 : Fin 6), (0 : Fin (n + 1))) ((0 : Fin 6), moCoolLevel α V ν n)

/-- Temperature whose witness Gibbs excited population is `p`: `T' = 1/ln(5(1-p)/p)`. -/
noncomputable def moWitnessTemp (p : ℝ) : ℝ := 1 / Real.log (5 * (1 - p) / p)

/-- Gibbs excited population of the six-level witness: `5e^{-1/T}/(1 + 5e^{-1/T})`. -/
theorem mo_witness_gibbs_excited (T : ℝ) :
    moGibbsExcited moWitnessEps moWitnessGround T =
      5 * Real.exp (-1 / T) / (1 + 5 * Real.exp (-1 / T)) := by
  sorry

/-- Below the initial Gibbs value, `moWitnessTemp p` lies in `(0,1)` and reproduces `p`. -/
theorem mo_witness_temp_spec {p : ℝ} (hp0 : 0 < p)
    (hp : p < moGibbsExcited moWitnessEps moWitnessGround 1) :
    0 < moWitnessTemp p ∧ moWitnessTemp p < 1 ∧
      moGibbsExcited moWitnessEps moWitnessGround (moWitnessTemp p) = p := by
  sorry

/-- A cooling instance of the eventual radiation time law (`ν = D/(D+1)`): for every `D ≥ 1`
there is `t₁ ≥ 4` such that for every `t ≥ t₁` the transposition protocol `moCoolSwap` on the
round-6 witness (six-level system Gibbs at temperature `1`, power-law bath of volume `t^D` with
`α = ℓ = log 2` at `β = 1`) is doubly stochastic, obeys the work cap `w = t - 1`, lowers the
excited population strictly below its initial Gibbs value, reaches a final temperature
`0 < T' < 1`, and satisfies the round-4 lower bound on `T'`. -/
theorem mo_radiation_cooling_witness (D : ℕ) (hD : 1 ≤ D) :
    ∃ t₁ : ℝ, 4 ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t →
      let ν : ℝ := (D : ℝ) / (D + 1)
      let ℓ : ℝ := Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2))
      let V : ℝ := t ^ D
      let n : ℕ := moBathCutoff V
      let E := moPowerBathEnergy ℓ V ν n
      let P := moCoolSwap ℓ V ν n
      let p := moFinalExcited 1 moWitnessLam E moWitnessGround P
      (∀ y x, 0 ≤ P y x) ∧ (∀ y, ∑ x, P y x = 1) ∧ (∀ x, ∑ y, P y x = 1) ∧
      (∀ y x, P y x ≠ 0 →
        moJointEnergy moWitnessEps E y - moJointEnergy moWitnessEps E x ≤ t - 1) ∧
      p < moGibbsExcited moWitnessEps moWitnessGround 1 ∧
      0 < moWitnessTemp p ∧ moWitnessTemp p < 1 ∧
      p = moGibbsExcited moWitnessEps moWitnessGround (moWitnessTemp p) ∧
      1 / (2 * 1 * 1 ^ D * (2 * ℓ * 1 / ℓ) ^ ((D : ℝ) + 1)) * t ^ (-(2 * (D : ℝ) + 1)) ≤
        moWitnessTemp p := by
  sorry

end CoolingWitness

end Coelestis.Thermodynamics
