/- @dashboard
id: landauer_erasure_reversible_bath
label: Landauer erasure from reversible dynamics with a finite Gibbs bath
domain: information_theory
phase: 10
difficulty: medium
blockedBy: canonical_feedback_work, info_joint_distribution
desc: Classical finite Reeb-Wolf form of Landauer's principle. A finite system starts uncorrelated with a finite bath in its canonical (Gibbs) law, and a bijection of the joint state space moves them. Proves the exact identity beta*Q = [H(system before) - H(system after)] + I(system:bath after) + D(bath after || Gibbs), hence beta*Q >= the system's entropy drop, for every real beta. For a fair bit erased to error e this gives beta*Q >= log 2 - h(e), and for an error cap e <= 1/2 it gives beta*Q >= log 2 - h(cap). With a full-support bit and a finite Gibbs bath, exact erasure is impossible and error 1 is impossible too; for a fair bit with a two-level bath, the errors attained by bijective dynamics are exactly the open interval (0, 1), each one attained by the swap with a suitable two-level Gibbs bath. A swap with a two-level bath witnesses the hypotheses. Kernel-checked controls show bijectivity, the Gibbs bath and the error cap are each load-bearing, that reading the bound as a lower bound on heat needs positive temperature (beta > 0), and that the uncorrected slogan beta*Q >= log 2 is false for imperfect erasure. Classical finite model only.
relevance: Supplies the theorem that Validation/LandauerTest.lean only names. That file compares measured erasure heats with the line kT ln 2; this module derives the line, with its error correction, from reversible microscopic dynamics and a thermal bath. It does not touch the experimental literals or their open s921 owner decision.
ref: Reeb & Wolf, New J. Phys. 16, 103011 (2014)
url: https://arxiv.org/abs/1306.4352
links:
  - Reeb & Wolf 2014: An improved Landauer principle with finite-size corrections | https://doi.org/10.1088/1367-2630/16/10/103011 | paper
  - Esposito, Lindenberg & Van den Broeck 2010: Entropy production as correlation between system and reservoir | https://doi.org/10.1088/1367-2630/12/1/013013 | paper
  - Landauer 1961: Irreversibility and Heat Generation in the Computing Process | https://doi.org/10.1147/rd.53.0183 | paper
-/

/- PLAIN
Picture a sealed box holding a coin (the bit) and a tray of marbles that sits
in a warm room (the bath). You may move the coin and marbles however you like,
provided each arrangement maps to exactly one new arrangement, so nothing is
ever merged. Making the coin reliably show heads then forces the marbles to
end up more jumbled than before. A warm tray can only become more jumbled by
taking in heat. The file proves that bill exactly. The heat in temperature
units equals the disorder the coin lost, plus what the coin and marbles now
share, plus how far the tray is pushed from its thermal shape. A coin left
showing tails one time in four can pay less than the kT ln 2 the slogan
quotes for a perfect reset. A finite warm tray can never make the coin perfectly
reliable.
confidence: 78
breaks: The coin-and-marbles box is classical and finite, so it says nothing about quantum baths or continuous motion. The analogy also hides that "heat" here means the tray's average energy rise; no claim is made about the work an external drive supplies, and no claim that any real device reaches the bound.
-/

/- NARRATIVE
Validation/LandauerTest.lean names the line kT ln 2 and compares two lab
numbers to it, but nothing in the tree derived that line. This module derives
it in the classical finite setting of Reeb and Wolf. The bath starts in its
Gibbs law, uncorrelated with the bit, and the joint dynamics is a bijection.
Three facts carry the proof: a bijection preserves Shannon entropy, entropy
adds on an independent product, and log gamma_beta = -beta*E - log Z turns
the bath's relative entropy into beta times heat minus its entropy gain. The
result is an exact identity, beta*Q = Delta H_system + I + D, and Landauer
follows by dropping two nonnegative terms. The bit version carries the
binary entropy of the residual error, and the controls show why. A swap with a
two-level bath erases to error 1/4 for beta*Q = (log 3)/4, below log 2.
-/

/- REFERENCES
PAPER: Reeb & Wolf, "An improved Landauer principle with finite-size corrections", New J. Phys. 16, 103011 (2014)
  url: https://arxiv.org/abs/1306.4352
  doi: 10.1088/1367-2630/16/10/103011
  "Quantum setting with a unitary on system plus a thermal reservoir. States Landauer's bound as an equality (heat = entropy decrease + mutual information + relative entropy of the reservoir) and derives finite-size corrections. This module proves the classical finite analogue of the equality; the finite-size corrections are not formalized."

PAPER: Esposito, Lindenberg & Van den Broeck, "Entropy production as correlation between system and reservoir", New J. Phys. 12, 013013 (2010)
  url: https://arxiv.org/abs/0908.1125
  doi: 10.1088/1367-2630/12/1/013013
  "Exact decomposition of entropy production into system-reservoir mutual information and the reservoir's relative entropy to its initial equilibrium state; the same two nonnegative terms appear in `reeb_wolf_identity`."

PAPER: Landauer, "Irreversibility and Heat Generation in the Computing Process", IBM J. Res. Dev. 5, 183 (1961)
  doi: 10.1147/rd.53.0183
  "Original argument that logically irreversible erasure of one bit dissipates at least kT ln 2."
-/

import PhysProof.Foundations.InformationThermodynamics.CanonicalFeedback
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Landauer's bound from reversible finite dynamics and a Gibbs bath

One-line answer: in a classical finite system coupled to a finite bath that
starts in its Gibbs law, any bijective joint dynamics satisfies
`β·Q = [H(p) − H(p')] + I(S':B') + D(ρ'_B ‖ γ_β)`, so erasing a fair bit to
error `e` gives `β·Q ≥ log 2 − h(e)` for every real `β`. At positive
temperature (`β = 1/(k_B T) > 0`) this says the bath takes in at least
`k_B T (log 2 − h(e))` of heat; for `β < 0` the inequality on `Q` reverses.
Exact erasure is impossible.

## Main definitions

* `evolve U d` — push a finite law forward along a bijection `U` (the
  classical stand-in for unitary, volume-preserving microscopic dynamics).
* `pushforward f d` — the same for an arbitrary map; used only in the
  irreversible-reset control.
* `meanEnergy q E`, `finalJoint U p q`, `bathHeat E U p q` — heat is the
  bath's mean-energy increase under its fixed (undriven) energy function `E`.
* `erasureError U p q` — the final probability of the wrong bit value `true`.
* `swapEraser` — the bit swapped with a two-level bath (`Bool × Bool`).

## Main results

* `reeb_wolf_identity` — the exact equality above, for every real `β`.
* `landauer_entropy_heat_bound` — `β·Q ≥ H p − H (final).fst`, for every real
  `β` (no sign hypothesis is needed for this form).
* `landauer_heat_bound` — for `0 < β`, `Q ≥ (H p − H (final).fst)/β`, which is
  `Q ≥ k_B T · ΔH` with `β = 1/(k_B T)`.
* `landauer_bit_erasure_exact_error`, `landauer_bit_erasure_bound`,
  `landauer_bit_erasure_heat` — the fair-bit form with the residual-error
  binary entropy, and its monotone form under an error cap `ε ≤ 1/2`.
* `exact_erasure_impossible_finite_bath` — a full-support bit stays full
  support; `final_system_floor` is the quantitative floor.
* `erasureError_lt_one` — the error never reaches `1` either.
* `swap_error_attained`, `fair_bit_attainable_errors` — every error strictly
  between `0` and `1` is attained exactly by the swap with a suitable
  two-level Gibbs bath, and for a fair bit with a two-level bath the errors
  attained by some bijection at some real `β` (bath energies free) are
  exactly `(0, 1)`. The `β` is chosen with the error: at a fixed `β = 0` the
  bath is uniform and only `e = 1/2` occurs (`infinite_temperature_only_half`,
  `attainable_errors_not_per_beta`). So the impossibility is sharp at `0`.
  `approximate_erasure_reachable` is the weaker corollary that errors
  arbitrarily close to `0` are reachable.
* `swapEraser_witness`, `swap_concrete_reeb_wolf_terms` — the hypotheses are
  satisfiable with a strictly positive right-hand side, and each term of the
  identity is computed independently at the witness.
* Controls: `naive_landauer_fails_imperfect_erasure`,
  `irreversible_reset_violates_bound`, `pure_bath_violates_bound`,
  `error_cap_hypothesis_needed`, `already_erased_control`,
  `not_every_positive_error_reachable`, `attainable_errors_not_per_beta`,
  `heat_form_needs_positive_beta`.

## Why this matters

`Validation/LandauerTest.lean` compares laboratory erasure heats against the
line `kT ln 2`, which it asserts. Here the line is derived from reversibility
plus a thermal bath, and the derivation shows the correction an imperfect
erasure needs. The proof is information-theoretic bookkeeping: entropy
cannot be destroyed by a bijection, so the bit's lost entropy must reappear
as system-bath correlation or as the bath's displacement from equilibrium,
and the latter is paid for in heat.

## Where it breaks

* Classical and finite: finite system, finite bath, bijective dynamics on
  the product. The quantum statement (unitary on density matrices, von
  Neumann entropy) and continuous phase spaces are not formalized.
* The initial state is a product `p ⊗ γ_β` and the bath energy function is
  fixed. Heat means the bath's mean-energy increase. No energy conservation
  is assumed for `U`, and nothing is said about work done by an external
  drive.
* Reeb and Wolf's finite-size corrections (bounds depending on the bath
  dimension) are not formalized, and nothing shows the bound is attained.
  The swap witness is far from optimal.
* No theorem assumes that the final bit equals `dirac false`. With a
  full-support bit and a Gibbs bath that hypothesis is unreachable
  (`exact_erasure_impossible_finite_bath`), so every corollary is stated with
  the actual error or with an error cap `ε ≤ 1/2`.
* No experimental number is touched. The Bérut and Jun literals in
  `Validation/LandauerTest.lean`, and their open s921 owner decision, are
  outside this module.

Provenance: session 1061 worker task
claude-landauer-erasure-reversible-bath-2026-11-15.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace PhysProof.LandauerErasure

open Finset InformationTheory PhysProof.CanonicalFeedback
open scoped BigOperators

/-! ## Reversible evolution of a finite law -/

section Evolution

variable {Ω : Type*} [Fintype Ω]

/-- Push a finite law forward along a bijection of the microscopic state space:
the new mass at `z` is the old mass at `U⁻¹ z`. -/
def evolve (U : Ω ≃ Ω) (d : FinDist Ω) : FinDist Ω where
  prob z := d.prob (U.symm z)
  nonneg z := d.nonneg _
  sum_one := by
    rw [Equiv.sum_comp U.symm d.prob]
    exact d.sum_one

/-- A bijection only relabels states, so it preserves Shannon entropy. -/
theorem H_evolve (U : Ω ≃ Ω) (d : FinDist Ω) : H (evolve U d) = H d := by
  unfold H
  exact Equiv.sum_comp U.symm (fun z => Real.negMulLog (d.prob z))

/-- Push a finite law forward along an arbitrary map. Many-to-one maps merge
mass; this is used here only to state the irreversible-reset control. -/
def pushforward {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (f : Ω → Ω')
    (d : FinDist Ω) : FinDist Ω' where
  prob y := ∑ x, if f x = y then d.prob x else 0
  nonneg y := Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact d.nonneg x
    · exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact d.sum_one

/-- `evolve` is the pushforward along the bijection, so the reset control below
differs from the theorem's setting only in dropping bijectivity. -/
theorem evolve_eq_pushforward [DecidableEq Ω] (U : Ω ≃ Ω) (d : FinDist Ω) :
    evolve U d = pushforward U d := by
  ext y
  show d.prob (U.symm y) = ∑ x, if U x = y then d.prob x else 0
  rw [Finset.sum_eq_single (U.symm y)]
  · simp
  · intro x _ hx
    have : U x ≠ y := fun h => hx (by rw [← h, Equiv.symm_apply_apply])
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Evolution

/-! ## System, bath and heat -/

variable {S B : Type*} [Fintype S] [Fintype B]

/-- Mean energy of a bath law under the bath energy function `E`. -/
def meanEnergy (q : FinDist B) (E : B → ℝ) : ℝ := ∑ b, q.prob b * E b

/-- Final joint law: system law `p` and bath law `q` start independent, then
the bijection `U` of `S × B` acts. -/
def finalJoint (U : (S × B) ≃ (S × B)) (p : FinDist S) (q : FinDist B) :
    FinDist (S × B) :=
  evolve U (p.prod q)

/-- Heat delivered to the bath: its mean energy after the dynamics minus before,
with the bath energy function `E` held fixed. Energy conservation is not
assumed for `U`; any other energy change is work by an external drive, about
which nothing is claimed. -/
def bathHeat (E : B → ℝ) (U : (S × B) ≃ (S × B)) (p : FinDist S) (q : FinDist B) : ℝ :=
  meanEnergy (finalJoint U p q).snd E - meanEnergy q E

/-- Relative entropy to the Gibbs law is a free-energy difference in thermal
units: `D(q ‖ γ_β) = −H q + β⟨E⟩_q + log Z`. No support hypothesis on `q`,
and no sign condition on `β`. -/
theorem klDivD_gibbs [Nonempty B] (β : ℝ) (E : B → ℝ) (q : FinDist B) :
    klDivD q (gibbs β E) = -H q + β * meanEnergy q E + Real.log (partition β E) := by
  rw [H_eq_neg_sum]
  unfold klDivD meanEnergy
  have hterm : ∀ b ∈ (Finset.univ : Finset B),
      q.prob b * Real.log (q.prob b / (gibbs β E).prob b) =
        q.prob b * Real.log (q.prob b) + β * (q.prob b * E b) +
          q.prob b * Real.log (partition β E) := by
    intro b _
    rcases (q.nonneg b).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.log_div hpos.ne' (gibbs_pos β E b).ne', log_gibbs]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, q.sum_one]
  ring

/-- Entropy of the Gibbs law: `H γ_β = β⟨E⟩_γ + log Z`. -/
theorem H_gibbs [Nonempty B] (β : ℝ) (E : B → ℝ) :
    H (gibbs β E) = β * meanEnergy (gibbs β E) E + Real.log (partition β E) := by
  have h := klDivD_gibbs β E (gibbs β E)
  rw [klDivD_self] at h
  linarith

/-! ## The Reeb–Wolf equality and Landauer's bound -/

/-- **Reeb–Wolf equality, classical finite form.** For a bath that starts in its
Gibbs law, uncorrelated with the system, and any bijective joint dynamics:
`β·Q = [H p − H p'] + I(S':B') + D(ρ'_B ‖ γ_β)`.
Holds for every real `β`. The proof uses only entropy invariance under `U`,
additivity on the initial product, and `log γ_β = −βE − log Z`. -/
theorem reeb_wolf_identity [Nonempty B] (β : ℝ) (E : B → ℝ)
    (U : (S × B) ≃ (S × B)) (p : FinDist S) :
    β * bathHeat E U p (gibbs β E) =
      (H p - H (finalJoint U p (gibbs β E)).fst) +
        mutualInfo (finalJoint U p (gibbs β E)) +
        klDivD (finalJoint U p (gibbs β E)).snd (gibbs β E) := by
  have hH : H (finalJoint U p (gibbs β E)) = H p + H (gibbs β E) := by
    rw [finalJoint, H_evolve, H_prod]
  have hK := klDivD_gibbs β E (finalJoint U p (gibbs β E)).snd
  have hG := H_gibbs β E
  unfold bathHeat mutualInfo
  linear_combination hH - hK + hG

/-- **Landauer's bound, entropy form.** `β·Q` is at least the system's entropy
decrease, for every real `β`: both dropped terms of `reeb_wolf_identity` are
nonnegative. Read as a statement about heat, `Q ≥ k_B T·(H p − H p')`, it
needs positive temperature, where one may divide by `β > 0`
(`landauer_heat_bound`); for `β < 0` the inequality on `Q` reverses. -/
theorem landauer_entropy_heat_bound [Nonempty B] (β : ℝ) (E : B → ℝ)
    (U : (S × B) ≃ (S × B)) (p : FinDist S) :
    β * bathHeat E U p (gibbs β E) ≥ H p - H (finalJoint U p (gibbs β E)).fst := by
  rw [reeb_wolf_identity]
  have h1 := mutualInfo_nonneg (finalJoint U p (gibbs β E))
  have h2 := klDivD_nonneg (finalJoint U p (gibbs β E)).snd (gibbs β E) (gibbs_pos β E)
  linarith

/-- **Landauer's bound, heat form.** At positive temperature, `β = 1/(k_B T)`,
the heat is at least `k_B T` times the system's entropy decrease. -/
theorem landauer_heat_bound [Nonempty B] (β : ℝ) (hβ : 0 < β) (E : B → ℝ)
    (U : (S × B) ≃ (S × B)) (p : FinDist S) :
    bathHeat E U p (gibbs β E) ≥ (H p - H (finalJoint U p (gibbs β E)).fst) / β := by
  have h := landauer_entropy_heat_bound β E U p
  rw [ge_iff_le, div_le_iff₀ hβ]
  linarith

/-! ## Erasing one bit -/

/-- The entropy of a law on `Bool` is the binary entropy of its `true` mass. -/
theorem H_bool (r : FinDist Bool) : H r = Real.binEntropy (r.prob true) := by
  have hs : r.prob false = 1 - r.prob true := by
    have := r.sum_one
    rw [Fintype.sum_bool] at this
    linarith
  unfold H
  rw [Fintype.sum_bool, hs, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- A fair bit carries `log 2` nats. -/
theorem H_fairCoin : H fairCoin = Real.log 2 := by
  rw [H_bool, Real.binEntropy_eq_log_two]
  show (1 : ℝ) / 2 = 2⁻¹
  norm_num

/-- A fair bit has full support. -/
theorem fairCoin_pos (s : Bool) : 0 < fairCoin.prob s := by
  show (0 : ℝ) < 1 / 2
  norm_num

/-- Erasure targets the value `false`; the error is the final probability of
finding the bit at `true`. -/
def erasureError (U : (Bool × B) ≃ (Bool × B)) (p : FinDist Bool) (q : FinDist B) : ℝ :=
  (finalJoint U p q).fst.prob true

/-- **Bit erasure with its actual error.** Any bijective dynamics acting on a
fair bit and a Gibbs bath satisfies `β·Q ≥ log 2 − h(e)`, where `e` is the
erasure error the dynamics actually achieves. -/
theorem landauer_bit_erasure_exact_error [Nonempty B] (β : ℝ) (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B)) :
    β * bathHeat E U fairCoin (gibbs β E) ≥
      Real.log 2 - Real.binEntropy (erasureError U fairCoin (gibbs β E)) := by
  have h := landauer_entropy_heat_bound β E U fairCoin
  rwa [H_fairCoin, H_bool] at h

/-- **Bit erasure under an error cap.** If the dynamics erases a fair bit to
error at most `ε ≤ 1/2`, then `β·Q ≥ log 2 − h(ε)`. The cap `ε ≤ 1/2` is
load-bearing (`error_cap_hypothesis_needed`): `h` increases only on
`[0, 1/2]`. -/
theorem landauer_bit_erasure_bound [Nonempty B] (β : ℝ) (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B)) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (herr : erasureError U fairCoin (gibbs β E) ≤ ε) :
    β * bathHeat E U fairCoin (gibbs β E) ≥ Real.log 2 - Real.binEntropy ε := by
  have h := landauer_bit_erasure_exact_error β E U
  have h0 : 0 ≤ erasureError U fairCoin (gibbs β E) := FinDist.nonneg _ _
  have hmono : Real.binEntropy (erasureError U fairCoin (gibbs β E)) ≤ Real.binEntropy ε :=
    Real.binEntropy_strictMonoOn.monotoneOn
      ⟨h0, by linarith⟩ ⟨h0.trans herr, by linarith⟩ herr
  linarith

/-- **Bit erasure, heat form.** At positive temperature,
`Q ≥ k_B T (ln 2 − h(ε))` for erasure to error at most `ε ≤ 1/2`. -/
theorem landauer_bit_erasure_heat [Nonempty B] (β : ℝ) (hβ : 0 < β) (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B)) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (herr : erasureError U fairCoin (gibbs β E) ≤ ε) :
    bathHeat E U fairCoin (gibbs β E) ≥ (Real.log 2 - Real.binEntropy ε) / β := by
  have h := landauer_bit_erasure_bound β E U ε hε herr
  rw [ge_iff_le, div_le_iff₀ hβ]
  linarith

/-! ## Exact erasure is impossible with a finite Gibbs bath -/

/-- A full-support system and a full-support bath give a full-support final
joint law: a bijection moves mass but never zeroes it. -/
theorem finalJoint_pos (U : (S × B) ≃ (S × B)) (p : FinDist S) (q : FinDist B)
    (hp : ∀ s, 0 < p.prob s) (hq : ∀ b, 0 < q.prob b) (z : S × B) :
    0 < (finalJoint U p q).prob z :=
  mul_pos (hp _) (hq _)

/-- The final system law keeps full support. -/
theorem final_system_full_support [Nonempty B] (U : (S × B) ≃ (S × B)) (p : FinDist S)
    (q : FinDist B) (hp : ∀ s, 0 < p.prob s) (hq : ∀ b, 0 < q.prob b) (s : S) :
    0 < (finalJoint U p q).fst.prob s := by
  obtain ⟨b⟩ := ‹Nonempty B›
  exact lt_of_lt_of_le (finalJoint_pos U p q hp hq (s, b))
    ((finalJoint U p q).prob_le_fst s b)

/-- **Quantitative floor.** If every system mass is at least `c` and every bath
mass at least `g ≥ 0`, each final system state keeps mass at least
`|B|·c·g`. The swap witness attains it (`swap_floor_tight`). -/
theorem final_system_floor (U : (S × B) ≃ (S × B)) (p : FinDist S) (q : FinDist B)
    (c g : ℝ) (hc : ∀ s, c ≤ p.prob s) (hg : ∀ b, g ≤ q.prob b) (hg0 : 0 ≤ g) (s : S) :
    (Fintype.card B : ℝ) * (c * g) ≤ (finalJoint U p q).fst.prob s := by
  rw [FinDist.fst_prob]
  calc (Fintype.card B : ℝ) * (c * g) = ∑ _b : B, c * g := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ b, (finalJoint U p q).prob (s, b) :=
        Finset.sum_le_sum fun b _ => mul_le_mul (hc _) (hg _) hg0 (p.nonneg _)

/-- **Exact erasure is impossible with a finite Gibbs bath.** For a bit with
full support, any bijective dynamics with a Gibbs bath leaves a strictly
positive error, so the final bit is never `dirac false`. -/
theorem exact_erasure_impossible_finite_bath [Nonempty B] (β : ℝ) (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B)) (p : FinDist Bool) (hp : ∀ s, 0 < p.prob s) :
    0 < erasureError U p (gibbs β E) ∧ (finalJoint U p (gibbs β E)).fst ≠ dirac false := by
  have hpos : 0 < erasureError U p (gibbs β E) :=
    final_system_full_support U p (gibbs β E) hp (gibbs_pos β E) true
  refine ⟨hpos, fun h => ?_⟩
  have h1 : erasureError U p (gibbs β E) = 0 := by
    rw [erasureError, h, dirac_prob]
    simp
  linarith

/-- **Error `1` is impossible too.** Under the same hypotheses the target value
`false` keeps positive final mass, so the error stays strictly below `1`. -/
theorem erasureError_lt_one [Nonempty B] (β : ℝ) (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B)) (p : FinDist Bool) (hp : ∀ s, 0 < p.prob s) :
    erasureError U p (gibbs β E) < 1 := by
  have hf := final_system_full_support U p (gibbs β E) hp (gibbs_pos β E) false
  have hs := (finalJoint U p (gibbs β E)).fst.sum_one
  rw [Fintype.sum_bool] at hs
  unfold erasureError
  linarith

/-! ## Swap witness: the hypotheses are satisfiable -/

/-- Swap the bit with a two-level bath: `(s, b) ↦ (b, s)`. -/
def swapEraser : (Bool × Bool) ≃ (Bool × Bool) := Equiv.prodComm Bool Bool

/-- After the swap the bit carries the bath's initial law. -/
theorem swap_final_fst (p q : FinDist Bool) : (finalJoint swapEraser p q).fst = q := by
  ext s
  show ∑ b, p.prob b * q.prob s = q.prob s
  rw [← Finset.sum_mul, p.sum_one, one_mul]

/-- After the swap the bath carries the bit's initial law. -/
theorem swap_final_snd (p q : FinDist Bool) : (finalJoint swapEraser p q).snd = p := by
  ext b
  show ∑ s, p.prob b * q.prob s = p.prob b
  rw [← Finset.mul_sum, q.sum_one, mul_one]

/-- After the swap the joint law is the product `q ⊗ p`. -/
theorem swap_finalJoint (p q : FinDist Bool) : finalJoint swapEraser p q = q.prod p := by
  ext z
  show p.prob z.2 * q.prob z.1 = q.prob z.1 * p.prob z.2
  ring

theorem swap_bathHeat (E : Bool → ℝ) (p q : FinDist Bool) :
    bathHeat E swapEraser p q = meanEnergy p E - meanEnergy q E := by
  rw [bathHeat, swap_final_snd]

theorem swap_erasureError (p q : FinDist Bool) :
    erasureError swapEraser p q = q.prob true := by
  rw [erasureError, swap_final_fst]

/-- At `β = 1` with bath energies `0` and `log 3` (`binaryEnergy`), the Gibbs
bath is `(3/4, 1/4)`, so the swap erases a fair bit to error `1/4`. -/
theorem swap_concrete_error :
    erasureError swapEraser fairCoin (gibbs 1 binaryEnergy) = 1 / 4 := by
  rw [swap_erasureError, binary_gibbs_prob]
  rfl

/-- Heat of the concrete swap: `(log 3)/2 − (log 3)/4 = (log 3)/4`. -/
theorem swap_concrete_heat :
    bathHeat binaryEnergy swapEraser fairCoin (gibbs 1 binaryEnergy) = Real.log 3 / 4 := by
  rw [swap_bathHeat]
  simp only [meanEnergy, Fintype.sum_bool, binary_gibbs_prob, binaryEnergy, fairCoin,
    Bool.false_eq_true, ite_true, ite_false]
  ring

theorem binEntropy_quarter :
    Real.binEntropy (1 / 4) = 2 * Real.log 2 - 3 / 4 * Real.log 3 := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  have h4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have h34 : Real.log (1 - 1 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [show (1 - 1 / 4 : ℝ) = 3 / 2 ^ 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  rw [h4, h34]
  ring

/-- `16 < 27` and `3 < 4`, in logarithms. -/
theorem log_three_bounds : 4 * Real.log 2 < 3 * Real.log 3 ∧ Real.log 3 < 2 * Real.log 2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  constructor
  · rw [← Real.log_rpow h2, ← Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
    apply Real.log_lt_log (by positivity)
    norm_num
  · rw [← Real.log_rpow h2]
    apply Real.log_lt_log (by norm_num)
    norm_num

/-- **Swap witness.** The concrete swap erases a fair bit to error `1/4 ≤ 1/2`.
The bound `log 2 − h(1/4) = (3/4) log 3 − log 2` is strictly positive, it holds
for the swap's heat, and that heat is strictly positive. So the hypotheses of
`landauer_bit_erasure_bound` are satisfiable with a nontrivial conclusion. -/
theorem swapEraser_witness :
    erasureError swapEraser fairCoin (gibbs 1 binaryEnergy) = 1 / 4 ∧
    (1 / 4 : ℝ) ≤ 1 / 2 ∧
    0 < Real.log 2 - Real.binEntropy (1 / 4) ∧
    Real.log 2 - Real.binEntropy (1 / 4) ≤
      1 * bathHeat binaryEnergy swapEraser fairCoin (gibbs 1 binaryEnergy) ∧
    0 < bathHeat binaryEnergy swapEraser fairCoin (gibbs 1 binaryEnergy) := by
  obtain ⟨hA, _⟩ := log_three_bounds
  have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  refine ⟨swap_concrete_error, by norm_num, ?_, ?_, ?_⟩
  · rw [binEntropy_quarter]; linarith
  · exact landauer_bit_erasure_bound 1 binaryEnergy swapEraser (1 / 4) (by norm_num)
      swap_concrete_error.le
  · rw [swap_concrete_heat]; linarith

/-- KL divergence of the fair bit from the concrete Gibbs bath:
`(1/2) log(2/3) + (1/2) log 2 = log 2 − (log 3)/2`. -/
theorem klDivD_fairCoin_binaryGibbs :
    klDivD fairCoin (gibbs 1 binaryEnergy) = Real.log 2 - Real.log 3 / 2 := by
  unfold klDivD
  rw [Fintype.sum_bool, binary_gibbs_prob, binary_gibbs_prob]
  simp only [fairCoin, ite_true, Bool.false_eq_true, ite_false]
  rw [show (1 / 2 : ℝ) / (1 / 4) = 2 by norm_num, show (1 / 2 : ℝ) / (3 / 4) = 2 / 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num)]
  ring

/-- **Independent check of the identity at the witness.** Each term of
`reeb_wolf_identity` is computed directly: entropy drop `(3/4) log 3 − log 2`,
mutual information `0` (the swap leaves a product), bath divergence
`log 2 − (log 3)/2`. They sum to the directly computed `β·Q = (log 3)/4`. -/
theorem swap_concrete_reeb_wolf_terms :
    H fairCoin - H (finalJoint swapEraser fairCoin (gibbs 1 binaryEnergy)).fst =
        3 / 4 * Real.log 3 - Real.log 2 ∧
    mutualInfo (finalJoint swapEraser fairCoin (gibbs 1 binaryEnergy)) = 0 ∧
    klDivD (finalJoint swapEraser fairCoin (gibbs 1 binaryEnergy)).snd (gibbs 1 binaryEnergy) =
        Real.log 2 - Real.log 3 / 2 ∧
    (3 / 4 * Real.log 3 - Real.log 2) + 0 + (Real.log 2 - Real.log 3 / 2) =
        1 * bathHeat binaryEnergy swapEraser fairCoin (gibbs 1 binaryEnergy) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [swap_final_fst, H_fairCoin, H_bool, binary_gibbs_prob]
    simp only [ite_true]
    rw [binEntropy_quarter]
    ring
  · rw [swap_finalJoint, mutualInfo_prod]
  · rw [swap_final_snd, klDivD_fairCoin_binaryGibbs]
  · rw [swap_concrete_heat]
    ring

/-- The swap attains the quantitative floor: with `c = 1/2` (fair bit) and
`g = 1/4` (least Gibbs mass), `|B|·c·g = 1/4` equals the error. -/
theorem swap_floor_tight :
    (Fintype.card Bool : ℝ) * ((1 / 2) * (1 / 4)) =
      erasureError swapEraser fairCoin (gibbs 1 binaryEnergy) := by
  rw [swap_concrete_error, Fintype.card_bool]
  norm_num

/-! ## Sharpness: exactly the errors in `(0, 1)` are attained -/

/-- Two-level bath energies `0` (at `false`) and `Δ` (at `true`). -/
def twoLevel (Δ : ℝ) (b : Bool) : ℝ := if b then Δ else 0

theorem gibbs_twoLevel_true (Δ : ℝ) :
    (gibbs 1 (twoLevel Δ)).prob true = Real.exp (-Δ) / (Real.exp (-Δ) + 1) := by
  simp [gibbs, partition, twoLevel]

/-- **Approximate erasure is reachable.** For every `ε > 0`, the swap with a
two-level Gibbs bath of gap `Δ = −log ε` at `β = 1` erases a fair bit to an
error strictly between `0` and `ε`: errors arbitrarily close to `0` are
reachable. This is weaker than exact attainment (`swap_error_attained`), and
it does not say every positive error is reachable: error `1` never is
(`erasureError_lt_one`, `not_every_positive_error_reachable`). -/
theorem approximate_erasure_reachable (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ : ℝ, 0 < erasureError swapEraser fairCoin (gibbs 1 (twoLevel Δ)) ∧
      erasureError swapEraser fairCoin (gibbs 1 (twoLevel Δ)) < ε := by
  refine ⟨-Real.log ε, ?_, ?_⟩
  · rw [swap_erasureError]
    exact gibbs_pos _ _ _
  · rw [swap_erasureError, gibbs_twoLevel_true, neg_neg, Real.exp_log hε,
      div_lt_iff₀ (by linarith)]
    nlinarith

/-- **Exact attainment.** Every error `e` strictly between `0` and `1` is
attained exactly: the swap with the two-level Gibbs bath of gap
`Δ = log((1 − e)/e)` at `β = 1` erases a fair bit to error `e`. -/
theorem swap_error_attained (e : ℝ) (h0 : 0 < e) (h1 : e < 1) :
    erasureError swapEraser fairCoin (gibbs 1 (twoLevel (Real.log ((1 - e) / e)))) = e := by
  rw [swap_erasureError, gibbs_twoLevel_true, Real.exp_neg,
    Real.exp_log (div_pos (by linarith) h0)]
  have h1e : (1 - e) ≠ 0 := by linarith
  field_simp
  ring

/-- **The attainable errors are exactly `(0, 1)`.** For a fair bit and a
two-level bath, an error `e` is attained by some bijection of `Bool × Bool` and
some Gibbs bath (with `β` and the energies chosen freely) if and only if
`0 < e < 1`. The forward direction is `exact_erasure_impossible_finite_bath`
with `erasureError_lt_one`; the reverse is `swap_error_attained`. The `β` is
existential: at a fixed `β = 0` only `e = 1/2` occurs
(`infinite_temperature_only_half`, `attainable_errors_not_per_beta`). -/
theorem fair_bit_attainable_errors (e : ℝ) :
    (∃ (U : (Bool × Bool) ≃ (Bool × Bool)) (β : ℝ) (E : Bool → ℝ),
        erasureError U fairCoin (gibbs β E) = e) ↔ 0 < e ∧ e < 1 := by
  constructor
  · rintro ⟨U, β, E, rfl⟩
    exact ⟨(exact_erasure_impossible_finite_bath β E U fairCoin fairCoin_pos).1,
      erasureError_lt_one β E U fairCoin fairCoin_pos⟩
  · rintro ⟨h0, h1⟩
    exact ⟨swapEraser, 1, _, swap_error_attained e h0 h1⟩

/-! ## Controls: each hypothesis is load-bearing -/

/-- **Naive variant refuted.** The uncorrected slogan `β·Q ≥ log 2` fails for
imperfect erasure: the concrete swap has `β·Q = (log 3)/4 < log 2`. The
`− h(e)` correction in `landauer_bit_erasure_exact_error` is necessary. -/
theorem naive_landauer_fails_imperfect_erasure :
    ¬ (1 * bathHeat binaryEnergy swapEraser fairCoin (gibbs 1 binaryEnergy) ≥ Real.log 2) := by
  rw [swap_concrete_heat]
  obtain ⟨_, hB⟩ := log_three_bounds
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  intro h
  linarith

/-- At `β = −1` the two-level bath with energies `0` and `log 3` has Gibbs law
`(1/4, 3/4)`: the upper level carries more mass. -/
theorem binary_gibbs_prob_neg_one (x : Bool) :
    (gibbs (-1) binaryEnergy).prob x = if x then 3 / 4 else 1 / 4 := by
  cases x <;>
    norm_num [gibbs, partition, binaryEnergy, Fintype.sum_bool, Real.exp_log]

/-- **Positive temperature is load-bearing for the heat form.** At `β = −1`
the swap gives `Q = −(log 3)/4`, below `(H p − H p')/β = log 2 − (3/4) log 3`,
so the hypothesis `0 < β` of `landauer_heat_bound` does work. The `β·Q` form
`landauer_entropy_heat_bound` still holds at `β = −1`; only the reading as a
lower bound on heat needs `β > 0`. -/
theorem heat_form_needs_positive_beta :
    ¬ (bathHeat binaryEnergy swapEraser fairCoin (gibbs (-1) binaryEnergy) ≥
        (H fairCoin - H (finalJoint swapEraser fairCoin (gibbs (-1) binaryEnergy)).fst) / (-1)) := by
  rw [swap_bathHeat, swap_final_fst, H_fairCoin, H_bool, binary_gibbs_prob_neg_one]
  simp only [meanEnergy, Fintype.sum_bool, binary_gibbs_prob_neg_one, binaryEnergy, fairCoin,
    Bool.false_eq_true, ite_true, ite_false]
  rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, Real.binEntropy_one_sub, binEntropy_quarter]
  obtain ⟨_, hB⟩ := log_three_bounds
  intro h
  linarith

/-- The reset `(s, b) ↦ (false, b)`: erase the bit, leave the bath alone. -/
def resetMap (z : Bool × Bool) : Bool × Bool := (false, z.2)

theorem resetMap_not_injective : ¬ Function.Injective resetMap := by
  intro h
  have := h (a₁ := (true, false)) (a₂ := (false, false)) rfl
  simp at this

/-- Fair bit and bath law `q`, pushed forward along the irreversible reset. -/
def resetLaw (q : FinDist Bool) : FinDist (Bool × Bool) :=
  pushforward resetMap (fairCoin.prod q)

theorem resetLaw_fst (q : FinDist Bool) : (resetLaw q).fst = dirac false := by
  have hq := q.sum_one
  rw [Fintype.sum_bool] at hq
  ext s
  cases s <;>
    simp [resetLaw, pushforward, resetMap, Fintype.sum_prod_type, fairCoin]
  linarith

theorem resetLaw_snd (q : FinDist Bool) : (resetLaw q).snd = q := by
  ext b
  cases b <;>
    simp [resetLaw, pushforward, resetMap, Fintype.sum_prod_type, fairCoin]

/-- **Bijectivity is load-bearing.** With a genuine Gibbs bath at any `β` and
any bath energies, the many-to-one reset erases the fair bit exactly at zero
bath heat, so the inequality of `landauer_entropy_heat_bound` fails for it. -/
theorem irreversible_reset_violates_bound (β : ℝ) (E : Bool → ℝ) :
    ¬ (β * (meanEnergy (resetLaw (gibbs β E)).snd E - meanEnergy (gibbs β E) E) ≥
        H fairCoin - H (resetLaw (gibbs β E)).fst) := by
  rw [resetLaw_snd, resetLaw_fst, H_fairCoin, H_dirac]
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  intro h
  simp at h
  linarith

/-- A pure (`dirac`) bath state is not a Gibbs law at any `β`. -/
theorem dirac_not_gibbs (β : ℝ) (E : Bool → ℝ) : dirac false ≠ gibbs β E := by
  intro h
  have h1 := gibbs_pos β E true
  rw [← h, dirac_prob] at h1
  simp at h1

/-- **The Gibbs bath is load-bearing.** A bath that starts pure (`dirac false`,
a clean memory, energies all zero) lets the reversible swap erase the fair bit
exactly at zero heat, for every `β`. -/
theorem pure_bath_violates_bound (β : ℝ) :
    ¬ (β * bathHeat (fun _ => (0 : ℝ)) swapEraser fairCoin (dirac false) ≥
        H fairCoin - H (finalJoint swapEraser fairCoin (dirac false)).fst) := by
  rw [swap_bathHeat, swap_final_fst, H_fairCoin, H_dirac]
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simp [meanEnergy]
  exact h2

theorem identity_finalJoint (p : FinDist S) (q : FinDist B) :
    finalJoint (Equiv.refl (S × B)) p q = p.prod q := by
  ext z
  rfl

/-- **The error cap `ε ≤ 1/2` is load-bearing.** The identity dynamics leaves the
fair bit at error `1/2 ≤ 1` and puts no heat into the bath. The capped form
with `ε = 1` would demand `β·Q ≥ log 2 − h(1) = log 2`, which is false. -/
theorem error_cap_hypothesis_needed [Nonempty B] (β : ℝ) (E : B → ℝ) :
    erasureError (Equiv.refl (Bool × B)) fairCoin (gibbs β E) ≤ 1 ∧
    ¬ (β * bathHeat E (Equiv.refl (Bool × B)) fairCoin (gibbs β E) ≥
        Real.log 2 - Real.binEntropy 1) := by
  have hheat : bathHeat E (Equiv.refl (Bool × B)) fairCoin (gibbs β E) = 0 := by
    rw [bathHeat, identity_finalJoint, FinDist.snd_prod, sub_self]
  have herr : erasureError (Equiv.refl (Bool × B)) fairCoin (gibbs β E) = 1 / 2 := by
    rw [erasureError, identity_finalJoint, FinDist.fst_prod]
    rfl
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨by rw [herr]; norm_num, ?_⟩
  rw [hheat, Real.binEntropy_one]
  intro h
  linarith

/-- **Full support of the initial bit is load-bearing** for
`exact_erasure_impossible_finite_bath`. A bit that starts already erased stays
erased under the identity, with any Gibbs bath. -/
theorem already_erased_control [Nonempty B] (β : ℝ) (E : B → ℝ) :
    (finalJoint (Equiv.refl (Bool × B)) (dirac false) (gibbs β E)).fst = dirac false := by
  rw [identity_finalJoint, FinDist.fst_prod]

/-- **The sharpness claim must stop at `(0, 1)`.** The overstated reading "every
positive error is reachable" is false: no bijection of `Bool × Bool` and no
Gibbs bath at any `β` erases a fair bit to error `1`. What holds is
`fair_bit_attainable_errors`. -/
theorem not_every_positive_error_reachable :
    ¬ ∀ e : ℝ, 0 < e → ∃ (U : (Bool × Bool) ≃ (Bool × Bool)) (β : ℝ) (E : Bool → ℝ),
        erasureError U fairCoin (gibbs β E) = e := by
  intro h
  have := (fair_bit_attainable_errors 1).1 (h 1 one_pos)
  exact lt_irrefl _ this.2

/-- **At infinite temperature only `e = 1/2` occurs.** At `β = 0` the Gibbs bath
is uniform for every energy function, so the initial joint law of a fair bit
and the bath is uniform, every bijection leaves it uniform, and the bit ends
at error `1/2`. This holds for any finite bath. -/
theorem infinite_temperature_only_half [Nonempty B] (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B)) :
    erasureError U fairCoin (gibbs 0 E) = 1 / 2 := by
  have hc : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hg : ∀ b, (gibbs 0 E).prob b = 1 / (Fintype.card B : ℝ) := by
    intro b
    simp [gibbs, partition]
  have hz : ∀ b, (finalJoint U fairCoin (gibbs 0 E)).prob (true, b) =
      1 / 2 * (1 / (Fintype.card B : ℝ)) := by
    intro b
    show fairCoin.prob (U.symm (true, b)).1 * (gibbs 0 E).prob (U.symm (true, b)).2 = _
    rw [hg]
    rfl
  unfold erasureError
  rw [FinDist.fst_prob, Finset.sum_congr rfl fun b _ => hz b, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **The attainable set is not `(0, 1)` at each `β` separately.** The reading
"for each fixed `β`, every error in `(0, 1)` is attained" is false: at `β = 0`
the error `1/4` is attained by no bijection and no energies
(`infinite_temperature_only_half`). In `fair_bit_attainable_errors` the `β`
is chosen together with the bijection and the energies. -/
theorem attainable_errors_not_per_beta :
    ¬ ∀ β e : ℝ, 0 < e → e < 1 → ∃ (U : (Bool × Bool) ≃ (Bool × Bool)) (E : Bool → ℝ),
        erasureError U fairCoin (gibbs β E) = e := by
  intro h
  obtain ⟨U, E, hU⟩ := h 0 (1 / 4) (by norm_num) (by norm_num)
  rw [infinite_temperature_only_half] at hU
  norm_num at hU

/-! ## Inline instances -/

example : 1 * bathHeat binaryEnergy swapEraser fairCoin (gibbs 1 binaryEnergy) ≥
    H fairCoin - H (finalJoint swapEraser fairCoin (gibbs 1 binaryEnergy)).fst :=
  landauer_entropy_heat_bound 1 binaryEnergy swapEraser fairCoin

example : 0 < erasureError swapEraser fairCoin (gibbs 1 binaryEnergy) :=
  (exact_erasure_impossible_finite_bath 1 binaryEnergy swapEraser fairCoin
    (fun _ => by show (0 : ℝ) < 1 / 2; norm_num)).1

example : ∃ Δ : ℝ, 0 < erasureError swapEraser fairCoin (gibbs 1 (twoLevel Δ)) ∧
    erasureError swapEraser fairCoin (gibbs 1 (twoLevel Δ)) < 1 / 1000 :=
  approximate_erasure_reachable (1 / 1000) (by norm_num)

-- Gap `Δ = log 3` attains error `1/4`, matching `swap_concrete_error`.
example : erasureError swapEraser fairCoin
    (gibbs 1 (twoLevel (Real.log ((1 - 1 / 4) / (1 / 4))))) = 1 / 4 :=
  swap_error_attained (1 / 4) (by norm_num) (by norm_num)

example : (1 - 1 / 4 : ℝ) / (1 / 4) = 3 := by norm_num

-- The `β·Q` form needs no sign hypothesis: it holds at `β = −1` too.
example : (-1) * bathHeat binaryEnergy swapEraser fairCoin (gibbs (-1) binaryEnergy) ≥
    H fairCoin - H (finalJoint swapEraser fairCoin (gibbs (-1) binaryEnergy)).fst :=
  landauer_entropy_heat_bound (-1) binaryEnergy swapEraser fairCoin

example : ∃ (U : (Bool × Bool) ≃ (Bool × Bool)) (β : ℝ) (E : Bool → ℝ),
    erasureError U fairCoin (gibbs β E) = 999 / 1000 :=
  (fair_bit_attainable_errors (999 / 1000)).2 ⟨by norm_num, by norm_num⟩

example : bathHeat binaryEnergy swapEraser fairCoin (gibbs 1 binaryEnergy) ≥
    (Real.log 2 - Real.binEntropy (1 / 4)) / 1 :=
  landauer_bit_erasure_heat 1 one_pos binaryEnergy swapEraser (1 / 4) (by norm_num)
    swap_concrete_error.le

#check evolve
#check bathHeat
#check reeb_wolf_identity
#check landauer_entropy_heat_bound
#check landauer_heat_bound
#check landauer_bit_erasure_bound
#check exact_erasure_impossible_finite_bath
#check swapEraser_witness
#check fair_bit_attainable_errors

assert_pure_kernel H_evolve
assert_pure_kernel evolve_eq_pushforward
assert_pure_kernel klDivD_gibbs
assert_pure_kernel H_gibbs
assert_pure_kernel reeb_wolf_identity
assert_pure_kernel landauer_entropy_heat_bound
assert_pure_kernel landauer_heat_bound
assert_pure_kernel H_bool
assert_pure_kernel H_fairCoin
assert_pure_kernel landauer_bit_erasure_exact_error
assert_pure_kernel landauer_bit_erasure_bound
assert_pure_kernel landauer_bit_erasure_heat
assert_pure_kernel finalJoint_pos
assert_pure_kernel final_system_full_support
assert_pure_kernel final_system_floor
assert_pure_kernel exact_erasure_impossible_finite_bath
assert_pure_kernel swap_final_fst
assert_pure_kernel swap_final_snd
assert_pure_kernel swap_finalJoint
assert_pure_kernel swap_bathHeat
assert_pure_kernel swap_erasureError
assert_pure_kernel swap_concrete_error
assert_pure_kernel swap_concrete_heat
assert_pure_kernel binEntropy_quarter
assert_pure_kernel log_three_bounds
assert_pure_kernel swapEraser_witness
assert_pure_kernel klDivD_fairCoin_binaryGibbs
assert_pure_kernel swap_concrete_reeb_wolf_terms
assert_pure_kernel swap_floor_tight
assert_pure_kernel gibbs_twoLevel_true
assert_pure_kernel approximate_erasure_reachable
assert_pure_kernel naive_landauer_fails_imperfect_erasure
assert_pure_kernel resetMap_not_injective
assert_pure_kernel resetLaw_fst
assert_pure_kernel resetLaw_snd
assert_pure_kernel irreversible_reset_violates_bound
assert_pure_kernel dirac_not_gibbs
assert_pure_kernel pure_bath_violates_bound
assert_pure_kernel identity_finalJoint
assert_pure_kernel error_cap_hypothesis_needed
assert_pure_kernel already_erased_control
assert_pure_kernel fairCoin_pos
assert_pure_kernel erasureError_lt_one
assert_pure_kernel swap_error_attained
assert_pure_kernel fair_bit_attainable_errors
assert_pure_kernel not_every_positive_error_reachable
assert_pure_kernel infinite_temperature_only_half
assert_pure_kernel attainable_errors_not_per_beta
assert_pure_kernel binary_gibbs_prob_neg_one
assert_pure_kernel heat_form_needs_positive_beta

end PhysProof.LandauerErasure
