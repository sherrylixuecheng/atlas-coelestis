import ChemPaperLib.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels

/-!
# EG-06 · Air-water partitioning (Henry's law) and Mackay fugacity models (proof)

Proofs of the statements in `CoelestisStatements/Environmental/FugacityPartitioning.lean`, under the
same names and with the same definitions.

Proof sketch:
1. Henry's law: with `Z_air = 1 / (R T)` and `Z_water = 1 / K_H` the fugacities are `c_a R T = p`
   and `K_H c_w`; all three equivalences are field identities.
2. Level I and level II: the balance is linear in the single unknown `f` with a positive
   coefficient (`∑ V_i Z_i`, resp. `∑ D_i`), so it has exactly one root.
3. Level III: the fugacity balance is the open linear box model of FormalChem
   (`ChemPaperLib.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels`) with exchange matrix
   `K i j = T j i - [i = j] ∑ k, T j k` (zero column sums, non-negative off-diagonal) and outflow
   `d = L`. Its reachability condition is our chain-of-transfers condition, so FormalChem's
   `steadyState_unique` / `steadyState_solves` give existence and uniqueness and
   `steadyState_nonneg` gives `f ≥ 0`. The mass balance is the sum of the compartment balances, in
   which the transfer terms cancel.

Catalogue id EG-06 (propositions EG-06.1–EG-06.6).
-/

namespace Coelestis.Environmental

open Matrix
open ChemPaperLib.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels
  (ConservativeExchange OutflowReachable boxA steadyState steadyState_solves steadyState_unique
    steadyState_nonneg)

/-- Fugacity capacity of an ideal-gas air phase, `Z_air = 1 / (R T)` (mol m⁻³ Pa⁻¹). -/
noncomputable def zAir (R T : ℝ) : ℝ := 1 / (R * T)

/-- Fugacity capacity of water for a solute obeying Henry's law `p = K_H c_w`, `Z_water = 1 / K_H`. -/
noncomputable def zWater (KH : ℝ) : ℝ := 1 / KH

/-- **Henry's law is equality of fugacities between air and water.** For an ideal-gas air phase
(`p = c_a R T`, `R T > 0`) and a Henry's-law constant `K_H > 0`: the air fugacity `c_a / Z_air` is the
partial pressure `p`; equal fugacities `c_a / Z_air = c_w / Z_water` hold exactly when Henry's law
`p = K_H c_w` holds; Henry's law is equivalent to `c_a = (Z_air / Z_water) c_w`; and the air-water
partition coefficient is `K_AW = Z_air / Z_water = K_H / (R T)`. -/
theorem henry_air_water {R T KH p ca cw : ℝ} (hRT : 0 < R * T) (hKH : 0 < KH)
    (hIdeal : p = ca * (R * T)) :
    ca / zAir R T = p ∧
    (ca / zAir R T = cw / zWater KH ↔ p = KH * cw) ∧
    (p = KH * cw ↔ ca = zAir R T / zWater KH * cw) ∧
    zAir R T / zWater KH = KH / (R * T) := by
  have hRT0 := hRT.ne'
  have hKH0 := hKH.ne'
  have hA : ca / zAir R T = p := by rw [zAir, hIdeal]; field_simp
  have hW : cw / zWater KH = KH * cw := by rw [zWater]; field_simp
  have hK : zAir R T / zWater KH = KH / (R * T) := by rw [zAir, zWater]; field_simp
  refine ⟨hA, by rw [hA, hW], ?_, hK⟩
  rw [hK, hIdeal]
  constructor
  · intro h; rw [div_mul_eq_mul_div, eq_div_iff hRT0]; linarith
  · intro h; rw [h, div_mul_eq_mul_div, div_mul_cancel₀ _ hRT0]

variable {ι : Type*} [Fintype ι]

/-- **Mackay level I: one common fugacity `f = M / ∑ V_i Z_i`.** A closed system of compartments
with volumes `V_i > 0` and fugacity capacities `Z_i > 0` holds a total amount `M` of chemical at
equilibrium, so every compartment has the same fugacity `f` and holds `M_i = f V_i Z_i`. The
amounts add up to `M` exactly when `f = M / ∑ V_i Z_i`; for `M ≥ 0` every amount `M_i` is
non-negative. -/
theorem mackay_levelI [Nonempty ι] {V Z : ι → ℝ} (hV : ∀ i, 0 < V i) (hZ : ∀ i, 0 < Z i)
    (M : ℝ) :
    (∀ f : ℝ, ∑ i, f * V i * Z i = M ↔ f = M / ∑ i, V i * Z i) ∧
    (0 ≤ M → ∀ i, 0 ≤ M / (∑ j, V j * Z j) * V i * Z i) := by
  have hpos : 0 < ∑ i, V i * Z i :=
    Finset.sum_pos (fun i _ => mul_pos (hV i) (hZ i)) Finset.univ_nonempty
  have hsum (f : ℝ) : ∑ i, f * V i * Z i = f * ∑ i, V i * Z i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun f => ?_, fun hM i => ?_⟩
  · rw [hsum, eq_div_iff hpos.ne']
  · exact mul_nonneg (mul_nonneg (div_nonneg hM hpos.le) (hV i).le) (hZ i).le

/-- **Mackay level II: one common fugacity `f = ∑ E_i / ∑ D_i` at steady state.** Chemical is
emitted at rates `E_i` and lost by first-order reaction and advection with D-values `D_i`
(`D_i = V_i Z_i k_i + G_i Z_i`), with the compartments in equilibrium with each other (common fugacity
`f`). With total loss `∑ D_i > 0`, the steady state `∑ E_i = ∑ D_i f` holds exactly when
`f = ∑ E_i / ∑ D_i`, which is non-negative when every emission is. -/
theorem mackay_levelII {E D : ι → ℝ} (hD : 0 < ∑ i, D i) :
    (∀ f : ℝ, ∑ i, E i = ∑ i, D i * f ↔ f = (∑ i, E i) / ∑ i, D i) ∧
    ((∀ i, 0 ≤ E i) → 0 ≤ (∑ i, E i) / ∑ i, D i) := by
  refine ⟨fun f => ?_, fun hE => div_nonneg (Finset.sum_nonneg fun i _ => hE i) hD.le⟩
  rw [← Finset.sum_mul, eq_div_iff hD.ne']
  constructor <;> intro h <;> linarith

/-- **Mackay level III steady-state balance.** Compartment fugacities `f_i`, emissions `E_i`,
loss D-values `L_i` (reaction and advection out of the system) and transfer D-values `T i j`
(from compartment `i` to compartment `j`): in every compartment
`E_i + ∑_j T_ji f_j = (L_i + ∑_j T_ij) f_i` (input = output). A diagonal entry `T i i` appears on
both sides and cancels, so it has no effect. -/
def LevelIIIBalance (T : Matrix ι ι ℝ) (L E f : ι → ℝ) : Prop :=
  ∀ i, E i + ∑ j, T j i * f j = (L i + ∑ j, T i j) * f i

variable [DecidableEq ι]

/-- The FormalChem exchange matrix of a level III model: rate into `i` from `j` per unit fugacity. -/
private def exch (T : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => T j i - if i = j then ∑ k, T j k else 0

private theorem exch_conservative {T : Matrix ι ι ℝ} (hT : ∀ i j, 0 ≤ T i j) :
    ConservativeExchange (exch T) where
  offdiag_nonneg i j hij := by simp [exch, hij, hT j i]
  colsum_zero j := by simp [exch, Finset.sum_sub_distrib]

private theorem exch_outflow {T : Matrix ι ι ℝ} {L : ι → ℝ}
    (hOut : ∀ i, ∃ r, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < T a b) i r ∧ 0 < L r) :
    OutflowReachable (exch T) L := by
  intro j
  obtain ⟨r, hp, hr⟩ := hOut j
  refine ⟨r, Relation.ReflTransGen.mono (r := fun a b => a ≠ b ∧ 0 < T a b) ?_ j r hp, hr⟩
  intro a b hab
  exact ⟨hab.1, by simpa [exch, hab.1.symm] using hab.2⟩

private theorem balance_iff (T : Matrix ι ι ℝ) (L E f : ι → ℝ) :
    LevelIIIBalance T L E f ↔ boxA (exch T) L *ᵥ f + E = 0 := by
  have key (i : ι) : (boxA (exch T) L *ᵥ f + E) i =
      E i + ∑ j, T j i * f j - (L i + ∑ j, T i j) * f i := by
    simp only [Pi.add_apply, boxA, sub_mulVec, Pi.sub_apply, mulVec, dotProduct, diagonal_apply,
      exch, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  constructor
  · intro h; funext i; rw [key, Pi.zero_apply, h i]; ring
  · intro h i; have := key i; rw [h, Pi.zero_apply] at this; linarith

/-- **Mackay level III: the steady state exists and is unique.** With non-negative transfer
D-values `T i j ≥ 0` and loss D-values `L i ≥ 0`, and if from every compartment a chain of positive
transfers `T a b > 0` leads to a compartment with positive loss `L r > 0`, the level III balance has
exactly one solution `f` for any emissions `E`. -/
theorem mackay_levelIII_existsUnique {T : Matrix ι ι ℝ} {L : ι → ℝ} (E : ι → ℝ)
    (hT : ∀ i j, 0 ≤ T i j) (hL : ∀ i, 0 ≤ L i)
    (hOut : ∀ i, ∃ r, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < T a b) i r ∧ 0 < L r) :
    ∃! f : ι → ℝ, LevelIIIBalance T L E f := by
  have hK := exch_conservative hT
  have hO := exch_outflow (L := L) hOut
  refine ⟨steadyState (exch T) L E, (balance_iff T L E _).2 (steadyState_solves hK hL hO),
    fun f hf => steadyState_unique hK hL hO ((balance_iff T L E f).1 hf)⟩

/-- **Mackay level III: the steady-state fugacities are non-negative.** Under the hypotheses of
`mackay_levelIII_existsUnique` and with non-negative emissions `E i ≥ 0`, every solution of the
level III balance has `f_i ≥ 0` in every compartment. -/
theorem mackay_levelIII_nonneg {T : Matrix ι ι ℝ} {L E f : ι → ℝ}
    (hT : ∀ i j, 0 ≤ T i j) (hL : ∀ i, 0 ≤ L i)
    (hOut : ∀ i, ∃ r, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < T a b) i r ∧ 0 < L r)
    (hE : ∀ i, 0 ≤ E i) (hf : LevelIIIBalance T L E f) : ∀ i, 0 ≤ f i := by
  have hK := exch_conservative hT
  have hO := exch_outflow (L := L) hOut
  rw [steadyState_unique hK hL hO ((balance_iff T L E f).1 hf)]
  exact steadyState_nonneg hK hL hO hE

omit [DecidableEq ι] in
/-- **Mackay level III: total emission equals total loss.** Any solution of the level III balance
satisfies `∑_i E_i = ∑_i L_i f_i`: inter-compartment transfers only move chemical around. -/
theorem mackay_levelIII_massBalance {T : Matrix ι ι ℝ} {L E f : ι → ℝ}
    (hf : LevelIIIBalance T L E f) : ∑ i, E i = ∑ i, L i * f i := by
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hf i
  simp only [Finset.sum_add_distrib, add_mul, Finset.sum_mul] at hsum
  rw [Finset.sum_comm (f := fun i j => T j i * f j)] at hsum
  linarith

end Coelestis.Environmental
