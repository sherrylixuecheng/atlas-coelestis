import ChemPaperLib.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels

/-!
# EG-08 · Air-water partitioning (Henry's law) and Mackay fugacity models (statement)

**Theory.** *Henry's law*: at constant temperature a dilute volatile solute in equilibrium between
air and water has a partial pressure proportional to its aqueous concentration, `p = K_H c_w`.
Mackay's *fugacity* formulation writes the concentration in each phase as `C = Z f`, with one
fugacity `f` (Pa) and a fugacity capacity `Z` (mol m⁻³ Pa⁻¹) per phase: for an ideal-gas air phase
`Z_air = 1 / (R T)` (so `f_air = c_a R T = p`), for water `Z_water = 1 / K_H` (so `f_water = K_H c_w`).
Phases are in equilibrium when their fugacities are equal. On this basis Mackay's multimedia models:
* **Level I** — closed system, equilibrium: compartments with volumes `V_i` and capacities `Z_i` hold a
  total amount `M` at one common fugacity `f = M / ∑ V_i Z_i`, with amounts `M_i = f V_i Z_i`.
* **Level II** — steady state with emission and first-order loss, compartments still in mutual
  equilibrium: `∑ E_i = f ∑ D_i`, with loss D-values `D_i = V_i Z_i k_i` (reaction) `+ G_i Z_i`
  (advection), so `f = ∑ E_i / ∑ D_i`.
* **Level III** — steady state, compartments not in equilibrium, each with its own fugacity `f_i`,
  coupled by inter-compartment transfer D-values `T i j` (from `i` to `j`):
  `E_i + ∑_j T_ji f_j = (L_i + ∑_j T_ij) f_i`, where `L_i` is the loss D-value of compartment `i`
  (reaction plus advection out of the system).

**Setting.** Finite-dimensional and algebraic. Compartments form a finite type `ι`. All quantities
are real numbers; emissions `E_i` are amount rates (mol h⁻¹), and D-values are rates per unit
fugacity (mol Pa⁻¹ h⁻¹). The level III model is written
in terms of the D-values only (the volumes and capacities enter only through them); it is the open
linear box model of the vendored FormalChem library
`ChemPaperLib.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels` (whose `boxA`, `steadyState`
and reachability conditions the proofs reuse). The condition for a unique steady state is explicit:
from every compartment a chain of positive transfers leads to a compartment with positive loss;
without it (a closed loop of compartments with no loss) emissions accumulate and no steady state
exists, or a whole line of them does.

**Assumptions.** Ideal-gas air (`p = c_a R T`), `R T > 0`, `K_H > 0`; `V_i > 0`, `Z_i > 0` for level I;
positive total loss for level II; non-negative `T`, `L` and the reachability condition for level III,
plus non-negative emissions for the sign result.

**Not covered here.** Non-ideal solutions (activity coefficients, salting out), the temperature
dependence of `K_H` (van 't Hoff), fugacity capacities of soil, sediment and biota (`Z = K_d ρ / K_H`
etc.), dynamic, unsteady (level IV) models, intermittent rain or seasonal emissions, and the
derivation of individual D-values from mass-transfer coefficients. Positivity of the level III
fugacities (FormalChem `steadyState_pos`) is not restated.

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/Environmental/FugacityPartitioning.lean` under the same names. Catalogue id
EG-08 (propositions EG-08.1–EG-08.6).
-/

namespace Coelestis.Environmental

open Matrix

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
  sorry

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
  sorry

/-- **Mackay level II: one common fugacity `f = ∑ E_i / ∑ D_i` at steady state.** Chemical is
emitted at rates `E_i` and lost by first-order reaction and advection with D-values `D_i`
(`D_i = V_i Z_i k_i + G_i Z_i`), with the compartments in equilibrium with each other (common fugacity
`f`). With total loss `∑ D_i > 0`, the steady state `∑ E_i = ∑ D_i f` holds exactly when
`f = ∑ E_i / ∑ D_i`, which is non-negative when every emission is. -/
theorem mackay_levelII {E D : ι → ℝ} (hD : 0 < ∑ i, D i) :
    (∀ f : ℝ, ∑ i, E i = ∑ i, D i * f ↔ f = (∑ i, E i) / ∑ i, D i) ∧
    ((∀ i, 0 ≤ E i) → 0 ≤ (∑ i, E i) / ∑ i, D i) := by
  sorry

/-- **Mackay level III steady-state balance.** Compartment fugacities `f_i`, emissions `E_i`,
loss D-values `L_i` (reaction and advection out of the system) and transfer D-values `T i j`
(from compartment `i` to compartment `j`): in every compartment
`E_i + ∑_j T_ji f_j = (L_i + ∑_j T_ij) f_i` (input = output). A diagonal entry `T i i` appears on
both sides and cancels, so it has no effect. -/
def LevelIIIBalance (T : Matrix ι ι ℝ) (L E f : ι → ℝ) : Prop :=
  ∀ i, E i + ∑ j, T j i * f j = (L i + ∑ j, T i j) * f i

variable [DecidableEq ι]

/-- **Mackay level III: the steady state exists and is unique.** With non-negative transfer
D-values `T i j ≥ 0` and loss D-values `L i ≥ 0`, and if from every compartment a chain of positive
transfers `T a b > 0` leads to a compartment with positive loss `L r > 0`, the level III balance has
exactly one solution `f` for any emissions `E`. -/
theorem mackay_levelIII_existsUnique {T : Matrix ι ι ℝ} {L : ι → ℝ} (E : ι → ℝ)
    (hT : ∀ i j, 0 ≤ T i j) (hL : ∀ i, 0 ≤ L i)
    (hOut : ∀ i, ∃ r, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < T a b) i r ∧ 0 < L r) :
    ∃! f : ι → ℝ, LevelIIIBalance T L E f := by
  sorry

/-- **Mackay level III: the steady-state fugacities are non-negative.** Under the hypotheses of
`mackay_levelIII_existsUnique` and with non-negative emissions `E i ≥ 0`, every solution of the
level III balance has `f_i ≥ 0` in every compartment. -/
theorem mackay_levelIII_nonneg {T : Matrix ι ι ℝ} {L E f : ι → ℝ}
    (hT : ∀ i j, 0 ≤ T i j) (hL : ∀ i, 0 ≤ L i)
    (hOut : ∀ i, ∃ r, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < T a b) i r ∧ 0 < L r)
    (hE : ∀ i, 0 ≤ E i) (hf : LevelIIIBalance T L E f) : ∀ i, 0 ≤ f i := by
  sorry

omit [DecidableEq ι] in
/-- **Mackay level III: total emission equals total loss.** Any solution of the level III balance
satisfies `∑_i E_i = ∑_i L_i f_i`: inter-compartment transfers only move chemical around. -/
theorem mackay_levelIII_massBalance {T : Matrix ι ι ℝ} {L E f : ι → ℝ}
    (hf : LevelIIIBalance T L E f) : ∑ i, E i = ∑ i, L i * f i := by
  sorry

end Coelestis.Environmental
