import CoelestisStatements.MaterialsResponse.WeissMolecularField
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# MR-21 · Brillouin-function paramagnetism (statement)

**Theory.** Brillouin (1927): `n` independent magnetic ions per unit volume, each with total
angular momentum `J` and Landé factor `g`, in a field `B` at temperature `T`. An ion has the
`2J + 1` Zeeman levels `m = −J, −J + 1, …, J` with energies `E_m = −g μ_B m B`; the canonical
(Boltzmann) average of its moment `g μ_B m` gives the magnetization

`M = n g μ_B J B_J(g μ_B J B / (k_B T))`,

with the Brillouin function
`B_J(x) = ((2J + 1)/(2J)) coth((2J + 1) x / (2J)) − (1/(2J)) coth(x / (2J))`.
For `J = ½` this is `B_{1/2}(x) = tanh x`, the spin-½ law used in MR-04 (Weiss molecular field,
with moment `μ = g μ_B / 2`). In weak fields `M ≈ C B / T` with the Curie constant
`C = n g² μ_B² J (J + 1) / (3 k_B)`.

**Setting.** Finite-dimensional: one ion is a `(2J + 1)`-level system. `J` is a positive
half-integer, parametrized by the natural number `d = 2J ≥ 1`; level `k ∈ {0, …, d}` has
`m_k = k − d/2` (`mLevel`). Canonical ensemble with Boltzmann factors
`exp(−E_m / (k_B T))` (`partitionFunction`), thermal mean moment `⟨μ⟩ = g μ_B ⟨m⟩`
(`meanMoment`) and `M = n ⟨μ⟩` (`magnetization`): ions are independent and identical, so `M` is
`n` times the one-ion average. `coth`, `tanh` and `HasDerivAt` are Mathlib's. The Brillouin
function `brillouin J x` is written with Mathlib's convention `coth 0 = 0`, so
`B_J(0) = 0`, its continuous value.

Hypotheses: `g > 0`, `μ_B > 0`, `k_B > 0`, `T > 0`, `d ≥ 1` and `B ≠ 0` for the Brillouin form
(at `B = 0` the magnetization is `0`, `magnetization_zero_field`). The Curie-law derivative is an
algebraic identity and holds without sign assumptions. Units: one consistent system (SI with
`B` in tesla and `μ_B` in J/T, or Gaussian).

**Statements.**
* `magnetization_eq_brillouin`: `M = n g μ_B J B_J(g μ_B J B / (k_B T))` with `J = d/2`;
* `brillouin_half`: `B_{1/2}(x) = tanh x`;
* `magnetization_spin_half` and `magnetization_spin_half_weiss`: for `J = ½`,
  `M = n (g μ_B/2) tanh((g μ_B/2) B / (k_B T))`, i.e. MR-04's Weiss equation without molecular
  field (`γ = 0`) for the moment `μ = g μ_B / 2`;
* `magnetization_zero_field`: `M(0) = 0`;
* `magnetization_hasDerivAt_zero` (Curie law): `dM/dB |_{B=0} = C / T` with
  `C = n g² μ_B² J (J + 1) / (3 k_B)` (`brillouinCurieConstant`);
* `brillouinCurieConstant_half`: for `J = ½`, `C` is MR-04's `curieConstant n (g μ_B/2) k_B`.

**Not covered.** The saturation limit `M → n g μ_B J` as `B → ∞` and the monotonicity and
bounds `|B_J| < 1`; the classical (Langevin) limit `J → ∞`; where `g` and `J` come from
(Hund's rules, the Landé formula); crystal-field splitting, Van Vleck
paramagnetism and quenching of orbital moments; interactions between ions (MR-04, MR-07);
diamagnetic and Pauli contributions; the thermodynamic derivation of `M` from the free energy.
IC-07 covers only the weak-field Curie coefficient.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/MaterialsResponse/BrillouinParamagnetism.lean` under the same
names.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open Real

/-- Magnetic quantum number of level `k ∈ {0, …, d}` for `J = d/2`: `m_k = k − d/2`. -/
noncomputable def mLevel (d k : ℕ) : ℝ := (k : ℝ) - d / 2

/-- Zeeman energy `E = −g μ_B m B` of the level with magnetic quantum number `m`. -/
noncomputable def zeemanEnergy (g μB B m : ℝ) : ℝ := -(g * μB * m * B)

/-- Canonical one-ion partition function `Z = Σ_{k=0}^{d} exp(−E_{m_k} / (k_B T))` of the
`d + 1 = 2J + 1` Zeeman levels. -/
noncomputable def partitionFunction (d : ℕ) (g μB kB T B : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), exp (-zeemanEnergy g μB B (mLevel d k) / (kB * T))

/-- Thermal mean moment `⟨μ⟩ = Σ_k g μ_B m_k exp(−E_{m_k} / (k_B T)) / Z` of one ion. -/
noncomputable def meanMoment (d : ℕ) (g μB kB T B : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d + 1),
      g * μB * mLevel d k * exp (-zeemanEnergy g μB B (mLevel d k) / (kB * T))) /
    partitionFunction d g μB kB T B

/-- Magnetization `M = n ⟨μ⟩` of `n` independent ions per unit volume. -/
noncomputable def magnetization (n : ℝ) (d : ℕ) (g μB kB T B : ℝ) : ℝ :=
  n * meanMoment d g μB kB T B

/-- Brillouin function
`B_J(x) = ((2J + 1)/(2J)) coth((2J + 1) x / (2J)) − (1/(2J)) coth(x / (2J))`
(with Mathlib's `coth 0 = 0`, so `B_J(0) = 0`). -/
noncomputable def brillouin (J x : ℝ) : ℝ :=
  (2 * J + 1) / (2 * J) * coth ((2 * J + 1) * x / (2 * J)) - 1 / (2 * J) * coth (x / (2 * J))

/-- Curie constant `C = n g² μ_B² J (J + 1) / (3 k_B)` for `J = d/2`. -/
noncomputable def brillouinCurieConstant (n : ℝ) (d : ℕ) (g μB kB : ℝ) : ℝ :=
  n * g ^ 2 * μB ^ 2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1) / (3 * kB)

/-- `B_J(0) = 0` (Mathlib's `coth 0 = 0`). -/
theorem brillouin_zero (J : ℝ) : brillouin J 0 = 0 := by
  sorry

/-- **Brillouin law.** For `J = d/2` with `d ≥ 1`, `B ≠ 0`, `g, μ_B, k_B, T > 0`, the canonical
magnetization of `n` independent ions is `M = n g μ_B J B_J(g μ_B J B / (k_B T))`. -/
theorem magnetization_eq_brillouin {n g μB kB T B : ℝ} {d : ℕ} (hd : 0 < d) (hg : 0 < g)
    (hμB : 0 < μB) (hkB : 0 < kB) (hT : 0 < T) (hB : B ≠ 0) :
    magnetization n d g μB kB T B =
      n * g * μB * ((d : ℝ) / 2) *
        brillouin ((d : ℝ) / 2) (g * μB * ((d : ℝ) / 2) * B / (kB * T)) := by
  sorry

/-- **Spin ½.** `B_{1/2}(x) = tanh x`. -/
theorem brillouin_half (x : ℝ) : brillouin (1 / 2) x = tanh x := by
  sorry

/-- **Zero field.** Without field the magnetization vanishes. -/
theorem magnetization_zero_field (n : ℝ) (d : ℕ) (g μB kB T : ℝ) :
    magnetization n d g μB kB T 0 = 0 := by
  sorry

/-- **Spin ½ (closed form).** For `J = ½` (`d = 1`),
`M = n (g μ_B/2) tanh((g μ_B/2) B / (k_B T))` at every field. -/
theorem magnetization_spin_half {n g μB kB T : ℝ} (hg : 0 < g) (hμB : 0 < μB) (hkB : 0 < kB)
    (hT : 0 < T) (B : ℝ) :
    magnetization n 1 g μB kB T B = n * (g * μB / 2) * tanh (g * μB / 2 * B / (kB * T)) := by
  sorry

/-- **Link to MR-04.** For `J = ½` the Brillouin magnetization solves MR-04's Weiss
self-consistency equation without molecular field (`γ = 0`) for the moment `μ = g μ_B / 2`. -/
theorem magnetization_spin_half_weiss {n g μB kB T : ℝ} (hg : 0 < g) (hμB : 0 < μB)
    (hkB : 0 < kB) (hT : 0 < T) (B : ℝ) :
    WeissSelfConsistent n (g * μB / 2) kB 0 T B (magnetization n 1 g μB kB T B) := by
  sorry

/-- **Curie law.** The zero-field susceptibility is `dM/dB |_{B=0} = C / T` with
`C = n g² μ_B² J (J + 1) / (3 k_B)`, `J = d/2`. -/
theorem magnetization_hasDerivAt_zero (n g μB kB T : ℝ) (d : ℕ) :
    HasDerivAt (fun B => magnetization n d g μB kB T B)
      (brillouinCurieConstant n d g μB kB / T) 0 := by
  sorry

/-- For `J = ½` the Curie constant is MR-04's `C = n μ² / k_B` with `μ = g μ_B / 2`. -/
theorem brillouinCurieConstant_half (n g μB kB : ℝ) :
    brillouinCurieConstant n 1 g μB kB = curieConstant n (g * μB / 2) kB := by
  sorry

end Coelestis.MaterialsResponse
