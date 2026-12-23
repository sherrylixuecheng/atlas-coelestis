import Mathlib
import Stoodfast.Physics.StatMech.Oscillator

/-!
# Grüneisen relation for a finite-mode quasi-harmonic solid (new SS entry, proof)

**Theory.** A solid is modelled by finitely many independent quantum harmonic modes whose
frequencies depend on the volume. Its Helmholtz free energy is the quasi-harmonic sum

  F(T, V) = F₀(V) + Σᵢ [ħωᵢ(V)/2 + k T log(1 − exp(−ħωᵢ(V)/(kT)))],

with static (lattice) energy F₀. The pressure is P = −(∂F/∂V)_T. With per-mode heat capacities
cᵢ = k x² eˣ/(eˣ − 1)², x = ħωᵢ/(kT) (Einstein function), total heat capacity C_V = Σ cᵢ, mode
Grüneisen parameters γᵢ = −V ωᵢ'(V)/ωᵢ(V) and the heat-capacity-weighted mean
Γ = Σ γᵢ cᵢ / Σ cᵢ:

* `thermalPressure_eq_gruneisen_mul_heatCapacity`: (∂P/∂T)_V = −∂²F/∂T∂V = Γ C_V / V;
* `expansion_mul_bulkModulus_eq`: on an equilibrium branch V(T) with P(T, V(T)) = p,
  α_V K_T = Γ C_V / V, where α_V = V'(T)/V and K_T = V ∂²F/∂V²;
* `gruneisen_relation`: if moreover K_T > 0 (mechanical stability), α_V = Γ C_V / (V K_T).

**Conventions.** Following gap audit E §3.5(d): C_V is the total (extensive) heat capacity of the
modes, P and K_T are derived from the same extensive F, so the relation carries the explicit
factor 1/V; γᵢ is positive when a mode softens on expansion. The physical constants ħ and k are
explicit positive reals. The model is the quasi-harmonic approximation: frequencies depend on V
only, not on T, and there is no anharmonic or electronic contribution.

**Assumptions (explicit hypotheses).** `hħ`, `hk`: positive constants; `hT`/`hT₀`: positive
temperature; `hV`/`hV₀`: positive volume; `hωPos`: positive mode frequencies; `hωDiff`,
`hF₀Diff`: differentiable frequencies and static energy (at the volume, or on an open set `U`
around the branch volume for the branch theorems); `hω₂`, `hF₀₂`: the derivatives ωᵢ' and F₀'
are differentiable at the branch volume; `hBranch`: the branch V(T) is differentiable at T₀;
`hEquil`: P(T, V(T)) = p for T near T₀; `hStable`: K_T > 0. The implicit-function step is not
proved: existence and differentiability of the branch are hypotheses, and stability is not used
for the division-free identity.

**Proof sketch.** Differentiating the log term gives (∂F/∂V)_T = F₀' + Σ (ωᵢ'/ωᵢ) Eᵢ with
Eᵢ = ħωᵢ(1/2 + 1/(e^{x} − 1)) Planck's mean oscillator energy; its temperature derivative is
cᵢ (Stoodfast's `hasDerivAt_meanEnergy_T`). Hence (∂P/∂T)_V = −Σ (ωᵢ'/ωᵢ) cᵢ = Σ γᵢ cᵢ / V.
For the branch, ∂F/∂V is jointly differentiable in (T, V), so the chain rule along
T ↦ (T, V(T)) applied to the constant −p gives F_VT + V' F_VV = 0, i.e. V' F_VV = Γ C_V / V.

**Reused.** `Stoodfast.Physics.StatMech.Oscillator.einsteinFn`, `planckOcc`, `meanEnergy_eq`,
`hasDerivAt_meanEnergy_T` (SM-07 Einstein oscillator).

**Not covered.** The thermodynamic limit or a phonon continuum (Debye model), anharmonic
corrections, temperature-dependent frequencies, the implicit-function construction of the
branch, the reference result Γ = α_V K_T / C_V as an upstream import, and the numerical
known answer 3.746577 of gap audit E §3.5(d) (the tests use exact single-mode answers).

Source: Grüneisen 1912, Ann. Phys. 344, 257, doi 10.1002/andp.19123441202 (recorded as
Crossref-verified in gap audit E; catalogue `ref` still to be added).
Catalogue id: SS-46. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology
open Stoodfast.Physics.StatMech.Oscillator (einsteinFn planckOcc)

namespace Coelestis.SolidState

variable {n : ℕ}

/-- Quasi-harmonic Helmholtz free energy
`F(T, V) = F₀(V) + Σᵢ [ħωᵢ(V)/2 + k T log(1 − exp(−ħωᵢ(V)/(kT)))]`. -/
def qhFreeEnergy (ħ k : ℝ) (F₀ : ℝ → ℝ) (ω : Fin n → ℝ → ℝ) (T V : ℝ) : ℝ :=
  F₀ V + ∑ i, (ħ * ω i V / 2 + k * T * Real.log (1 - Real.exp (-(ħ * ω i V) / (k * T))))

/-- Pressure `P(T, V) = −(∂F/∂V)_T`. -/
def qhPressure (ħ k : ℝ) (F₀ : ℝ → ℝ) (ω : Fin n → ℝ → ℝ) (T V : ℝ) : ℝ :=
  -deriv (qhFreeEnergy ħ k F₀ ω T) V

/-- Heat capacity of mode `i`: `cᵢ = k x² eˣ/(eˣ − 1)²` with `x = ħωᵢ(V)/(kT)`. -/
def modeHeatCapacity (ħ k : ℝ) (ω : Fin n → ℝ → ℝ) (T V : ℝ) (i : Fin n) : ℝ :=
  k * einsteinFn (ħ * ω i V / (k * T))

/-- Total (extensive) heat capacity at constant volume, `C_V = Σᵢ cᵢ`. -/
def qhHeatCapacity (ħ k : ℝ) (ω : Fin n → ℝ → ℝ) (T V : ℝ) : ℝ :=
  ∑ i, modeHeatCapacity ħ k ω T V i

/-- Mode Grüneisen parameter `γᵢ = −V ωᵢ'(V)/ωᵢ(V) = −d log ωᵢ / d log V`. -/
def modeGruneisen (ω : Fin n → ℝ → ℝ) (V : ℝ) (i : Fin n) : ℝ :=
  -V * deriv (ω i) V / ω i V

/-- Heat-capacity-weighted Grüneisen parameter `Γ = Σᵢ γᵢ cᵢ / Σᵢ cᵢ`. -/
def qhGruneisen (ħ k : ℝ) (ω : Fin n → ℝ → ℝ) (T V : ℝ) : ℝ :=
  (∑ i, modeGruneisen ω V i * modeHeatCapacity ħ k ω T V i) / qhHeatCapacity ħ k ω T V

/-- Isothermal bulk modulus `K_T = −V (∂P/∂V)_T = V (∂²F/∂V²)_T`. -/
def qhBulkModulus (ħ k : ℝ) (F₀ : ℝ → ℝ) (ω : Fin n → ℝ → ℝ) (T V : ℝ) : ℝ :=
  V * deriv (deriv (qhFreeEnergy ħ k F₀ ω T)) V

/-- Volumetric thermal expansion coefficient `α_V = V'(T)/V(T)` along a branch `V(T)`. -/
def volumetricExpansion (Vb : ℝ → ℝ) (T : ℝ) : ℝ :=
  deriv Vb T / Vb T

/-- Planck mean energy of mode `i`, `Eᵢ = ħωᵢ (1/2 + 1/(eˣ − 1))`. -/
private def modeEnergy (ħ k : ℝ) (ω : Fin n → ℝ → ℝ) (T V : ℝ) (i : Fin n) : ℝ :=
  ħ * ω i V * (1 / 2 + planckOcc (ħ * ω i V / (k * T)))

/-- Closed form of `(∂F/∂V)_T` as a function of the pair `(T, V)`. -/
private def dFdV (ħ k : ℝ) (F₀ : ℝ → ℝ) (ω : Fin n → ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv F₀ q.2 + ∑ i, deriv (ω i) q.2 / ω i q.2 * modeEnergy ħ k ω q.1 q.2 i

/-- `(∂F/∂V)_T = F₀' + Σᵢ (ωᵢ'/ωᵢ) Eᵢ`. -/
private lemma hasDerivAt_qhFreeEnergy_V {ħ k T V : ℝ} {F₀ : ℝ → ℝ} {ω : Fin n → ℝ → ℝ}
    (hħ : 0 < ħ) (hk : 0 < k) (hT : 0 < T) (hωPos : ∀ i, 0 < ω i V)
    (hωDiff : ∀ i, DifferentiableAt ℝ (ω i) V) (hF₀Diff : DifferentiableAt ℝ F₀ V) :
    HasDerivAt (qhFreeEnergy ħ k F₀ ω T) (dFdV ħ k F₀ ω (T, V)) V := by
  have hkT : 0 < k * T := mul_pos hk hT
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasDerivAt
      (fun V' => ħ * ω i V' / 2 + k * T * Real.log (1 - Real.exp (-(ħ * ω i V') / (k * T))))
      (deriv (ω i) V / ω i V * modeEnergy ħ k ω T V i) V := by
    intro i _
    have hω := (hωDiff i).hasDerivAt
    have hx : 0 < ħ * ω i V / (k * T) := div_pos (mul_pos hħ (hωPos i)) hkT
    have hneg : -(ħ * ω i V) / (k * T) < 0 := by rw [neg_div]; linarith
    have hne : 1 - Real.exp (-(ħ * ω i V) / (k * T)) ≠ 0 :=
      (sub_pos.2 (Real.exp_lt_one_iff.2 hneg)).ne'
    have hinner : HasDerivAt (fun V' => -(ħ * ω i V') / (k * T))
        (-(ħ * deriv (ω i) V) / (k * T)) V :=
      (hω.const_mul ħ).neg.div_const (k * T)
    have h := ((hω.const_mul ħ).div_const 2).add
      ((((hinner.exp).const_sub 1).log hne).const_mul (k * T))
    refine h.congr_deriv ?_
    have hE : 1 < Real.exp (ħ * ω i V / (k * T)) := Real.one_lt_exp_iff.2 hx
    have hE1 : Real.exp (ħ * ω i V / (k * T)) - 1 ≠ 0 := (sub_pos.2 hE).ne'
    have hE0 : Real.exp (ħ * ω i V / (k * T)) ≠ 0 := (Real.exp_pos _).ne'
    have hw : ω i V ≠ 0 := (hωPos i).ne'
    have hk0 : k ≠ 0 := hk.ne'
    have hT0 : T ≠ 0 := hT.ne'
    simp only [modeEnergy, planckOcc, neg_div, Real.exp_neg]
    generalize Real.exp (ħ * ω i V / (k * T)) = E at hE hE1 hE0 ⊢
    field_simp
  exact hF₀Diff.hasDerivAt.add (HasDerivAt.fun_sum hterm)

/-- The temperature derivative of Planck's mean energy is the Einstein heat capacity. -/
private lemma hasDerivAt_modeEnergy_T {ħ k T V : ℝ} {ω : Fin n → ℝ → ℝ} (i : Fin n)
    (hħ : 0 < ħ) (hk : 0 < k) (hT : 0 < T) (hω : 0 < ω i V) :
    HasDerivAt (fun T' => modeEnergy ħ k ω T' V i) (modeHeatCapacity ħ k ω T V i) T := by
  have hε : 0 < ħ * ω i V := mul_pos hħ hω
  have h := Stoodfast.Physics.StatMech.Oscillator.hasDerivAt_meanEnergy_T hε hk hT
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hT] with t ht
  have hβ : 0 < 1 / (k * t) := by positivity
  show modeEnergy ħ k ω t V i = Stoodfast.Physics.StatMech.meanEnergy
    (Stoodfast.Physics.StatMech.Oscillator.level (ħ * ω i V)) (1 / (k * t))
  rw [Stoodfast.Physics.StatMech.Oscillator.meanEnergy_eq hβ hε, modeEnergy,
    show 1 / (k * t) * (ħ * ω i V) = ħ * ω i V / (k * t) by ring]

/-- `(∂/∂T)(∂F/∂V)_T = Σᵢ (ωᵢ'/ωᵢ) cᵢ` at fixed volume. -/
private lemma hasDerivAt_dFdV_T {ħ k T V : ℝ} {F₀ : ℝ → ℝ} {ω : Fin n → ℝ → ℝ}
    (hħ : 0 < ħ) (hk : 0 < k) (hT : 0 < T) (hωPos : ∀ i, 0 < ω i V) :
    HasDerivAt (fun T' => dFdV ħ k F₀ ω (T', V))
      (∑ i, deriv (ω i) V / ω i V * modeHeatCapacity ħ k ω T V i) T := by
  have h := (hasDerivAt_const T (deriv F₀ V)).add (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_modeEnergy_T i hħ hk hT (hωPos i)).const_mul (deriv (ω i) V / ω i V))
  rw [zero_add] at h
  exact h

/-- `Γ C_V = Σᵢ γᵢ cᵢ` (both vanish when every `cᵢ` vanishes). -/
private lemma gruneisen_mul_heatCapacity (ħ k T V : ℝ) (ω : Fin n → ℝ → ℝ) (hk : 0 ≤ k) :
    qhGruneisen ħ k ω T V * qhHeatCapacity ħ k ω T V =
      ∑ i, modeGruneisen ω V i * modeHeatCapacity ħ k ω T V i := by
  by_cases hC : qhHeatCapacity ħ k ω T V = 0
  · have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ modeHeatCapacity ħ k ω T V i := by
      intro i _
      unfold modeHeatCapacity einsteinFn
      positivity
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hC
    rw [hC, mul_zero]
    exact (Finset.sum_eq_zero fun i hi => by rw [hzero i hi, mul_zero]).symm
  · unfold qhGruneisen
    exact div_mul_cancel₀ _ hC

/-- `−Σᵢ (ωᵢ'/ωᵢ) cᵢ = Γ C_V / V`. -/
private lemma neg_sum_eq_gruneisen {ħ k T V : ℝ} {ω : Fin n → ℝ → ℝ} (hk : 0 ≤ k)
    (hV : V ≠ 0) :
    -∑ i, deriv (ω i) V / ω i V * modeHeatCapacity ħ k ω T V i =
      qhGruneisen ħ k ω T V * qhHeatCapacity ħ k ω T V / V := by
  rw [gruneisen_mul_heatCapacity ħ k T V ω hk, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold modeGruneisen
  rw [show -V * deriv (ω i) V / ω i V * modeHeatCapacity ħ k ω T V i / V =
      -(deriv (ω i) V / ω i V * modeHeatCapacity ħ k ω T V i) * (V / V) by ring,
    div_self hV, mul_one]

/-- **Thermal-pressure coefficient.** At fixed volume, `(∂P/∂T)_V = −∂²F/∂T∂V = Γ C_V / V`. -/
theorem thermalPressure_eq_gruneisen_mul_heatCapacity {ħ k T V : ℝ} {F₀ : ℝ → ℝ}
    {ω : Fin n → ℝ → ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hT : 0 < T) (hV : 0 < V)
    (hωPos : ∀ i, 0 < ω i V) (hωDiff : ∀ i, DifferentiableAt ℝ (ω i) V)
    (hF₀Diff : DifferentiableAt ℝ F₀ V) :
    HasDerivAt (fun T' => qhPressure ħ k F₀ ω T' V)
      (qhGruneisen ħ k ω T V * qhHeatCapacity ħ k ω T V / V) T := by
  have hEv : (fun T' => qhPressure ħ k F₀ ω T' V) =ᶠ[𝓝 T]
      fun T' => -dFdV ħ k F₀ ω (T', V) := by
    filter_upwards [eventually_gt_nhds hT] with t ht
    show qhPressure ħ k F₀ ω t V = -dFdV ħ k F₀ ω (t, V)
    rw [qhPressure, (hasDerivAt_qhFreeEnergy_V hħ hk ht hωPos hωDiff hF₀Diff).deriv]
  refine ((hasDerivAt_dFdV_T (F₀ := F₀) hħ hk hT hωPos).neg.congr_of_eventuallyEq hEv).congr_deriv ?_
  exact neg_sum_eq_gruneisen hk.le hV.ne'

/-- **Grüneisen relation, division-free form.** On an equilibrium branch `V(T)` with
`P(T, V(T)) = p` near `T₀`, `α_V K_T = Γ C_V / V` at `T₀`. -/
theorem expansion_mul_bulkModulus_eq {ħ k p T₀ : ℝ} {F₀ : ℝ → ℝ} {ω : Fin n → ℝ → ℝ}
    {Vb : ℝ → ℝ} {U : Set ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hT₀ : 0 < T₀) (hV₀ : 0 < Vb T₀)
    (hU : IsOpen U) (hVbU : Vb T₀ ∈ U) (hωPos : ∀ i, ∀ V ∈ U, 0 < ω i V)
    (hωDiff : ∀ i, ∀ V ∈ U, DifferentiableAt ℝ (ω i) V)
    (hF₀Diff : ∀ V ∈ U, DifferentiableAt ℝ F₀ V)
    (hω₂ : ∀ i, DifferentiableAt ℝ (deriv (ω i)) (Vb T₀))
    (hF₀₂ : DifferentiableAt ℝ (deriv F₀) (Vb T₀)) (hBranch : DifferentiableAt ℝ Vb T₀)
    (hEquil : ∀ᶠ T in 𝓝 T₀, qhPressure ħ k F₀ ω T (Vb T) = p) :
    volumetricExpansion Vb T₀ * qhBulkModulus ħ k F₀ ω T₀ (Vb T₀) =
      qhGruneisen ħ k ω T₀ (Vb T₀) * qhHeatCapacity ħ k ω T₀ (Vb T₀) / Vb T₀ := by
  -- Joint differentiability of `∂F/∂V` at the branch point.
  have hcomp : ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ (Vb T₀) →
      DifferentiableAt ℝ (fun q : ℝ × ℝ => φ q.2) (T₀, Vb T₀) := fun φ hφ =>
    DifferentiableAt.comp (f := Prod.snd) (T₀, Vb T₀) hφ differentiableAt_snd
  have hfst : DifferentiableAt ℝ (fun q : ℝ × ℝ => k * q.1) (T₀, Vb T₀) :=
    differentiableAt_fst.const_mul k
  have hinv : DifferentiableAt ℝ (fun q : ℝ × ℝ => (k * q.1)⁻¹) (T₀, Vb T₀) :=
    hfst.inv (mul_pos hk hT₀).ne'
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), DifferentiableAt ℝ
      (fun q : ℝ × ℝ => deriv (ω i) q.2 / ω i q.2 *
        (ħ * ω i q.2 * (1 / 2 + planckOcc (ħ * ω i q.2 * (k * q.1)⁻¹)))) (T₀, Vb T₀) := by
    intro i _
    have hωi := hωPos i (Vb T₀) hVbU
    have hw : DifferentiableAt ℝ (fun q : ℝ × ℝ => ω i q.2) (T₀, Vb T₀) :=
      hcomp (ω i) (hωDiff i (Vb T₀) hVbU)
    have hr : DifferentiableAt ℝ (fun q : ℝ × ℝ => deriv (ω i) q.2 / ω i q.2) (T₀, Vb T₀) :=
      hcomp (fun V => deriv (ω i) V / ω i V) ((hω₂ i).div (hωDiff i (Vb T₀) hVbU) hωi.ne')
    have hs : DifferentiableAt ℝ (fun q : ℝ × ℝ => ħ * ω i q.2 * (k * q.1)⁻¹) (T₀, Vb T₀) :=
      (hw.const_mul ħ).mul hinv
    have hx : 0 < ħ * ω i (Vb T₀) * (k * T₀)⁻¹ := by positivity
    have hne : Real.exp (ħ * ω i (Vb T₀) * (k * T₀)⁻¹) - 1 ≠ 0 :=
      (sub_pos.2 (Real.one_lt_exp_iff.2 hx)).ne'
    have hpl : DifferentiableAt ℝ planckOcc (ħ * ω i (Vb T₀) * (k * T₀)⁻¹) :=
      ((hasDerivAt_const (ħ * ω i (Vb T₀) * (k * T₀)⁻¹) (1 : ℝ)).div
        ((Real.hasDerivAt_exp (ħ * ω i (Vb T₀) * (k * T₀)⁻¹)).sub_const 1) hne).differentiableAt
    have hplq : DifferentiableAt ℝ
        (fun q : ℝ × ℝ => planckOcc (ħ * ω i q.2 * (k * q.1)⁻¹)) (T₀, Vb T₀) :=
      DifferentiableAt.comp (f := fun q : ℝ × ℝ => ħ * ω i q.2 * (k * q.1)⁻¹) (T₀, Vb T₀) hpl hs
    exact hr.mul ((hw.const_mul ħ).mul ((differentiableAt_const (1 / 2 : ℝ)).add hplq))
  have hGdiff : DifferentiableAt ℝ (dFdV ħ k F₀ ω) (T₀, Vb T₀) := by
    have hGeq : dFdV ħ k F₀ ω = fun q : ℝ × ℝ => deriv F₀ q.2 + ∑ i, deriv (ω i) q.2 / ω i q.2 *
        (ħ * ω i q.2 * (1 / 2 + planckOcc (ħ * ω i q.2 * (k * q.1)⁻¹))) := by
      funext q
      simp only [dFdV, modeEnergy, div_eq_mul_inv]
    rw [hGeq]
    exact (hcomp (deriv F₀) hF₀₂).add (DifferentiableAt.fun_sum hterm)
  obtain ⟨L, hL⟩ : ∃ L, HasFDerivAt (dFdV ħ k F₀ ω) L (T₀, Vb T₀) := ⟨_, hGdiff.hasFDerivAt⟩
  -- Along the branch `∂F/∂V = −p` is constant, so its total derivative vanishes.
  have hconst : (dFdV ħ k F₀ ω ∘ fun T => (T, Vb T)) =ᶠ[𝓝 T₀] fun _ => -p := by
    filter_upwards [hEquil, eventually_gt_nhds hT₀,
      hBranch.continuousAt.preimage_mem_nhds (hU.mem_nhds hVbU)] with T hP hT hVT
    have hVT' : Vb T ∈ U := hVT
    have hd := (hasDerivAt_qhFreeEnergy_V hħ hk hT (fun i => hωPos i (Vb T) hVT')
      (fun i => hωDiff i (Vb T) hVT') (hF₀Diff (Vb T) hVT')).deriv
    rw [qhPressure, hd] at hP
    show dFdV ħ k F₀ ω (T, Vb T) = -p
    linarith
  have htot := hL.comp_hasDerivAt_of_eq T₀ ((hasDerivAt_id' T₀).prodMk hBranch.hasDerivAt) rfl
  have h0 : L (1, deriv Vb T₀) = 0 :=
    htot.unique ((hasDerivAt_const T₀ (-p)).congr_of_eventuallyEq hconst)
  -- Partial derivative in `T`.
  have hLT : L (1, 0) = ∑ i, deriv (ω i) (Vb T₀) / ω i (Vb T₀) *
      modeHeatCapacity ħ k ω T₀ (Vb T₀) i :=
    (hL.comp_hasDerivAt_of_eq T₀ ((hasDerivAt_id' T₀).prodMk (hasDerivAt_const T₀ (Vb T₀)))
      rfl).unique (hasDerivAt_dFdV_T (F₀ := F₀) hħ hk hT₀ fun i => hωPos i (Vb T₀) hVbU)
  -- Partial derivative in `V` is `∂²F/∂V²`.
  have hev : deriv (qhFreeEnergy ħ k F₀ ω T₀) =ᶠ[𝓝 (Vb T₀)]
      (dFdV ħ k F₀ ω ∘ fun V => (T₀, V)) := by
    filter_upwards [hU.mem_nhds hVbU] with V hV
    exact (hasDerivAt_qhFreeEnergy_V hħ hk hT₀ (fun i => hωPos i V hV)
      (fun i => hωDiff i V hV) (hF₀Diff V hV)).deriv
  have hLV : deriv (deriv (qhFreeEnergy ħ k F₀ ω T₀)) (Vb T₀) = L (0, 1) :=
    ((hL.comp_hasDerivAt_of_eq (Vb T₀)
      ((hasDerivAt_const (Vb T₀) T₀).prodMk (hasDerivAt_id' (Vb T₀))) rfl).congr_of_eventuallyEq
        hev).deriv
  have hsplit : ((1 : ℝ), deriv Vb T₀) = ((1 : ℝ), (0 : ℝ)) + deriv Vb T₀ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul, hLT, ← hLV] at h0
  have hΓ := neg_sum_eq_gruneisen (ħ := ħ) (T := T₀) (ω := ω) hk.le hV₀.ne'
  unfold volumetricExpansion qhBulkModulus
  rw [← mul_assoc, div_mul_cancel₀ _ hV₀.ne', ← hΓ]
  linarith

/-- **Grüneisen relation.** On a mechanically stable equilibrium branch (`K_T > 0`),
`α_V = Γ C_V / (V K_T)`. -/
theorem gruneisen_relation {ħ k p T₀ : ℝ} {F₀ : ℝ → ℝ} {ω : Fin n → ℝ → ℝ}
    {Vb : ℝ → ℝ} {U : Set ℝ} (hħ : 0 < ħ) (hk : 0 < k) (hT₀ : 0 < T₀) (hV₀ : 0 < Vb T₀)
    (hU : IsOpen U) (hVbU : Vb T₀ ∈ U) (hωPos : ∀ i, ∀ V ∈ U, 0 < ω i V)
    (hωDiff : ∀ i, ∀ V ∈ U, DifferentiableAt ℝ (ω i) V)
    (hF₀Diff : ∀ V ∈ U, DifferentiableAt ℝ F₀ V)
    (hω₂ : ∀ i, DifferentiableAt ℝ (deriv (ω i)) (Vb T₀))
    (hF₀₂ : DifferentiableAt ℝ (deriv F₀) (Vb T₀)) (hBranch : DifferentiableAt ℝ Vb T₀)
    (hEquil : ∀ᶠ T in 𝓝 T₀, qhPressure ħ k F₀ ω T (Vb T) = p)
    (hStable : 0 < qhBulkModulus ħ k F₀ ω T₀ (Vb T₀)) :
    volumetricExpansion Vb T₀ =
      qhGruneisen ħ k ω T₀ (Vb T₀) * qhHeatCapacity ħ k ω T₀ (Vb T₀) /
        (Vb T₀ * qhBulkModulus ħ k F₀ ω T₀ (Vb T₀)) := by
  have h := expansion_mul_bulkModulus_eq hħ hk hT₀ hV₀ hU hVbU hωPos hωDiff hF₀Diff hω₂ hF₀₂
    hBranch hEquil
  rw [← div_div]
  exact eq_div_of_mul_eq hStable.ne' h

end Coelestis.SolidState
