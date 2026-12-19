import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Stoodfast.Physics.StatMech.FermiGas

/-!
# BS-02 · Sommerfeld free-electron gas

**Theory.** In Sommerfeld's model of a metal (1928) the conduction electrons are independent
spin-1/2 fermions of mass `m` moving freely in a box of volume `V`. A one-electron plane wave
`e^{i k·r}` has energy `ε(k) = ħ²|k|²/(2m)`. Periodic (Born–von Kármán) boundary conditions in a
cube of side `ℓ` allow exactly the wavevectors `k = (2π/ℓ) m` with `m ∈ ℤ³`, one per volume
`(2π)³/V` of `k`-space. In the ground state the `N` electrons fill, two per wavevector (spin up
and spin down), all states inside the Fermi sphere `|k| ≤ k_F`. Counting the states gives

* electron density `n = N/V = k_F³/(3π²)`, i.e. `k_F = (3π² n)^{1/3}`;
* Fermi energy `E_F = ħ² k_F²/(2m) = (ħ²/(2m)) (3π² n)^{2/3}`;
* number of states with energy at most `E`: `𝒩(E) = (V/(3π²)) (2mE/ħ²)^{3/2}`;
* density of states `g(E) = d𝒩/dE = (V/(2π²)) (2m/ħ²)^{3/2} √E`;
* and `∫₀^{E_F} g(E) dE = N`.

**Setting.** Three dimensions; `k`-space is `EuclideanSpace ℝ (Fin 3)` with Mathlib's Lebesgue
measure, whose ball volume `4π r³/3` (`EuclideanSpace.volume_closedBall_fin_three`) is the only
geometric input. `V`, `m`, `ħ` are real parameters with `0 < m`, `0 < ħ` (and `0 ≤ V`).
The prefactor of `g` is Stoodfast's `dosPrefactor m ħ = (2m/ħ²)^{3/2}/(2π²)` (density of states
per unit volume; Stoodfast takes it as a cited definition, and here it is derived).

**Two levels of counting.**
1. `planeWaveCount ℓ k_F` counts the integer vectors `m ∈ ℤ³` with `|(2π/ℓ) m| ≤ k_F`, i.e. the
   allowed Born–von Kármán wavevectors in the Fermi sphere. `tendsto_two_mul_planeWaveCount_div`
   proves that `2 · planeWaveCount ℓ k_F / ℓ³ → k_F³/(3π²)` as `ℓ → ∞` (thermodynamic limit at
   fixed `k_F`): the exact lattice count becomes the density `n`. This is the step that justifies
   replacing the sum over `k` by `V/(2π)³ ∫ d³k`.
2. In the continuum, `stateCount V m ħ E = 2 · V/(2π)³ · vol{k : ħ²|k|²/(2m) ≤ E}`; its closed
   form, derivative (the density of states) and integral are exact identities.

**Assumptions.** Non-interacting electrons (no Coulomb repulsion, no ionic potential), parabolic
dispersion `ħ²k²/(2m)`, spin degeneracy 2, zero temperature (sharp Fermi sphere), periodic
boundary conditions in a cube.

**Not covered here.** Finite temperature and the Sommerfeld expansion (Stoodfast's Fermi–Dirac
integrals cover those, see the note in the catalogue); other box shapes or hard-wall boundary
conditions; the rate of convergence of the lattice count (Gauss sphere problem); dimensions other
than three; interacting electrons (Fermi-liquid theory, Luttinger's theorem BS-11); band structure
(BS-01, BS-03); the identification of `k_F` with the ground state of a many-body Hamiltonian.

**Proof sketch.** (1) Writing `c = (k_F ℓ/(2π))³`, the condition `|(2π/ℓ) m| ≤ k_F` is
`|m|³ ≤ c`, so `planeWaveCount ℓ k_F` counts points of `ℤ³` in the ball of volume `4πc/3`.
Mathlib's lattice-point theorem `ZLattice.covolume.tendsto_card_le_div` gives
`#(ℤ³ ∩ {|x|³ ≤ c})/c → vol{|x| ≤ 1}/covol(ℤ³) = 4π/3`; the unit-ball volume comes from
`MeasureTheory.volume_sum_rpow_le` (with `Γ(3/2) = √π/2`), its boundary is null because the open and
closed balls have the same volume, and the covolume of `ℤ³` is `det 1 = 1`. (2) Mathlib's
`EuclideanSpace.volume_closedBall_fin_three`. (3) Real cube roots. (4) The energy region is the
closed ball of radius `√(2mE)/ħ`; then differentiate `E^{3/2}`. (5) `integral_rpow`.

Statement in `CoelestisStatements/SolidElectronic/FreeElectronGas.lean`; catalogue id BS-02.
Catalogue id BS-02 (propositions BS-02.1 to BS-02.7).
-/

noncomputable section

namespace Coelestis.SolidElectronic

open Real MeasureTheory Filter Topology Module

/-- Number of Born–von Kármán wavevectors `k = (2π/ℓ) m`, `m ∈ ℤ³`, of a cube of side `ℓ` that lie
in the closed Fermi sphere `|k| ≤ k_F`: the integer vectors with `(2π/ℓ)² (m₁² + m₂² + m₃²) ≤ k_F²`.
Each such wavevector carries two electron states (spin up and down). -/
def planeWaveCount (ℓ kF : ℝ) : ℕ :=
  Nat.card {m : Fin 3 → ℤ // (2 * π / ℓ) ^ 2 * ∑ i, ((m i : ℤ) : ℝ) ^ 2 ≤ kF ^ 2}

/-- Continuum number of one-electron states (spin included) with energy `ħ²|k|²/(2m) ≤ E` in a box
of volume `V`: two spin states times `V/(2π)³` states per unit `k`-space volume times the volume of
the region `{k : ħ²|k|²/(2m) ≤ E}` (Lebesgue measure on `ℝ³`). -/
def stateCount (V m hbar E : ℝ) : ℝ :=
  2 * V / (2 * π) ^ 3 *
    (volume {k : EuclideanSpace ℝ (Fin 3) | hbar ^ 2 * ‖k‖ ^ 2 / (2 * m) ≤ E}).toReal

/-- Free-electron density of states of a box of volume `V`,
`g(E) = V (2m/ħ²)^{3/2} √E / (2π²)`, using Stoodfast's per-volume prefactor `dosPrefactor`. -/
def densityOfStates (V m hbar E : ℝ) : ℝ :=
  V * Stoodfast.Physics.StatMech.FermiGas.dosPrefactor m hbar * Real.sqrt E

/-- Fermi wavevector of a free-electron gas of density `n`: `k_F = (3π² n)^{1/3}`. -/
def fermiWavevector (n : ℝ) : ℝ := (3 * π ^ 2 * n) ^ (1 / 3 : ℝ)

namespace FreeElectron

/-- Euclidean length of a vector of `ℝ³` written in coordinates. -/
private def euclidLen (x : Fin 3 → ℝ) : ℝ := √(∑ i, x i ^ 2)

private lemma euclidLen_nonneg (x : Fin 3 → ℝ) : 0 ≤ euclidLen x := Real.sqrt_nonneg _

private lemma continuous_euclidLen : Continuous euclidLen := by unfold euclidLen; fun_prop

private lemma euclidLen_eq_rpow (x : Fin 3 → ℝ) :
    euclidLen x = (∑ i, |x i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  rw [euclidLen, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.rpow_two, sq_abs]

private lemma euclidLen_smul {r : ℝ} (hr : 0 ≤ r) (x : Fin 3 → ℝ) : euclidLen (r • x) = r * euclidLen x := by
  unfold euclidLen
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

private lemma abs_le_euclidLen (x : Fin 3 → ℝ) (i : Fin 3) : |x i| ≤ euclidLen x :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => x j ^ 2)
    (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

lemma volume_euclidLen_le : volume {x : Fin 3 → ℝ | euclidLen x ≤ 1} = ENNReal.ofReal (4 * π / 3) := by
  have h := MeasureTheory.volume_sum_rpow_le (ι := Fin 3) (p := 2) (by norm_num) 1
  simp_rw [← euclidLen_eq_rpow] at h
  rw [h]
  have g1 : Real.Gamma (1 / 2 + 1) = √π / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have g2 : Real.Gamma ((3 : ℕ) / 2 + 1) = 3 * √π / 4 := by
    rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), g1]; ring
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [g1, g2]
  congr 1
  have hs : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hs2 : √π ^ 2 = π := Real.sq_sqrt pi_pos.le
  field_simp
  nlinarith [hs2]

lemma volume_euclidLen_lt : volume {x : Fin 3 → ℝ | euclidLen x < 1} = ENNReal.ofReal (4 * π / 3) := by
  rw [← volume_euclidLen_le]
  have h1 := MeasureTheory.volume_sum_rpow_le (ι := Fin 3) (p := 2) (by norm_num) 1
  have h2 := MeasureTheory.volume_sum_rpow_lt (ι := Fin 3) (p := 2) (by norm_num) 1
  simp_rw [← euclidLen_eq_rpow] at h1 h2
  rw [h1, h2]

lemma volume_frontier_euclidLen :
    volume (frontier {x : Fin 3 → ℝ | euclidLen x ≤ 1}) = 0 := by
  refine measure_mono_null (frontier_le_subset_eq continuous_euclidLen continuous_const) ?_
  have hsub : {x : Fin 3 → ℝ | euclidLen x = 1} ⊆
      {x | euclidLen x ≤ 1} \ {x | euclidLen x < 1} := fun x hx => by
    simp only [Set.mem_ofPred_eq] at hx
    simp [hx]
  refine measure_mono_null hsub ?_
  have hlt : {x : Fin 3 → ℝ | euclidLen x < 1} ⊆ {x | euclidLen x ≤ 1} := fun x (hx : euclidLen x < 1) => show euclidLen x ≤ 1 from le_of_lt hx
  rw [measure_sdiff hlt
    (measurableSet_lt continuous_euclidLen.measurable measurable_const).nullMeasurableSet
    (by rw [volume_euclidLen_lt]; exact ENNReal.ofReal_ne_top), volume_euclidLen_le, volume_euclidLen_lt,
    tsub_self]

/-- The integer lattice `ℤ³ ⊂ ℝ³`. -/
abbrev intLattice : Submodule ℤ (Fin 3 → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))

lemma covolume_intLattice : ZLattice.covolume intLattice = 1 := by
  rw [ZLattice.covolume_eq_det intLattice ((Pi.basisFun ℝ (Fin 3)).restrictScalars ℤ)]
  have : Matrix.of ((↑) ∘ ((Pi.basisFun ℝ (Fin 3)).restrictScalars ℤ)) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [this, Matrix.det_one, abs_one]

private lemma mem_intLattice_iff (x : Fin 3 → ℝ) :
    x ∈ intLattice ↔ ∃ m : Fin 3 → ℤ, (fun i => (m i : ℝ)) = x := by
  rw [Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr, Set.mem_range, algebraMap_int_eq, eq_intCast]
  constructor
  · intro h
    choose m hm using h
    exact ⟨m, funext hm⟩
  · rintro ⟨m, rfl⟩ i
    exact ⟨m i, rfl⟩

lemma tendsto_card_euclidLen :
    Tendsto (fun c : ℝ => (Nat.card (({x | x ∈ (Set.univ : Set (Fin 3 → ℝ)) ∧ euclidLen x ^ 3 ≤ c}
      ∩ (intLattice : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))) : ℝ) / c) atTop (𝓝 (4 * π / 3)) := by
  have hset : {x | x ∈ (Set.univ : Set (Fin 3 → ℝ)) ∧ euclidLen x ^ 3 ≤ 1} = {x | euclidLen x ≤ 1} := by
    ext x
    simp [pow_le_one_iff_of_nonneg (euclidLen_nonneg x) (by norm_num : (3 : ℕ) ≠ 0)]
  have h := ZLattice.covolume.tendsto_card_le_div intLattice (X := Set.univ)
    (F := fun x => euclidLen x ^ 3) (fun _ _ _ _ => Set.mem_univ _)
    (fun x r hr => by simp only [Fintype.card_fin]; rw [euclidLen_smul hr, mul_pow])
    (by
      rw [hset]
      refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun x hx => ?_⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun i => (Real.norm_eq_abs _).le.trans ((abs_le_euclidLen x i).trans hx))
    (by rw [hset]; exact measurableSet_le continuous_euclidLen.measurable measurable_const)
    (by rw [hset]; exact volume_frontier_euclidLen)
  rw [hset, covolume_intLattice, div_one, measureReal_def, volume_euclidLen_le,
    ENNReal.toReal_ofReal (by positivity)] at h
  exact h

end FreeElectron

open FreeElectron

lemma planeWaveCount_eq {kF ℓ : ℝ} (hkF : 0 < kF) (hℓ : 0 < ℓ) :
    planeWaveCount ℓ kF = Nat.card (({x | x ∈ (Set.univ : Set (Fin 3 → ℝ)) ∧
      euclidLen x ^ 3 ≤ (kF / (2 * π) * ℓ) ^ 3} ∩ (intLattice : Set (Fin 3 → ℝ)) :
        Set (Fin 3 → ℝ))) := by
  set f : (Fin 3 → ℤ) → (Fin 3 → ℝ) := fun m i => (m i : ℝ) with hf
  have hinj : Function.Injective f := fun m m' h => funext fun i => by
    have := congrFun h i
    simpa [hf] using this
  have hb : 0 < 2 * π / ℓ := by positivity
  have hr : 0 ≤ kF / (2 * π) * ℓ := by positivity
  have key : ∀ m : Fin 3 → ℤ, (2 * π / ℓ) ^ 2 * ∑ i, ((m i : ℤ) : ℝ) ^ 2 ≤ kF ^ 2 ↔
      euclidLen (f m) ^ 3 ≤ (kF / (2 * π) * ℓ) ^ 3 := fun m => by
    rw [pow_le_pow_iff_left₀ (euclidLen_nonneg _) hr (by norm_num), euclidLen,
      Real.sqrt_le_left hr]
    have hk : kF ^ 2 = (2 * π / ℓ) ^ 2 * (kF / (2 * π) * ℓ) ^ 2 := by
      field_simp
    rw [hk, mul_le_mul_iff_right₀ (by positivity)]
  have hset : ({x | x ∈ (Set.univ : Set (Fin 3 → ℝ)) ∧
      euclidLen x ^ 3 ≤ (kF / (2 * π) * ℓ) ^ 3} ∩ (intLattice : Set (Fin 3 → ℝ))) =
      f '' {m | (2 * π / ℓ) ^ 2 * ∑ i, ((m i : ℤ) : ℝ) ^ 2 ≤ kF ^ 2} := by
    ext x
    constructor
    · rintro ⟨⟨-, hx⟩, hL⟩
      obtain ⟨m, rfl⟩ := (mem_intLattice_iff x).1 hL
      exact ⟨m, (key m).2 hx, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨Set.mem_univ _, (key m).1 hm⟩, (mem_intLattice_iff _).2 ⟨m, rfl⟩⟩
  rw [hset, Nat.card_image_of_injective hinj]
  rfl

/-- **BS-02.1 · Thermodynamic limit of the plane-wave count.** For a Fermi wavevector `k_F > 0`,
twice the number of Born–von Kármán wavevectors of a cube of side `ℓ` inside the Fermi sphere,
divided by the volume `ℓ³`, tends to `k_F³/(3π²)` as `ℓ → ∞`. -/
theorem tendsto_two_mul_planeWaveCount_div {kF : ℝ} (hkF : 0 < kF) :
    Tendsto (fun ℓ : ℝ => 2 * (planeWaveCount ℓ kF : ℝ) / ℓ ^ 3) atTop
      (𝓝 (kF ^ 3 / (3 * π ^ 2))) := by
  set a := kF / (2 * π) with ha
  have ha0 : 0 < a := by positivity
  have hc : Tendsto (fun ℓ : ℝ => (a * ℓ) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
      (tendsto_id.const_mul_atTop ha0)
  have h := (tendsto_card_euclidLen.comp hc).const_mul (2 * a ^ 3)
  have hlim : 2 * a ^ 3 * (4 * π / 3) = kF ^ 3 / (3 * π ^ 2) := by
    rw [ha]; have := pi_pos; field_simp; ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
  simp only [Function.comp]
  rw [planeWaveCount_eq hkF hℓ, ← ha]
  generalize (Nat.card (({x | x ∈ (Set.univ : Set (Fin 3 → ℝ)) ∧ euclidLen x ^ 3 ≤ (a * ℓ) ^ 3} ∩
    (intLattice : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))) : ℝ) = N
  field_simp

/-- **BS-02.2 · Electron number of a filled Fermi sphere.** Two spin states times `V/(2π)³` times
the volume `4π k_F³/3` of the Fermi sphere (Mathlib's ball volume) is `N = V k_F³/(3π²)`. -/
theorem two_mul_volume_fermiSphere {V kF : ℝ} (hkF : 0 ≤ kF) :
    2 * V / (2 * π) ^ 3 *
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) kF)).toReal =
      V * kF ^ 3 / (3 * π ^ 2) := by
  rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hkF, ENNReal.toReal_ofReal (by positivity)]
  have := pi_pos
  field_simp
  ring

/-- **BS-02.3 · Fermi wavevector from the density.** For `k_F ≥ 0` and `n ≥ 0`,
`n = k_F³/(3π²)` holds exactly when `k_F = (3π² n)^{1/3}`. -/
theorem density_eq_iff_fermiWavevector {n kF : ℝ} (hn : 0 ≤ n) (hkF : 0 ≤ kF) :
    n = kF ^ 3 / (3 * π ^ 2) ↔ kF = fermiWavevector n := by
  have hp : 0 < 3 * π ^ 2 := by positivity
  have cube : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / 3 : ℝ)) ^ 3 = y := fun y hy => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  constructor
  · rintro rfl
    rw [fermiWavevector, mul_div_cancel₀ _ hp.ne', ← Real.rpow_natCast,
      ← Real.rpow_mul hkF]
    norm_num
  · rintro rfl
    rw [fermiWavevector, cube _ (by positivity)]
    field_simp

private lemma stateCount_set {m hbar E : ℝ} (hm : 0 < m) (hhbar : 0 < hbar) (hE : 0 ≤ E) :
    {k : EuclideanSpace ℝ (Fin 3) | hbar ^ 2 * ‖k‖ ^ 2 / (2 * m) ≤ E} =
      Metric.closedBall 0 (√(2 * m * E) / hbar) := by
  ext k
  simp only [Set.mem_ofPred_eq, mem_closedBall_zero_iff]
  rw [div_le_iff₀ (by positivity), le_div_iff₀ hhbar, Real.le_sqrt (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **BS-02.4 · Fermi energy from the density.** With `k_F = (3π² n)^{1/3}`, the Fermi energy is
`ħ² k_F²/(2m) = (ħ²/(2m)) (3π² n)^{2/3}`. -/
theorem fermiEnergy_eq (m hbar : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    hbar ^ 2 * fermiWavevector n ^ 2 / (2 * m) =
      hbar ^ 2 / (2 * m) * (3 * π ^ 2 * n) ^ (2 / 3 : ℝ) := by
  rw [fermiWavevector, ← Real.rpow_natCast ((3 * π ^ 2 * n) ^ (1 / 3 : ℝ)) 2,
    ← Real.rpow_mul (by positivity)]
  norm_num
  ring

/-- **BS-02.5 · Integrated density of states.** For `E ≥ 0` the number of one-electron states
(spin included) with energy at most `E` is `(V/(3π²)) (2mE/ħ²)^{3/2}`. -/
theorem stateCount_eq (V : ℝ) {m hbar E : ℝ} (hm : 0 < m) (hhbar : 0 < hbar) (hE : 0 ≤ E) :
    stateCount V m hbar E = V / (3 * π ^ 2) * (2 * m * E / hbar ^ 2) ^ (3 / 2 : ℝ) := by
  rw [stateCount, stateCount_set hm hhbar hE, two_mul_volume_fermiSphere (by positivity)]
  have hx : 0 ≤ 2 * m * E / hbar ^ 2 := by positivity
  have hR : √(2 * m * E) / hbar = √(2 * m * E / hbar ^ 2) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hhbar.le]
  rw [Stoodfast.Physics.StatMech.FermiGas.rpow_three_halves hx, hR,
    show √(2 * m * E / hbar ^ 2) ^ 3 = √(2 * m * E / hbar ^ 2) ^ 2 * √(2 * m * E / hbar ^ 2) by
      ring, Real.sq_sqrt hx]
  ring

/-- **BS-02.6 · Density of states.** For `E > 0` the derivative in `E` of the state count is
`g(E) = V (2m/ħ²)^{3/2} √E/(2π²)`. -/
theorem hasDerivAt_stateCount (V : ℝ) {m hbar E : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hE : 0 < E) :
    HasDerivAt (stateCount V m hbar) (densityOfStates V m hbar E) E := by
  set c := (2 * m / hbar ^ 2) ^ (3 / 2 : ℝ) with hc
  have heq : (fun x => V / (3 * π ^ 2) * c * x ^ (3 / 2 : ℝ)) =ᶠ[𝓝 E] stateCount V m hbar := by
    filter_upwards [Ioi_mem_nhds hE] with x (hx : 0 < x)
    rw [stateCount_eq V hm hhbar hx.le, hc,
      show 2 * m * x / hbar ^ 2 = 2 * m / hbar ^ 2 * x by ring,
      Real.mul_rpow (by positivity) hx.le]
    ring
  have hd := ((Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hE.ne')).const_mul
    (V / (3 * π ^ 2) * c))
  refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [densityOfStates, Stoodfast.Physics.StatMech.FermiGas.dosPrefactor, ← hc,
    Real.sqrt_eq_rpow]
  have := pi_pos
  norm_num
  field_simp

/-- **BS-02.7 · The density of states integrates to the electron number.** With
`E_F = ħ² k_F²/(2m)`, `∫₀^{E_F} g(E) dE = V k_F³/(3π²) = N`. -/
theorem integral_densityOfStates_fermiEnergy (V : ℝ) {m hbar kF : ℝ} (hm : 0 < m)
    (hhbar : 0 < hbar) (hkF : 0 ≤ kF) :
    ∫ E in (0 : ℝ)..(hbar ^ 2 * kF ^ 2 / (2 * m)), densityOfStates V m hbar E =
      V * kF ^ 3 / (3 * π ^ 2) := by
  simp only [densityOfStates, Real.sqrt_eq_rpow]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    Stoodfast.Physics.StatMech.FermiGas.dosPrefactor]
  have hEF : 0 ≤ hbar ^ 2 * kF ^ 2 / (2 * m) := by positivity
  rw [Real.zero_rpow (by norm_num), sub_zero]
  have key : (2 * m / hbar ^ 2) ^ (3 / 2 : ℝ) * (hbar ^ 2 * kF ^ 2 / (2 * m)) ^ (1 / 2 + 1 : ℝ) =
      kF ^ 3 := by
    rw [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num, ← Real.mul_rpow (by positivity) hEF,
      show 2 * m / hbar ^ 2 * (hbar ^ 2 * kF ^ 2 / (2 * m)) = kF ^ 2 by field_simp,
      ← Real.rpow_natCast kF 2, ← Real.rpow_mul hkF]
    norm_num
  have := pi_pos
  calc V * ((2 * m / hbar ^ 2) ^ (3 / 2 : ℝ) / (2 * π ^ 2)) *
        ((hbar ^ 2 * kF ^ 2 / (2 * m)) ^ (1 / 2 + 1 : ℝ) / (1 / 2 + 1))
      = V * ((2 * m / hbar ^ 2) ^ (3 / 2 : ℝ) *
          (hbar ^ 2 * kF ^ 2 / (2 * m)) ^ (1 / 2 + 1 : ℝ)) / (3 * π ^ 2) := by
        field_simp; ring
    _ = V * kF ^ 3 / (3 * π ^ 2) := by rw [key]

end Coelestis.SolidElectronic
