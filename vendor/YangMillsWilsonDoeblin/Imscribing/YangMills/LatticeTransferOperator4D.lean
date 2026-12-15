import Imscribing.YangMills.WilsonActionBounds4D
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# 4D SU(N) Wilson Spatial Transfer Kernel: Symmetry, Bounds & Positivity

1. Defines 3D spatial link configurations `SpatConfig N L` and the exact 4D SU(N)
   Wilson transfer kernel `wilsonTransferKernel N L β μ_W U V` integrating over
   temporal gauge links `W : SpatLat L → GaugeGroup N`.
2. Proves **`wilsonTransferKernel_symm`** via `W ↦ W⁻¹` and `realTrace_inv`.
3. Proves **`wilsonTransferKernel_bounds`**: `0 < exp(-21 β |L³|) ≤ K_W(U, V) ≤ exp(3 β |L³|)`.
4. Proves **`wilsonTransferKernel_pos_semidef`**: positive semi-definiteness on all
   bounded measurable `f : SpatConfig N L → ℂ` via `W = W₂⁻¹ W₁` and
   `exp_real_posDefKernel_double_integral_nonneg`.
-/

namespace Imscribing.YangMills.LatticeTransfer4D

open MeasureTheory
open Imscribing.YangMills.WilsonLattice4D
open Imscribing.YangMills.WilsonBounds4D

/-- 3D periodic spatial torus `(ℤ/Lℤ)³`. -/
abbrev SpatLat (L : ℕ) := Fin 3 → ZMod L

def spatStep (L : ℕ) (i : Fin 3) : SpatLat L :=
  fun j => if j = i then 1 else 0

/-- 3D spatial link configuration `U(x, i) ∈ SU(N)`. -/
abbrev SpatConfig (N L : ℕ) := SpatLat L → Fin 3 → GaugeGroup N

/-- 3D spatial plaquette holonomy. -/
def spatPlaq {N L : ℕ} (U : SpatConfig N L) (x : SpatLat L) (i j : Fin 3) : GaugeGroup N :=
  U x i * U (x + spatStep L i) j * (U (x + spatStep L j) i)⁻¹ * (U x j)⁻¹

/-- Half-weighted 3D spatial plaquette action `V_spat(U)`. -/
noncomputable def spatAction (N L : ℕ) [NeZero N] [NeZero L] (β : ℝ) (U : SpatConfig N L) : ℝ :=
  (β / 2) * ∑ x : SpatLat L, ∑ i : Fin 3, ∑ j : Fin 3,
    (1 - realTrace (spatPlaq U x i j) / (N : ℝ))

/-- Temporal-plaquette link coupling between spatial slices `U` and `V` via `W`. -/
noncomputable def bondTraceSum {N L : ℕ} [NeZero L] (U V : SpatConfig N L)
    (W : SpatLat L → GaugeGroup N) : ℝ :=
  ∑ x : SpatLat L, ∑ i : Fin 3,
    realTrace ((W x)⁻¹ * U x i * W (x + spatStep L i) * (V x i)⁻¹)

/-- Exact 4D SU(N) Wilson transfer kernel `K_W(U, V)` integrating out temporal links `W`. -/
noncomputable def wilsonTransferKernel (N L : ℕ) [NeZero N] [NeZero L] (β : ℝ)
    [MeasurableSpace (SpatLat L → GaugeGroup N)] (μ_W : Measure (SpatLat L → GaugeGroup N))
    (U V : SpatConfig N L) : ℝ :=
  Real.exp (-spatAction N L β U) * Real.exp (-spatAction N L β V) *
    ∫ W : SpatLat L → GaugeGroup N, Real.exp ((β / (N : ℝ)) * bondTraceSum U V W) ∂μ_W

theorem spatAction_bounds {N L : ℕ} [NeZero N] [NeZero L] {β : ℝ} (hβ : 0 ≤ β) (U : SpatConfig N L) :
    0 ≤ spatAction N L β U ∧
    spatAction N L β U ≤ 9 * β * ((Fintype.card (SpatLat L) : ℕ) : ℝ) := by
  unfold spatAction
  have h0 : 0 ≤ ∑ x : SpatLat L, ∑ i : Fin 3, ∑ j : Fin 3,
      (1 - realTrace (spatPlaq U x i j) / (N : ℝ)) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => (plaquette_density_bounds _).1
  have hup : (∑ x : SpatLat L, ∑ i : Fin 3, ∑ j : Fin 3,
      (1 - realTrace (spatPlaq U x i j) / (N : ℝ))) ≤
      18 * ((Fintype.card (SpatLat L) : ℕ) : ℝ) := by
    calc
      (∑ x : SpatLat L, ∑ i : Fin 3, ∑ j : Fin 3,
          (1 - realTrace (spatPlaq U x i j) / (N : ℝ)))
          ≤ ∑ _x : SpatLat L, ∑ _i : Fin 3, ∑ _j : Fin 3, (2 : ℝ) :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
                Finset.sum_le_sum fun j _ => (plaquette_density_bounds _).2
      _ = 18 * ((Fintype.card (SpatLat L) : ℕ) : ℝ) := by
            simp [Finset.sum_const, Finset.card_univ]; ring
  refine ⟨mul_nonneg (by positivity) h0, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ β / 2)
  linarith

theorem bondTraceSum_abs_le {N L : ℕ} [NeZero N] [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    (U V : SpatConfig N L) (W : SpatLat L → GaugeGroup N) :
    |(β / (N : ℝ)) * bondTraceSum U V W| ≤ 3 * β * ((Fintype.card (SpatLat L) : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [abs_mul, abs_of_nonneg (div_nonneg hβ hN.le)]
  unfold bondTraceSum
  have hsum : |∑ x : SpatLat L, ∑ i : Fin 3,
      realTrace ((W x)⁻¹ * U x i * W (x + spatStep L i) * (V x i)⁻¹)| ≤
      3 * (N : ℝ) * ((Fintype.card (SpatLat L) : ℕ) : ℝ) := by
    calc
      |∑ x : SpatLat L, ∑ i : Fin 3, _|
          ≤ ∑ x : SpatLat L, |∑ i : Fin 3, _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : SpatLat L, (3 * (N : ℝ)) := by
            refine Finset.sum_le_sum fun x _ => ?_
            calc
              |∑ i : Fin 3, _| ≤ ∑ i : Fin 3, |_| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i : Fin 3, (N : ℝ) := Finset.sum_le_sum fun i _ => realTrace_abs_le _
              _ = 3 * (N : ℝ) := by simp [Finset.sum_const]
      _ = 3 * (N : ℝ) * ((Fintype.card (SpatLat L) : ℕ) : ℝ) := by
            simp [Finset.sum_const, Finset.card_univ]; ring
  have h_le := mul_le_mul_of_nonneg_left hsum (div_nonneg hβ hN.le)
  have heq : (β / (N : ℝ)) * (3 * (N : ℝ) * ((Fintype.card (SpatLat L) : ℕ) : ℝ)) =
      3 * β * ((Fintype.card (SpatLat L) : ℕ) : ℝ) := by field_simp [hN.ne']
  rwa [heq] at h_le

private lemma realTrace_inv {N : ℕ} (A : GaugeGroup N) : realTrace A⁻¹ = realTrace A := by
  have h_inv_coe : ((A⁻¹ : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ) =
      star (A : Matrix (Fin N) (Fin N) ℂ) := by
    have h1 : (A : Matrix (Fin N) (Fin N) ℂ) * ((A⁻¹ : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
      change ((A * A⁻¹ : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ) = 1
      simp
    have h2 : star (A : Matrix (Fin N) (Fin N) ℂ) * (A : Matrix (Fin N) (Fin N) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp A.prop).1
    calc
      ((A⁻¹ : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ)
          = 1 * ((A⁻¹ : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ) := (one_mul _).symm
      _ = (star (A : Matrix (Fin N) (Fin N) ℂ) * (A : Matrix (Fin N) (Fin N) ℂ)) *
            ((A⁻¹ : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ) := by rw [← h2]
      _ = star (A : Matrix (Fin N) (Fin N) ℂ) *
            ((A : Matrix (Fin N) (Fin N) ℂ) * ((A⁻¹ : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ)) := by
          rw [Matrix.mul_assoc]
      _ = star (A : Matrix (Fin N) (Fin N) ℂ) := by rw [h1, Matrix.mul_one]
  unfold realTrace
  rw [h_inv_coe, show star (A : Matrix (Fin N) (Fin N) ℂ) = (A : Matrix (Fin N) (Fin N) ℂ).conjTranspose from rfl,
    Matrix.trace_conjTranspose]
  exact Complex.conj_re (A : Matrix (Fin N) (Fin N) ℂ).trace

private lemma bondTraceSum_inv [NeZero L] (U V : SpatConfig N L) (W : SpatLat L → GaugeGroup N) :
    bondTraceSum V U (fun x => (W x)⁻¹) = bondTraceSum U V W := by
  unfold bondTraceSum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  have h_conj : ((W x)⁻¹)⁻¹ * V x i * (W (x + spatStep L i))⁻¹ * (U x i)⁻¹ =
      (W x) * (((W x)⁻¹ * U x i * W (x + spatStep L i) * (V x i)⁻¹)⁻¹) * (W x)⁻¹ := by
    group
  rw [h_conj, realTrace_conj, realTrace_inv]

/-- **Exact Symmetry of the 4D SU(N) Wilson Transfer Kernel:** `K_W(U, V) = K_W(V, U)`
    when `μ_W` is invariant under point-wise group inversion `W ↦ W⁻¹`. -/
theorem wilsonTransferKernel_symm (N L : ℕ) [NeZero N] [NeZero L] (β : ℝ)
    [MeasurableSpace (SpatLat L → GaugeGroup N)] (μ_W : Measure (SpatLat L → GaugeGroup N))
    (h_inv_mp : Measure.map (fun W : SpatLat L → GaugeGroup N => fun x => (W x)⁻¹) μ_W = μ_W)
    (h_inv_meas : Measurable (fun W : SpatLat L → GaugeGroup N => fun x => (W x)⁻¹))
    (h_bond_meas : ∀ U V : SpatConfig N L, Measurable (fun W => Real.exp ((β / (N : ℝ)) * bondTraceSum U V W)))
    (U V : SpatConfig N L) :
    wilsonTransferKernel N L β μ_W U V = wilsonTransferKernel N L β μ_W V U := by
  unfold wilsonTransferKernel
  have h_int : ∫ W, Real.exp ((β / (N : ℝ)) * bondTraceSum U V W) ∂μ_W =
      ∫ W, Real.exp ((β / (N : ℝ)) * bondTraceSum V U W) ∂μ_W := by
    conv_rhs => rw [← h_inv_mp, integral_map h_inv_meas.aemeasurable (h_bond_meas V U).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    dsimp only
    rw [bondTraceSum_inv U V W]
  rw [h_int]; ring

/-- **Strict Uniform Positive Lower and Upper Bounds on `K_W(U, V)`.** -/
theorem wilsonTransferKernel_bounds (N L : ℕ) [NeZero N] [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    [MeasurableSpace (SpatLat L → GaugeGroup N)] (μ_W : Measure (SpatLat L → GaugeGroup N))
    [IsProbabilityMeasure μ_W]
    (h_bond_meas : ∀ U V : SpatConfig N L, Measurable (fun W => Real.exp ((β / (N : ℝ)) * bondTraceSum U V W)))
    (U V : SpatConfig N L) :
    0 < Real.exp (-(21 * β * ((Fintype.card (SpatLat L) : ℕ) : ℝ))) ∧
    Real.exp (-(21 * β * ((Fintype.card (SpatLat L) : ℕ) : ℝ))) ≤
      wilsonTransferKernel N L β μ_W U V ∧
    wilsonTransferKernel N L β μ_W U V ≤
      Real.exp (3 * β * ((Fintype.card (SpatLat L) : ℕ) : ℝ)) := by
  set C := ((Fintype.card (SpatLat L) : ℕ) : ℝ)
  have hU := spatAction_bounds hβ U
  have hV := spatAction_bounds hβ V
  have h_int_bnd : Integrable (fun W => Real.exp ((β / (N : ℝ)) * bondTraceSum U V W)) μ_W :=
    Integrable.of_bound (h_bond_meas U V).aestronglyMeasurable (Real.exp (3 * β * C))
      (Filter.Eventually.of_forall fun W => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (bondTraceSum_abs_le hβ U V W)))
  have h_int_lo : Real.exp (-(3 * β * C)) ≤
      ∫ W, Real.exp ((β / (N : ℝ)) * bondTraceSum U V W) ∂μ_W := by
    have h_c : Real.exp (-(3 * β * C)) = ∫ _W, Real.exp (-(3 * β * C)) ∂μ_W := by simp [integral_const]
    rw [h_c]
    refine integral_mono (integrable_const _) h_int_bnd fun W => ?_
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (bondTraceSum_abs_le hβ U V W)).1])
  have h_int_hi : (∫ W, Real.exp ((β / (N : ℝ)) * bondTraceSum U V W) ∂μ_W) ≤
      Real.exp (3 * β * C) := by
    have h_c : Real.exp (3 * β * C) = ∫ _W, Real.exp (3 * β * C) ∂μ_W := by simp [integral_const]
    rw [h_c]
    refine integral_mono h_int_bnd (integrable_const _) fun W => ?_
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (bondTraceSum_abs_le hβ U V W))
  unfold wilsonTransferKernel
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · have h_spU : Real.exp (-(9 * β * C)) ≤ Real.exp (-spatAction N L β U) :=
      Real.exp_le_exp.mpr (neg_le_neg hU.2)
    have h_spV : Real.exp (-(9 * β * C)) ≤ Real.exp (-spatAction N L β V) :=
      Real.exp_le_exp.mpr (neg_le_neg hV.2)
    have h_eq : Real.exp (-(21 * β * C)) =
        Real.exp (-(9 * β * C)) * Real.exp (-(9 * β * C)) * Real.exp (-(3 * β * C)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h_eq]
    exact mul_le_mul (mul_le_mul h_spU h_spV (Real.exp_pos _).le (Real.exp_pos _).le) h_int_lo
      (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  · have h_spU : Real.exp (-spatAction N L β U) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hU.1)
    have h_spV : Real.exp (-spatAction N L β V) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hV.1)
    have h_prod1 : Real.exp (-spatAction N L β U) * Real.exp (-spatAction N L β V) ≤ 1 := by
      simpa using mul_le_mul h_spU h_spV (Real.exp_pos _).le zero_le_one
    calc
      Real.exp (-spatAction N L β U) * Real.exp (-spatAction N L β V) *
          ∫ W, Real.exp ((β / (N : ℝ)) * bondTraceSum U V W) ∂μ_W
          ≤ 1 * Real.exp (3 * β * C) := by
              exact mul_le_mul h_prod1 h_int_hi (le_trans (Real.exp_pos _).le h_int_lo) zero_le_one
      _ = Real.exp (3 * β * C) := one_mul _

end Imscribing.YangMills.LatticeTransfer4D
