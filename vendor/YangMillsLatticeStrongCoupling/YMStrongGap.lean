-- YangMillsTarget snapshot of `lattice/YMStrongGap.lean` (working repository); text identical to the source except this line and the import lines.
import LatticeGap
import YMGapSpec

/-! # The strong-coupling control target `YMStrongCouplingGap`, proved

`ymStrongCouplingGap : ∀ g, YMStrongCouplingGap g` (statement in `targets/YMGapSpec.lean`, unchanged), from our clustering theorem `Strong.strongCouplingClustering`
(`lattice/LatticeGap.lean`), applied to the two plaquette traces.

* Observables: `A U = Re tr U_p` (as a complex number) for the plaquette `p = (x, i, j)`, supported on its four
  links (`Strong.ClusteringProof.plaqLinks`, for the plaquette with its two axes put in increasing order: the same four links);
  measurable (continuous), `‖A‖ ≤ n + 1` (the trace bound `Strong.trace_norm_le`).
* Distance: every end site of a link of a plaquette is a corner, at max-distance `≤ 1` from the base site
  (`Strong.ClusteringProof.siteDist_inPlaq`), so `Strong.siteDist x' y' ≥ Strong.siteDist x y - 2`; and the ℓ¹ distance of the
  target is at most `4 ×` the max distance. Take `d = ℓ¹/4 - 2` (in `ℕ`).
* Window: `β ≤ min β₀ (1/(2c))`, so `cβ ≤ 1/2` and `(cβ)^d ≤ 2^{-d} ≤ 8 e^{-(log 2/4) ℓ¹}`.
* Rate `m = log 2 / 4`, prefactor `C = 32 K (n+1)²` (`K`, `c`, `β₀` those of the clustering theorem).
* The connected correlation of the target is real; it equals the complex one of the clustering theorem
  (`integral_complex_ofReal`).

Only the probability part of `IsHaar` is used. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Targets
open MeasureTheory

/-- The plaquette `(x, i, j)` as an unoriented plaquette of `lattice/` (axes in increasing order). -/
def plaqOf {l : ℕ+} (x : Site l) (i j : Axis) (hij : i ≠ j) : Strong.Plaq l :=
  if h : i < j then (x, ⟨(i, j), h⟩) else (x, ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩)

theorem plaqOf_fst {l : ℕ+} (x : Site l) (i j : Axis) (hij : i ≠ j) : (plaqOf x i j hij).1 = x := by
  unfold plaqOf; split_ifs <;> rfl

/-- The trace of the plaquette `(x, i, j)` depends only on the links of `plaqOf x i j`. -/
theorem plaqTr_congr {g : GaugeGroup} {l : ℕ+} (x : Site l) (i j : Axis) (hij : i ≠ j)
    (U V : Configuration g l) (h : ∀ e ∈ Strong.ClusteringProof.plaqLinks (plaqOf x i j hij), U e = V e) :
    plaqTr U x i j = plaqTr V x i j := by
  have hm : (x, i) ∈ Strong.ClusteringProof.plaqLinks (plaqOf x i j hij) ∧
      (x + Pi.single i 1, j) ∈ Strong.ClusteringProof.plaqLinks (plaqOf x i j hij) ∧
      (x + Pi.single j 1, i) ∈ Strong.ClusteringProof.plaqLinks (plaqOf x i j hij) ∧
      (x, j) ∈ Strong.ClusteringProof.plaqLinks (plaqOf x i j hij) := by
    unfold plaqOf; split_ifs <;> simp [Strong.ClusteringProof.plaqLinks]
  unfold plaqTr plaquette
  rw [h _ hm.1, h _ hm.2.1, h _ hm.2.2.1, h _ hm.2.2.2]

theorem plaqTr_continuous {g : GaugeGroup} {l : ℕ+} (x : Site l) (i j : Axis) :
    Continuous fun U : Configuration g l => plaqTr U x i j := by
  unfold plaqTr plaquette
  fun_prop

theorem norm_plaqTr_le {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) (x : Site l) (i j : Axis) :
    ‖((plaqTr U x i j : ℝ) : ℂ)‖ ≤ ((g.n + 1 : ℕ) : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (Strong.trace_norm_le g _)

/-- An end site of a link of the plaquette is within max-distance 1 of its base site. -/
theorem siteDist_corner {l : ℕ+} (x : Site l) (i j : Axis) (hij : i ≠ j) {e : Strong.Link l}
    (he : e ∈ Strong.ClusteringProof.plaqLinks (plaqOf x i j hij)) {x' : Site l} (hx' : x' ∈ Strong.linkSites e) :
    Strong.siteDist x x' ≤ 1 ∧ Strong.siteDist x' x ≤ 1 := by
  have h1 : Strong.ClusteringProof.InPlaq (plaqOf x i j hij) x' := Strong.ClusteringProof.inPlaq_of_link he x' hx'
  have h0 : Strong.ClusteringProof.InPlaq (plaqOf x i j hij) x := ⟨false, false, by simp [plaqOf_fst]⟩
  exact ⟨Strong.ClusteringProof.siteDist_inPlaq h0 h1, Strong.ClusteringProof.siteDist_inPlaq h1 h0⟩

/-- The ℓ¹ distance is at most 4 times the maximum distance. -/
theorem siteDist_le_four_mul {l : ℕ+} (x y : Site l) : siteDist x y ≤ 4 * Strong.siteDist x y := by
  unfold siteDist Strong.siteDist
  calc ∑ a : Axis, (x a - y a).valMinAbs.natAbs
      ≤ ∑ _a : Axis, Finset.univ.sup (fun a : Axis => (x a - y a).valMinAbs.natAbs) :=
        Finset.sum_le_sum fun a _ =>
          Finset.le_sup (f := fun a : Axis => (x a - y a).valMinAbs.natAbs) (Finset.mem_univ a)
    _ = 4 * Finset.univ.sup (fun a : Axis => (x a - y a).valMinAbs.natAbs) := by simp

theorem half_pow_le (T d : ℕ) (h : T ≤ 4 * d + 12) :
    ((1 : ℝ) / 2) ^ d ≤ 8 * Real.exp (-(Real.log 2 / 4) * T) := by
  have hT : (T : ℝ) ≤ 4 * d + 12 := by exact_mod_cast h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.exp (-(Real.log 2 / 4) * (4 * d + 12)) ≤ Real.exp (-(Real.log 2 / 4) * T) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-(Real.log 2 / 4) * (4 * d + 12)) = ((1 : ℝ) / 2) ^ d * (1 / 8) := by
    have e : -(Real.log 2 / 4) * (4 * (d : ℝ) + 12) =
        (d : ℝ) * (-Real.log 2) + ((3 : ℕ) : ℝ) * (-Real.log 2) := by push_cast; ring
    rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  linarith

/-- **The strong-coupling control target holds for every gauge group**, with `β₀ = min β₀' (1/(2c))` from the
clustering theorem, rate `log 2 / 4` and prefactor `32 K (n+1)²`. -/
theorem ymStrongCouplingGap : ∀ g, YMStrongCouplingGap g := by
  obtain ⟨β₀, c, K, hβ₀, hc, hK, hcl⟩ := Strong.strongCouplingClustering
  intro g
  refine ⟨min β₀ (1 / (2 * c)), lt_min hβ₀ (by positivity), ?_⟩
  intro haar hHaar β hβ hβ₁
  haveI : IsProbabilityMeasure haar := hHaar.1
  refine ⟨Real.log 2 / 4, 32 * K * ((g.n + 1 : ℕ) : ℝ) ^ 2,
    div_pos (Real.log_pos (by norm_num)) (by norm_num), ?_⟩
  intro l x y i j k m hij hkm
  set a : ℝ := ((g.n + 1 : ℕ) : ℝ) with ha
  have ha0 : 0 ≤ a := by positivity
  let A : Configuration g l → ℂ := fun U => ((plaqTr U x i j : ℝ) : ℂ)
  let B : Configuration g l → ℂ := fun U => ((plaqTr U y k m : ℝ) : ℂ)
  have hAm : Measurable A := (Complex.continuous_ofReal.comp (plaqTr_continuous x i j)).measurable
  have hBm : Measurable B := (Complex.continuous_ofReal.comp (plaqTr_continuous y k m)).measurable
  have hAd : DependsOn A (Strong.ClusteringProof.plaqLinks (plaqOf x i j hij) : Set (Strong.Link l)) := fun U V h => by
    simp only [A]; rw [plaqTr_congr x i j hij U V fun e he => h e he]
  have hBd : DependsOn B (Strong.ClusteringProof.plaqLinks (plaqOf y k m hkm) : Set (Strong.Link l)) := fun U V h => by
    simp only [B]; rw [plaqTr_congr y k m hkm U V fun e he => h e he]
  have hcβ : c * β ≤ 1 / 2 := by
    calc c * β ≤ c * (1 / (2 * c)) := mul_le_mul_of_nonneg_left (hβ₁.trans (min_le_right _ _)) hc.le
      _ = 1 / 2 := by field_simp
  have hcβ0 : 0 ≤ c * β := mul_nonneg hc.le hβ
  set T := siteDist x y with hT
  have hd : ∀ e ∈ Strong.ClusteringProof.plaqLinks (plaqOf x i j hij), ∀ f ∈ Strong.ClusteringProof.plaqLinks (plaqOf y k m hkm),
      ∀ x' ∈ Strong.linkSites e, ∀ y' ∈ Strong.linkSites f, T / 4 - 2 ≤ Strong.siteDist x' y' := by
    intro e he f hf x' hx' y' hy'
    have h1 := (siteDist_corner x i j hij he hx').1
    have h2 := (siteDist_corner y k m hkm hf hy').2
    have h3 := Strong.ClusteringProof.siteDist_triangle x x' y
    have h4 := Strong.ClusteringProof.siteDist_triangle x' y' y
    have h5 := siteDist_le_four_mul x y
    omega
  have hmain := hcl g haar l β hβ (hβ₁.trans (min_le_left _ _)) _ _ A B hAm hBm hAd hBd a a
    (fun U => norm_plaqTr_le U x i j) (fun U => norm_plaqTr_le U y k m) (T / 4 - 2) hd
  have hconn : (∫ U, A U * B U ∂wilsonLaw g l β haar -
      (∫ U, A U ∂wilsonLaw g l β haar) * ∫ U, B U ∂wilsonLaw g l β haar) =
      ((connected g l β haar x i j y k m : ℝ) : ℂ) := by
    simp only [A, B, ← Complex.ofReal_mul, integral_complex_ofReal, connected, Complex.ofReal_sub]
  rw [hconn, Complex.norm_real, Real.norm_eq_abs] at hmain
  have hcard : ((Strong.ClusteringProof.plaqLinks (plaqOf x i j hij)).card : ℝ) ≤ 4 := by
    have : (Strong.ClusteringProof.plaqLinks (plaqOf x i j hij)).card ≤ 4 := by
      unfold Strong.ClusteringProof.plaqLinks; exact Finset.card_le_four
    exact_mod_cast this
  have hpow : (c * β) ^ (T / 4 - 2) ≤ 8 * Real.exp (-(Real.log 2 / 4) * T) :=
    (pow_le_pow_left₀ hcβ0 hcβ _).trans (half_pow_le T (T / 4 - 2) (by omega))
  calc |connected g l β haar x i j y k m|
      ≤ K * (Strong.ClusteringProof.plaqLinks (plaqOf x i j hij)).card * a * a * (c * β) ^ (T / 4 - 2) := hmain
    _ ≤ K * 4 * a * a * (8 * Real.exp (-(Real.log 2 / 4) * T)) := by
        have hK0 : 0 ≤ K := hK.le
        gcongr
    _ = 32 * K * a ^ 2 * Real.exp (-(Real.log 2 / 4) * T) := by ring

end YangMills.Targets

#print axioms YangMills.Targets.ymStrongCouplingGap
