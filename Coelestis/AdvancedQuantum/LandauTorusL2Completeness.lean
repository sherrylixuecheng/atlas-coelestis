import Coelestis.AdvancedQuantum.LandauTorusRegularity
import Coelestis.AdvancedQuantum.LandauTorusUnfoldedBasis
import CoelestisShared.AdvancedQuantum.LandauPlanarModes
import Mathlib.Analysis.Fourier.AddCircle

/-!
# QA-19 · The Landau levels are complete on the magnetic torus (continuous functions)

**Theory.** On the rectangular magnetic torus `Lx × Ly` in the Landau gauge with integer flux
`e B Lx Ly = 2π ħ N`, the torus states of all Landau levels together are complete:
`landau_torus_levels_complete` — a continuous magnetic-periodic function `f` on `ℝ²`
(`T_(Lx,0) f = f`, `T_(0,Ly) f = f`) whose cell pairing `∫_{(0,Lx]×(0,Ly]} conj ψ · f` with every
state `ψ` of every level space `landauCovariantLevelSpace 0 m e B {(Lx, 0), (0, Ly)} 1 n` vanishes
is identically zero.

**Setting and assumptions.** QA-37/QA-46 conventions: charge `e > 0`, mass `m > 0`, field `B > 0`,
Landau gauge `α = 0`, `Lx, Ly > 0`, integer flux `N`; level states are `C^∞` (round 1's spaces,
each of dimension `N`, QA-19.44). The tested function `f` is only assumed continuous.

**Proof sketch** (flux-residue gluing). Write `c_k(x) = ∫₀^Ly e^{-i k_y t} g(x,t) dt`,
`k_y = 2πk/Ly`, for the `y`-Fourier coefficients. (1) Parseval on the circle, polarized, gives
`Σ_k conj c_k[ψ](x) c_k[f](x) = Ly ∫₀^Ly conj ψ f dt` for each `x`. (2) The flux condition shifts
labels, `c_{s−jN}(x) = c_s(x + j Lx)`, so the chain `s + N ℤ` glues the cell slices of `c_s` to one
function on `ℝ`; with QA-52.7 (residue unfolding of the norm) and Parseval its `L²(ℝ)` norm is at
most the `L²(cell)` norm, so every `c_s` of a continuous magnetic-periodic function is in `L²(ℝ)`.
(3) For a level-`n` state the coefficient `c_k` solves Weber's equation `c'' = Q_k c` (round 2),
as does the translated cyclotron Hermite function `h_n(x − x_k)`, `x_k = ħ k_y/(eB)` (Physlib's
oscillator ODE); both pairs are in `L²`, so their constant Wronskian is integrable on `ℝ`, hence
zero, and `c_k = c_k(x₁)/h_n(x₀) · h_n(· − x_k)`. (4) The evaluation map
`ψ ↦ (c_s[ψ](x₀ + x_s))_{s<N}` is injective on the `N`-dimensional level space (round 2's residue
reduction and Fourier uniqueness), hence onto: for each `r < N` there is a level state with
`c_r = h_n(· − x_r)` and no coefficients off `r + N ℤ`. (5) Summing (1) over that chain and
unfolding the cell integral gives `Ly ⟨ψ, f⟩_cell = ∫_ℝ conj h_n(x − x_r) c_r[f](x) dx`, so the
translate `c_r[f](· + x_r)` is orthogonal to every Hermite function and vanishes by Physlib's
Hermite completeness (QA-52.6's ingredient, with Plancherel from `LandauPlanarModes`). (6) All
coefficients then vanish (residue reduction) and `f = 0` (Fourier uniqueness on each slice).

**Not covered.** `L²` statements proper: the closure of the continuous magnetic-periodic functions
in `L²(cell)` (density of continuous functions is not formalized here), the torus Hamiltonian as a
self-adjoint operator, its spectral projections and the resolution of the identity. Other gauges,
lattices and multipliers.

Catalogue: QA-19.
-/

set_option autoImplicit false

open Complex Constants MeasureTheory Set Filter
open scoped ContDiff Topology Real Interval ComplexConjugate ENNReal InnerProductSpace

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension


/-! ## One-period Fourier analysis -/

private lemma lc_memLp {Ly : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioc 0 Ly)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Ly)).exists_bound_of_continuousOn
    hg.continuousOn
  have : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) Ly)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun t ht => hC t (Ioc_subset_Icc_self ht)

private lemma lc_fourier_eq {Ly : ℝ} (hLy : 0 < Ly) (g : ℝ → ℂ) (k : ℤ) :
    ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * g t = (Ly : ℂ) * AddCircle.fourierCoeffOn hLy g k := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  have hint : ∫ t in (0:ℝ)..Ly, AddCircle.fourier (-k) (t : AddCircle (Ly - 0)) • g t =
      ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * g t := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [smul_eq_mul]
    congr 1
    rw [AddCircle.fourier_coe_apply, ltdWave, ltdFreq]
    congr 1
    push_cast
    rw [sub_zero]
    have hLy' : (Ly : ℂ) ≠ 0 := ofReal_ne_zero.2 hLy.ne'
    field_simp
  rw [hint, Complex.real_smul, sub_zero, ← mul_assoc, ← ofReal_mul,
    mul_one_div_cancel hLy.ne', ofReal_one, one_mul]


section Hermite

variable (Q : HarmonicOscillator)

private lemma lc_eig_deriv_diff (n : ℕ) (x : ℝ) :
    DifferentiableAt ℝ (deriv (Q.eigenfunction n)) x := by
  cases n with
  | zero =>
    rw [HarmonicOscillator.deriv_eigenfunction_zero]
    exact (Complex.differentiableAt_ofReal.const_smul _).mul (Q.eigenfunction_differentiableAt x 0)
  | succ n =>
    rw [HarmonicOscillator.deriv_eigenfunction_succ]
    fun_prop

private lemma lc_eig_deriv_memHS (n : ℕ) : MemLp (deriv (Q.eigenfunction n)) 2 volume := by
  cases n with
  | zero =>
    rw [HarmonicOscillator.deriv_eigenfunction_zero']
    exact MemLp.const_smul (Q.eigenfunction_memHS 1 : MemLp _ 2 volume) _
  | succ n =>
    have h1 : ((√(2 ^ n * n.factorial) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
    have h2 : ((√(2 ^ (n + 2) * (n + 2).factorial) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
    have hξ : ((Q.ξ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 Q.ξ_ne_zero
    have hrec : ∀ u : ℝ, Polynomial.physHermite (n + 2) u =
        2 * u * Polynomial.physHermite (n + 1) u -
          2 * ((n + 1 : ℕ) : ℝ) * Polynomial.physHermite n u := by
      intro u
      have := Polynomial.physHermite_succ_apply' (n + 1) u
      rw [Nat.add_sub_cancel] at this
      exact this
    have hEq : deriv (Q.eigenfunction (n + 1)) = fun x =>
        ((((1 / √(2 ^ (n + 1) * (n + 1).factorial) * (1 / Q.ξ)) : ℝ) : ℂ) * (n + 1) /
            (((1 / √(2 ^ n * n.factorial)) : ℝ) : ℂ)) * Q.eigenfunction n x +
          (-((((1 / √(2 ^ (n + 1) * (n + 1).factorial) * (1 / Q.ξ)) : ℝ) : ℂ)) /
            (2 * (((1 / √(2 ^ (n + 2) * (n + 2).factorial)) : ℝ) : ℂ))) * Q.eigenfunction (n + 2) x := by
      funext x
      rw [HarmonicOscillator.deriv_eigenfunction_succ, Q.eigenfunction_eq_mul_eigenfunction_zero n,
        Q.eigenfunction_eq_mul_eigenfunction_zero (n + 2)]
      simp only [smul_eq_mul]
      rw [hrec]
      push_cast
      field_simp
      ring
    rw [hEq]
    exact (MemLp.const_mul (Q.eigenfunction_memHS n : MemLp _ 2 volume) _).add
      (MemLp.const_mul (Q.eigenfunction_memHS (n + 2) : MemLp _ 2 volume) _)

end Hermite

section HermiteODE

variable {m e B : ℝ}

/-- The translated cyclotron eigenfunction solves the coefficient Weber equation of label `k`. -/
private lemma lc_herm_ode (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) (Ly : ℝ) (n : ℕ)
    (k : ℤ) (x : ℝ) :
    HasDerivAt (fun y => deriv ((cyclotronOscillator m e B hMass hCharge hField).eigenfunction n)
        (y - (ℏ : ℝ) * ltdFreq Ly k / (e * B)))
      (rgQ m e B Ly (landauLevel m e B n) k x *
        (cyclotronOscillator m e B hMass hCharge hField).eigenfunction n
          (x - (ℏ : ℝ) * ltdFreq Ly k / (e * B))) x := by
  set Q := cyclotronOscillator m e B hMass hCharge hField with hQ
  set c := (ℏ : ℝ) * ltdFreq Ly k / (e * B) with hc
  have h1 := (lc_eig_deriv_diff Q n (x - c)).hasDerivAt.comp_sub_const x c
  convert h1 using 1
  rw [Q.deriv_deriv_eigenfunction n (x - c)]
  have hħ : (ℏ : ℝ) ≠ 0 := ℏ_pos.ne'
  have heB : e * B ≠ 0 := (mul_pos hCharge hField).ne'
  have hξ : (Q.ξ : ℝ) ^ 2 = (ℏ : ℝ) / (e * B) := by
    rw [Q.ξ_sq]
    simp only [hQ, cyclotronOscillator, cyclotronFrequency]
    field_simp
  have hξc : ((Q.ξ : ℝ) : ℂ) ^ 2 = (((ℏ : ℝ) / (e * B) : ℝ) : ℂ) := by
    rw [← ofReal_pow, hξ]
  rw [hξc]
  simp only [rgQ, landauLevel, cyclotronFrequency, hc]
  have hm : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hMass.ne'
  have hħc : ((ℏ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
  have heBc : ((e : ℂ) * (B : ℂ)) ≠ 0 := by exact_mod_cast heB
  push_cast
  field_simp
  ring

end HermiteODE

section Parseval

variable {Ly : ℝ}

private lemma lc_parseval (hLy : 0 < Ly) {g : ℝ → ℂ} (hg : Continuous g) :
    HasSum (fun k : ℤ => ‖∫ t in (0:ℝ)..Ly, ltdWave Ly k t * g t‖ ^ 2)
      (Ly * ∫ t in (0:ℝ)..Ly, ‖g t‖ ^ 2) := by
  have h := (AddCircle.hasSum_sq_fourierCoeffOn hLy (lc_memLp hg)).mul_left (Ly ^ 2)
  convert h using 1
  · funext k
    rw [lc_fourier_eq hLy g k, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hLy.le]
  · rw [sub_zero, smul_eq_mul]
    field_simp

private lemma lc_polar (A B : ℂ) :
    conj A * B = (((‖A + B‖ ^ 2 - ‖A - B‖ ^ 2) / 4 : ℝ) : ℂ) +
      I * (((‖A - I * B‖ ^ 2 - ‖A + I * B‖ ^ 2) / 4 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [Complex.sq_norm, Complex.normSq_apply, mul_re, mul_im, conj_re, conj_im, add_re,
      add_im, sub_re, sub_im, I_re, I_im, ofReal_re, ofReal_im] <;> ring

private lemma lc_wave_lin (k : ℤ) {a b : ℝ → ℂ} (ha : Continuous a) (hb : Continuous b) (c : ℂ) :
    ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * (a t + c * b t) =
      (∫ t in (0:ℝ)..Ly, ltdWave Ly k t * a t) + c * ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * b t := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · congr 1; funext t; ring
  · exact ((ltdWave_continuous k).mul ha).intervalIntegrable _ _
  · exact (continuous_const.mul ((ltdWave_continuous k).mul hb)).intervalIntegrable _ _

/-- **Parseval's identity for the pairing** on one period. -/
private lemma lc_parseval_inner (hLy : 0 < Ly) {a b : ℝ → ℂ} (ha : Continuous a)
    (hb : Continuous b) :
    HasSum (fun k : ℤ => conj (∫ t in (0:ℝ)..Ly, ltdWave Ly k t * a t) *
        ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * b t)
      (Ly * ∫ t in (0:ℝ)..Ly, conj (a t) * b t) := by
  have hP : ∀ c : ℂ, HasSum (fun k : ℤ => ‖(∫ t in (0:ℝ)..Ly, ltdWave Ly k t * a t) +
      c * ∫ t in (0:ℝ)..Ly, ltdWave Ly k t * b t‖ ^ 2)
      (Ly * ∫ t in (0:ℝ)..Ly, ‖a t + c * b t‖ ^ 2) := fun c => by
    have := lc_parseval hLy (g := fun t => a t + c * b t) (ha.add (continuous_const.mul hb))
    convert this using 1
    funext k
    rw [lc_wave_lin k ha hb c]
  have h1 := hP 1
  have h2 := hP (-1)
  have h3 := hP (-I)
  have h4 := hP I
  have hS := (Complex.hasSum_ofReal.2 (((h1.sub h2).div_const 4))).add
    ((Complex.hasSum_ofReal.2 ((h3.sub h4).div_const 4)).mul_left I)
  have hval : (Ly : ℂ) * ∫ t in (0:ℝ)..Ly, conj (a t) * b t =
      ((((Ly * ∫ t in (0:ℝ)..Ly, ‖a t + 1 * b t‖ ^ 2) -
        (Ly * ∫ t in (0:ℝ)..Ly, ‖a t + -1 * b t‖ ^ 2)) / 4 : ℝ) : ℂ) +
      I * ((((Ly * ∫ t in (0:ℝ)..Ly, ‖a t + -I * b t‖ ^ 2) -
        (Ly * ∫ t in (0:ℝ)..Ly, ‖a t + I * b t‖ ^ 2)) / 4 : ℝ) : ℂ) := by
    have hc : ∀ c : ℂ, Continuous fun t => ‖a t + c * b t‖ ^ 2 := fun c =>
      (ha.add (continuous_const.mul hb)).norm.pow 2
    have hI : ∀ c : ℂ, IntervalIntegrable (fun t => ‖a t + c * b t‖ ^ 2) volume 0 Ly := fun c =>
      (hc c).intervalIntegrable _ _
    rw [← mul_sub, ← mul_sub, ← intervalIntegral.integral_sub (hI 1) (hI (-1)),
      ← intervalIntegral.integral_sub (hI (-I)) (hI I)]
    have hpt : ∀ t, conj (a t) * b t =
        (((‖a t + 1 * b t‖ ^ 2 - ‖a t + -1 * b t‖ ^ 2) / 4 : ℝ) : ℂ) +
        I * (((‖a t + -I * b t‖ ^ 2 - ‖a t + I * b t‖ ^ 2) / 4 : ℝ) : ℂ) := fun t => by
      rw [lc_polar]
      simp only [one_mul, neg_mul, ← sub_eq_add_neg]
    simp_rw [hpt]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_div, intervalIntegral.integral_div]
    · push_cast; ring
    · exact (continuous_ofReal.comp (((hc 1).sub (hc (-1))).div_const 4)).intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_ofReal.comp
        (((hc (-I)).sub (hc I)).div_const 4))).intervalIntegrable _ _
  rw [hval]
  convert hS using 1
  funext k
  rw [lc_polar]
  simp only [one_mul, neg_mul, ← sub_eq_add_neg]

end Parseval

section Unfold

private lemma lc_unfold_lintegral {φ : ℝ → ℝ≥0∞} {L : ℝ} (hL : 0 < L) :
    ∑' j : ℤ, ∫⁻ x in Ioc (0:ℝ) L, φ (x + j * L) = ∫⁻ x, φ x := by
  let D (n : ℤ) := Ioc (0 + n • L) (0 + (n + 1) • L)
  have hCover : (⋃ n, D n) = univ := iUnion_Ioc_add_zsmul hL 0
  have hPart : Pairwise (Function.onFun Disjoint D) := pairwise_disjoint_Ioc_add_zsmul 0 L
  have hTranslate (n : ℤ) :
      (∫⁻ x in Ioc (0 : ℝ) L, φ (x + n * L)) = ∫⁻ x in D n, φ x := by
    let a := n * L
    have hm : MeasurableEmbedding (fun x : ℝ => x + a) :=
      (MeasurableEquiv.addRight a).measurableEmbedding
    have hSet : (fun x : ℝ => x + a) '' Ioc 0 L = D n := by
      rw [image_add_const_Ioc]
      simp only [D, a, zero_add, zsmul_eq_mul]
      congr 1
      push_cast
      ring
    rw [← hSet, ← (measurePreserving_add_right volume a).setLIntegral_comp_emb hm φ (Ioc 0 L)]
  simp_rw [hTranslate]
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) hPart, hCover, Measure.restrict_univ]

private lemma lc_unfold_integral {G : ℝ → ℂ} {L : ℝ} (hL : 0 < L) (hG : Integrable G) :
    ∑' j : ℤ, ∫ x in Ioc (0:ℝ) L, G (x + j * L) = ∫ x, G x := by
  let D (n : ℤ) := Ioc (0 + n • L) (0 + (n + 1) • L)
  have hCover : (⋃ n, D n) = univ := iUnion_Ioc_add_zsmul hL 0
  have hPart : Pairwise (Function.onFun Disjoint D) := pairwise_disjoint_Ioc_add_zsmul 0 L
  have hTranslate (n : ℤ) :
      (∫ x in Ioc (0 : ℝ) L, G (x + n * L)) = ∫ x in D n, G x := by
    let a := n * L
    have hm : MeasurableEmbedding (fun x : ℝ => x + a) :=
      (MeasurableEquiv.addRight a).measurableEmbedding
    have hSet : (fun x : ℝ => x + a) '' Ioc 0 L = D n := by
      rw [image_add_const_Ioc]
      simp only [D, a, zero_add, zsmul_eq_mul]
      congr 1
      push_cast
      ring
    rw [← hSet, (measurePreserving_add_right volume a).setIntegral_image_emb hm G (Ioc 0 L)]
  simp_rw [hTranslate]
  rw [← integral_iUnion (fun _ => measurableSet_Ioc) hPart (by rw [hCover]; exact hG.integrableOn),
    hCover, Measure.restrict_univ]

end Unfold

/-! ## Coefficient profiles on the torus -/

section Profiles

variable {Ly Lx : ℝ} {N : ℕ}

private lemma lc_coeff_cont {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) (k : ℤ) :
    Continuous (ltdCoeff Ly k F) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (((ltdWave_continuous k).comp continuous_snd).mul hF) 0 Ly

/-- Flux shift of the labels for every integer number of horizontal periods. -/
private lemma lc_shift_int {F : ℝ → ℝ → ℂ}
    (hcov : ∀ x t, F x t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * F (x - Lx) t) (s : ℤ) :
    ∀ (j : ℤ) (x : ℝ), ltdCoeff Ly (s - j * N) F x = ltdCoeff Ly s F (x + j * Lx) := by
  intro j
  induction j using Int.induction_on with
  | zero => intro x; simp
  | succ i ih =>
    intro x
    have h := ltdCoeff_shift (N : ℤ) hcov (s - i * N) (x + Lx)
    rw [add_sub_cancel_right] at h
    rw [show s - ((i : ℤ) + 1) * (N : ℤ) = s - i * N - N by ring, ← h, ih (x + Lx)]
    congr 1
    push_cast
    ring
  | pred i ih =>
    intro x
    have h := ltdCoeff_shift (N : ℤ) hcov (s - (-(i : ℤ) - 1) * N) x
    rw [h, show s - (-(i : ℤ) - 1) * (N : ℤ) - N = s - (-(i : ℤ)) * N by ring, ih (x - Lx)]
    congr 1
    push_cast
    ring

/-- **Coefficient profiles are square integrable on the line** (Parseval on each slice, then
unfolding along the flux shift). -/
private lemma lc_coeff_memLp (hLx : 0 < Lx) (hLy : 0 < Ly) (hN : 0 < N)
    {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    (hcov : ∀ x t, F x t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * F (x - Lx) t) (s : ℤ) :
    MemLp (ltdCoeff Ly s F) 2 volume := by
  have hc := lc_coeff_cont (Ly := Ly) hF
  refine (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (hc s).aestronglyMeasurable).2 ?_
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hP : ∀ x, ∑' k : ℤ, ‖ltdCoeff Ly k F x‖ₑ ^ 2 =
      ENNReal.ofReal (Ly * ∫ t in (0:ℝ)..Ly, ‖F x t‖ ^ 2) := fun x => by
    have h := lc_parseval hLy (slice_continuous hF x)
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable]
    congr 1
    funext k
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  have hinj : Function.Injective (fun j : ℤ => s - j * N) := by
    intro a b hab
    have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have : a * (N : ℤ) = b * N := by simp only at hab; linarith
    exact mul_right_cancel₀ hNz this
  have hcontP : Continuous fun x => Ly * ∫ t in (0:ℝ)..Ly, ‖F x t‖ ^ 2 :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hF.norm.pow 2) 0 Ly)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Lx)).exists_bound_of_continuousOn
    hcontP.continuousOn
  calc ∫⁻ x, ‖ltdCoeff Ly s F x‖ₑ ^ 2
      = ∑' j : ℤ, ∫⁻ x in Ioc (0:ℝ) Lx, ‖ltdCoeff Ly s F (x + j * Lx)‖ₑ ^ 2 := by
        rw [← landau_torus_residue_unfold_norm (ltdCoeff Ly s F) Lx 0 hLx]
        simp only [sub_zero, zsmul_eq_mul]
    _ = ∑' j : ℤ, ∫⁻ x in Ioc (0:ℝ) Lx, ‖ltdCoeff Ly (s - j * N) F x‖ₑ ^ 2 := by
        simp_rw [lc_shift_int hcov s]
    _ ≤ ∑' k : ℤ, ∫⁻ x in Ioc (0:ℝ) Lx, ‖ltdCoeff Ly k F x‖ₑ ^ 2 :=
        tsum_comp_le_tsum_of_injective hinj (fun k => ∫⁻ x in Ioc (0:ℝ) Lx, ‖ltdCoeff Ly k F x‖ₑ ^ 2)
    _ = ∫⁻ x in Ioc (0:ℝ) Lx, ∑' k : ℤ, ‖ltdCoeff Ly k F x‖ₑ ^ 2 :=
        (lintegral_tsum fun k => ((hc k).measurable.eNorm.pow_const 2).aemeasurable).symm
    _ = ∫⁻ x in Ioc (0:ℝ) Lx, ENNReal.ofReal (Ly * ∫ t in (0:ℝ)..Ly, ‖F x t‖ ^ 2) := by
        simp_rw [hP]
    _ ≤ ∫⁻ x in Ioc (0:ℝ) Lx, ENNReal.ofReal C :=
        setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal
          ((le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hC x (Ioc_subset_Icc_self hx)))
    _ < (⊤ : ℝ≥0∞) := by
        rw [setLIntegral_const, Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Products of two square-integrable functions are integrable. -/
private lemma lc_int_mul {u v : ℝ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => u x * v x) := by
  exact hu.integrable_mul (p := 2) (q := 2) hv

/-- **The cell pairing in unfolded coordinates**, for a state whose coefficients vanish off the
residue class of `r`. -/
private lemma lc_cell_unfold (hLx : 0 < Lx) (hLy : 0 < Ly) (hN : 0 < N)
    {ψ f : ℝ → ℝ → ℂ} (hψ : Continuous (Function.uncurry ψ)) (hf : Continuous (Function.uncurry f))
    (hψx : ∀ x t, ψ x t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * ψ (x - Lx) t)
    (hfx : ∀ x t, f x t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * f (x - Lx) t) (r : ℤ)
    (hzero : ∀ k : ℤ, (∀ j : ℤ, k ≠ r - j * N) → ∀ x, ltdCoeff Ly k ψ x = 0) :
    (Ly : ℂ) * ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, conj (ψ x t) * f x t =
      ∫ x, conj (ltdCoeff Ly r ψ x) * ltdCoeff Ly r f x := by
  set G : ℝ → ℂ := fun x => conj (ltdCoeff Ly r ψ x) * ltdCoeff Ly r f x with hG
  have hGc : Continuous G :=
    (continuous_conj.comp (lc_coeff_cont hψ r)).mul (lc_coeff_cont hf r)
  have hGi : Integrable G :=
    lc_int_mul (lc_coeff_memLp hLx hLy hN hψ hψx r).star (lc_coeff_memLp hLx hLy hN hf hfx r)
  have hinj : Function.Injective (fun j : ℤ => r - j * N) := by
    intro a b hab
    have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have : a * (N : ℤ) = b * N := by simp only at hab; linarith
    exact mul_right_cancel₀ hNz this
  have hsum : ∀ x, HasSum (fun j : ℤ => G (x + j * Lx))
      (Ly * ∫ t in (0:ℝ)..Ly, conj (ψ x t) * f x t) := fun x => by
    have hP := lc_parseval_inner hLy (slice_continuous hψ x) (slice_continuous hf x)
    have hP' := (Function.Injective.hasSum_iff hinj (fun k hk => by
      have hk' : ∀ j : ℤ, k ≠ r - j * N := fun j hj => hk ⟨j, hj.symm⟩
      have := hzero k hk' x
      simp only [ltdCoeff] at this
      rw [this, map_zero, zero_mul])).2 hP
    convert hP' using 1
    funext j
    simp only [Function.comp, hG]
    rw [← lc_shift_int hψx r j x, ← lc_shift_int hfx r j x]
    rfl
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hLx.le]
  have hcongr : ∫ x in Ioc (0:ℝ) Lx, (Ly : ℂ) * ∫ t in (0:ℝ)..Ly, conj (ψ x t) * f x t =
      ∫ x in Ioc (0:ℝ) Lx, ∑' j : ℤ, G (x + j * Lx) :=
    setIntegral_congr_fun measurableSet_Ioc fun x _ => (hsum x).tsum_eq.symm
  rw [hcongr, integral_tsum (f := fun (j : ℤ) (x : ℝ) => G (x + j * Lx))
    (μ := volume.restrict (Ioc 0 Lx))
    (fun j => (hGc.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (by
      have hU := lc_unfold_lintegral (φ := fun x => ‖G x‖ₑ) hLx
      rw [hU]
      exact hGi.2.ne),
    lc_unfold_integral hLx hGi]

end Profiles

/-! ## Level states with a single residue chain -/

section Main

variable {m e B Lx Ly : ℝ} {N : ℕ}

private lemma lc_DX_cont {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    Continuous (Function.uncurry (rgDX ψ)) :=
  (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const

private lemma lc_DX_cov {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hcov : ∀ x t, ψ x t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * ψ (x - Lx) t) (x t : ℝ) :
    rgDX ψ x t = cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * rgDX ψ (x - Lx) t := by
  have hX : ∀ x t, HasDerivAt (fun x' => ψ x' t) (rgDX ψ x t) x := fun x t =>
    hasDerivAt_sliceX (hasFDerivAt_uncurry hψ (x, t))
  have h1 : HasDerivAt (fun x' => cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * ψ (x' - Lx) t)
      (cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * rgDX ψ (x - Lx) t) x :=
    ((hX (x - Lx) t).comp_sub_const x Lx).const_mul _
  have h2 : (fun x' => cexp (I * ((ltdFreq Ly N * t : ℝ) : ℂ)) * ψ (x' - Lx) t) =
      fun x' => ψ x' t := funext fun x' => (hcov x' t).symm
  rw [h2] at h1
  exact (hX x t).unique h1

private lemma lc_mem {n : ℕ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n) :
    IsTorusC2 m e B Lx Ly n ψ := by
  obtain ⟨hlev, hcov⟩ := Submodule.mem_inf.1 hψ
  obtain ⟨hsm, hH⟩ := mem_landauLevelSpace.1 hlev
  exact ⟨landauLadder_contDiff_two hsm, hH, by simpa using hcov (Lx, 0) (by simp),
    by simpa using hcov (0, Ly) (by simp)⟩

private lemma lc_memLp_shift {u : ℝ → ℂ} (hu : MemLp u 2 volume) (c : ℝ) :
    MemLp (fun x => u (x - c)) 2 volume :=
  hu.comp_measurePreserving (measurePreserving_sub_right volume c)

/-- A constant Wronskian of two square-integrable solution pairs vanishes. -/
private lemma lc_wronskian_zero {Q f f₁ g g₁ : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (Q x * f x) x)
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (Q x * g x) x)
    (hfL : MemLp f 2 volume) (hf₁L : MemLp f₁ 2 volume) (hgL : MemLp g 2 volume)
    (hg₁L : MemLp g₁ 2 volume) (x : ℝ) :
    f x * g₁ x - f₁ x * g x = 0 := by
  have hInt : Integrable (fun y => f y * g₁ y - f₁ y * g y) :=
    (lc_int_mul hfL hg₁L).sub (lc_int_mul hf₁L hgL)
  have hInt' : Integrable (fun _ : ℝ => f x * g₁ x - f₁ x * g x) :=
    hInt.congr (ae_of_all _ fun y => rg_wronskian_const hf hf₁ hg hg₁ y x)
  rcases integrable_const_iff.1 hInt' with h | h
  · exact h
  · exact absurd (measure_lt_top (volume : Measure ℝ) univ) (by simp)

private lemma lc_exists_ne (Q : HarmonicOscillator) (n : ℕ) : ∃ x₀, Q.eigenfunction n x₀ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := Q.eigenfunction_normalized n
  rw [HilbertSpace.inner_mk_mk] at h1
  simp [hcon] at h1

/-- **Each coefficient of a level state is a multiple of the translated Hermite function.** -/
private lemma lc_coeff_prop (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx)
    (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) {n : ℕ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n)
    (k : ℤ) {x₀ : ℝ}
    (hx₀ : (cyclotronOscillator m e B hMass hCharge hField).eigenfunction n x₀ ≠ 0) (x : ℝ) :
    ltdCoeff Ly k ψ x =
      ltdCoeff Ly k ψ (x₀ + (ℏ : ℝ) * ltdFreq Ly k / (e * B)) /
        (cyclotronOscillator m e B hMass hCharge hField).eigenfunction n x₀ *
        (cyclotronOscillator m e B hMass hCharge hField).eigenfunction n
          (x - (ℏ : ℝ) * ltdFreq Ly k / (e * B)) := by
  set Q := cyclotronOscillator m e B hMass hCharge hField with hQ
  set c := (ℏ : ℝ) * ltdFreq Ly k / (e * B) with hc
  have hC2 := lc_mem hψ
  obtain ⟨o1, o2⟩ := rg_coeff_ode hMass hLy hC2 k
  obtain ⟨hs, -, hTx, -⟩ := hC2
  have hcov := cov_shift hLy hFlux hTx
  have hN := flux_pos hCharge hField hLx hLy hFlux
  have hg : ∀ x, HasDerivAt (fun y => Q.eigenfunction n (y - c))
      (deriv (Q.eigenfunction n) (x - c)) x := fun x =>
    (Q.eigenfunction_differentiableAt (x - c) n).hasDerivAt.comp_sub_const x c
  have hg₁ := lc_herm_ode hMass hCharge hField Ly n k
  have hW := lc_wronskian_zero o1 o2 hg hg₁ (lc_coeff_memLp hLx hLy hN hs.continuous hcov k)
    (lc_coeff_memLp hLx hLy hN (lc_DX_cont hs) (lc_DX_cov hs hcov) k)
    (lc_memLp_shift (Q.eigenfunction_memHS n) c) (lc_memLp_shift (lc_eig_deriv_memHS Q n) c)
  have h := rg_dependent (rgQ_continuous m e B Ly (landauLevel m e B n) k) o1 o2 hg hg₁ hW
    (x₁ := x₀ + c) (by simpa using hx₀) x
  rw [add_sub_cancel_right] at h
  exact h

/-- The cell integral as an iterated integral. -/
private lemma lc_set (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) {F : ℝ → ℝ → ℂ}
    (hF : Continuous (Function.uncurry F)) :
    ∫ p in Ioc 0 Lx ×ˢ Ioc 0 Ly, F p.1 p.2 = ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, F x t := by
  have hI : IntegrableOn (Function.uncurry F) (Ioc 0 Lx ×ˢ Ioc 0 Ly) :=
    (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod (fun p : ℝ × ℝ => F p.1 p.2) hI,
    intervalIntegral.integral_of_le hLx]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [intervalIntegral.integral_of_le hLy]

/-- **Single-chain level states.** For each level `n` and residue `r < N` there is a level state
whose label-`r` coefficient is the translated Hermite function and whose coefficients off the
chain `r + N ℤ` vanish; pairing it with `f` gives the line pairing of `h_n(· − x_r)` with the
label-`r` coefficient of `f`. -/
private lemma lc_mode_orth (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx)
    (hLy : 0 < Ly) (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) {f : ℝ → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f)) (hfx : magneticTranslation 0 e B Lx 0 f = f)
    (hOrth : ∀ n : ℕ, ∀ ψ ∈
      landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n,
      ∫ p in Ioc 0 Lx ×ˢ Ioc 0 Ly, conj (ψ p.1 p.2) * f p.1 p.2 = 0)
    (n r : ℕ) (hr : r < N) :
    ∫ x, conj ((cyclotronOscillator m e B hMass hCharge hField).eigenfunction n
        (x - (ℏ : ℝ) * ltdFreq Ly r / (e * B))) * ltdCoeff Ly r f x = 0 := by
  set Q := cyclotronOscillator m e B hMass hCharge hField with hQ
  have hN := flux_pos hCharge hField hLx hLy hFlux
  obtain ⟨x₀, hx₀⟩ := lc_exists_ne Q n
  let V := landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n
  let A : V →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun ψ s => ltdCoeff Ly (s : ℕ) (ψ : ℝ → ℝ → ℂ)
        (x₀ + (ℏ : ℝ) * ltdFreq Ly (s : ℕ) / (e * B))
      map_add' := fun ψ φ => by
        funext s
        simp only [Submodule.coe_add, Pi.add_apply]
        exact ltdCoeff_add (lc_mem ψ.2).1.continuous (lc_mem φ.2).1.continuous _ _
      map_smul' := fun a ψ => by
        funext s
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact ltdCoeff_smul a _ _ }
  have hzeroOf : ∀ ψ : V, ∀ s : ℕ, (hs : s < N) → A ψ ⟨s, hs⟩ = 0 →
      ∀ x, ltdCoeff Ly s (ψ : ℝ → ℝ → ℂ) x = 0 := by
    intro ψ s hs h0 x
    have h0' : ltdCoeff Ly s (ψ : ℝ → ℝ → ℂ) (x₀ + (ℏ : ℝ) * ltdFreq Ly s / (e * B)) = 0 := h0
    rw [lc_coeff_prop hMass hCharge hField hLx hLy hFlux ψ.2 s hx₀ x, h0', zero_div, zero_mul]
  have hinjA : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ψ hψ0
    have hval : ∀ s : ℕ, s < N → ∀ x, ltdCoeff Ly s (ψ : ℝ → ℝ → ℂ) x = 0 := fun s hs =>
      hzeroOf ψ s hs (congrFun hψ0 ⟨s, hs⟩)
    obtain ⟨hs, -, hTx, hTy⟩ := lc_mem ψ.2
    have hall := rg_all_coeff_zero hN (cov_shift hLy hFlux hTx) hval
    apply Subtype.ext
    funext x
    exact ltd_eq_zero_of_coeff hLy (slice_continuous hs.continuous x)
      (fun t => cov_period hTy x t) (fun k => hall k x)
  have hfinV : Module.finrank ℂ V = N :=
    landau_torus_level_finrank hMass hCharge hField hLx hLy hFlux n
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by rw [hfinV]; exact hN)
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hfinV, Module.finrank_fin_fun])).1 hinjA
  obtain ⟨ψ, hψA⟩ := hsurj (Pi.single ⟨r, hr⟩ (Q.eigenfunction n x₀))
  obtain ⟨hψs, -, hψTx, -⟩ := lc_mem ψ.2
  have hψcov := cov_shift hLy hFlux hψTx
  have hfcov := cov_shift hLy hFlux hfx
  -- the label-`r` coefficient
  have hcr : ∀ x, ltdCoeff Ly r (ψ : ℝ → ℝ → ℂ) x =
      Q.eigenfunction n (x - (ℏ : ℝ) * ltdFreq Ly r / (e * B)) := by
    intro x
    have hv : ltdCoeff Ly r (ψ : ℝ → ℝ → ℂ) (x₀ + (ℏ : ℝ) * ltdFreq Ly r / (e * B)) =
        Q.eigenfunction n x₀ := by
      have := congrFun hψA ⟨r, hr⟩
      simpa [A] using this
    rw [lc_coeff_prop hMass hCharge hField hLx hLy hFlux ψ.2 r hx₀ x, hv, div_self hx₀, one_mul]
  -- coefficients off the chain vanish
  have hzero : ∀ k : ℤ, (∀ j : ℤ, k ≠ (r : ℤ) - j * N) → ∀ x,
      ltdCoeff Ly k (ψ : ℝ → ℝ → ℂ) x = 0 := by
    intro k hk x
    have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have hs0 : 0 ≤ k % N := Int.emod_nonneg k hNz
    have hsN : k % N < N := Int.emod_lt_of_pos k (by exact_mod_cast hN)
    have hk' : k = ((k % N).toNat : ℤ) - (-(k / N)) * N := by
      rw [Int.toNat_of_nonneg hs0]
      have := Int.emod_add_ediv_mul k N
      linear_combination -this
    have hsr : (k % N).toNat ≠ r := by
      intro hEq
      apply hk (-(k / N))
      have h2 := hk'
      rw [hEq] at h2
      exact h2
    have hsN' : (k % N).toNat < N := by omega
    rw [hk', lc_shift_int hψcov]
    refine hzeroOf ψ _ hsN' ?_ _
    rw [hψA]
    simp only [Pi.single_apply, Fin.mk.injEq, ite_eq_right_iff]
    intro hEq
    exact absurd hEq hsr
  have hU := lc_cell_unfold hLx hLy hN hψs.continuous hf hψcov hfcov r hzero
  rw [← lc_set (F := fun x t => conj ((ψ : ℝ → ℝ → ℂ) x t) * f x t) hLx.le hLy.le
      ((continuous_conj.comp hψs.continuous).mul hf),
    hOrth n ψ ψ.2, mul_zero] at hU
  simp_rw [hcr] at hU
  exact hU.symm

private lemma lc_ae_zero (Q : HarmonicOscillator) {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    (hOrth : ∀ n, ∫ x, conj (Q.eigenfunction n x) * g x = 0) : g =ᵐ[volume] 0 := by
  have hg' : HilbertSpace.MemHS g := hg
  have h := Q.zero_of_orthogonal_mk g hg'
    (fun n => by rw [HilbertSpace.inner_mk_mk]; exact hOrth n)
    (fun hInt hL2 => real_plancherel_integral hInt hL2)
  have hc := HilbertSpace.coe_mk_ae hg'
  rw [h] at hc
  exact hc.symm.trans (Lp.coeFn_zero _ _ _)

end Main

/-! ## Public result -/

/-- **The Landau levels span `L²` of the torus** (continuous version). For `m, e, B, Lx, Ly > 0`
and integer flux `e B Lx Ly = 2π ħ N`, a continuous function on the plane that is
magnetic-periodic (`T_(Lx,0) f = f`, `T_(0,Ly) f = f`, Landau gauge) and whose cell pairing with
every state of every Landau level vanishes is zero. -/
theorem landau_torus_levels_complete {m e B Lx Ly : ℝ} {N : ℕ} (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) {f : ℝ → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f)) (hTx : magneticTranslation 0 e B Lx 0 f = f)
    (hTy : magneticTranslation 0 e B 0 Ly f = f)
    (hOrth : ∀ n : ℕ, ∀ ψ ∈
      landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n,
      ∫ p in Ioc 0 Lx ×ˢ Ioc 0 Ly, conj (ψ p.1 p.2) * f p.1 p.2 = 0) :
    f = 0 := by
  have hN := flux_pos hCharge hField hLx hLy hFlux
  have hcov := cov_shift hLy hFlux hTx
  set Q := cyclotronOscillator m e B hMass hCharge hField with hQ
  have hr : ∀ r : ℕ, r < N → ∀ x, ltdCoeff Ly r f x = 0 := by
    intro r hr
    set c := (ℏ : ℝ) * ltdFreq Ly r / (e * B) with hc
    have hFL : MemLp (fun x => ltdCoeff Ly r f (x + c)) 2 volume :=
      (lc_coeff_memLp hLx hLy hN hf hcov r).comp_measurePreserving
        (measurePreserving_add_right volume c)
    have hO : ∀ n, ∫ x, conj (Q.eigenfunction n x) * ltdCoeff Ly r f (x + c) = 0 := by
      intro n
      have h := lc_mode_orth hMass hCharge hField hLx hLy hFlux hf hTx hOrth n r hr
      have h2 := integral_add_right_eq_self (μ := volume)
        (fun x => conj (Q.eigenfunction n (x - c)) * ltdCoeff Ly r f x) c
      simp only [add_sub_cancel_right] at h2
      rw [← h2] at h
      exact h
    have hFc : Continuous fun x => ltdCoeff Ly r f (x + c) :=
      (lc_coeff_cont hf r).comp (continuous_id.add continuous_const)
    have hF0 : (fun x => ltdCoeff Ly r f (x + c)) = fun _ => (0 : ℂ) :=
      (hFc.ae_eq_iff_eq (μ := volume) continuous_const).1 (lc_ae_zero Q hFL hO)
    intro x
    have := congrFun hF0 (x - c)
    simpa using this
  have hall := rg_all_coeff_zero hN hcov hr
  funext x
  exact ltd_eq_zero_of_coeff hLy (slice_continuous hf x) (fun t => cov_period hTy x t)
    (fun k => hall k x)

end Coelestis.AdvancedQuantum
