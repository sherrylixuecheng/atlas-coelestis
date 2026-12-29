import Coelestis.AdvancedQuantum.LandauMagneticTranslation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Star


/-!
# QA-19 · Landau levels on the `L²` torus cell: symmetry, orthogonality, no other energies

**Theory.** On the rectangular magnetic torus `Lx × Ly` in the Landau gauge, with the `L²` pairing
of the fundamental cell `⟨u, g⟩ = ∫_{(0,Lx]×(0,Ly]} conj u · g`:

* `landau_torus_hamiltonian_symmetric`: `H = (Πₓ² + Π_y²)/(2m)` is symmetric on smooth
  magnetic-periodic functions, `⟨u, H g⟩ = ⟨H u, g⟩`;
* `landau_torus_levels_orthogonal`: torus states of distinct Landau levels are orthogonal;
* `landau_torus_eigenvalue_mem_level`: the Landau levels are the only energies — a nonzero smooth
  magnetic-periodic solution of `H ψ = E ψ`, `E ∈ ℂ`, has `E = ħω_c(n + 1/2)` for some `n` and lies
  in that level's torus space `landauCovariantLevelSpace 0 m e B {(Lx, 0), (0, Ly)} 1 n`.

**Setting and assumptions.** QA-37/QA-46 conventions: charge `e > 0`, mass `m > 0`, field `B > 0`
(not needed for the symmetry), Landau gauge `α = 0`, `Lx, Ly > 0`, boundary conditions
`T_(Lx,0) ψ = ψ`, `T_(0,Ly) ψ = ψ` (`χ ≡ 1`), wave functions `C^∞` on `ℝ²`. No flux quantization is
assumed; with integer flux `N` each level space has dimension `N` (QA-19.44).

**Proof sketch.** Integration by parts along `x` (resp. `y`) on the cell: the boundary term
`conj u · g` agrees at `x = 0` and `x = Lx` because both functions pick up the same unimodular phase
under `T_(Lx,0)`, so `Πₓ` and `Π_y` are symmetric; magnetic translations commute with `Πₓ`, `Π_y`,
`a` (QA-46), so `Πₓg`, `Π_y g`, `a g` stay magnetic-periodic. Hence `H`, and `a† a` with
`a = (Πₓ + iΠ_y)/√(2ħeB)`, are symmetric and `a` is adjoint to `a†`. Orthogonality: on level `n`,
`a† a = n`, so `n ⟨ψ, φ⟩ = ⟨a†aψ, φ⟩ = ⟨ψ, a†aφ⟩ = n' ⟨ψ, φ⟩`. No other energies: `H ψ = E ψ` gives
`a† a ψ = λ ψ`, `λ = E/(ħω_c) − 1/2`; `λ ‖ψ‖² = ‖aψ‖² ≥ 0` with `‖ψ‖² > 0` (a continuous
magnetic-periodic function vanishing on the closed cell vanishes everywhere, since `|ψ|` is
`Lx`- and `Ly`-periodic); `a ψ` is again a torus eigenfunction with `λ − 1`, so lowering terminates
(`a ψ = 0` forces `λ = 0`) and `λ ∈ ℕ`.

**Not covered.** Completeness in `L²(cell)`: that the torus level states of all `n` span a dense
subspace of the magnetic-periodic `L²` functions (a self-adjoint torus Hamiltonian with pure point
spectrum `{ħω_c(n + 1/2)}` of multiplicity `N`). Domains, closures and spectral projections are not
formalized; eigenfunctions are smooth. Other gauges, lattices and multipliers.

Catalogue: QA-19.
-/

set_option autoImplicit false

open Complex Constants MeasureTheory Set
open scoped ContDiff Interval ComplexConjugate

namespace Coelestis.AdvancedQuantum

section CellL2

/-- One-dimensional integration by parts with matching boundary values of `conj u * v`. -/
private lemma cl_ibp {a b : ℝ} {u u' v v' L R : ℝ → ℂ} (c : ℂ)
    (hu : ∀ s, HasDerivAt u (u' s) s) (hv : ∀ s, HasDerivAt v (v' s) s)
    (hu' : Continuous u') (hv' : Continuous v') (hL : Continuous L) (hR : Continuous R)
    (hLR : ∀ s, L s - R s = c * (conj (u' s) * v s + conj (u s) * v' s))
    (hbd : conj (u b) * v b = conj (u a) * v a) :
    ∫ s in a..b, L s = ∫ s in a..b, R s := by
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun s => (hu s).continuousAt
  have hcv : Continuous v := continuous_iff_continuousAt.2 fun s => (hv s).continuousAt
  have hw : ∀ s, HasDerivAt (fun s => conj (u s) * v s)
      (conj (u' s) * v s + conj (u s) * v' s) s := fun s => (hu s).star.mul (hv s)
  have hd : Continuous (fun s => conj (u' s) * v s + conj (u s) * v' s) :=
    ((continuous_conj.comp hu').mul hcv).add ((continuous_conj.comp hcu).mul hv')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hw s)
    (hd.intervalIntegrable a b)
  rw [hbd, sub_self] at hint
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub (hL.intervalIntegrable a b)
    (hR.intervalIntegrable a b), intervalIntegral.integral_congr (fun s _ => hLR s),
    intervalIntegral.integral_const_mul, hint, mul_zero]

variable {Lx Ly : ℝ}

private lemma cl_integrableOn {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) :
    IntegrableOn (Function.uncurry F) (Ι (0:ℝ) Lx ×ˢ Ι (0:ℝ) Ly) :=
  (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

private lemma cl_swap {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) :
    ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, F x t = ∫ t in (0:ℝ)..Ly, ∫ x in (0:ℝ)..Lx, F x t :=
  intervalIntegral_intervalIntegral_swap (cl_integrableOn hF)

/-- The cell integral as an iterated integral. -/
private lemma cl_set (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) {F : ℝ → ℝ → ℂ}
    (hF : Continuous (Function.uncurry F)) :
    ∫ p in Ioc 0 Lx ×ˢ Ioc 0 Ly, F p.1 p.2 = ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, F x t := by
  have hI := cl_integrableOn (Lx := Lx) (Ly := Ly) hF
  rw [uIoc_of_le hLx, uIoc_of_le hLy] at hI
  rw [Measure.volume_eq_prod, setIntegral_prod (fun p : ℝ × ℝ => F p.1 p.2) hI,
    intervalIntegral.integral_of_le hLx]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [intervalIntegral.integral_of_le hLy]

private lemma cl_add {F G : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) :
    ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, (F x t + G x t) =
      (∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, F x t) + ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, G x t := by
  have hs : ∀ {K : ℝ → ℝ → ℂ}, Continuous (Function.uncurry K) → ∀ x,
      Continuous (fun t => K x t) := fun hK x => hK.comp (continuous_const.prodMk continuous_id)
  have hi : ∀ {K : ℝ → ℝ → ℂ}, Continuous (Function.uncurry K) →
      Continuous (fun x => ∫ t in (0:ℝ)..Ly, K x t) := fun hK =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK 0 Ly
  rw [← intervalIntegral.integral_add ((hi hF).intervalIntegrable _ _)
    ((hi hG).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  exact intervalIntegral.integral_add ((hs hF x).intervalIntegrable _ _)
    ((hs hG x).intervalIntegrable _ _)

private lemma cl_const_mul (c : ℂ) (F : ℝ → ℝ → ℂ) :
    ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, c * F x t =
      c * ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, F x t := by
  simp_rw [intervalIntegral.integral_const_mul]

private lemma cl_cont {u K : ℝ → ℝ → ℂ} (hu : Continuous (Function.uncurry u))
    (hK : Continuous (Function.uncurry K)) :
    Continuous (Function.uncurry fun x t => conj (u x t) * K x t) :=
  (continuous_conj.comp hu).mul hK

private lemma conj_phase_mul (θ : ℝ) : conj (cexp (I * θ)) * cexp (I * θ) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, conj_I, conj_ofReal]
  simp

variable {e B : ℝ}

/-- `x`-direction integration by parts on the cell, for functions invariant under `T_(Lx,0)`. -/
private lemma cl_partX {u g : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hTu : magneticTranslation 0 e B Lx 0 u = u) (hTg : magneticTranslation 0 e B Lx 0 g = g) :
    ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, conj (u x t) * kineticX 0 e B g x t =
      ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, conj (kineticX 0 e B u x t) * g x t := by
  have hu2 := landauLadder_contDiff_two hu
  have hg2 := landauLadder_contDiff_two hg
  have hKu := contDiff_kineticX (α := 0) (e := e) (B := B) hu
  have hKg := contDiff_kineticX (α := 0) (e := e) (B := B) hg
  rw [cl_swap (cl_cont hu.continuous hKg.continuous),
    cl_swap (cl_cont hKu.continuous hg.continuous)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hfd : ∀ {f : ℝ → ℝ → ℂ}, ContDiff ℝ ∞ (Function.uncurry f) →
      Continuous (fun x => fderiv ℝ (Function.uncurry f) (x, t) (1, 0)) := fun hf =>
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_id.prodMk continuous_const)
  have hsl : ∀ {f : ℝ → ℝ → ℂ}, Continuous (Function.uncurry f) →
      Continuous (fun x => f x t) := fun hf => hf.comp (continuous_id.prodMk continuous_const)
  refine cl_ibp (-(I * (ℏ : ℝ))) (fun x => hasDerivAt_sliceX (hasFDerivAt_uncurry hu2 (x, t)))
    (fun x => hasDerivAt_sliceX (hasFDerivAt_uncurry hg2 (x, t))) (hfd hu) (hfd hg)
    ((continuous_conj.comp (hsl hu.continuous)).mul (hsl hKg.continuous))
    ((continuous_conj.comp (hsl hKu.continuous)).mul (hsl hg.continuous)) (fun x => ?_) ?_
  · rw [kineticX_apply 0 e B hg2, kineticX_apply 0 e B hu2]
    simp only [Function.uncurry_apply_pair, map_mul, map_neg, conj_I, conj_ofReal,
      zero_mul, ofReal_zero, add_zero]
    ring
  · have h1 := congrFun (congrFun hTu Lx) t
    have h2 := congrFun (congrFun hTg Lx) t
    simp only [magneticTranslation, sub_self, sub_zero] at h1 h2
    simp only [Function.uncurry_apply_pair]
    rw [← h1, ← h2, map_mul]
    linear_combination (conj (u 0 t) * g 0 t) * conj_phase_mul (magneticPhase 0 e B Lx 0 Lx t)

/-- `y`-direction integration by parts on the cell, for functions invariant under `T_(0,Ly)`. -/
private lemma cl_partY {u g : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hTu : magneticTranslation 0 e B 0 Ly u = u) (hTg : magneticTranslation 0 e B 0 Ly g = g) :
    ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, conj (u x t) * kineticY 0 e B g x t =
      ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, conj (kineticY 0 e B u x t) * g x t := by
  have hu2 := landauLadder_contDiff_two hu
  have hg2 := landauLadder_contDiff_two hg
  have hKu := contDiff_kineticY (α := 0) (e := e) (B := B) hu
  have hKg := contDiff_kineticY (α := 0) (e := e) (B := B) hg
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hfd : ∀ {f : ℝ → ℝ → ℂ}, ContDiff ℝ ∞ (Function.uncurry f) →
      Continuous (fun t => fderiv ℝ (Function.uncurry f) (x, t) (0, 1)) := fun hf =>
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.prodMk continuous_id)
  have hsl : ∀ {f : ℝ → ℝ → ℂ}, Continuous (Function.uncurry f) →
      Continuous (fun t => f x t) := fun hf => hf.comp (continuous_const.prodMk continuous_id)
  refine cl_ibp (-(I * (ℏ : ℝ))) (fun t => hasDerivAt_sliceY (hasFDerivAt_uncurry hu2 (x, t)))
    (fun t => hasDerivAt_sliceY (hasFDerivAt_uncurry hg2 (x, t))) (hfd hu) (hfd hg)
    ((continuous_conj.comp (hsl hu.continuous)).mul (hsl hKg.continuous))
    ((continuous_conj.comp (hsl hKu.continuous)).mul (hsl hg.continuous)) (fun t => ?_) ?_
  · rw [kineticY_apply 0 e B hg2, kineticY_apply 0 e B hu2]
    simp only [Function.uncurry_apply_pair, map_sub, map_mul, map_neg, conj_I, conj_ofReal]
    ring
  · have h1 := congrFun (congrFun hTu x) Ly
    have h2 := congrFun (congrFun hTg x) Ly
    simp only [magneticTranslation, sub_self, sub_zero] at h1 h2
    simp only [Function.uncurry_apply_pair]
    rw [← h1, ← h2, map_mul]
    linear_combination (conj (u x 0) * g x 0) * conj_phase_mul (magneticPhase 0 e B 0 Ly x Ly)


/-! ### The cell pairing as a bilinear form -/

/-- Iterated cell integral `∫₀^{Lx} ∫₀^{Ly} F`. -/
private noncomputable def clInt (Lx Ly : ℝ) (F : ℝ → ℝ → ℂ) : ℂ :=
  ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, F x t

/-- Pointwise pairing `conj u · g`. -/
private def clPr (u g : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ := fun x t => conj (u x t) * g x t

private lemma clInt_add {F G : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) :
    clInt Lx Ly (F + G) = clInt Lx Ly F + clInt Lx Ly G :=
  cl_add hF hG

private lemma clInt_smul (c : ℂ) (F : ℝ → ℝ → ℂ) :
    clInt Lx Ly (c • F) = c * clInt Lx Ly F :=
  cl_const_mul c F

private lemma clPr_cont {u g : ℝ → ℝ → ℂ} (hu : Continuous (Function.uncurry u))
    (hg : Continuous (Function.uncurry g)) : Continuous (Function.uncurry (clPr u g)) :=
  cl_cont hu hg

private lemma clPr_smul_cont (c : ℂ) {u g : ℝ → ℝ → ℂ} (hu : Continuous (Function.uncurry u))
    (hg : Continuous (Function.uncurry g)) : Continuous (Function.uncurry (c • clPr u g)) :=
  continuous_const.mul (cl_cont hu hg)

private lemma clX {u g : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hTu : magneticTranslation 0 e B Lx 0 u = u) (hTg : magneticTranslation 0 e B Lx 0 g = g) :
    clInt Lx Ly (clPr u (kineticX 0 e B g)) = clInt Lx Ly (clPr (kineticX 0 e B u) g) :=
  cl_partX hu hg hTu hTg

private lemma clY {u g : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hTu : magneticTranslation 0 e B 0 Ly u = u) (hTg : magneticTranslation 0 e B 0 Ly g = g) :
    clInt Lx Ly (clPr u (kineticY 0 e B g)) = clInt Lx Ly (clPr (kineticY 0 e B u) g) :=
  cl_partY hu hg hTu hTg

/-! ### Magnetic periodicity is preserved by `Πₓ`, `Π_y`, `a` -/

private lemma cl_kX_T {a b : ℝ} {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ))
    (hT : magneticTranslation 0 e B a b ψ = ψ) :
    magneticTranslation 0 e B a b (kineticX 0 e B ψ) = kineticX 0 e B ψ := by
  have h := kineticX_magneticTranslation (α := 0) (e := e) (B := B) (a := a) (b := b) (ψ := ψ) (fun x y =>
    (hasDerivAt_sliceX (hasFDerivAt_uncurry (landauLadder_contDiff_two hψ) (x, y))).differentiableAt)
  rw [hT] at h
  exact h.symm

private lemma cl_kY_T {a b : ℝ} {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ))
    (hT : magneticTranslation 0 e B a b ψ = ψ) :
    magneticTranslation 0 e B a b (kineticY 0 e B ψ) = kineticY 0 e B ψ := by
  have h := kineticY_magneticTranslation (α := 0) (e := e) (B := B) (a := a) (b := b) (ψ := ψ) (fun x y =>
    (hasDerivAt_sliceY (hasFDerivAt_uncurry (landauLadder_contDiff_two hψ) (x, y))).differentiableAt)
  rw [hT] at h
  exact h.symm

private lemma cl_lower_T {a b : ℝ} {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ))
    (hT : magneticTranslation 0 e B a b ψ = ψ) :
    magneticTranslation 0 e B a b (ladderLower 0 e B ψ) = ladderLower 0 e B ψ := by
  rw [← ladderLower_magneticTranslation_of_contDiff (landauLadder_contDiff_two hψ), hT]

/-! ### Symmetry of `H` and adjointness of `a`, `a†` on the cell -/

private lemma cl_H (m : ℝ) {u g : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hTu1 : magneticTranslation 0 e B Lx 0 u = u) (hTu2 : magneticTranslation 0 e B 0 Ly u = u)
    (hTg1 : magneticTranslation 0 e B Lx 0 g = g) (hTg2 : magneticTranslation 0 e B 0 Ly g = g) :
    clInt Lx Ly (clPr u (magneticHamiltonian 0 m e B g)) =
      clInt Lx Ly (clPr (magneticHamiltonian 0 m e B u) g) := by
  have hXu := contDiff_kineticX (α := 0) (e := e) (B := B) hu
  have hXg := contDiff_kineticX (α := 0) (e := e) (B := B) hg
  have hYu := contDiff_kineticY (α := 0) (e := e) (B := B) hu
  have hYg := contDiff_kineticY (α := 0) (e := e) (B := B) hg
  have h1 : clPr u (magneticHamiltonian 0 m e B g) = (2 * (m : ℂ))⁻¹ •
      (clPr u (kineticX 0 e B (kineticX 0 e B g)) + clPr u (kineticY 0 e B (kineticY 0 e B g))) := by
    funext x t
    simp only [clPr, magneticHamiltonian, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have h2 : clPr (magneticHamiltonian 0 m e B u) g = (2 * (m : ℂ))⁻¹ •
      (clPr (kineticX 0 e B (kineticX 0 e B u)) g + clPr (kineticY 0 e B (kineticY 0 e B u)) g) := by
    funext x t
    simp only [clPr, magneticHamiltonian, Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_div₀,
      map_add, map_mul, conj_ofReal, map_ofNat]
    ring
  rw [h1, h2, clInt_smul, clInt_smul,
    clInt_add (clPr_cont hu.continuous (contDiff_kineticX hXg).continuous)
      (clPr_cont hu.continuous (contDiff_kineticY hYg).continuous),
    clInt_add (clPr_cont (contDiff_kineticX hXu).continuous hg.continuous)
      (clPr_cont (contDiff_kineticY hYu).continuous hg.continuous),
    clX hu hXg hTu1 (cl_kX_T hg hTg1), clX hXu hg (cl_kX_T hu hTu1) hTg1,
    clY hu hYg hTu2 (cl_kY_T hg hTg2), clY hYu hg (cl_kY_T hu hTu2) hTg2]

private lemma cl_lower_adj {u g : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hTu1 : magneticTranslation 0 e B Lx 0 u = u) (hTu2 : magneticTranslation 0 e B 0 Ly u = u)
    (hTg1 : magneticTranslation 0 e B Lx 0 g = g) (hTg2 : magneticTranslation 0 e B 0 Ly g = g) :
    clInt Lx Ly (clPr (ladderLower 0 e B u) g) = clInt Lx Ly (clPr u (ladderRaise 0 e B g)) := by
  have hXu := contDiff_kineticX (α := 0) (e := e) (B := B) hu
  have hXg := contDiff_kineticX (α := 0) (e := e) (B := B) hg
  have hYu := contDiff_kineticY (α := 0) (e := e) (B := B) hu
  have hYg := contDiff_kineticY (α := 0) (e := e) (B := B) hg
  have h1 : clPr (ladderLower 0 e B u) g = (ladderScale e B : ℂ) • clPr (kineticX 0 e B u) g +
      (-I * (ladderScale e B : ℂ)) • clPr (kineticY 0 e B u) g := by
    funext x t
    simp only [clPr, ladderLower, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_add,
      conj_ofReal, conj_I]
    ring
  have h2 : clPr u (ladderRaise 0 e B g) = (ladderScale e B : ℂ) • clPr u (kineticX 0 e B g) +
      (-I * (ladderScale e B : ℂ)) • clPr u (kineticY 0 e B g) := by
    funext x t
    simp only [clPr, ladderRaise, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2, clInt_add (clPr_smul_cont _ hXu.continuous hg.continuous)
      (clPr_smul_cont _ hYu.continuous hg.continuous),
    clInt_add (clPr_smul_cont _ hu.continuous hXg.continuous)
      (clPr_smul_cont _ hu.continuous hYg.continuous),
    clInt_smul, clInt_smul, clInt_smul, clInt_smul, clX hu hg hTu1 hTg1, clY hu hg hTu2 hTg2]

private lemma cl_raise_adj {u g : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hTu1 : magneticTranslation 0 e B Lx 0 u = u) (hTu2 : magneticTranslation 0 e B 0 Ly u = u)
    (hTg1 : magneticTranslation 0 e B Lx 0 g = g) (hTg2 : magneticTranslation 0 e B 0 Ly g = g) :
    clInt Lx Ly (clPr (ladderRaise 0 e B u) g) = clInt Lx Ly (clPr u (ladderLower 0 e B g)) := by
  have hXu := contDiff_kineticX (α := 0) (e := e) (B := B) hu
  have hXg := contDiff_kineticX (α := 0) (e := e) (B := B) hg
  have hYu := contDiff_kineticY (α := 0) (e := e) (B := B) hu
  have hYg := contDiff_kineticY (α := 0) (e := e) (B := B) hg
  have h1 : clPr (ladderRaise 0 e B u) g = (ladderScale e B : ℂ) • clPr (kineticX 0 e B u) g +
      (I * (ladderScale e B : ℂ)) • clPr (kineticY 0 e B u) g := by
    funext x t
    simp only [clPr, ladderRaise, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_sub,
      conj_ofReal, conj_I]
    ring
  have h2 : clPr u (ladderLower 0 e B g) = (ladderScale e B : ℂ) • clPr u (kineticX 0 e B g) +
      (I * (ladderScale e B : ℂ)) • clPr u (kineticY 0 e B g) := by
    funext x t
    simp only [clPr, ladderLower, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2, clInt_add (clPr_smul_cont _ hXu.continuous hg.continuous)
      (clPr_smul_cont _ hYu.continuous hg.continuous),
    clInt_add (clPr_smul_cont _ hu.continuous hXg.continuous)
      (clPr_smul_cont _ hu.continuous hYg.continuous),
    clInt_smul, clInt_smul, clInt_smul, clInt_smul, clX hu hg hTu1 hTg1, clY hu hg hTu2 hTg2]

/-- `a†a` is symmetric on the cell. -/
private lemma cl_number_adj {u g : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hTu1 : magneticTranslation 0 e B Lx 0 u = u) (hTu2 : magneticTranslation 0 e B 0 Ly u = u)
    (hTg1 : magneticTranslation 0 e B Lx 0 g = g) (hTg2 : magneticTranslation 0 e B 0 Ly g = g) :
    clInt Lx Ly (clPr (ladderRaise 0 e B (ladderLower 0 e B u)) g) =
      clInt Lx Ly (clPr u (ladderRaise 0 e B (ladderLower 0 e B g))) := by
  rw [cl_raise_adj (contDiff_ladderLower hu) hg (cl_lower_T hu hTu1) (cl_lower_T hu hTu2) hTg1 hTg2,
    cl_lower_adj hu (contDiff_ladderLower hg) hTu1 hTu2 (cl_lower_T hg hTg1) (cl_lower_T hg hTg2)]

private lemma clPr_smul_right (c : ℂ) (u g : ℝ → ℝ → ℂ) : clPr u (c • g) = c • clPr u g := by
  funext x t
  simp only [clPr, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Positivity of the cell norm -/

private lemma cl_normsq (ψ : ℝ → ℝ → ℂ) :
    clInt Lx Ly (clPr ψ ψ) = ((∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, ‖ψ x t‖ ^ 2 : ℝ) : ℂ) := by
  have h : ∀ x t, clPr ψ ψ x t = ((‖ψ x t‖ ^ 2 : ℝ) : ℂ) := fun x t => by
    rw [clPr, Complex.conj_mul', ofReal_pow]
  simp only [clInt, h, intervalIntegral.integral_ofReal]

private lemma cl_nonneg (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (ψ : ℝ → ℝ → ℂ) :
    0 ≤ ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, ‖ψ x t‖ ^ 2 :=
  intervalIntegral.integral_nonneg hLx fun _ _ =>
    intervalIntegral.integral_nonneg hLy fun _ _ => by positivity

private lemma cl_zero_on {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hf : Continuous f)
    (hnn : ∀ x, 0 ≤ f x) (h0 : ∫ x in (0:ℝ)..b, f x = 0) : ∀ x ∈ Icc 0 b, f x = 0 := by
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hb.le
    (Filter.Eventually.of_forall fun x => hnn x) (hf.intervalIntegrable 0 b)).1 h0
  have hae' : f =ᵐ[volume.restrict (Icc 0 b)] 0 := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hEq := Measure.eqOn_Icc_of_ae_eq (μ := volume) hb.ne hae' hf.continuousOn
    continuous_zero.continuousOn
  exact fun x hx => by simpa using hEq hx

private lemma cl_reduce {P : ℝ → Prop} {L : ℝ} (hL : 0 < L) (hP : ∀ s, P s ↔ P (s - L))
    (s : ℝ) : ∃ s₀ ∈ Icc 0 L, (P s ↔ P s₀) := by
  have hj : ∀ j : ℤ, ∀ s, P (s + j * L) ↔ P s := by
    intro j
    induction j using Int.induction_on with
    | zero => intro s; simp
    | succ i ih =>
      intro s
      rw [hP (s + ((i : ℤ) + 1 : ℤ) * L),
        show s + (((i : ℤ) + 1 : ℤ) : ℝ) * L - L = s + ((i : ℤ) : ℝ) * L by push_cast; ring]
      exact ih s
    | pred i ih =>
      intro s
      rw [← ih s, hP (s + ((-(i : ℤ) : ℤ) : ℝ) * L),
        show s + ((-(i : ℤ) : ℤ) : ℝ) * L - L = s + ((-(i : ℤ) - 1 : ℤ) : ℝ) * L by push_cast; ring]
  refine ⟨s - ⌊s / L⌋ * L, ⟨?_, ?_⟩, ?_⟩
  · have := Int.floor_le (s / L)
    rw [le_div_iff₀ hL] at this
    linarith
  · have := Int.lt_floor_add_one (s / L)
    rw [div_lt_iff₀ hL] at this
    linarith
  · have := hj ⌊s / L⌋ (s - ⌊s / L⌋ * L)
    rwa [sub_add_cancel] at this

private lemma cl_shiftX {ψ : ℝ → ℝ → ℂ} (hT : magneticTranslation 0 e B Lx 0 ψ = ψ) (x y : ℝ) :
    ψ x y = 0 ↔ ψ (x - Lx) y = 0 := by
  have h := congrFun (congrFun hT x) y
  simp only [magneticTranslation, sub_zero] at h
  rw [← h, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]

private lemma cl_shiftY {ψ : ℝ → ℝ → ℂ} (hT : magneticTranslation 0 e B 0 Ly ψ = ψ) (x y : ℝ) :
    ψ x y = 0 ↔ ψ x (y - Ly) = 0 := by
  have h := congrFun (congrFun hT x) y
  simp only [magneticTranslation, sub_zero] at h
  rw [← h, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]

private lemma cl_zero_ext (hLx : 0 < Lx) (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ}
    (hTx : magneticTranslation 0 e B Lx 0 ψ = ψ) (hTy : magneticTranslation 0 e B 0 Ly ψ = ψ)
    (h0 : ∀ x ∈ Icc 0 Lx, ∀ t ∈ Icc 0 Ly, ψ x t = 0) : ψ = 0 := by
  funext x y
  obtain ⟨x₀, hx₀, hx⟩ := cl_reduce (P := fun s => ψ s y = 0) hLx (fun s => cl_shiftX hTx s y) x
  obtain ⟨y₀, hy₀, hy⟩ := cl_reduce (P := fun s => ψ x₀ s = 0) hLy (fun s => cl_shiftY hTy x₀ s) y
  exact hx.2 (hy.2 (h0 x₀ hx₀ y₀ hy₀))

private lemma cl_pos (hLx : 0 < Lx) (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ}
    (hψ : Continuous (Function.uncurry ψ))
    (hTx : magneticTranslation 0 e B Lx 0 ψ = ψ) (hTy : magneticTranslation 0 e B 0 Ly ψ = ψ)
    (hne : ψ ≠ 0) : 0 < ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, ‖ψ x t‖ ^ 2 := by
  have hc2 : Continuous (Function.uncurry fun x t => ‖ψ x t‖ ^ 2) := hψ.norm.pow 2
  have hG : Continuous fun x => ∫ t in (0:ℝ)..Ly, ‖ψ x t‖ ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 0 Ly
  have hGnn : ∀ x, 0 ≤ ∫ t in (0:ℝ)..Ly, ‖ψ x t‖ ^ 2 := fun x =>
    intervalIntegral.integral_nonneg hLy.le fun t _ => by positivity
  refine lt_of_le_of_ne (cl_nonneg hLx.le hLy.le ψ) fun h => hne ?_
  have hG0 := cl_zero_on hLx hG hGnn h.symm
  refine cl_zero_ext hLx hLy hTx hTy fun x hx t ht => ?_
  have hs : Continuous fun t => ‖ψ x t‖ ^ 2 := hc2.comp (continuous_const.prodMk continuous_id)
  have := cl_zero_on hLy hs (fun t => by positivity) (hG0 x hx) t ht
  simpa using this

/-! ### The number operator has natural-number eigenvalues on the torus -/

private lemma cl_raise_zero : ladderRaise 0 e B (0 : ℝ → ℝ → ℂ) = 0 := by
  simpa using ladderRaise_smul (α := 0) (e := e) (B := B) 0 (0 : ℝ → ℝ → ℂ)

private lemma cl_re_nonneg (hLx : 0 < Lx) (hLy : 0 < Ly) {lam : ℂ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ))
    (hTx : magneticTranslation 0 e B Lx 0 ψ = ψ) (hTy : magneticTranslation 0 e B 0 Ly ψ = ψ)
    (hne : ψ ≠ 0) (hN : ladderRaise 0 e B (ladderLower 0 e B ψ) = lam • ψ) : 0 ≤ lam.re := by
  have hadj := cl_lower_adj (Ly := Ly) hψ (contDiff_ladderLower hψ) hTx hTy
    (cl_lower_T hψ hTx) (cl_lower_T hψ hTy)
  rw [hN, clPr_smul_right, clInt_smul, cl_normsq, cl_normsq] at hadj
  have hr := cl_pos hLx hLy hψ.continuous hTx hTy hne
  have hr' := cl_nonneg hLx.le hLy.le (ladderLower 0 e B ψ)
  have hlam : lam = (((∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, ‖ladderLower 0 e B ψ x t‖ ^ 2) /
      ∫ x in (0:ℝ)..Lx, ∫ t in (0:ℝ)..Ly, ‖ψ x t‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_div, hadj, mul_div_cancel_right₀ _ (ofReal_ne_zero.2 hr.ne')]
  rw [hlam, ofReal_re]
  exact div_nonneg hr' hr.le

private lemma cl_number_nat (hCharge : 0 < e) (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly) :
    ∀ (k : ℕ) (lam : ℂ) (ψ : ℝ → ℝ → ℂ), ContDiff ℝ ∞ (Function.uncurry ψ) →
      magneticTranslation 0 e B Lx 0 ψ = ψ → magneticTranslation 0 e B 0 Ly ψ = ψ → ψ ≠ 0 →
      ladderRaise 0 e B (ladderLower 0 e B ψ) = lam • ψ → lam.re < k → ∃ n : ℕ, lam = n := by
  intro k
  induction k with
  | zero =>
    intro lam ψ hψ h1 h2 hne hN hk
    have := cl_re_nonneg hLx hLy hψ h1 h2 hne hN
    push_cast at hk
    linarith
  | succ k ih =>
    intro lam ψ hψ h1 h2 hne hN hk
    by_cases h0 : ladderLower 0 e B ψ = 0
    · refine ⟨0, ?_⟩
      rw [h0, cl_raise_zero] at hN
      have := (smul_eq_zero.1 hN.symm).resolve_right hne
      simpa using this
    · have hL := contDiff_ladderLower (α := 0) (e := e) (B := B) hψ
      have hN' : ladderRaise 0 e B (ladderLower 0 e B (ladderLower 0 e B ψ)) =
          (lam - 1) • ladderLower 0 e B ψ := by
        have hc := ladderLower_ladderRaise_eq (α := 0) hCharge hField (landauLadder_contDiff_two hL)
        rw [hN, ladderLower_smul] at hc
        rw [sub_smul, one_smul, hc, add_sub_cancel_right]
      have hk' : (lam - 1).re < k := by
        simp only [sub_re, one_re]
        push_cast at hk
        linarith
      obtain ⟨n, hn⟩ := ih (lam - 1) (ladderLower 0 e B ψ) hL (cl_lower_T hψ h1)
        (cl_lower_T hψ h2) h0 hN' hk'
      exact ⟨n + 1, by push_cast; linear_combination hn⟩

private lemma cl_cov_of_mem {m : ℝ} {n : ℕ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n) :
    ContDiff ℝ ∞ (Function.uncurry ψ) ∧ magneticTranslation 0 e B Lx 0 ψ = ψ ∧
      magneticTranslation 0 e B 0 Ly ψ = ψ := by
  obtain ⟨hlev, hcov⟩ := Submodule.mem_inf.1 hψ
  exact ⟨(mem_landauLevelSpace.1 hlev).1, by simpa using hcov (Lx, 0) (by simp),
    by simpa using hcov (0, Ly) (by simp)⟩

end CellL2

/-! ## Public results -/

/-- **`H` is symmetric on the `L²` torus cell.** For smooth magnetic-periodic `u`, `g` on the
`Lx × Ly` torus (Landau gauge), `⟨u, H g⟩ = ⟨H u, g⟩` in `L²(cell)`. -/
theorem landau_torus_hamiltonian_symmetric {m e B Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {u g : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hTux : magneticTranslation 0 e B Lx 0 u = u) (hTuy : magneticTranslation 0 e B 0 Ly u = u)
    (hTgx : magneticTranslation 0 e B Lx 0 g = g) (hTgy : magneticTranslation 0 e B 0 Ly g = g) :
    ∫ p in Ioc 0 Lx ×ˢ Ioc 0 Ly, conj (u p.1 p.2) * magneticHamiltonian 0 m e B g p.1 p.2 =
      ∫ p in Ioc 0 Lx ×ˢ Ioc 0 Ly, conj (magneticHamiltonian 0 m e B u p.1 p.2) * g p.1 p.2 := by
  have hHc : ∀ {f : ℝ → ℝ → ℂ}, ContDiff ℝ ∞ (Function.uncurry f) →
      Continuous (Function.uncurry (magneticHamiltonian 0 m e B f)) := fun hf =>
    ((contDiff_kineticX (contDiff_kineticX (α := 0) (e := e) (B := B) hf)).continuous.add
      (contDiff_kineticY (contDiff_kineticY (α := 0) (e := e) (B := B) hf)).continuous).div_const _
  rw [cl_set hLx.le hLy.le (cl_cont hu.continuous (hHc hg)),
    cl_set hLx.le hLy.le (cl_cont (hHc hu) hg.continuous)]
  exact cl_H m hu hg hTux hTuy hTgx hTgy

/-- **Distinct Landau levels are orthogonal in `L²` of the torus cell.** -/
theorem landau_torus_levels_orthogonal {m e B Lx Ly : ℝ} (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly) {n n' : ℕ} (hnn : n ≠ n')
    {ψ φ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n)
    (hφ : φ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n') :
    ∫ p in Ioc 0 Lx ×ˢ Ioc 0 Ly, conj (ψ p.1 p.2) * φ p.1 p.2 = 0 := by
  obtain ⟨hψs, hψ1, hψ2⟩ := cl_cov_of_mem hψ
  obtain ⟨hφs, hφ1, hφ2⟩ := cl_cov_of_mem hφ
  have key := cl_number_adj (Lx := Lx) (Ly := Ly) hψs hφs hψ1 hψ2 hφ1 hφ2
  rw [ladderRaise_ladderLower_of_mem hMass hCharge hField (Submodule.mem_inf.1 hψ).1,
    ladderRaise_ladderLower_of_mem hMass hCharge hField (Submodule.mem_inf.1 hφ).1] at key
  have e1 : clPr ((n : ℂ) • ψ) φ = (n : ℂ) • clPr ψ φ := by
    funext x t
    simp only [clPr, Pi.smul_apply, smul_eq_mul, map_mul, map_natCast]
    ring
  rw [e1, clPr_smul_right, clInt_smul, clInt_smul] at key
  have hne : (n : ℂ) ≠ n' := by exact_mod_cast hnn
  have hz : clInt Lx Ly (clPr ψ φ) = 0 := by
    have h := sub_eq_zero.2 key
    rw [← sub_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)
  rw [cl_set hLx.le hLy.le (cl_cont hψs.continuous hφs.continuous)]
  exact hz

/-- **The Landau levels are the only energies on the torus.** Every nonzero smooth
magnetic-periodic solution of `H ψ = E ψ` (`E ∈ ℂ`) has `E = ħω_c(n + 1/2)` for some `n`, and lies in
that level's torus space. -/
theorem landau_torus_eigenvalue_mem_level {m e B Lx Ly : ℝ} (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly) {E : ℂ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ))
    (hTx : magneticTranslation 0 e B Lx 0 ψ = ψ) (hTy : magneticTranslation 0 e B 0 Ly ψ = ψ)
    (hne : ψ ≠ 0) (hH : magneticHamiltonian 0 m e B ψ = E • ψ) :
    ∃ n : ℕ, E = landauLevel m e B n ∧
      ψ ∈ landauCovariantLevelSpace 0 m e B ({(Lx, 0), (0, Ly)} : Set (ℝ × ℝ)) (fun _ => 1) n := by
  have hwpos : 0 < (ℏ : ℝ) * cyclotronFrequency m e B := by
    have := ℏ_pos
    simp only [cyclotronFrequency]
    positivity
  have hw0 : ((((ℏ : ℝ) * cyclotronFrequency m e B : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.2 hwpos.ne'
  have hinv := mul_inv_cancel₀ hw0
  have hN : ladderRaise 0 e B (ladderLower 0 e B ψ) =
      (E / (((ℏ : ℝ) * cyclotronFrequency m e B : ℝ) : ℂ) - 1 / 2) • ψ := by
    funext x y
    have h := congrFun (congrFun hH x) y
    rw [magneticHamiltonian_eq_ladder 0 m e B hCharge hField (landauLadder_contDiff_two hψ)] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [div_eq_mul_inv]
    linear_combination ((((ℏ : ℝ) * cyclotronFrequency m e B : ℝ) : ℂ))⁻¹ * h -
      (ladderRaise 0 e B (ladderLower 0 e B ψ) x y + 1 / 2 * ψ x y) * hinv
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ,
      lam = E / (((ℏ : ℝ) * cyclotronFrequency m e B : ℝ) : ℂ) - 1 / 2 := ⟨_, rfl⟩
  rw [← hlam] at hN
  have hceil := Nat.le_ceil lam.re
  obtain ⟨n, hn⟩ := cl_number_nat hCharge hField hLx hLy (⌈lam.re⌉₊ + 1) lam ψ hψ hTx hTy hne hN
    (by push_cast; linarith)
  rw [hlam] at hn
  have hE : E = landauLevel m e B n := by
    have h2 : E / (((ℏ : ℝ) * cyclotronFrequency m e B : ℝ) : ℂ) = n + 1 / 2 := by
      linear_combination hn
    rw [div_eq_iff hw0] at h2
    rw [h2, landauLevel]
    push_cast
    ring
  refine ⟨n, hE, Submodule.mem_inf.2 ⟨mem_landauLevelSpace.2 ⟨hψ, by rw [hH, hE]⟩, ?_⟩⟩
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · simpa using hTx
  · simpa using hTy

end Coelestis.AdvancedQuantum
