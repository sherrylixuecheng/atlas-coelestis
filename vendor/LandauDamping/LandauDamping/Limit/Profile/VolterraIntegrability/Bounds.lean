import LandauDamping.Limit.Existence.Barrier.L2Class
import LandauDamping.Limit.Existence.Continuity

/-!
# P22 Layer E item E3, part 1 — the two uniform pointwise bounds

`Limit.volterra_hprofile_of_solution` (`Limit/Profile/Volterra.lean:200`) carries eight named
integrability hypotheses. Every one of them is an integral of a **Gaussian in `ξ` times one of the
two terms of `eq:reg-profile`**, so the whole block reduces to two pointwise statements, proved
here:

* `Limit.norm_regBg_le_envBound` — the background term is bounded by
  `Limit.volterraBgBound d C_W S S_{f⁰}`, **uniformly in `(s, ξ)` and in the mode**;
* `Limit.norm_regQuad_le_envBound` — the quadratic term is bounded by
  `Limit.volterraNlBound d hε C_W S s`, uniformly in `ξ` and in the mode, with the single
  `(1 + |s|)` that the streaming symbol `i(ξ − s·k)` costs.

## Why each is bounded, and where the `ε > 0` is spent

The background term collapses to a **single** lattice term (`Limit.shearDot_of_homogeneous`,
the equilibrium is spatially homogeneous), so no summability enters; its `η`-growth is the one
power `|(ξ − s·k)_j|` of `∇_v f̂⁰`, which the equilibrium's envelope pays for at order `q0 + 1`
(`Limit.MomentData.hf0env` is stated at exactly that order for exactly this reason).

The quadratic term is a lattice sum, and it is **finite**: `Limit.fieldCoeff` carries the mode
cutoff `Π_ε`, whose support is finite (`FieldTrace.finite_support_Pieps`, packaged as
`Limit.regModes`). Its `η`-growth is the streaming symbol's one power `‖ξ − s·k‖ ≤ (1+|s|)⟨k,ξ⟩`,
and the *outer* Gaussian symbol `σ_ε(k,ξ)` pays for exactly that one power with the explicit
constant `ε⁻¹` (`Limit.bracket_mul_sepsSymbol_le`). Both mechanisms are unavailable at `ε = 0`.

## Interval and regime

Every `d`, every `0 < ε`, every real `s` (**no sign condition** — the `(1 + |s|)` is two-sided),
every mode `k`, every velocity frequency `ξ`, every kernel symbol `W` obeying `ass:P00-potential`
with `C_W > 0` and `γ ≥ 1`. The envelope order needs only `0 ≤ q0`; the threshold `d < q0` is
spent downstream, in `Limit/Profile/VolterraIntegrability/Continuity.lean`.

## Source

`IntakeTex/P11_*`: the `hprofile` slot of `LandauDamping.Density.volterra_flat`. The bounds
themselves are class constructs and carry no source label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The two named constants -/

/-- **The uniform bound on `eq:reg-profile`'s background term**, `d·C_W·S·S_{f⁰}`: `d` components,
each a field coefficient (`≤ C_W·S`) against a velocity-gradient fibre (`≤ S_{f⁰}`).

`ε`-free, `s`-free, `k`-free, `ξ`-free. -/
def volterraBgBound (d : ℕ) (C_W S Sf0 : ℝ) : ℝ := (d : ℝ) * (C_W * S) * Sf0

theorem volterraBgBound_nonneg {C_W S Sf0 : ℝ} (hCW : 0 ≤ C_W) (hS : 0 ≤ S) (hSf0 : 0 ≤ Sf0) :
    0 ≤ volterraBgBound d C_W S Sf0 := by
  rw [volterraBgBound]; positivity

/-- **The uniform bound on `eq:reg-profile`'s quadratic term** at time `s`,

    #supp Π_ε · d · C_W · S² · (1 + |s|) · ε⁻¹ .

The three factors are the three mechanisms of the module docstring: the finite mode support, the
two envelope legs (field and datum), and the Gaussian gain `⟨k,ξ⟩σ_ε(k,ξ) ≤ ε⁻¹` against the
streaming symbol's `(1 + |s|)⟨k,ξ⟩`. It is `k`-free and `ξ`-free, and grows linearly in `|s|`. -/
def volterraNlBound (d : ℕ) {ε : ℝ} (hε : 0 < ε) (C_W S s : ℝ) : ℝ :=
  ((regModes (d := d) hε).card : ℝ) * ((d : ℝ) * (C_W * S) * S) * ((1 + |s|) * ε⁻¹)

theorem volterraNlBound_nonneg {ε : ℝ} (hε : 0 < ε) {C_W S s : ℝ} (hCW : 0 ≤ C_W)
    (hS : 0 ≤ S) : 0 ≤ volterraNlBound d hε C_W S s := by
  rw [volterraNlBound]
  have h1 : (0 : ℝ) ≤ 1 + |s| := by positivity
  have h2 : (0 : ℝ) ≤ ε⁻¹ := by positivity
  positivity

/-- Both bounds are monotone in the datum's envelope budget, which is what lets a **window**
constant (one `S` for every time in `[0, T]`) replace the time-graded budget the barrier
produces. -/
theorem volterraBgBound_le {C_W S S' Sf0 : ℝ} (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0)
    (hSS : S ≤ S') : volterraBgBound d C_W S Sf0 ≤ volterraBgBound d C_W S' Sf0 := by
  rw [volterraBgBound, volterraBgBound]
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  gcongr

/-- The quadratic bound is monotone in the budget **and** in `|s|`, the two directions a window
constant needs. -/
theorem volterraNlBound_le {ε : ℝ} (hε : 0 < ε) {C_W S S' s s' : ℝ} (hCW : 0 ≤ C_W)
    (hS : 0 ≤ S) (hSS : S ≤ S') (hss : |s| ≤ |s'|) :
    volterraNlBound d hε C_W S s ≤ volterraNlBound d hε C_W S' s' := by
  have hS'0 : (0 : ℝ) ≤ S' := le_trans hS hSS
  have hcard : (0 : ℝ) ≤ ((regModes (d := d) hε).card : ℝ) := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have heps : (0 : ℝ) ≤ ε⁻¹ := by positivity
  have h1 : (d : ℝ) * (C_W * S) * S ≤ (d : ℝ) * (C_W * S') * S' := by gcongr
  have h2 : (1 + |s|) * ε⁻¹ ≤ (1 + |s'|) * ε⁻¹ := by gcongr
  have hpos1 : (0 : ℝ) ≤ (d : ℝ) * (C_W * S) * S :=
    mul_nonneg (mul_nonneg hd0 (mul_nonneg hCW hS)) hS
  have hpos2 : (0 : ℝ) ≤ (1 + |s|) * ε⁻¹ := by positivity
  rw [volterraNlBound, volterraNlBound]
  gcongr

/-! ## The equilibrium's velocity gradient at `α = 0`

The `α = 0` collapse itself is the landed `Limit.gradVCoeff_zero_apply`
(`Limit/Existence/Continuity.lean`): the Leibniz remainder dies by its own coefficient
`(α_j : ℂ) = 0`, leaving the bare velocity gradient `i·v_j·f̂⁰(m, v)`. -/

/-- **The one power of `η` that `∇_v f̂⁰` costs is paid by the equilibrium's envelope at
`q0 + 1`.** `|v_j| ≤ ‖v‖ ≤ ⟨0, v⟩ ≤ ⟨0, v⟩^{q0+1}`, and the envelope at that order bounds the
product by `S_{f⁰}` outright.

This is why `Limit.MomentData.hf0env` is stated one order above the datum's. -/
theorem norm_gradVCoeff_zero_le {q0 Sf0 : ℝ} (hq0 : 0 ≤ q0)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0env : EnvBound (q0 + 1) Sf0 (f0 0))
    (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖gradVCoeff f0 0 j 0 v‖ ≤ Sf0 := by
  have hcoord : ‖((v j : ℝ) : ℂ)‖ ≤ mixedBracket (0 : LatticeVec d) v := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (norm_le_mixedBracket (0 : LatticeVec d) v)
    have h := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ) v j
    rwa [Real.norm_eq_abs] at h
  have hmb1 : mixedBracket (0 : LatticeVec d) v
      ≤ mixedBracket (0 : LatticeVec d) v ^ (q0 + 1) := by
    have h := mixedBracket_rpow_le_rpow (σ₁ := (1 : ℝ)) (σ₂ := q0 + 1) (by linarith)
      (0 : LatticeVec d) v
    rwa [Real.rpow_one] at h
  have hbd := hf0env (0 : LatticeVec d) v
  rw [gradVCoeff_zero_apply]
  calc ‖Complex.I * ((v j : ℝ) : ℂ) * f0 0 0 v‖
      = ‖((v j : ℝ) : ℂ)‖ * ‖f0 0 0 v‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    _ ≤ mixedBracket (0 : LatticeVec d) v ^ (q0 + 1) * ‖f0 0 0 v‖ :=
        mul_le_mul_of_nonneg_right (le_trans hcoord hmb1) (norm_nonneg _)
    _ ≤ Sf0 := hbd

/-! ## The background term -/

/-- The homogeneous collapse of the background term at `α = 0`, in the single-term form the
bound and the continuity argument both consume. -/
theorem regBg_zero_apply (ε : ℝ) (W : LatticeVec d → ℂ) (s : ℝ) (b : MixedCoeffField d d)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (β : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 β m η = 0)
    (k : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)) :
    regBg ε W s b (gradVCoeff f0 0) k ξ
      = ∑ j : Fin d, fieldCoeff ε W b s k j
          * gradVCoeff f0 0 j 0 (ξ - s • latticeToEuclidean k) := by
  have hg : ∀ (j : Fin d) (m : LatticeVec d), m ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), gradVCoeff f0 0 j m η = 0 := by
    intro j m hm η
    rw [gradVCoeff_apply, hf0hom 0 m hm η, hf0hom (0 - Pi.single j 1) m hm η]
    ring
  rw [regBg]
  exact shearDot_of_homogeneous s (fieldCoeff ε W b s) (gradVCoeff f0 0) hg k ξ

/-- **The background term's uniform bound.** `‖Bg(s)(k,ξ)‖ ≤ d·C_W·S·S_{f⁰}`, with no
dependence on `s`, `k` or `ξ`.

Regime: every real `s`, every `k`, every `ξ`; `0 ≤ q0` only. -/
theorem norm_regBg_le_envBound {ε q0 C_W gamma S Sf0 : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    {b : MixedCoeffField d d} (henv : EnvBound q0 S b)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (β : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 β m η = 0)
    (hf0env : EnvBound (q0 + 1) Sf0 (f0 0))
    (s : ℝ) (k : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖regBg ε W s b (gradVCoeff f0 0) k ξ‖ ≤ volterraBgBound d C_W S Sf0 := by
  classical
  have hS0 : (0 : ℝ) ≤ S := henv.nonneg
  have hCWS : (0 : ℝ) ≤ C_W * S := mul_nonneg hCW.le hS0
  have hbd : ∀ j : Fin d,
      ‖fieldCoeff ε W b s k j * gradVCoeff f0 0 j 0 (ξ - s • latticeToEuclidean k)‖
        ≤ C_W * S * Sf0 := by
    intro j
    rw [norm_mul]
    exact mul_le_mul (norm_fieldCoeff_le_of_envBound hε hq0 hCW hgam W hW henv s k j)
      (norm_gradVCoeff_zero_le hq0 hf0env j _) (norm_nonneg _) hCWS
  rw [regBg_zero_apply ε W s b hf0hom k ξ, volterraBgBound]
  calc ‖∑ j : Fin d, fieldCoeff ε W b s k j
          * gradVCoeff f0 0 j 0 (ξ - s • latticeToEuclidean k)‖
      ≤ ∑ j : Fin d, ‖fieldCoeff ε W b s k j
          * gradVCoeff f0 0 j 0 (ξ - s • latticeToEuclidean k)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, C_W * S * Sf0 := Finset.sum_le_sum fun j _ => hbd j
    _ = (d : ℝ) * (C_W * S) * Sf0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ## The quadratic term -/

/-- **`Π_ε` makes the quadratic term's lattice sum finite.** Off `Limit.regModes` every field
coefficient vanishes (`Limit.fieldCoeff_eq_zero_of_not_mem_regModes`), so the `tsum` of
`Limit.regQuad_apply` is the `Finset` sum over the cutoff's support. No summability hypothesis. -/
theorem regQuad_eq_finsum {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ) (s : ℝ)
    (b : MixedCoeffField d d) (k : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)) :
    regQuad ε W s b k ξ
      = (sepsSymbol ε k ξ : ℂ) * ∑ l ∈ regModes (d := d) hε,
          (∑ j : Fin d, fieldCoeff ε W b s l j * Nonlinear.dtSymbol s k ξ j)
            * ((sepsSymbol ε (k - l) (ξ - s • latticeToEuclidean l) : ℝ) : ℂ)
            * b (k - l) (ξ - s • latticeToEuclidean l) := by
  classical
  rw [regQuad_apply]
  congr 1
  refine tsum_eq_sum ?_
  intro l hl
  have hz : ∀ j : Fin d, fieldCoeff ε W b s l j = 0 := fun j =>
    fieldCoeff_eq_zero_of_not_mem_regModes hε W b s hl j
  simp [hz]

/-- **The Gaussian gain against the streaming symbol.**
`σ_ε(k,ξ)·‖ξ − s·k‖ ≤ (1 + |s|)·ε⁻¹`: the shift costs `(1 + |s|)` powers of nothing and one power
of `⟨k,ξ⟩`, and `Limit.bracket_mul_sepsSymbol_le` pays for that one power. -/
theorem sepsSymbol_mul_norm_shift_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) (k : LatticeVec d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    sepsSymbol ε k ξ * ‖ξ - s • latticeToEuclidean k‖ ≤ (1 + |s|) * ε⁻¹ := by
  have habs : (0 : ℝ) ≤ |s| := abs_nonneg s
  have hmb : (0 : ℝ) ≤ mixedBracket k ξ := mixedBracket_nonneg k ξ
  have hsmul : ‖s • latticeToEuclidean (d := d) k‖ = |s| * latticeNorm k := by
    rw [norm_smul, Real.norm_eq_abs]
    rfl
  have hshift : ‖ξ - s • latticeToEuclidean k‖ ≤ (1 + |s|) * mixedBracket k ξ := by
    have h1 : ‖ξ‖ ≤ mixedBracket k ξ := norm_le_mixedBracket k ξ
    have h3 : latticeNorm k ≤ mixedBracket k ξ := latticeNorm_le_mixedBracket k ξ
    calc ‖ξ - s • latticeToEuclidean k‖
        ≤ ‖ξ‖ + ‖s • latticeToEuclidean (d := d) k‖ := norm_sub_le _ _
      _ = ‖ξ‖ + |s| * latticeNorm k := by rw [hsmul]
      _ ≤ mixedBracket k ξ + |s| * mixedBracket k ξ := by
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h3 habs)
      _ = (1 + |s|) * mixedBracket k ξ := by ring
  have hgain : mixedBracket k ξ * sepsSymbol ε k ξ ≤ ε⁻¹ := bracket_mul_sepsSymbol_le hε k ξ
  calc sepsSymbol ε k ξ * ‖ξ - s • latticeToEuclidean k‖
      ≤ sepsSymbol ε k ξ * ((1 + |s|) * mixedBracket k ξ) :=
        mul_le_mul_of_nonneg_left hshift (sepsSymbol_nonneg ε k ξ)
    _ = (1 + |s|) * (mixedBracket k ξ * sepsSymbol ε k ξ) := by ring
    _ ≤ (1 + |s|) * ε⁻¹ := mul_le_mul_of_nonneg_left hgain (by linarith)

/-- **The quadratic term's uniform bound**, at fixed time `s`:
`‖Q(s)(k,ξ)‖ ≤ #supp Π_ε · d · C_W · S² · (1+|s|) · ε⁻¹`, with no dependence on `k` or `ξ`.

Regime: every real `s`, every `k`, every `ξ`; `0 ≤ q0` only. -/
theorem norm_regQuad_le_envBound {ε q0 C_W gamma S : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    {b : MixedCoeffField d d} (henv : EnvBound q0 S b)
    (s : ℝ) (k : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖regQuad ε W s b k ξ‖ ≤ volterraNlBound d hε C_W S s := by
  classical
  have hS0 : (0 : ℝ) ≤ S := henv.nonneg
  have hCWS : (0 : ℝ) ≤ C_W * S := mul_nonneg hCW.le hS0
  set v : EuclideanSpace ℝ (Fin d) := ξ - s • latticeToEuclidean k with hv
  set A : ℝ := (d : ℝ) * (C_W * S) * S with hA
  have hA0 : (0 : ℝ) ≤ A := by
    rw [hA]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hCWS) hS0
  have hDv : (0 : ℝ) ≤ (d : ℝ) * (C_W * S) * ‖v‖ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hCWS) (norm_nonneg _)
  -- the streaming symbol, componentwise
  have hdt : ∀ j : Fin d, ‖Nonlinear.dtSymbol s k ξ j‖ ≤ ‖v‖ := by
    intro j
    rw [Nonlinear.dtSymbol_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have h := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ) v j
    rwa [Real.norm_eq_abs] at h
  -- the inner component sum, at every mode of the cutoff's support
  have hinner : ∀ l : LatticeVec d,
      ‖∑ j : Fin d, fieldCoeff ε W b s l j * Nonlinear.dtSymbol s k ξ j‖
        ≤ (d : ℝ) * (C_W * S) * ‖v‖ := by
    intro l
    have hb : ∀ j : Fin d, ‖fieldCoeff ε W b s l j * Nonlinear.dtSymbol s k ξ j‖
        ≤ C_W * S * ‖v‖ := by
      intro j
      rw [norm_mul]
      exact mul_le_mul (norm_fieldCoeff_le_of_envBound hε hq0 hCW hgam W hW henv s l j)
        (hdt j) (norm_nonneg _) hCWS
    calc ‖∑ j : Fin d, fieldCoeff ε W b s l j * Nonlinear.dtSymbol s k ξ j‖
        ≤ ∑ j : Fin d, ‖fieldCoeff ε W b s l j * Nonlinear.dtSymbol s k ξ j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin d, C_W * S * ‖v‖ := Finset.sum_le_sum fun j _ => hb j
      _ = (d : ℝ) * (C_W * S) * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- one summand of the finite lattice sum
  have hterm : ∀ l : LatticeVec d,
      ‖(∑ j : Fin d, fieldCoeff ε W b s l j * Nonlinear.dtSymbol s k ξ j)
          * ((sepsSymbol ε (k - l) (ξ - s • latticeToEuclidean l) : ℝ) : ℂ)
          * b (k - l) (ξ - s • latticeToEuclidean l)‖ ≤ A * ‖v‖ := by
    intro l
    have hsig : ‖((sepsSymbol ε (k - l) (ξ - s • latticeToEuclidean l) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sepsSymbol_nonneg ε (k - l) (ξ - s • latticeToEuclidean l))]
      exact sepsSymbol_le_one ε _ _
    have hbb : ‖b (k - l) (ξ - s • latticeToEuclidean l)‖ ≤ S := henv.norm_le hq0 _ _
    rw [norm_mul, norm_mul]
    calc ‖∑ j : Fin d, fieldCoeff ε W b s l j * Nonlinear.dtSymbol s k ξ j‖
            * ‖((sepsSymbol ε (k - l) (ξ - s • latticeToEuclidean l) : ℝ) : ℂ)‖
            * ‖b (k - l) (ξ - s • latticeToEuclidean l)‖
        ≤ ((d : ℝ) * (C_W * S) * ‖v‖) * 1 * S := by
          refine mul_le_mul (mul_le_mul (hinner l) hsig (norm_nonneg _) hDv) hbb
            (norm_nonneg _) ?_
          rw [mul_one]
          exact hDv
      _ = A * ‖v‖ := by rw [hA]; ring
  -- the finite lattice sum
  have hsum : ‖∑ l ∈ regModes (d := d) hε,
      (∑ j : Fin d, fieldCoeff ε W b s l j * Nonlinear.dtSymbol s k ξ j)
        * ((sepsSymbol ε (k - l) (ξ - s • latticeToEuclidean l) : ℝ) : ℂ)
        * b (k - l) (ξ - s • latticeToEuclidean l)‖
      ≤ ((regModes (d := d) hε).card : ℝ) * (A * ‖v‖) := by
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ l ∈ regModes (d := d) hε,
          ‖(∑ j : Fin d, fieldCoeff ε W b s l j * Nonlinear.dtSymbol s k ξ j)
            * ((sepsSymbol ε (k - l) (ξ - s • latticeToEuclidean l) : ℝ) : ℂ)
            * b (k - l) (ξ - s • latticeToEuclidean l)‖
        ≤ ∑ _l ∈ regModes (d := d) hε, A * ‖v‖ :=
          Finset.sum_le_sum fun l _ => hterm l
      _ = ((regModes (d := d) hε).card : ℝ) * (A * ‖v‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsigk : ‖((sepsSymbol ε k ξ : ℝ) : ℂ)‖ = sepsSymbol ε k ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sepsSymbol_nonneg ε k ξ)]
  have hcardA : (0 : ℝ) ≤ ((regModes (d := d) hε).card : ℝ) * A :=
    mul_nonneg (Nat.cast_nonneg _) hA0
  rw [regQuad_eq_finsum hε W s b k ξ, volterraNlBound, norm_mul, hsigk]
  calc sepsSymbol ε k ξ * ‖∑ l ∈ regModes (d := d) hε,
        (∑ j : Fin d, fieldCoeff ε W b s l j * Nonlinear.dtSymbol s k ξ j)
          * ((sepsSymbol ε (k - l) (ξ - s • latticeToEuclidean l) : ℝ) : ℂ)
          * b (k - l) (ξ - s • latticeToEuclidean l)‖
      ≤ sepsSymbol ε k ξ * (((regModes (d := d) hε).card : ℝ) * (A * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hsum (sepsSymbol_nonneg ε k ξ)
    _ = ((regModes (d := d) hε).card : ℝ) * A * (sepsSymbol ε k ξ * ‖v‖) := by ring
    _ ≤ ((regModes (d := d) hε).card : ℝ) * A * ((1 + |s|) * ε⁻¹) :=
        mul_le_mul_of_nonneg_left (sepsSymbol_mul_norm_shift_le hε s k ξ) hcardA

end

end Limit

end LandauDamping
