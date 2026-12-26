import Coelestis.ClassicalMechanics.Rutherford

/-!
# CM-12 · Orientation of the asymptotes of repulsive Coulomb motion

**What changes against CM-12.9.** CM-12.9 shows that along Newton's equation with the
repulsive Coulomb force `κ r/|r|³` and positive energy the distance diverges as `t → ±∞` and the
cosine of the angle `φ` between `r(t)` and the Laplace–Runge–Lenz vector `A` tends to `1/e`.
Which of the two asymptotes `φ = ±arccos(1/e)` is incoming and which outgoing was taken, and the
deflection angle was the angle between the asymptotes by definition. Here both are derived.

**Setting.** Mass `m > 0`, force constant `κ > 0`, a global solution of `m v̇ = κ r/|r|³`
(CM-01 `IsKeplerMotion m (−κ)`), conserved angular momentum `L ≠ 0`, Laplace–Runge–Lenz vector
`A`, energy `E > 0`, eccentricity `e = |A|/(m κ)`. In the orbital plane take the orthonormal pair
`Â = A/|A|` and `ŵ = (L × A)/|L × A|`.

**Results.**
* CM-12.10: the transverse coordinate `r · (L × A)/|r|` (that is `|L||A| sin φ`) is strictly
  increasing in time, for every repulsive motion with `L ≠ 0`; the polar angle measured from `A`
  increases monotonically.
* CM-12.11: with `E > 0`, the unit direction `r(t)/|r(t)|` tends to
  `u₋ = (1/e) Â − √(1 − 1/e²) ŵ` as `t → −∞` and to `u₊ = (1/e) Â + √(1 − 1/e²) ŵ` as `t → +∞`,
  and the angle between the incoming direction of motion `−u₋` and the outgoing direction `u₊`
  is `arccos(−u₋ · u₊) = π − 2 arccos(1/e)`, the deflection angle of CM-12.3.

**Proof sketch.** With `w = L × A` the Binet–Cauchy identity and `r × v = L/m`, `r · L = 0`
give `|r|²(v · w) − (r · w)(r · v) = (r · A)|L|²/m`, and the orbit identity
`r · A = |L|² + m κ |r| > 0`, so the derivative of `r · w/|r|` is positive. Because `A`, `w`, `L`
are orthogonal with `|w| = |L||A|`, every vector of the orbital plane decomposes along `Â` and
`ŵ`; hence `C² + S² = 1` for the two direction cosines `C`, `S`. The monotone bounded `S` has
limits at `±∞`, their squares are `1 − 1/e²` by CM-12.9, and strict monotonicity separates them,
so they are `∓√(1 − 1/e²)`.

Not covered: the limits of the velocity direction (the angle here is between the asymptotic
position directions, the asymptotes of the orbit), existence of trajectories, and the
identification of `dσ/dΩ`, which stays the definition of CM-12.7.

Catalogue id: CM-12. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix Filter Topology Set Real

/-- Unit vector along the asymptote of the repulsive Coulomb orbit through the state `(x, y)`
(position, velocity) for force constant `κ`: `(1/e) Â + σ √(1 − 1/e²) ŵ`, with `Â = A/|A|`,
`ŵ = (L × A)/|L × A|` and `1/e = m κ/|A|`. The choice `σ = −1` is the incoming asymptote and
`σ = 1` the outgoing one. -/
noncomputable def repulsiveAsymptoteDirection (m κ : ℝ) (x y : Fin 3 → ℝ) (σ : ℝ) :
    Fin 3 → ℝ :=
  (m * κ / keplerNorm (laplaceRungeLenz m (-κ) x y)) •
      ((keplerNorm (laplaceRungeLenz m (-κ) x y))⁻¹ • laplaceRungeLenz m (-κ) x y) +
    (σ * √(1 - (m * κ / keplerNorm (laplaceRungeLenz m (-κ) x y)) ^ 2)) •
      ((keplerNorm (keplerAngularMomentum m x y ⨯₃ laplaceRungeLenz m (-κ) x y))⁻¹ •
        (keplerAngularMomentum m x y ⨯₃ laplaceRungeLenz m (-κ) x y))

/-- Binet–Cauchy step: with `L = x × (m y)` and `w = L × a`,
`m (|x|²(y · w) − (x · w)(x · y)) = (x · a)|L|²`. -/
private theorem orientation_numerator (m : ℝ) (x y a : Fin 3 → ℝ) :
    m * ((y ⬝ᵥ ((x ⨯₃ (m • y)) ⨯₃ a)) * (x ⬝ᵥ x) -
        (x ⬝ᵥ ((x ⨯₃ (m • y)) ⨯₃ a)) * (x ⬝ᵥ y)) =
      (x ⬝ᵥ a) * ((x ⨯₃ (m • y)) ⬝ᵥ (x ⨯₃ (m • y))) := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  simp
  ring

/-- Lagrange identity `|L × A|² = |L|²|A|² − (L · A)²`. -/
private theorem orientation_lagrange (l a : Fin 3 → ℝ) :
    (l ⨯₃ a) ⬝ᵥ (l ⨯₃ a) = (l ⬝ᵥ l) * (a ⬝ᵥ a) - (l ⬝ᵥ a) ^ 2 := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three]
  simp
  ring

/-- Decomposition of a vector orthogonal to `l` along `a` and `l × a` when `a · l = 0`. -/
private theorem orientation_decomp (l a x : Fin 3 → ℝ) (hla : a ⬝ᵥ l = 0)
    (hxl : x ⬝ᵥ l = 0) :
    ((l ⬝ᵥ l) * (a ⬝ᵥ a)) • x = ((x ⬝ᵥ a) * (l ⬝ᵥ l)) • a + (x ⬝ᵥ (l ⨯₃ a)) • (l ⨯₃ a) := by
  have hla' : a 0 * l 0 + a 1 * l 1 + a 2 * l 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hla
  have hxl' : x 0 * l 0 + x 1 * l 1 + x 2 * l 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hxl
  funext i
  fin_cases i <;>
    simp [cross_apply, dotProduct, Fin.sum_univ_three] <;>
    first
    | linear_combination
        (x 0 * (a 0 * l 0 + a 1 * l 1 + a 2 * l 2) - a 0 * (l 0 * x 0 + l 1 * x 1 + l 2 * x 2) -
          l 0 * (a 0 * x 0 + a 1 * x 1 + a 2 * x 2)) * hla' +
        (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * l 0 * hxl'
    | linear_combination
        (x 1 * (a 0 * l 0 + a 1 * l 1 + a 2 * l 2) - a 1 * (l 0 * x 0 + l 1 * x 1 + l 2 * x 2) -
          l 1 * (a 0 * x 0 + a 1 * x 1 + a 2 * x 2)) * hla' +
        (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * l 1 * hxl'
    | linear_combination
        (x 2 * (a 0 * l 0 + a 1 * l 1 + a 2 * l 2) - a 2 * (l 0 * x 0 + l 1 * x 1 + l 2 * x 2) -
          l 2 * (a 0 * x 0 + a 1 * x 1 + a 2 * x 2)) * hla' +
        (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * l 2 * hxl'

/-- Dot product of the two asymptote combinations of an orthonormal pair. -/
private theorem orientation_dot_pair (X Y : Fin 3 → ℝ) (hXX : X ⬝ᵥ X = 1) (hYY : Y ⬝ᵥ Y = 1)
    (hXY : X ⬝ᵥ Y = 0) (c s : ℝ) :
    -((c • X + (-1 * s) • Y) ⬝ᵥ (c • X + (1 * s) • Y)) = s * s - c ^ 2 := by
  have hYX : Y ⬝ᵥ X = 0 := by rw [dotProduct_comm]; exact hXY
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hXX,
    hYY, hXY, hYX]
  ring

private theorem orientation_norm_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < keplerNorm x := by
  unfold keplerNorm
  apply Real.sqrt_pos.2
  rcases lt_or_eq_of_le (rutherford_dot_self_nonneg x) with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) hx

/-- **The polar angle from `A` increases (CM-12.10).** Along Newton's equation with the
repulsive Coulomb force `κ r/|r|³` and nonzero angular momentum `L`, the transverse coordinate
`r(t) · (L × A)/|r(t)|` is strictly increasing in time. -/
theorem repulsive_transverse_strictMono {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v)
    (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) :
    StrictMono (fun t => r t ⬝ᵥ (keplerAngularMomentum m (r 0) (v 0) ⨯₃
      laplaceRungeLenz m (-κ) (r 0) (v 0)) / keplerNorm (r t)) := by
  set L := keplerAngularMomentum m (r 0) (v 0) with hLdef
  set A := laplaceRungeLenz m (-κ) (r 0) (v 0) with hAdef
  set w := L ⨯₃ A with hwdef
  have hDeriv (t : ℝ) : HasDerivAt (fun s => r s ⬝ᵥ w / keplerNorm (r s))
      (((v t ⬝ᵥ w) * keplerNorm (r t) -
        (r t ⬝ᵥ w) * ((v t ⬝ᵥ r t + r t ⬝ᵥ v t) / (2 * √(r t ⬝ᵥ r t)))) /
        keplerNorm (r t) ^ 2) t := by
    have hn := orientation_norm_pos (hK.ne_zero t)
    have hnum : HasDerivAt (fun s => r s ⬝ᵥ w) (v t ⬝ᵥ w) t := by
      have h := rutherford_hasDerivAt_dot (hK.hasDerivAt_pos t) (hasDerivAt_const t w)
      simpa using h
    have hdd := rutherford_hasDerivAt_dot (hK.hasDerivAt_pos t) (hK.hasDerivAt_pos t)
    have hsq0 : r t ⬝ᵥ r t ≠ 0 := by
      intro h0; exact hK.ne_zero t (dotProduct_self_eq_zero.mp h0)
    have hden : HasDerivAt (fun s => keplerNorm (r s))
        ((v t ⬝ᵥ r t + r t ⬝ᵥ v t) / (2 * √(r t ⬝ᵥ r t))) t := hdd.sqrt hsq0
    exact hnum.div hden hn.ne'
  apply strictMono_of_deriv_pos
  intro t
  rw [(hDeriv t).deriv]
  have hn := orientation_norm_pos (hK.ne_zero t)
  have hsq := rutherford_keplerNorm_sq (r t)
  have hsqrt : √(r t ⬝ᵥ r t) = keplerNorm (r t) := rfl
  rw [hsqrt, dotProduct_comm (v t) (r t)]
  -- the numerator identity at time `t`
  have hLt := kepler_angularMomentum_const hK t
  have hAt := kepler_laplaceRungeLenz_const hm hK t
  have hKey := orientation_numerator m (r t) (v t) A
  have hLeq : r t ⨯₃ (m • v t) = L := hLt
  rw [hLeq] at hKey
  have hOrbit := position_dot_laplaceRungeLenz m (-κ) (r t) (v t)
  rw [hAt, hLt] at hOrbit
  have hLL : 0 < L ⬝ᵥ L := by
    have := orientation_norm_pos hL
    rw [← rutherford_keplerNorm_sq]; positivity
  have hrA : 0 < r t ⬝ᵥ A := by
    rw [hOrbit]
    have := pow_pos (orientation_norm_pos hL) 2
    nlinarith [mul_pos (mul_pos hm hκ) hn]
  have hNumPos : 0 < (v t ⬝ᵥ w) * (r t ⬝ᵥ r t) - (r t ⬝ᵥ w) * (r t ⬝ᵥ v t) := by
    have hprod : 0 < m * ((v t ⬝ᵥ w) * (r t ⬝ᵥ r t) - (r t ⬝ᵥ w) * (r t ⬝ᵥ v t)) := by
      rw [hKey]; exact mul_pos hrA hLL
    exact pos_of_mul_pos_right hprod hm.le
  have hEq : ((v t ⬝ᵥ w) * keplerNorm (r t) -
        (r t ⬝ᵥ w) * ((r t ⬝ᵥ v t + r t ⬝ᵥ v t) / (2 * keplerNorm (r t)))) /
        keplerNorm (r t) ^ 2 =
      ((v t ⬝ᵥ w) * (r t ⬝ᵥ r t) - (r t ⬝ᵥ w) * (r t ⬝ᵥ v t)) / keplerNorm (r t) ^ 3 := by
    rw [← hsq]
    field_simp
    ring
  rw [hEq]
  positivity

/-- **Incoming and outgoing asymptotes and the deflection angle (CM-12.11).** Along Newton's
equation with the repulsive Coulomb force `κ r/|r|³`, positive energy and nonzero angular
momentum, the direction `r(t)/|r(t)|` tends to the incoming asymptote
`u₋ = (1/e) Â − √(1 − 1/e²) ŵ` as `t → −∞` and to the outgoing asymptote
`u₊ = (1/e) Â + √(1 − 1/e²) ŵ` as `t → +∞`, and the angle between the incoming direction of
motion `−u₋` and `u₊` is the deflection angle `π − 2 arccos(1/e)`, `e = |A|/(m κ)`. -/
theorem repulsive_asymptote_directions {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m (-κ) r v)
    (hE : 0 < keplerEnergy m (-κ) (r 0) (v 0))
    (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) :
    Tendsto (fun t => (keplerNorm (r t))⁻¹ • r t) atBot
        (𝓝 (repulsiveAsymptoteDirection m κ (r 0) (v 0) (-1))) ∧
      Tendsto (fun t => (keplerNorm (r t))⁻¹ • r t) atTop
        (𝓝 (repulsiveAsymptoteDirection m κ (r 0) (v 0) 1)) ∧
      Real.arccos (-(repulsiveAsymptoteDirection m κ (r 0) (v 0) (-1) ⬝ᵥ
          repulsiveAsymptoteDirection m κ (r 0) (v 0) 1)) =
        deflectionAngle (keplerNorm (laplaceRungeLenz m (-κ) (r 0) (v 0)) / (m * κ)) := by
  set L := keplerAngularMomentum m (r 0) (v 0) with hLdef
  set A := laplaceRungeLenz m (-κ) (r 0) (v 0) with hAdef
  set w := L ⨯₃ A with hwdef
  set E := keplerEnergy m (-κ) (r 0) (v 0) with hEdef
  have hmk : 0 < m * κ := mul_pos hm hκ
  have hℓ : 0 < keplerNorm L := orientation_norm_pos hL
  have hLL : L ⬝ᵥ L = keplerNorm L ^ 2 := (rutherford_keplerNorm_sq L).symm
  have hAsq := laplaceRungeLenz_normSq m (-κ) hm.ne' (r 0) (v 0) (hK.ne_zero 0)
  -- `|A| > m κ > 0`
  have hAgt : m * κ < keplerNorm A := by
    have h2 : (m * κ) ^ 2 < keplerNorm A ^ 2 := by
      rw [hAsq]
      have : 0 < 2 * m * E * keplerNorm L ^ 2 := by positivity
      nlinarith
    have hA0 : 0 ≤ keplerNorm A := Real.sqrt_nonneg _
    nlinarith
  have ha : 0 < keplerNorm A := hmk.trans hAgt
  have hAA : A ⬝ᵥ A = keplerNorm A ^ 2 := (rutherford_keplerNorm_sq A).symm
  have hAL : A ⬝ᵥ L = 0 := laplaceRungeLenz_dot_angularMomentum m (-κ) (r 0) (v 0)
  have hww : w ⬝ᵥ w = keplerNorm L ^ 2 * keplerNorm A ^ 2 := by
    rw [hwdef, orientation_lagrange, dotProduct_comm L A, hAL, hLL, hAA]; ring
  have hwn : keplerNorm w = keplerNorm L * keplerNorm A := by
    rw [show keplerNorm w = √(w ⬝ᵥ w) from rfl, hww, ← mul_pow,
      Real.sqrt_sq (mul_nonneg hℓ.le ha.le)]
  have hwpos : 0 < keplerNorm w := by rw [hwn]; positivity
  have hAw : A ⬝ᵥ w = 0 := dot_cross_self L A
  set c := m * κ / keplerNorm A with hcdef
  have hc0 : 0 < c := div_pos hmk ha
  have hc1 : c < 1 := (div_lt_one ha).2 hAgt
  set d := 1 - c ^ 2 with hddef
  have hd : 0 < d := by nlinarith
  -- direction cosines
  set C : ℝ → ℝ := fun t => r t ⬝ᵥ A / (keplerNorm (r t) * keplerNorm A) with hCdef
  set S : ℝ → ℝ := fun t => r t ⬝ᵥ w / keplerNorm (r t) / keplerNorm w with hSdef
  have hDecomp (t : ℝ) :
      (keplerNorm (r t))⁻¹ • r t =
        C t • ((keplerNorm A)⁻¹ • A) + S t • ((keplerNorm w)⁻¹ • w) := by
    have hn := orientation_norm_pos (hK.ne_zero t)
    have hrL : r t ⬝ᵥ L = 0 := kepler_position_dot_angularMomentum hK t
    have h := orientation_decomp L A (r t) hAL hrL
    rw [hLL, hAA] at h
    have hk : (keplerNorm L ^ 2 * keplerNorm A ^ 2) ≠ 0 := by positivity
    have h' := congrArg (fun z => (keplerNorm L ^ 2 * keplerNorm A ^ 2)⁻¹ • z) h
    simp only [smul_add, smul_smul] at h'
    rw [inv_mul_cancel₀ hk, one_smul] at h'
    have e1 := congrArg (fun z => (keplerNorm (r t))⁻¹ • z) h'
    rw [e1]
    simp only [smul_add, smul_smul, hCdef, hSdef, hwn]
    congr 1
    · congr 1
      field_simp
    · congr 1
      first | (field_simp; done) | (field_simp; ring)
  have hPyth (t : ℝ) : C t ^ 2 + S t ^ 2 = 1 := by
    have hn := orientation_norm_pos (hK.ne_zero t)
    have hrL : r t ⬝ᵥ L = 0 := kepler_position_dot_angularMomentum hK t
    have h := orientation_decomp L A (r t) hAL hrL
    have hd2 := congrArg (fun z => z ⬝ᵥ r t) h
    simp only [smul_dotProduct, add_dotProduct, smul_eq_mul] at hd2
    rw [dotProduct_comm A (r t), dotProduct_comm w (r t), ← rutherford_keplerNorm_sq (r t),
      hLL, hAA] at hd2
    simp only [hCdef, hSdef, hwn]
    field_simp
    first
    | linear_combination (-2 : ℝ) * hd2
    | linear_combination (2 : ℝ) * hd2
    | linear_combination hd2
    | linear_combination -hd2
  -- limits of `C`
  have hEsc := repulsive_escape_asymptote hm hκ hK hE
  have hCtop : Tendsto C atTop (𝓝 c) := hEsc.2.2.1
  have hCbot : Tendsto C atBot (𝓝 c) := hEsc.2.2.2
  -- `S` is strictly monotone and bounded
  have hSmono : StrictMono S := by
    intro s t hst
    have := repulsive_transverse_strictMono hm hκ hK hL hst
    simp only [hSdef]
    exact div_lt_div_of_pos_right this hwpos
  have hSle (t : ℝ) : |S t| ≤ 1 := by
    have h := hPyth t
    have : S t ^ 2 ≤ 1 := by nlinarith [sq_nonneg (C t)]
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hBddA : BddAbove (range S) := ⟨1, by rintro _ ⟨t, rfl⟩; exact (abs_le.1 (hSle t)).2⟩
  have hBddB : BddBelow (range S) := ⟨-1, by rintro _ ⟨t, rfl⟩; exact (abs_le.1 (hSle t)).1⟩
  have hStop : Tendsto S atTop (𝓝 (⨆ t, S t)) := tendsto_atTop_ciSup hSmono.monotone hBddA
  have hSbot : Tendsto S atBot (𝓝 (⨅ t, S t)) := tendsto_atBot_ciInf hSmono.monotone hBddB
  set Sp := ⨆ t, S t with hSp
  set Sm := ⨅ t, S t with hSm
  have hSqLim {l : Filter ℝ} [l.NeBot] (hCl : Tendsto C l (𝓝 c)) (σ : ℝ)
      (hSl : Tendsto S l (𝓝 σ)) : σ ^ 2 = d := by
    have h1 : Tendsto (fun t => S t ^ 2) l (𝓝 (σ ^ 2)) := hSl.pow 2
    have h2 : Tendsto (fun t => S t ^ 2) l (𝓝 (1 - c ^ 2)) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub (hCl.pow 2)
      refine this.congr fun t => ?_
      have := hPyth t; linarith
    exact tendsto_nhds_unique h1 h2
  have hSp2 : Sp ^ 2 = d := hSqLim hCtop Sp hStop
  have hSm2 : Sm ^ 2 = d := hSqLim hCbot Sm hSbot
  have hlt : Sm < Sp := by
    have h0 : Sm ≤ S 0 := ciInf_le hBddB 0
    have h1 : S 1 ≤ Sp := le_ciSup hBddA 1
    have := hSmono (show (0 : ℝ) < 1 by norm_num)
    linarith
  have hSpm : Sp = -Sm := by
    have h : (Sp - Sm) * (Sp + Sm) = 0 := by nlinarith
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (by linarith)
    · linarith
  have hSpPos : 0 < Sp := by linarith
  have hSpEq : Sp = √d := by
    rw [← hSp2, Real.sqrt_sq hSpPos.le]
  have hSmEq : Sm = -√d := by linarith
  -- the vector limits
  have hVec {l : Filter ℝ} (σ : ℝ) (hCl : Tendsto C l (𝓝 c)) (hSl : Tendsto S l (𝓝 (σ * √d))) :
      Tendsto (fun t => (keplerNorm (r t))⁻¹ • r t) l
        (𝓝 (repulsiveAsymptoteDirection m κ (r 0) (v 0) σ)) := by
    have h := (hCl.smul_const ((keplerNorm A)⁻¹ • A)).add
      (hSl.smul_const ((keplerNorm w)⁻¹ • w))
    have hfun : (fun t => (keplerNorm (r t))⁻¹ • r t) =
        fun t => C t • ((keplerNorm A)⁻¹ • A) + S t • ((keplerNorm w)⁻¹ • w) :=
      funext hDecomp
    rw [hfun]
    exact h
  refine ⟨hVec (-1) hCbot (by rw [hSmEq] at hSbot; simpa using hSbot),
    hVec 1 hCtop (by rw [hSpEq] at hStop; simpa using hStop), ?_⟩
  -- the deflection angle
  have hDot : -(repulsiveAsymptoteDirection m κ (r 0) (v 0) (-1) ⬝ᵥ
      repulsiveAsymptoteDirection m κ (r 0) (v 0) 1) = 1 - 2 * c ^ 2 := by
    have hÂÂ : ((keplerNorm A)⁻¹ • A) ⬝ᵥ ((keplerNorm A)⁻¹ • A) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, hAA, smul_eq_mul, smul_eq_mul]; field_simp
    have hŵŵ : ((keplerNorm w)⁻¹ • w) ⬝ᵥ ((keplerNorm w)⁻¹ • w) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, ← rutherford_keplerNorm_sq w, smul_eq_mul,
        smul_eq_mul]
      field_simp
    have hÂŵ : ((keplerNorm A)⁻¹ • A) ⬝ᵥ ((keplerNorm w)⁻¹ • w) = 0 := by
      rw [smul_dotProduct, dotProduct_smul, hAw]; simp
    have h := orientation_dot_pair _ _ hÂÂ hŵŵ hÂŵ c (√d)
    rw [Real.mul_self_sqrt hd.le] at h
    have h2 : -(repulsiveAsymptoteDirection m κ (r 0) (v 0) (-1) ⬝ᵥ
        repulsiveAsymptoteDirection m κ (r 0) (v 0) 1) = d - c ^ 2 := h
    rw [h2, hddef]; ring
  rw [hDot]
  have hinv : 1 / (keplerNorm A / (m * κ)) = c := by rw [hcdef]; field_simp
  have hθ : deflectionAngle (keplerNorm A / (m * κ)) = π - 2 * Real.arccos c := by
    unfold deflectionAngle asymptoteAngle; rw [hinv]
  rw [hθ]
  have hcos : Real.cos (π - 2 * Real.arccos c) = 1 - 2 * c ^ 2 := by
    rw [Real.cos_pi_sub, Real.cos_two_mul, Real.cos_arccos (by linarith) hc1.le]; ring
  have hlo : 0 ≤ π - 2 * Real.arccos c := by
    have := Real.arccos_le_pi_div_two.2 hc0.le; linarith
  have hhi : π - 2 * Real.arccos c ≤ π := by
    have := Real.arccos_nonneg c; linarith
  rw [← hcos, Real.arccos_cos hlo hhi]

end Coelestis.ClassicalMechanics
