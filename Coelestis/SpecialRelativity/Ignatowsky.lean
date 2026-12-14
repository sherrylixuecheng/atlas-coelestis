import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Coelestis.SpecialRelativity.VelocityAddition

/-!
# SR-09 · Lorentz transformations from the relativity principle without the light postulate

**Theory.** Von Ignatowsky (1910), in the group-theoretic form of Lévy-Leblond (Am. J. Phys. 44,
271 (1976)): linear frame changes `Λ v` of `(t, x)` that move the primed origin with velocity `v`,
form a group, satisfy reciprocity `Λ (-v) = (Λ v)⁻¹` and isotropy `P Λ v P = Λ (-v)` and are
orthochronous, are `Λ v = γ(v) [[1, -K v], [-v, 1]]` with `γ(v) = 1/√(1 - K v²)` for one constant
`K`. `K = 0` is Galilean, `K = 1/c²` is the Lorentz boost (SR-02's `boostMatrix (v/c)` in
coordinates `(c t, x)`). The setting, hypotheses and what is not covered are described in
`CoelestisStatements/SpecialRelativity/Ignatowsky.lean`.

**Proof sketch.** Write `Λ v = [[a, b], [c, d]]`. The origin condition gives `c = -v d`; isotropy
gives `Λ (-v) = [[a, -b], [-c, d]]`; reciprocity then gives `a² - b c = d² - b c = 1` and
`c (a - d) = 0`, so `d ≠ 0` and, for `v ≠ 0`, `a = d = γ`, `c = -v γ`. Put `K(v) = -b/(v γ)`, so
`b = -K(v) v γ` and `γ² (1 - K(v) v²) = 1`. The diagonal entries of `Λ u Λ v = Λ w` must be equal,
which gives `u v γ_u γ_v (K(u) - K(v)) = 0`: `K` is the same for all nonzero velocities.
Orthochronicity `γ > 0` gives `γ = 1/√(1 - K v²)`. The second row of `Λ u Λ v = Λ w` gives the
composition law. The converse (SR-09.7) uses
`(1 + K u v)² - K (u + v)² = (1 - K u²)(1 - K v²)`.

Catalogue id SR-09 (propositions SR-09.1 … SR-09.7). Reuses SR-02's `boostMatrix` and `velAdd`
(`Coelestis.SpecialRelativity.VelocityAddition`) and Physlib's Lorentz factor `LorentzGroup.γ`.
-/

namespace Coelestis.SpecialRelativity

open Matrix

/-- The candidate frame change in coordinates `(t, x)` with constant `K`, factor `γ` and velocity
`v`: `γ [[1, -K v], [-v, 1]]`, i.e. `t' = γ (t - K v x)`, `x' = γ (x - v t)`. -/
def ignatowskyMatrix (K γ v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![γ, -(γ * K * v); -(γ * v), γ]

/-- The parity (space reflection) `x ↦ -x` in coordinates `(t, x)`. -/
def parity : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The hypotheses of Ignatowsky's theorem on a family `Λ v`, `v ∈ D`, of linear frame changes of
`(t, x)`; see the module docstring. -/
structure IgnatowskyFamily (D : Set ℝ) (Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  /-- Velocity zero is admissible. -/
  zero_mem : (0 : ℝ) ∈ D
  /-- The reversed velocity is admissible. -/
  neg_mem : ∀ v ∈ D, -v ∈ D
  /-- The primed origin moves with velocity `v`: events `x = v t` have `x' = 0`. -/
  origin : ∀ v ∈ D, ∀ t : ℝ, (Λ v *ᵥ ![t, v * t]) 1 = 0
  /-- Zero velocity is the identity. -/
  map_zero : Λ 0 = 1
  /-- Group property: composites of frame changes are frame changes. -/
  closed : ∀ u ∈ D, ∀ v ∈ D, ∃ w ∈ D, Λ u * Λ v = Λ w
  /-- Reciprocity: `Λ (-v)` is the inverse of `Λ v`. -/
  reciprocity : ∀ v ∈ D, Λ v * Λ (-v) = 1
  /-- Isotropy: the parity reverses the velocity. -/
  isotropy : ∀ v ∈ D, parity * Λ v * parity = Λ (-v)
  /-- Orthochronous: `t'` increases with `t` at the origin. -/
  orthochronous : ∀ v ∈ D, 0 < Λ v 0 0

/-- A positive `a` with `a² s = 1` is `1/√s`. -/
private lemma eq_one_div_sqrt {a s : ℝ} (ha : 0 < a) (hEq : a ^ 2 * s = 1) :
    a = 1 / Real.sqrt s := by
  have hs : s = (1 / a) ^ 2 := by
    field_simp
    linarith
  rw [hs, Real.sqrt_sq (by positivity)]
  field_simp

/-- The entries of a member of an Ignatowsky family: `d = a`, `c = -v a`, `a² + v a b = 1`. -/
private lemma family_entries {D : Set ℝ} {Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hFam : IgnatowskyFamily D Λ) {v : ℝ} (hv : v ∈ D) :
    Λ v 1 1 = Λ v 0 0 ∧ Λ v 1 0 = -(v * Λ v 0 0) ∧
      Λ v 0 0 ^ 2 + v * Λ v 0 0 * Λ v 0 1 = 1 := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [hFam.map_zero]
    simp
  have hO : Λ v 1 0 + Λ v 1 1 * v = 0 := by
    have := hFam.origin v hv 1
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  have hI := hFam.isotropy v hv
  have hI00 : Λ (-v) 0 0 = Λ v 0 0 := by
    rw [← hI]; simp [parity, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  have hI01 : Λ (-v) 0 1 = -Λ v 0 1 := by
    rw [← hI]; simp [parity, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  have hI10 : Λ (-v) 1 0 = -Λ v 1 0 := by
    rw [← hI]; simp [parity, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  have hI11 : Λ (-v) 1 1 = Λ v 1 1 := by
    rw [← hI]; simp [parity, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  have hR := hFam.reciprocity v hv
  have r00 := congrFun (congrFun hR 0) 0
  have r10 := congrFun (congrFun hR 1) 0
  have r11 := congrFun (congrFun hR 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hI00, hI01, hI10, hI11, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at r00 r10 r11
  have hd : Λ v 1 1 ≠ 0 := by
    intro hd0
    have hc0 : Λ v 1 0 = 0 := by rw [hd0] at hO; linarith
    rw [hd0, hc0] at r11
    norm_num at r11
  have hc : Λ v 1 0 ≠ 0 := by
    intro hc0
    rw [hc0] at hO
    exact mul_ne_zero hd hv0 (by linarith)
  have had : Λ v 0 0 = Λ v 1 1 := by
    have : Λ v 1 0 * (Λ v 0 0 - Λ v 1 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc
    · linarith
  have hcv : Λ v 1 0 = -(v * Λ v 0 0) := by rw [had]; linarith
  refine ⟨had.symm, hcv, ?_⟩
  rw [hcv] at r00
  linarith

/-- **SR-09.1 · Ignatowsky's theorem.** Under the relativity principle (group property),
reciprocity, isotropy and orthochronicity, there is one constant `K` with
`Λ v = γ(v) [[1, -K v], [-v, 1]]`, `γ(v) = 1/√(1 - K v²)` and `1 - K v² > 0`, for every `v ∈ D`. -/
theorem ignatowsky_theorem {D : Set ℝ} {Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hFam : IgnatowskyFamily D Λ) :
    ∃ K : ℝ, ∀ v ∈ D, 0 < 1 - K * v ^ 2 ∧
      Λ v = ignatowskyMatrix K (1 / Real.sqrt (1 - K * v ^ 2)) v := by
  classical
  set kOf : ℝ → ℝ := fun v => -Λ v 0 1 / (v * Λ v 0 0) with hkOf
  have hb : ∀ v ∈ D, v ≠ 0 → Λ v 0 1 = -(Λ v 0 0 * kOf v * v) := by
    intro v hv hv0
    have ha := (hFam.orthochronous v hv).ne'
    simp only [hkOf]
    field_simp
  -- `K(v)` does not depend on the nonzero velocity `v`.
  have hconst : ∀ u ∈ D, ∀ v ∈ D, u ≠ 0 → v ≠ 0 → kOf u = kOf v := by
    intro u hu v hv hu0 hv0
    obtain ⟨w, hw, hEq⟩ := hFam.closed u hu v hv
    have e00 := congrFun (congrFun hEq 0) 0
    have e11 := congrFun (congrFun hEq 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e11
    obtain ⟨hu11, hu10, -⟩ := family_entries hFam hu
    obtain ⟨hv11, hv10, -⟩ := family_entries hFam hv
    obtain ⟨hw11, -, -⟩ := family_entries hFam hw
    rw [hb u hu hu0, hv10] at e00
    rw [hb v hv hv0, hu10, hu11, hv11, hw11] at e11
    have hprod : (Λ u 0 0 * Λ v 0 0 * u * v) * (kOf u - kOf v) = 0 := by
      linear_combination e00 - e11
    have hne : Λ u 0 0 * Λ v 0 0 * u * v ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hFam.orthochronous u hu).ne'
        (hFam.orthochronous v hv).ne') hu0) hv0
    have := (mul_eq_zero.mp hprod).resolve_left hne
    linarith
  -- The form at a single velocity, for any `K` that agrees with `K(v)` when `v ≠ 0`.
  have hform : ∀ K : ℝ, ∀ v ∈ D, (v ≠ 0 → kOf v = K) →
      0 < 1 - K * v ^ 2 ∧ Λ v = ignatowskyMatrix K (1 / Real.sqrt (1 - K * v ^ 2)) v := by
    intro K v hv hK
    by_cases hv0 : v = 0
    · subst hv0
      refine ⟨by simp, ?_⟩
      rw [hFam.map_zero]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ignatowskyMatrix]
    have ha := hFam.orthochronous v hv
    obtain ⟨h11, h10, hsq⟩ := family_entries hFam hv
    have h01 := hb v hv hv0
    rw [hK hv0] at h01
    have hγ : Λ v 0 0 ^ 2 * (1 - K * v ^ 2) = 1 := by
      rw [h01] at hsq; linear_combination hsq
    have hpos : 0 < 1 - K * v ^ 2 := by
      by_contra hneg
      push Not at hneg
      have : Λ v 0 0 ^ 2 * (1 - K * v ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg
      linarith
    have hgam := eq_one_div_sqrt ha hγ
    refine ⟨hpos, ?_⟩
    rw [← hgam]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ignatowskyMatrix, h11, h10, h01]; ring
  by_cases hex : ∃ v₀ ∈ D, v₀ ≠ 0
  · obtain ⟨v₀, hv₀, hne⟩ := hex
    exact ⟨kOf v₀, fun v hv => hform _ v hv fun hv0 => hconst v hv v₀ hv₀ hv0 hne⟩
  · push Not at hex
    exact ⟨0, fun v hv => hform 0 v hv fun hv0 => absurd (hex v hv) hv0⟩

/-- **SR-09.2 · The constant `K` is unique** once some nonzero velocity is seen: two matrices of
Ignatowsky form with nonzero `γ` and the same nonzero `v` agree only if their constants agree. -/
theorem ignatowsky_K_unique {K K' γ γ' v : ℝ} (hγ : γ ≠ 0) (hv : v ≠ 0)
    (hEq : ignatowskyMatrix K γ v = ignatowskyMatrix K' γ' v) : K = K' := by
  have e00 := congrFun (congrFun hEq 0) 0
  have e01 := congrFun (congrFun hEq 0) 1
  simp only [ignatowskyMatrix, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one] at e00 e01
  subst e00
  have : (γ * v) * (K - K') = 0 := by linear_combination -e01
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hγ hv))

/-- **SR-09.3 · Composition law of velocities.** If three frame changes have Ignatowsky form with
the same `K` and `Λ u Λ v = Λ w`, then `1 + K u v > 0` and `w = (u + v)/(1 + K u v)`. -/
theorem ignatowsky_composition {K u v w : ℝ}
    (hu : 0 < 1 - K * u ^ 2) (hv : 0 < 1 - K * v ^ 2) (hw : 0 < 1 - K * w ^ 2)
    (hComp : ignatowskyMatrix K (1 / Real.sqrt (1 - K * u ^ 2)) u *
        ignatowskyMatrix K (1 / Real.sqrt (1 - K * v ^ 2)) v =
      ignatowskyMatrix K (1 / Real.sqrt (1 - K * w ^ 2)) w) :
    0 < 1 + K * u * v ∧ w = (u + v) / (1 + K * u * v) := by
  set gu := 1 / Real.sqrt (1 - K * u ^ 2) with hgu
  set gv := 1 / Real.sqrt (1 - K * v ^ 2) with hgv
  set gw := 1 / Real.sqrt (1 - K * w ^ 2) with hgw
  have hgu0 : 0 < gu := by positivity
  have hgv0 : 0 < gv := by positivity
  have hgw0 : 0 < gw := by positivity
  clear_value gu gv gw
  have e10 := congrFun (congrFun hComp 1) 0
  have e11 := congrFun (congrFun hComp 1) 1
  simp [ignatowskyMatrix, Matrix.mul_apply, Fin.sum_univ_two] at e10 e11
  have h11 : gw = gu * gv * (1 + K * u * v) := by rw [← e11]; ring
  have h10 : gw * w = gu * gv * (u + v) := by linear_combination e10
  have hpos : 0 < 1 + K * u * v := by
    by_contra hneg
    push Not at hneg
    have : gu * gv * (1 + K * u * v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    linarith
  refine ⟨hpos, ?_⟩
  rw [eq_div_iff hpos.ne']
  have : gu * gv * (w * (1 + K * u * v) - (u + v)) = 0 := by
    linear_combination h10 - w * h11
  have := (mul_eq_zero.mp this).resolve_left (by positivity)
  linarith

/-- **SR-09.4 · `K = 0` is the Galilean transformation** `t' = t`, `x' = x - v t`. -/
theorem ignatowsky_galilean (v : ℝ) :
    ignatowskyMatrix 0 (1 / Real.sqrt (1 - 0 * v ^ 2)) v = !![1, 0; -v, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ignatowskyMatrix]

/-- **SR-09.5 · `K = 1/c²` is the Lorentz boost.** For `c > 0` and `|v| < c`, in the coordinates
`(c t, x)` the Ignatowsky matrix with `K = 1/c²` is the SR-02 boost `boostMatrix (v/c)`, whose
factor is Physlib's `LorentzGroup.γ (v/c) = 1/√(1 - (v/c)²)`. -/
theorem ignatowsky_lorentz {c v : ℝ} (hc : 0 < c) (hv : |v| < c) :
    0 < 1 - (1 / c ^ 2) * v ^ 2 ∧
      diagonal ![c, 1] * ignatowskyMatrix (1 / c ^ 2) (1 / Real.sqrt (1 - (1 / c ^ 2) * v ^ 2)) v *
        diagonal ![1 / c, 1] = boostMatrix (v / c) := by
  have hsq : v ^ 2 < c ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hv (abs_nonneg v) two_ne_zero
  have hrw : 1 - (1 / c ^ 2) * v ^ 2 = 1 - (v / c) ^ 2 := by ring
  have hpos : 0 < 1 - (1 / c ^ 2) * v ^ 2 := by
    rw [hrw, div_pow, sub_pos, div_lt_one (by positivity)]; exact hsq
  refine ⟨hpos, ?_⟩
  rw [hrw]
  have hc0 := hc.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ignatowskyMatrix, boostMatrix, LorentzGroup.γ, Matrix.mul_apply,
      diagonal] <;> field_simp

/-- **SR-09.6 · For `K = 1/c²` the composition law is Einstein's velocity addition** (SR-02's
`velAdd` in units of `c`). -/
theorem ignatowsky_composition_lorentz {c u v : ℝ} (hc : 0 < c) :
    (u + v) / (1 + (1 / c ^ 2) * u * v) = c * velAdd (u / c) (v / c) := by
  have hc0 := hc.ne'
  have h1 : u / c * (v / c) = 1 / c ^ 2 * u * v := by field_simp
  rw [velAdd, h1, ← add_div, mul_div_assoc', mul_div_cancel₀ _ hc0]

/-- **SR-09.7 · Converse: every `K ≥ 0` occurs.** For `K ≥ 0` the Ignatowsky matrices
`v ↦ γ(v) [[1, -K v], [-v, 1]]` on the velocities `D = {v | K v² < 1}` (all of `ℝ` when `K = 0`)
satisfy every hypothesis of SR-09.1. -/
theorem ignatowskyFamily_of_nonneg {K : ℝ} (hK : 0 ≤ K) :
    IgnatowskyFamily {v : ℝ | K * v ^ 2 < 1}
      (fun v => ignatowskyMatrix K (1 / Real.sqrt (1 - K * v ^ 2)) v) := by
  refine
    { zero_mem := by simp
      neg_mem := fun v hv => by simpa using hv
      origin := fun v _ t => by
        simp [ignatowskyMatrix, mulVec, dotProduct, Fin.sum_univ_two]; ring
      map_zero := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ignatowskyMatrix]
      closed := ?_
      reciprocity := ?_
      isotropy := fun v _ => by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [ignatowskyMatrix, parity, Matrix.mul_apply, Fin.sum_univ_two]
      orthochronous := fun v hv => by
        have : 0 < 1 - K * v ^ 2 := by simp only [Set.mem_ofPred_eq] at hv; linarith
        show 0 < 1 / Real.sqrt (1 - K * v ^ 2)
        positivity }
  · intro u hu v hv
    simp only [Set.mem_ofPred_eq] at hu hv
    have hu0 : 0 ≤ K * u ^ 2 := by positivity
    have hv0 : 0 ≤ K * v ^ 2 := by positivity
    -- `|K u v| < 1`, so the denominator is positive.
    have hsq : (K * u * v) ^ 2 < 1 := by
      have : (K * u * v) ^ 2 = (K * u ^ 2) * (K * v ^ 2) := by ring
      rw [this]
      calc (K * u ^ 2) * (K * v ^ 2) ≤ (K * u ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hv.le hu0
        _ < 1 := by linarith
    have hden : 0 < 1 + K * u * v := by
      have := abs_lt_of_sq_lt_sq' (a := K * u * v) (b := 1) (by rw [one_pow]; exact hsq) zero_le_one
      linarith [this.1]
    set w := (u + v) / (1 + K * u * v) with hwdef
    have hkey : 1 - K * w ^ 2 = (1 - K * u ^ 2) * (1 - K * v ^ 2) / (1 + K * u * v) ^ 2 := by
      rw [hwdef]; field_simp; ring
    have hwpos : 0 < 1 - K * w ^ 2 := by
      rw [hkey]; apply div_pos (mul_pos (by linarith) (by linarith)); positivity
    refine ⟨w, by simp only [Set.mem_ofPred_eq]; linarith, ?_⟩
    set su := Real.sqrt (1 - K * u ^ 2) with hsu
    set sv := Real.sqrt (1 - K * v ^ 2) with hsv
    have hsu0 : 0 < su := Real.sqrt_pos.mpr (by linarith)
    have hsv0 : 0 < sv := Real.sqrt_pos.mpr (by linarith)
    have hsw : Real.sqrt (1 - K * w ^ 2) = su * sv / (1 + K * u * v) := by
      rw [hkey, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_mul (by linarith),
        Real.sqrt_sq hden.le]
    have hden2 : 1 + K * v * u ≠ 0 := by rw [mul_right_comm]; exact hden.ne'
    have hden3 : 1 + u * v * K ≠ 0 := by
      rw [show u * v * K = K * u * v by ring]; exact hden.ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ignatowskyMatrix, Matrix.mul_apply, Fin.sum_univ_two, hsw] <;>
      (try simp only [hwdef]) <;>
      field_simp [hden.ne', hden2, hden3, hsu0.ne', hsv0.ne'] <;> ring
  · intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    have hpos : 0 < 1 - K * v ^ 2 := by linarith
    have hs := Real.sq_sqrt hpos.le
    have hs0 := (Real.sqrt_pos.mpr hpos).ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ignatowskyMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> nlinarith [hs]

end Coelestis.SpecialRelativity
