import Coelestis.SoftMatter.FreelyJointedChain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic

/-!
# DD-11 · Vacancy self-diffusion on cubic lattices from a nearest-neighbour random walk (proof)

Proofs of the statements in `CoelestisStatements/DefectsDiffusion/LatticeRandomWalkDiffusion.lean`,
under the same names; see that file for the theory, the setting, the assumptions and what is not
covered.

**Proof sketch.**
1. *Jump sets.* The simple cubic, bcc and fcc nearest-neighbour vectors are listed explicitly
   (`6`, `8`, `12` vectors of length `a`, the bcc and fcc ones with components `a/√3` and `a/√2`).
   Their sum, their squared lengths and the nine entries of `∑ᵢ vᵢ vᵢᵀ` are computed coordinate by
   coordinate; `(a/√3)² = a²/3` and `(a/√2)² = a²/2` close the bcc and fcc cases.
2. *Mean-square displacement.* Because each jump set sums to zero and every vector has length `|a|`,
   PS-07's `Coelestis.SoftMatter.latticeChain_average` (expansion of `|∑ₖ v_{sₖ}|²` into
   `∑ₖ∑ₗ ⟨v_{sₖ}, v_{sₗ}⟩`, the cross terms vanishing after summing over the free step) gives
   `⟨∑ₖ v_{sₖ}⟩ = 0` and `⟨|∑ₖ v_{sₖ}|²⟩ = n a²` for the uniform average over `zⁿ` sequences.
3. *Einstein relation.* `D = ⟨r²⟩/(6t) = n a²/(6t)`, and `n = Γ t` gives `Γ a²/6`; with
   `Γ = z w` this is `z w a²/6`.
4. *Vacancy mechanism.* Substituting `Γ = f c_v z w` and the Arrhenius forms of `c_v`, `w`, then
   collecting exponentials with `exp x · exp y = exp (x + y)`. The logarithm splits because the
   prefactor and `exp (·)` are positive.

Catalogue id DD-11.
-/

namespace Coelestis.DefectsDiffusion

open Matrix

set_option autoImplicit false

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- The three cubic Bravais lattices. -/
inductive CubicLattice
  | sc
  | bcc
  | fcc
  deriving DecidableEq

/-- Coordination number `z`: `6` (sc), `8` (bcc), `12` (fcc). -/
def CubicLattice.coordination : CubicLattice → ℕ
  | .sc => 6
  | .bcc => 8
  | .fcc => 12

/-- Cartesian component `a/√3` of a bcc nearest-neighbour vector of length `a`. -/
noncomputable def bccComponent (a : ℝ) : ℝ := a / Real.sqrt 3

/-- Cartesian component `a/√2` of an fcc nearest-neighbour vector of length `a`. -/
noncomputable def fccComponent (a : ℝ) : ℝ := a / Real.sqrt 2

/-- The six simple cubic nearest-neighbour vectors `±a x̂, ±a ŷ, ±a ẑ`. -/
noncomputable def scJumps (a : ℝ) : Fin 6 → Space3 :=
  ![!₂[a, 0, 0], !₂[-a, 0, 0], !₂[0, a, 0], !₂[0, -a, 0], !₂[0, 0, a], !₂[0, 0, -a]]

/-- The eight bcc nearest-neighbour vectors `(a/√3)(±1, ±1, ±1)`. -/
noncomputable def bccJumps (a : ℝ) : Fin 8 → Space3 :=
  let c := bccComponent a
  ![!₂[c, c, c], !₂[c, c, -c], !₂[c, -c, c], !₂[c, -c, -c],
    !₂[-c, c, c], !₂[-c, c, -c], !₂[-c, -c, c], !₂[-c, -c, -c]]

/-- The twelve fcc nearest-neighbour vectors `(a/√2)(±1, ±1, 0)` and permutations. -/
noncomputable def fccJumps (a : ℝ) : Fin 12 → Space3 :=
  let c := fccComponent a
  ![!₂[c, c, 0], !₂[c, -c, 0], !₂[-c, c, 0], !₂[-c, -c, 0],
    !₂[c, 0, c], !₂[c, 0, -c], !₂[-c, 0, c], !₂[-c, 0, -c],
    !₂[0, c, c], !₂[0, c, -c], !₂[0, -c, c], !₂[0, -c, -c]]

/-- The nearest-neighbour jump vectors of lattice `L` with jump length `a`. -/
noncomputable def CubicLattice.jumps : (L : CubicLattice) → ℝ → Fin L.coordination → Space3
  | .sc, a => scJumps a
  | .bcc, a => bccJumps a
  | .fcc, a => fccJumps a

/-- Second-moment tensor `∑ᵢ vᵢ vᵢᵀ` of a finite set of vectors in `ℝ³`. -/
def secondMoment {z : ℕ} (v : Fin z → Space3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun j k => ∑ i, v i j * v i k

/-- Mean displacement after `n` steps: the average of `∑ₖ v_{sₖ}` over all `zⁿ` step sequences
`s : Fin n → Fin z`, each step uniform over the `z` vectors and independent of the others. -/
noncomputable def meanDisplacement {z : ℕ} (v : Fin z → Space3) (n : ℕ) : Space3 :=
  ((z : ℝ) ^ n)⁻¹ • ∑ s : Fin n → Fin z, ∑ k, v (s k)

/-- Mean-square displacement `⟨|∑ₖ v_{sₖ}|²⟩` after `n` steps, averaged over all `zⁿ` step
sequences. -/
noncomputable def meanSqDisplacement {z : ℕ} (v : Fin z → Space3) (n : ℕ) : ℝ :=
  (∑ s : Fin n → Fin z, ‖∑ k, v (s k)‖ ^ 2) / (z : ℝ) ^ n

/-- Einstein relation in three dimensions: `D = ⟨r²⟩/(6t)`. -/
noncomputable def einsteinDiffusivity (msd t : ℝ) : ℝ := msd / (6 * t)

/-! ### Explicit computations for the three jump sets -/

private lemma bccComponent_sq (a : ℝ) : bccComponent a ^ 2 = a ^ 2 / 3 := by
  rw [bccComponent, div_pow, Real.sq_sqrt (by norm_num)]

private lemma fccComponent_sq (a : ℝ) : fccComponent a ^ 2 = a ^ 2 / 2 := by
  rw [fccComponent, div_pow, Real.sq_sqrt (by norm_num)]

private lemma norm_eq_abs_of_sq {x : Space3} {a : ℝ} (hSq : ‖x‖ ^ 2 = a ^ 2) : ‖x‖ = |a| := by
  rw [← Real.sqrt_sq (norm_nonneg x), hSq, Real.sqrt_sq_eq_abs]

private lemma sc_sum (a : ℝ) : ∑ i, scJumps a i = 0 := by
  ext j
  fin_cases j <;> simp [scJumps, Fin.sum_univ_succ]

private lemma bcc_sum (a : ℝ) : ∑ i, bccJumps a i = 0 := by
  ext j
  fin_cases j <;> simp [bccJumps, Fin.sum_univ_succ]

private lemma fcc_sum (a : ℝ) : ∑ i, fccJumps a i = 0 := by
  ext j
  fin_cases j <;> simp [fccJumps, Fin.sum_univ_succ]

private lemma sc_normSq (a : ℝ) (i : Fin 6) : ‖scJumps a i‖ ^ 2 = a ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> simp [scJumps, Fin.sum_univ_succ]

private lemma bcc_normSq (a : ℝ) (i : Fin 8) : ‖bccJumps a i‖ ^ 2 = a ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> simp [bccJumps, Fin.sum_univ_succ] <;>
    linear_combination (3 : ℝ) * bccComponent_sq a

private lemma fcc_normSq (a : ℝ) (i : Fin 12) : ‖fccJumps a i‖ ^ 2 = a ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> simp [fccJumps, Fin.sum_univ_succ] <;>
    linear_combination (2 : ℝ) * fccComponent_sq a

private lemma sc_secondMoment (a : ℝ) :
    secondMoment (scJumps a) = (6 * a ^ 2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [secondMoment, scJumps, Fin.sum_univ_succ] <;> ring

private lemma bcc_secondMoment (a : ℝ) :
    secondMoment (bccJumps a) = (8 * a ^ 2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [secondMoment, bccJumps, Fin.sum_univ_succ] <;>
    linear_combination (8 : ℝ) * bccComponent_sq a

private lemma fcc_secondMoment (a : ℝ) :
    secondMoment (fccJumps a) = (12 * a ^ 2 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [secondMoment, fccJumps, Fin.sum_univ_succ] <;>
    linear_combination (8 : ℝ) * fccComponent_sq a

/-! ### Step 1: mean zero, length `a`, isotropic second moment -/

/-- **Mean zero.** The nearest-neighbour jump vectors of each cubic lattice sum to zero. -/
theorem jumps_sum_eq_zero (L : CubicLattice) (a : ℝ) : ∑ i, L.jumps a i = 0 := by
  cases L
  · exact sc_sum a
  · exact bcc_sum a
  · exact fcc_sum a

/-- **Jump length.** Every nearest-neighbour jump vector has length `|a|`. -/
theorem norm_jumps (L : CubicLattice) (a : ℝ) (i : Fin L.coordination) :
    ‖L.jumps a i‖ = |a| := by
  apply norm_eq_abs_of_sq
  cases L
  · exact sc_normSq a i
  · exact bcc_normSq a i
  · exact fcc_normSq a i

/-- **Isotropic second moment.** `∑ᵢ vᵢ vᵢᵀ = (z a²/3) I` for each cubic lattice. -/
theorem secondMoment_jumps (L : CubicLattice) (a : ℝ) :
    secondMoment (L.jumps a) =
      ((L.coordination : ℝ) * a ^ 2 / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  cases L
  · rw [show ((CubicLattice.sc.coordination : ℕ) : ℝ) = 6 by norm_num [CubicLattice.coordination]]
    exact sc_secondMoment a
  · rw [show ((CubicLattice.bcc.coordination : ℕ) : ℝ) = 8 by norm_num [CubicLattice.coordination]]
    exact bcc_secondMoment a
  · rw [show ((CubicLattice.fcc.coordination : ℕ) : ℝ) = 12 by norm_num [CubicLattice.coordination]]
    exact fcc_secondMoment a

/-! ### Step 2: mean and mean-square displacement of the `n`-step walk -/

private lemma coordination_pos (L : CubicLattice) : 0 < L.coordination := by
  cases L <;> decide

private lemma walk_average (L : CubicLattice) (a : ℝ) (n : ℕ) :
    meanDisplacement (L.jumps a) n = 0 ∧ meanSqDisplacement (L.jumps a) n = n * a ^ 2 := by
  have : Nonempty (Fin L.coordination) := ⟨⟨0, coordination_pos L⟩⟩
  have h := Coelestis.SoftMatter.latticeChain_average (L.jumps a) |a| (jumps_sum_eq_zero L a)
    (norm_jumps L a) n
  rw [Fintype.card_fin, sq_abs] at h
  exact h

/-- **Mean displacement vanishes**: `⟨∑ₖ v_{sₖ}⟩ = 0` after any number of steps. -/
theorem meanDisplacement_jumps (L : CubicLattice) (a : ℝ) (n : ℕ) :
    meanDisplacement (L.jumps a) n = 0 :=
  (walk_average L a n).1

/-- **Mean-square displacement** `⟨|∑ₖ v_{sₖ}|²⟩ = n a²` for the `n`-step walk with independent
steps uniform over the `z` nearest neighbours. -/
theorem meanSqDisplacement_jumps (L : CubicLattice) (a : ℝ) (n : ℕ) :
    meanSqDisplacement (L.jumps a) n = n * a ^ 2 :=
  (walk_average L a n).2

/-! ### Step 3: Einstein relation -/

/-- **`D = Γ a²/6`.** With `n = Γ t` jumps in time `t > 0`, the Einstein relation
`D = ⟨r²⟩/(6t)` gives `D = Γ a²/6`. -/
theorem einsteinDiffusivity_jumps (L : CubicLattice) (a : ℝ) {n : ℕ} {Γ t : ℝ} (hTime : 0 < t)
    (hJumps : (n : ℝ) = Γ * t) :
    einsteinDiffusivity (meanSqDisplacement (L.jumps a) n) t = Γ * a ^ 2 / 6 := by
  rw [einsteinDiffusivity, meanSqDisplacement_jumps, hJumps]
  field_simp

/-- **`D = z w a²/6`.** If the total jump rate is `Γ = z w` with per-neighbour exchange rate `w`. -/
theorem einsteinDiffusivity_perNeighbour (L : CubicLattice) (a : ℝ) {n : ℕ} {Γ t w : ℝ}
    (hTime : 0 < t) (hJumps : (n : ℝ) = Γ * t) (hRate : Γ = L.coordination * w) :
    einsteinDiffusivity (meanSqDisplacement (L.jumps a) n) t =
      L.coordination * w * a ^ 2 / 6 := by
  rw [einsteinDiffusivity_jumps L a hTime hJumps, hRate]

/-! ### Step 4: vacancy mechanism with Arrhenius inputs -/

/-- **Arrhenius form of vacancy self-diffusion.** Tracer jump rate `Γ = f c_v z w`, vacancy
fraction `c_v = e^{S_f/k} e^{−H_f/kT}` and exchange rate `w = ν e^{S_m/k} e^{−H_m/kT}` give
`D = (1/6) f a² z ν e^{(S_f+S_m)/k} e^{−(H_f+H_m)/kT}`. -/
theorem vacancyDiffusivity_arrhenius (L : CubicLattice) (a : ℝ) {n : ℕ}
    {Γ t f cv w ν kB T Sf Hf Sm Hm : ℝ} (hTime : 0 < t) (hJumps : (n : ℝ) = Γ * t)
    (hTracer : Γ = f * cv * L.coordination * w)
    (hVacancy : cv = Real.exp (Sf / kB) * Real.exp (-Hf / (kB * T)))
    (hExchange : w = ν * Real.exp (Sm / kB) * Real.exp (-Hm / (kB * T))) :
    einsteinDiffusivity (meanSqDisplacement (L.jumps a) n) t =
      (1 / 6) * f * a ^ 2 * L.coordination * ν * Real.exp ((Sf + Sm) / kB) *
        Real.exp (-(Hf + Hm) / (kB * T)) := by
  rw [einsteinDiffusivity_jumps L a hTime hJumps, hTracer, hVacancy, hExchange]
  have hS : Real.exp ((Sf + Sm) / kB) = Real.exp (Sf / kB) * Real.exp (Sm / kB) := by
    rw [← Real.exp_add, add_div]
  have hH : Real.exp (-(Hf + Hm) / (kB * T)) =
      Real.exp (-Hf / (kB * T)) * Real.exp (-Hm / (kB * T)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hS, hH]
  ring

/-- **Arrhenius plot.** Under the hypotheses of `vacancyDiffusivity_arrhenius`, with `f, ν > 0` and
`a ≠ 0`, `ln D = ln D₀ − ((H_f + H_m)/k) · T⁻¹` with `D₀ = (1/6) f a² z ν e^{(S_f+S_m)/k}`:
`ln D` is affine in `1/T` with slope `−(H_f+H_m)/k`. -/
theorem vacancyDiffusivity_log_affine (L : CubicLattice) {a : ℝ} {n : ℕ}
    {Γ t f cv w ν kB T Sf Hf Sm Hm : ℝ} (hTime : 0 < t) (hJumps : (n : ℝ) = Γ * t)
    (hTracer : Γ = f * cv * L.coordination * w)
    (hVacancy : cv = Real.exp (Sf / kB) * Real.exp (-Hf / (kB * T)))
    (hExchange : w = ν * Real.exp (Sm / kB) * Real.exp (-Hm / (kB * T)))
    (hCorr : 0 < f) (hFreq : 0 < ν) (hLen : a ≠ 0) :
    Real.log (einsteinDiffusivity (meanSqDisplacement (L.jumps a) n) t) =
      Real.log ((1 / 6) * f * a ^ 2 * L.coordination * ν * Real.exp ((Sf + Sm) / kB)) -
        ((Hf + Hm) / kB) * T⁻¹ := by
  rw [vacancyDiffusivity_arrhenius L a hTime hJumps hTracer hVacancy hExchange]
  have hz : (0 : ℝ) < L.coordination := by exact_mod_cast coordination_pos L
  have hD₀ : 0 < (1 / 6) * f * a ^ 2 * L.coordination * ν * Real.exp ((Sf + Sm) / kB) := by
    have : 0 < a ^ 2 := by positivity
    positivity
  rw [Real.log_mul hD₀.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

end Coelestis.DefectsDiffusion
