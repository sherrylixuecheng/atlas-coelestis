import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# KN-30 · Integrated rate laws for second-order kinetics

**Theory.** Two textbook second-order rate laws in a closed, isothermal, well-mixed batch
system at constant volume, written as ordinary differential equations in time.

* *Equal reactants*, `2 A → P`, with the IUPAC rate of reaction `v = -(1/2) d[A]/dt = k [A]²`,
  that is `d[A]/dt = -2 k [A]²`. The integrated law is `1/[A] = 1/[A]₀ + 2 k t`, with the
  explicit solution `[A](t) = [A]₀ / (1 + 2 k [A]₀ t)`. (Texts that write `d[A]/dt = -k [A]²`
  obtain `1/[A] = 1/[A]₀ + k t`; that is the case `k ↦ k/2` here.)
* *Two reactants*, `A + B → P`, with `d[A]/dt = d[B]/dt = -k [A][B]`. Then `[B] - [A]` is
  conserved, and the integrated law is `ln([B][A]₀ / ([A][B]₀)) = ([B]₀ - [A]₀) k t`. The
  explicit solution for `[A]₀ ≠ [B]₀` is
  `[A](t) = [A]₀ ([B]₀ - [A]₀) / ([B]₀ e^{([B]₀ - [A]₀) k t} - [A]₀)` and
  `[B](t) = [A](t) + [B]₀ - [A]₀`.

**Setting and assumptions.** Mass-action rate laws with a constant rate coefficient `k` are
the hypotheses `hRate…` (a function with the stated derivative at every `t ≥ 0`). Positivity
of the concentrations on `t ≥ 0` is the explicit hypothesis `hPos…`; it is needed to divide by
and take logarithms of concentrations. No sign of `k` is assumed. The explicit solutions are
stated wherever their denominator is nonzero (hypothesis `hDen`).

**Version.** Forward in time on `[0, ∞)` only: the integrated laws hold for every positive
solution, which gives uniqueness of the positive solution of `2 A → P`
(`secondOrder_unique`). For `A + B → P` the integrated law determines the solution through the
conserved difference; this file states the law and that the explicit pair solves the system.

**Proof sketch.** `1/[A] - 2 k t` and `ln [B] - ln [A] - ([B]₀ - [A]₀) k t` have zero derivative
on `[0, ∞)` (using `[B] - [A] = [B]₀ - [A]₀`), so they are constant by the mean value theorem.

**Not covered.** Reversible reactions, non-isothermal or open systems, variable volume, rate
laws with orders other than one in each reactant, and backward-in-time behaviour (solutions of
`d[A]/dt = -2 k [A]²` blow up in finite negative time).

Direction 16 (chemical kinetics). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Kinetics

open Set

/-- A function with zero derivative at every `t ≥ 0` is constant on `[0, ∞)`. -/
private lemma const_of_hasDerivAt_zero_Ici {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f 0 t) : ∀ t, 0 ≤ t → f t = f 0 := by
  intro t ht
  exact constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => (hf s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hf s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

/-- Explicit concentration `[A](t) = [A]₀ / (1 + 2 k [A]₀ t)` for `2 A → P`. -/
noncomputable def secondOrderConc (k a₀ t : ℝ) : ℝ := a₀ / (1 + 2 * k * a₀ * t)

/-- The explicit concentration solves `d[A]/dt = -2 k [A]²` wherever it is defined. -/
theorem secondOrderConc_hasDerivAt {k a₀ t : ℝ} (hDen : 1 + 2 * k * a₀ * t ≠ 0) :
    HasDerivAt (secondOrderConc k a₀) (-2 * k * secondOrderConc k a₀ t ^ 2) t := by
  have h1 : HasDerivAt (fun s => 1 + 2 * k * a₀ * s) (2 * k * a₀) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * k * a₀)).const_add 1
  have h2 := (hasDerivAt_const t a₀).div h1 hDen
  unfold secondOrderConc
  convert h2 using 1
  field_simp
  ring

/-- **Integrated second-order law** for `2 A → P`: every solution of `d[A]/dt = -2 k [A]²` that
stays positive on `[0, ∞)` satisfies `1/[A](t) = 1/[A]₀ + 2 k t` for `t ≥ 0`. -/
theorem secondOrder_integrated_law {k a₀ : ℝ} {a : ℝ → ℝ} (hInit : a 0 = a₀)
    (hPos : ∀ t, 0 ≤ t → 0 < a t)
    (hRate : ∀ t, 0 ≤ t → HasDerivAt a (-2 * k * a t ^ 2) t) :
    ∀ t, 0 ≤ t → (a t)⁻¹ = a₀⁻¹ + 2 * k * t := by
  have hDeriv : ∀ t, 0 ≤ t → HasDerivAt (fun s => (a s)⁻¹ - 2 * k * s) 0 t := by
    intro t ht
    have hne : a t ≠ 0 := (hPos t ht).ne'
    have hInv := (hRate t ht).inv hne
    have hLin : HasDerivAt (fun s => 2 * k * s) (2 * k) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * k)
    convert hInv.sub hLin using 1
    field_simp
    ring
  intro t ht
  have h := const_of_hasDerivAt_zero_Ici hDeriv t ht
  simp only [mul_zero, sub_zero, hInit] at h
  linarith

/-- **Uniqueness** for `2 A → P`: a solution that stays positive on `[0, ∞)` is the explicit
one there. -/
theorem secondOrder_unique {k a₀ : ℝ} {a : ℝ → ℝ} (hInit : a 0 = a₀)
    (hPos : ∀ t, 0 ≤ t → 0 < a t)
    (hRate : ∀ t, 0 ≤ t → HasDerivAt a (-2 * k * a t ^ 2) t) :
    ∀ t, 0 ≤ t → a t = secondOrderConc k a₀ t := by
  intro t ht
  have hLaw := secondOrder_integrated_law hInit hPos hRate t ht
  have ha₀ : 0 < a₀ := hInit ▸ hPos 0 le_rfl
  have hat : 0 < a t := hPos t ht
  have hSum : 0 < a₀⁻¹ + 2 * k * t := hLaw ▸ inv_pos.mpr hat
  have hDen : 1 + 2 * k * a₀ * t = a₀ * (a₀⁻¹ + 2 * k * t) := by
    field_simp
  unfold secondOrderConc
  rw [hDen, ← inv_inv (a t), hLaw]
  field_simp

/-- Explicit concentration of `A` for `A + B → P` with initial values `a₀ ≠ b₀`. -/
noncomputable def mixedConcA (k a₀ b₀ t : ℝ) : ℝ :=
  a₀ * (b₀ - a₀) / (b₀ * Real.exp ((b₀ - a₀) * k * t) - a₀)

/-- Explicit concentration of `B` for `A + B → P` with initial values `a₀ ≠ b₀`. -/
noncomputable def mixedConcB (k a₀ b₀ t : ℝ) : ℝ :=
  b₀ * (b₀ - a₀) * Real.exp ((b₀ - a₀) * k * t) / (b₀ * Real.exp ((b₀ - a₀) * k * t) - a₀)

/-- The explicit pair solves `d[A]/dt = d[B]/dt = -k [A][B]` wherever it is defined. -/
theorem mixedConc_hasDerivAt {k a₀ b₀ t : ℝ}
    (hDen : b₀ * Real.exp ((b₀ - a₀) * k * t) - a₀ ≠ 0) :
    HasDerivAt (mixedConcA k a₀ b₀)
        (-k * mixedConcA k a₀ b₀ t * mixedConcB k a₀ b₀ t) t ∧
      HasDerivAt (mixedConcB k a₀ b₀)
        (-k * mixedConcA k a₀ b₀ t * mixedConcB k a₀ b₀ t) t := by
  set c := (b₀ - a₀) * k with hc
  have hE : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).exp
  have hD : HasDerivAt (fun s => b₀ * Real.exp (c * s) - a₀) (b₀ * (Real.exp (c * t) * c)) t := by
    simpa using (hE.const_mul b₀).sub_const a₀
  have hDen' : b₀ * Real.exp (c * t) - a₀ ≠ 0 := by
    simpa [hc, mul_assoc] using hDen
  have hEq : ∀ s, (b₀ - a₀) * k * s = c * s := fun s => by rw [hc]
  constructor
  · have h := (hasDerivAt_const t (a₀ * (b₀ - a₀))).div hD hDen'
    have hf : mixedConcA k a₀ b₀ = fun s => a₀ * (b₀ - a₀) / (b₀ * Real.exp (c * s) - a₀) := by
      funext s; simp only [mixedConcA, hEq]
    rw [hf]
    convert h using 1
    simp only [mixedConcB, hEq]
    field_simp
    ring
  · have h := ((hE.const_mul (b₀ * (b₀ - a₀)))).div hD hDen'
    have hf : mixedConcB k a₀ b₀ =
        fun s => b₀ * (b₀ - a₀) * Real.exp (c * s) / (b₀ * Real.exp (c * s) - a₀) := by
      funext s; simp only [mixedConcB, hEq]
    rw [hf]
    convert h using 1
    simp only [mixedConcA, hEq]
    field_simp
    ring

/-- **Integrated law for `A + B → P`**: for every solution of `d[A]/dt = d[B]/dt = -k [A][B]`
with both concentrations positive on `[0, ∞)`,
`ln([B](t) [A]₀ / ([A](t) [B]₀)) = ([B]₀ - [A]₀) k t` for `t ≥ 0`. -/
theorem mixedSecondOrder_integrated_law {k a₀ b₀ : ℝ} {a b : ℝ → ℝ}
    (hInitA : a 0 = a₀) (hInitB : b 0 = b₀)
    (hPosA : ∀ t, 0 ≤ t → 0 < a t) (hPosB : ∀ t, 0 ≤ t → 0 < b t)
    (hRateA : ∀ t, 0 ≤ t → HasDerivAt a (-k * a t * b t) t)
    (hRateB : ∀ t, 0 ≤ t → HasDerivAt b (-k * a t * b t) t) :
    ∀ t, 0 ≤ t → Real.log (b t * a₀ / (a t * b₀)) = (b₀ - a₀) * k * t := by
  -- The difference `[B] - [A]` is conserved.
  have hDiff : ∀ t, 0 ≤ t → b t - a t = b₀ - a₀ := by
    have hd : ∀ t, 0 ≤ t → HasDerivAt (fun s => b s - a s) 0 t := by
      intro t ht
      convert (hRateB t ht).sub (hRateA t ht) using 1
      ring
    intro t ht
    have h := const_of_hasDerivAt_zero_Ici hd t ht
    simpa [hInitA, hInitB] using h
  have hDeriv : ∀ t, 0 ≤ t →
      HasDerivAt (fun s => Real.log (b s) - Real.log (a s) - (b₀ - a₀) * k * s) 0 t := by
    intro t ht
    have hA := hPosA t ht
    have hB := hPosB t ht
    have hLB := (hRateB t ht).log hB.ne'
    have hLA := (hRateA t ht).log hA.ne'
    have hLin : HasDerivAt (fun s => (b₀ - a₀) * k * s) ((b₀ - a₀) * k) t := by
      simpa using (hasDerivAt_id t).const_mul ((b₀ - a₀) * k)
    convert (hLB.sub hLA).sub hLin using 1
    have hd := hDiff t ht
    field_simp
    rw [← hd]
    ring
  intro t ht
  have h := const_of_hasDerivAt_zero_Ici hDeriv t ht
  have hA := hPosA t ht
  have hB := hPosB t ht
  have hA₀ : 0 < a₀ := hInitA ▸ hPosA 0 le_rfl
  have hB₀ : 0 < b₀ := hInitB ▸ hPosB 0 le_rfl
  simp only [mul_zero, sub_zero, hInitA, hInitB] at h
  rw [Real.log_div (mul_pos hB hA₀).ne' (mul_pos hA hB₀).ne',
    Real.log_mul hB.ne' hA₀.ne', Real.log_mul hA.ne' hB₀.ne']
  linarith

end Coelestis.Kinetics
