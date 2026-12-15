import BoltzmannGaussian.GaussianEnvelope
import BoltzmannGaussian.JapaneseBracket
import BoltzmannGaussian.Vandermonde
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Complete abstract closure of Paper A

The declarations in this file formalize the full logical passage from explicit
characteristic/envelope inputs to the Paper A contradictions. Genuine Boltzmann
loss estimates, mild-solution construction, and kinetic-neighborhood production
are parameters rather than unproved imported theorems.
-/

open Filter Topology Set

namespace BoltzmannGaussian

/-- A positive quadratic coefficient dominates every supplied `o(r^2)`
perturbation. -/
theorem quadraticGapWithLowerOrderTendstoAtTop
    {gap : ℝ} {lowerOrder : ℝ → ℝ} (hgap : 0 < gap)
    (hlower : Tendsto (fun x => lowerOrder x / x ^ (2 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun x => gap * x ^ (2 : ℝ) + lowerOrder x) atTop atTop := by
  have hmain : Tendsto (fun _x : ℝ => gap) atTop (𝓝 gap) := tendsto_const_nhds
  have hnorm : Tendsto
      (fun x => (gap * x ^ (2 : ℝ) + lowerOrder x) / x ^ (2 : ℝ))
      atTop (𝓝 gap) := by
    have h := hmain.add hlower
    have heq :
        (fun x : ℝ => gap + lowerOrder x / x ^ (2 : ℝ)) =ᶠ[atTop]
        (fun x => (gap * x ^ (2 : ℝ) + lowerOrder x) / x ^ (2 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx2 : x ^ (2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx _)
      field_simp [hx2]
    simpa using h.congr' heq
  have hmul := hnorm.pos_mul_atTop hgap (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2))
  have heq :
      (fun x => ((gap * x ^ (2 : ℝ) + lowerOrder x) / x ^ (2 : ℝ)) *
        x ^ (2 : ℝ)) =ᶠ[atTop]
      (fun x => gap * x ^ (2 : ℝ) + lowerOrder x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx2 : x ^ (2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx _)
    field_simp [hx2]
  exact hmul.congr' heq

/-- An exponentially growing lower-to-upper ratio cannot be squeezed through a
single nonnegative quantity. This is the abstract contradiction at the end of
all Paper A transport-envelope arguments. -/
theorem exponentialSandwichImpossible
    {q G : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    (hlower : ∀ᶠ n : ℕ in atTop, Real.exp (q n) ≤ G n)
    (hupper : ∀ᶠ n : ℕ in atTop, G n ≤ 1) : False := by
  have hpositive : ∀ᶠ n : ℕ in atTop, 0 < q n := hq.eventually (eventually_gt_atTop 0)
  obtain ⟨n, hnpos, hnlow, hnup⟩ := (hpositive.and (hlower.and hupper)).exists
  have hexp : 1 < Real.exp (q n) := (Real.one_lt_exp_iff).2 hnpos
  linarith

/-- Complete abstract strict-quadratic Gaussian mismatch: after cancellation of
the proposed upper envelope, a positive quadratic gap and an `o(r^2)` remainder
make the lower and upper bounds incompatible. -/
theorem strictQuadraticEnvelopeContradiction
    {r G : ℕ → ℝ} {gap : ℝ} {lowerOrder : ℝ → ℝ}
    (hr : Tendsto r atTop atTop) (hgap : 0 < gap)
    (hlowerOrder : Tendsto (fun x => lowerOrder x / x ^ (2 : ℝ)) atTop (𝓝 0))
    (hlower : ∀ᶠ n : ℕ in atTop,
      Real.exp (gap * r n ^ (2 : ℝ) + lowerOrder (r n)) ≤ G n)
    (hupper : ∀ᶠ n : ℕ in atTop, G n ≤ 1) : False := by
  exact exponentialSandwichImpossible
    ((quadraticGapWithLowerOrderTendstoAtTop hgap hlowerOrder).comp hr) hlower hupper

/-- Complete abstract critical obstruction for a Japanese-bracket loss with
`p < 1`, including every lower-order term whose ratio to the radius vanishes. -/
theorem criticalSublinearEnvelopeContradiction
    {r G : ℕ → ℝ} {gap loss p : ℝ} {lowerOrder : ℝ → ℝ}
    (hr : Tendsto r atTop atTop) (hgap : 0 < gap) (hp : p < 1)
    (hlowerOrder : Tendsto (fun x => lowerOrder x / x) atTop (𝓝 0))
    (hlower : ∀ᶠ n : ℕ in atTop,
      Real.exp (gap * r n - loss * (Real.sqrt (1 + ‖r n‖ ^ 2)) ^ p +
        lowerOrder (r n)) ≤ G n)
    (hupper : ∀ᶠ n : ℕ in atTop, G n ≤ 1) : False := by
  exact exponentialSandwichImpossible
    ((criticalJapaneseBracketGapWithLowerOrderTendstoAtTop hgap hp hlowerOrder).comp hr)
    hlower hupper

/-- Complete abstract `p = 1` critical obstruction under the strict residual
coefficient condition. -/
theorem criticalLinearEnvelopeContradiction
    {r G : ℕ → ℝ} {gap lossRate time : ℝ} {lowerOrder : ℝ → ℝ}
    (hr : Tendsto r atTop atTop) (hresidual : 0 < gap - lossRate * time)
    (hlowerOrder : Tendsto (fun x => lowerOrder x / x) atTop (𝓝 0))
    (hlower : ∀ᶠ n : ℕ in atTop,
      Real.exp (gap * r n - lossRate * time * Real.sqrt (1 + ‖r n‖ ^ 2) +
        lowerOrder (r n)) ≤ G n)
    (hupper : ∀ᶠ n : ℕ in atTop, G n ≤ 1) : False := by
  exact exponentialSandwichImpossible
    ((criticalJapaneseBracketLinearLossWithLowerOrderTendstoAtTop
      hresidual hlowerOrder).comp hr) hlower hupper

/-- The quantitative Gaussian lower exponent is incompatible with an eventual
strictly better normalized upper exponent. -/
theorem transportedGaussianStrictUpperContradiction
    {r G : ℕ → ℝ} {a b c p η : ℝ}
    (hr : Tendsto r atTop atTop) (hp : p < 2) (hη : 0 < η)
    (hlower : ∀ᶠ n : ℕ in atTop,
      Real.exp (c - a * r n ^ (2 : ℝ) - b * r n ^ p) ≤ G n)
    (hupper : ∀ᶠ n : ℕ in atTop,
      Real.log (G n) / r n ^ (2 : ℝ) ≤ -a - η) : False := by
  have hlowerExp := transportedGaussianExponentEventually hr hp hlower (half_pos hη)
  obtain ⟨n, hnlow, hnup⟩ := (hlowerExp.and hupper).exists
  linarith

/-- The positive-slack family conclusion implies the exact infimum bound when
the source coefficient range is nonempty and bounded below. -/
theorem universalEnvelopeInfimumBound
    {I : Type*} {target : ℝ} {source : I → ℝ}
    (hI : Nonempty I) (hbdd : BddBelow (range source))
    (h : ∀ i η, 0 < η → target ≤ source i + η) :
    target ≤ sInf (range source) := by
  rw [le_csInf_iff hbdd]
  · rintro b ⟨i, rfl⟩
    exact universalEnvelopeFamilyBound h i
  · rcases hI with ⟨i⟩
    exact ⟨source i, ⟨i, rfl⟩⟩

/-- Full abstract prepared-family selection: complete Vandermonde extraction
produces one fixed parameter and one diverging positive-tail sequence, after
which any explicitly supplied analytic bridge yields the desired obstruction. -/
theorem preparedVandermondeObstruction
    {n : ℕ} {δ : Fin (n + 1) → ℝ}
    {a : ℝ → Fin (n + 1) → ℝ} {r : Fin (n + 1) → ℝ → ℝ}
    (hδ : ∀ ⦃i j⦄, i ≠ j → δ i ≠ δ j)
    (ha0 : ∀ s, a s 0 = 1)
    (hr : ∀ k, Tendsto (r k) atTop (𝓝 0))
    (hnonneg : ∀ k, ∀ᶠ s in atTop,
      0 ≤ (∑ j : Fin (n + 1), (δ k) ^ (j : ℕ) * a s j) + r k s)
    {Obstruction : Fin (n + 1) → Prop}
    (hbridge : ∀ (k : Fin (n + 1)) (c : ℝ) (s : ℕ → ℝ),
      0 < c → Tendsto s atTop atTop →
      (∀ m, c ≤ (∑ j : Fin (n + 1), (δ k) ^ (j : ℕ) * a (s m) j) + r k (s m)) →
      Obstruction k) :
    ∃ k, Obstruction k := by
  have hinjective : Function.Injective δ := by
    intro i j hij
    by_contra hne
    exact (hδ hne) hij
  obtain ⟨k, c, s, hc, hs, hlower⟩ :=
    vandermondeTailExtractionSequence hinjective ha0 hr hnonneg
  exact ⟨k, hbridge k c s hc hs hlower⟩

end BoltzmannGaussian
