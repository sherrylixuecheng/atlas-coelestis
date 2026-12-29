import Coelestis.Microstructure.AllenCahnRadialAnnulusBarrier
import Coelestis.Microstructure.AllenCahnMovingInterval

/-!
# MK-14 · Invariant pure-phase interval for clipped radial Allen–Cahn

The clipped cubic reaction vanishes at every value outside the
physical interval from minus one to one. At a positive excursion of
either signed excess, the existing moving-interval comparison theorem
therefore applies with zero reaction coefficient and with the radial
drift `m/x`. Classical solutions with initial and boundary values in
the phase interval stay there. They consequently satisfy the original
radial Allen–Cahn equation.

The result applies to an existing classical solution on a fixed positive
annulus. Establishing such a solution is a separate existence step.
For the sharp-interface setting see Evans, Soner and Souganidis (1992),
`evans1992phase`, doi:10.1002/cpa.3160450903.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set

namespace Coelestis.Microstructure

/-- The physical-coordinate radial residual with only the cubic reaction clipped. -/
noncomputable def allenCahnAnnulusClippedResidual (ε m : ℝ) (u : ℝ × ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  let z := max (-1) (min 1 (u (t, x)))
  deriv (fun s => u (s, x)) t -
    (deriv (deriv (fun y => u (t, y))) x + m / x * deriv (fun y => u (t, y)) x +
      1 / ε ^ 2 * (z - z ^ 3))

set_option maxHeartbeats 900000 in
/-- The pure-phase interval is invariant for the clipped classical equation,
and on that interval the physical equation follows. -/
theorem allenCahn_annulus_clipped_invariant (u : ℝ × ℝ → ℝ) (ε a b m T : ℝ)
    (ha : 0 < a) (hab : a < b) (hT : 0 < T)
    (hu : Continuous u)
    (huTime : ∀ x, Differentiable ℝ (fun t => u (t, x)))
    (huSpace : ∀ t, Differentiable ℝ (fun x => u (t, x)))
    (huSecond : ∀ t, Differentiable ℝ (deriv (fun x => u (t, x))))
    (hPDE : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo a b,
      allenCahnAnnulusClippedResidual ε m u t x = 0)
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, |u (t, a)| ≤ 1 ∧ |u (t, b)| ≤ 1)
    (hInitial : ∀ x ∈ Icc a b, |u (0, x)| ≤ 1) :
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc a b, |u (t, x)| ≤ 1) ∧
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo a b, allenCahnAnnulusResidual ε m u t x = 0 := by
  have hSigned (σ : ℝ) (hSign : σ = -1 ∨ σ = 1) :
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc a b, σ * u (t, x) ≤ 1 := by
    let d := fun p : ℝ × ℝ => σ * u p - 1
    have hDC : Continuous d := (continuous_const.mul hu).sub continuous_const
    have hDTime (x : ℝ) : Differentiable ℝ (fun t => d (t, x)) :=
      ((huTime x).const_mul σ).sub_const 1
    have hDSpace (t : ℝ) : Differentiable ℝ (fun x => d (t, x)) :=
      ((huSpace t).const_mul σ).sub_const 1
    have hDt (t x : ℝ) :
        deriv (fun s => d (s, x)) t = σ * deriv (fun s => u (s, x)) t :=
      (((huTime x t).hasDerivAt.const_mul σ).sub_const 1).deriv
    have hDx (t : ℝ) :
        deriv (fun y => d (t, y)) = fun x => σ * deriv (fun y => u (t, y)) x :=
      funext fun x => (((huSpace t x).hasDerivAt.const_mul σ).sub_const 1).deriv
    have hDSecond (t : ℝ) : Differentiable ℝ (deriv (fun y => d (t, y))) := by
      rw [hDx]
      exact (huSecond t).const_mul σ
    have hDxx (t x : ℝ) :
        deriv (deriv (fun y => d (t, y))) x = σ * deriv (deriv (fun y => u (t, y))) x := by
      rw [hDx]
      exact ((huSecond t x).hasDerivAt.const_mul σ).deriv
    have hSignBound (z : ℝ) (hz : |z| ≤ 1) : σ * z - 1 ≤ 0 := by
      obtain ⟨hl, hh⟩ := abs_le.mp hz
      rcases hSign with rfl | rfl <;> linarith
    have hAbove := allenCahn_moving_interval_comparison d (fun _ => a) (fun _ => b)
      (fun _ => 1) (fun p => m / p.2) T 0 hT continuous_const continuous_const (fun _ _ => hab)
      (fun _ => zero_le_one) hDC hDTime hDSpace hDSecond
      (fun x hx => hSignBound _ (hInitial x hx))
      (fun t ht => ⟨hSignBound _ (hBoundary t ht).1, hSignBound _ (hBoundary t ht).2⟩) (by
        intro t ht x hx hd
        change 0 < σ * u (t, x) - 1 at hd
        have hClip : max (-1) (min 1 (u (t, x))) -
            (max (-1) (min 1 (u (t, x)))) ^ 3 = 0 := by
          rcases hSign with rfl | rfl
          · have hLow : u (t, x) ≤ -1 := by linarith
            rw [min_eq_right (hLow.trans (by norm_num)), max_eq_left hLow]
            norm_num
          · have hHigh : 1 ≤ u (t, x) := by linarith
            rw [min_eq_left hHigh, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
            norm_num
        have hHeat := hPDE t ht x hx
        simp only [allenCahnAnnulusClippedResidual, hClip, mul_zero, add_zero, sub_eq_zero] at hHeat
        rw [hDt, hDxx, hHeat]
        change σ * _ ≤ 1 * _ + m / x * _ + 0 * _
        rw [congrFun (hDx t) x]
        ring_nf
        exact le_rfl)
    intro t ht x hx
    exact sub_nonpos.mp (hAbove t ht x hx)
  have hRange (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) (hx : x ∈ Icc a b) :
      |u (t, x)| ≤ 1 := by
    have hLower := hSigned (-1) (Or.inl rfl) t ht x hx
    have hUpper := hSigned 1 (Or.inr rfl) t ht x hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hRange, ?_⟩
  intro t ht x hx
  obtain ⟨hLower, hUpper⟩ := abs_le.mp (hRange t ⟨ht.1.le, ht.2⟩ x ⟨hx.1.le, hx.2.le⟩)
  simpa only [allenCahnAnnulusClippedResidual, allenCahnAnnulusResidual,
    min_eq_right hUpper, max_eq_right hLower] using hPDE t ht x hx

end Coelestis.Microstructure
