import Coelestis.Microstructure.GrooveSelfSimilarUnique

open Filter MeasureTheory Set
open scoped Topology
open Coelestis.Microstructure

/-- Non-vacuity witness: the flat surface is a member of the finite-energy class with zero
root slope, so the hypotheses of `groove_energy_class_unique` hold together. -/
theorem groove_energy_class_flat (B : ℝ) : GrooveEnergyClass B 0 (fun _ _ => 0) := by
  have hzero : ∀ k : ℕ, iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [iteratedDeriv_succ, ih]; funext x; exact deriv_const x 0
  refine ⟨⟨fun t _ => contDiff_const, fun x _ => tendsto_const_nhds,
    fun t _ => tendsto_const_nhds, fun t _ => ⟨?_, ?_⟩, fun t _ x _ => ?_⟩,
    fun t _ k _ => ?_, fun t ht => ⟨t / 2, by linarith, by linarith, fun _ => 0, 0,
      integrableOn_zero, fun x _ => ⟨le_rfl, fun s _ k _ => ?_⟩⟩, ?_⟩
  · exact deriv_const 0 0
  · rw [hzero]
  · rw [hzero, mul_zero]
    exact hasDerivAt_const t (0 : ℝ)
  · rw [hzero]
    exact tendsto_const_nhds
  · rw [hzero, abs_zero]
  · simp

/-- Known answer: with zero root slope every finite-energy groove is the flat surface. -/
example {B : ℝ} (hB : 0 < B) (g : ℝ → ℝ → ℝ) (hg : GrooveEnergyClass B 0 g)
    (t x : ℝ) (ht : 0 < t) (hx : 0 < x) : g t x = 0 :=
  groove_energy_class_unique hB.le hg (groove_energy_class_flat B) t ht x hx

/-- Known answer for the scaling: doubling the length multiplies time by 16 and the
groove height by 2. -/
example (K : ℝ → ℝ) (t x : ℝ) (ht : 0 ≤ t) :
    grooveFromKernel K 1 1 (16 * t) (2 * x) = 2 * grooveFromKernel K 1 1 t x := by
  have h := groove_from_kernel_self_similar K zero_le_one 1 2 t x two_pos ht
  norm_num at h
  exact h
