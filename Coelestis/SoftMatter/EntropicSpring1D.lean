import Mathlib

/-!
# PS-64 · Entropic spring: the one-dimensional freely jointed chain under tension

**Theory.** A chain of N links of length b, each pointing forward or backward along a line, has
end-to-end extension x = b Σ_k σ_k with σ_k = ±1. The number of conformations with m forward
links is the binomial coefficient C(N, m), and their extension is b(2m − N); the Boltzmann
entropy S(x) = k ln C(N, (N + x/b)/2) is therefore largest at x = 0. Under an applied force f at
temperature T (thermal energy kT) each conformation carries the weight exp(f x / kT). The
partition function is (2 cosh(fb/kT))^N and the mean extension is the exact force–extension
law ⟨x⟩ = N b tanh(fb/kT). At small force the chain is a Hookean spring:
d⟨x⟩/df at f = 0 equals N b²/kT, i.e. spring constant kT/(N b²), proportional to temperature.

**Setting and assumptions.** Conformations are the 2^N maps `Fin N → Bool` (`true` = forward
link); real parameters b, f, kT. The canonical (fixed-force) ensemble is the definition of
`meanExtension`. No hypothesis is needed: for kT = 0 Lean's convention x/0 = 0 makes both sides
of every identity degenerate consistently; the physical case is kT > 0.

**Version.** One-dimensional freely jointed (Ising-like) chain, exact for every finite N.

**Results.**
* `count_forward_links`: exactly C(N, m) conformations have m forward links.
* `extension_eq_of_count`: such a conformation has extension b(2m − N).
* `chainPartition_eq`: Z = (2 cosh(fb/kT))^N.
* `meanExtension_eq`: ⟨x⟩ = N b tanh(fb/kT).
* `meanExtension_hasDerivAt_zero`: d⟨x⟩/df = N b²/kT at f = 0.

**Proof sketch.** The weight factorizes over links, so Z is the N-th power of a one-link sum;
differentiating Z with respect to fb/kT yields the numerator of ⟨x⟩. Counting uses the
bijection between conformations and the sets of their forward links.

**Not covered.** The three-dimensional freely jointed chain and its Langevin function, the
Gaussian (large-N) force law from Stirling's formula, the fixed-extension (Helmholtz) ensemble
and its tension, excluded volume, and finite extensibility of real polymers.

Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open Finset

/-- Direction of one link: `+1` forward (`true`), `−1` backward (`false`). -/
def linkSign (s : Bool) : ℝ := if s then 1 else -1

/-- End-to-end extension `x = b Σ_k σ_k` of the conformation `s`. -/
def chainExtension (N : ℕ) (b : ℝ) (s : Fin N → Bool) : ℝ := b * ∑ k, linkSign (s k)

/-- Boltzmann weight `exp(f x / kT)` of a conformation under the applied force `f`. -/
noncomputable def chainWeight (N : ℕ) (b f kT : ℝ) (s : Fin N → Bool) : ℝ :=
  Real.exp (f * chainExtension N b s / kT)

/-- Partition function of the chain at fixed force. -/
noncomputable def chainPartition (N : ℕ) (b f kT : ℝ) : ℝ :=
  ∑ s, chainWeight N b f kT s

/-- Mean end-to-end extension at fixed force. -/
noncomputable def meanExtension (N : ℕ) (b f kT : ℝ) : ℝ :=
  (∑ s, chainExtension N b s * chainWeight N b f kT s) / chainPartition N b f kT

/-- The number of conformations with exactly `m` forward links is `C(N, m)`. -/
theorem count_forward_links (N m : ℕ) :
    #{s : Fin N → Bool | #{k | s k = true} = m} = N.choose m := by
  have hCard : #(powersetCard m (univ : Finset (Fin N))) = N.choose m := by
    simp [card_powersetCard]
  rw [← hCard]
  refine Finset.card_nbij' (fun s => univ.filter fun k => s k = true)
    (fun t k => decide (k ∈ t)) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [coe_filter, mem_univ, true_and] at hs
    simpa [mem_powersetCard] using hs
  · intro t ht
    simp only [mem_coe, mem_powersetCard] at ht
    simp [ht.2]
  · intro s _
    funext k
    simp
  · intro t _
    ext k
    simp

/-- A conformation with `m` forward links has extension `b (2m − N)`. -/
theorem extension_eq_of_count (N : ℕ) (b : ℝ) (s : Fin N → Bool) :
    chainExtension N b s = b * (2 * (#{k | s k = true} : ℝ) - N) := by
  have hSign (k : Fin N) : linkSign (s k) = 2 * (if s k = true then 1 else 0) - 1 := by
    cases s k <;> norm_num [linkSign]
  simp only [chainExtension, hSign, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Sum over one link of `exp(c σ)`. -/
private lemma sum_link_exp (c : ℝ) :
    ∑ x : Bool, Real.exp (c * linkSign x) = 2 * Real.cosh c := by
  simp [linkSign, Real.cosh_eq]
  ring

/-- The reduced partition function `Σ_s exp(c Σ_k σ_k) = (2 cosh c)^N`. -/
private lemma reduced_partition (N : ℕ) (c : ℝ) :
    ∑ s : Fin N → Bool, Real.exp (c * ∑ k, linkSign (s k)) = (2 * Real.cosh c) ^ N := by
  rw [← sum_link_exp, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Real.exp_sum]

private lemma weight_eq (N : ℕ) (b f kT : ℝ) (s : Fin N → Bool) :
    chainWeight N b f kT s = Real.exp (f * b / kT * ∑ k, linkSign (s k)) := by
  simp only [chainWeight, chainExtension]
  congr 1
  ring

/-- Partition function of the one-dimensional chain: `Z = (2 cosh(fb/kT))^N`. -/
theorem chainPartition_eq (N : ℕ) (b f kT : ℝ) :
    chainPartition N b f kT = (2 * Real.cosh (f * b / kT)) ^ N := by
  simp only [chainPartition, weight_eq]
  exact reduced_partition N _

/-- Derivative of the reduced partition function with respect to `c`. -/
private lemma reduced_numerator (N : ℕ) (c : ℝ) :
    ∑ s : Fin N → Bool, (∑ k, linkSign (s k)) * Real.exp (c * ∑ k, linkSign (s k)) =
      N * (2 * Real.cosh c) ^ (N - 1) * (2 * Real.sinh c) := by
  have hSum : HasDerivAt (fun c => ∑ s : Fin N → Bool, Real.exp (c * ∑ k, linkSign (s k)))
      (∑ s : Fin N → Bool, (∑ k, linkSign (s k)) * Real.exp (c * ∑ k, linkSign (s k))) c := by
    refine HasDerivAt.fun_sum fun s _ => ?_
    have h := ((hasDerivAt_id c).mul_const (∑ k, linkSign (s k))).exp
    simpa [mul_comm] using h
  have hPow : HasDerivAt (fun c => (2 * Real.cosh c) ^ N)
      (N * (2 * Real.cosh c) ^ (N - 1) * (2 * Real.sinh c)) c := by
    exact ((Real.hasDerivAt_cosh c).const_mul 2).fun_pow N
  have hEq : (fun c => ∑ s : Fin N → Bool, Real.exp (c * ∑ k, linkSign (s k))) =
      fun c => (2 * Real.cosh c) ^ N := funext (reduced_partition N)
  rw [hEq] at hSum
  exact hSum.unique hPow

/-- Exact force–extension law of the one-dimensional freely jointed chain:
`⟨x⟩ = N b tanh(fb/kT)`. -/
theorem meanExtension_eq (N : ℕ) (b f kT : ℝ) :
    meanExtension N b f kT = N * b * Real.tanh (f * b / kT) := by
  set c := f * b / kT
  have hNum : ∑ s, chainExtension N b s * chainWeight N b f kT s =
      b * (N * (2 * Real.cosh c) ^ (N - 1) * (2 * Real.sinh c)) := by
    rw [← reduced_numerator, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [weight_eq, chainExtension]
    ring
  have hCosh : 0 < Real.cosh c := Real.cosh_pos c
  have hZ : chainPartition N b f kT = (2 * Real.cosh c) ^ N := chainPartition_eq N b f kT
  rw [meanExtension, hNum, hZ, Real.tanh_eq_sinh_div_cosh]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp

/-- Small-force spring constant: `d⟨x⟩/df = N b²/kT` at `f = 0`, i.e. the chain is a Hookean
spring of stiffness `kT/(N b²)`. -/
theorem meanExtension_hasDerivAt_zero (N : ℕ) (b kT : ℝ) :
    HasDerivAt (fun f => meanExtension N b f kT) (N * b ^ 2 / kT) 0 := by
  have hEq : (fun f => meanExtension N b f kT) =
      fun f => N * b * (Real.sinh (f * (b / kT)) / Real.cosh (f * (b / kT))) := by
    funext f
    rw [meanExtension_eq, Real.tanh_eq_sinh_div_cosh, mul_div_assoc]
  rw [hEq]
  have hInner : HasDerivAt (fun f : ℝ => f * (b / kT)) (b / kT) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (b / kT)
  have hSinh := (Real.hasDerivAt_sinh _).comp 0 hInner
  have hCosh := (Real.hasDerivAt_cosh _).comp 0 hInner
  have hDiv := (hSinh.div hCosh (by simp)).const_mul ((N : ℝ) * b)
  convert hDiv using 1
  · funext f
    simp [Function.comp]
  · simp only [Function.comp, zero_mul, Real.cosh_zero, Real.sinh_zero]
    ring

end Coelestis.SoftMatter
