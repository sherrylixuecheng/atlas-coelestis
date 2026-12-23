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
  sorry

/-- A conformation with `m` forward links has extension `b (2m − N)`. -/
theorem extension_eq_of_count (N : ℕ) (b : ℝ) (s : Fin N → Bool) :
    chainExtension N b s = b * (2 * (#{k | s k = true} : ℝ) - N) := by
  sorry

/-- Partition function of the one-dimensional chain: `Z = (2 cosh(fb/kT))^N`. -/
theorem chainPartition_eq (N : ℕ) (b f kT : ℝ) :
    chainPartition N b f kT = (2 * Real.cosh (f * b / kT)) ^ N := by
  sorry

/-- Exact force–extension law of the one-dimensional freely jointed chain:
`⟨x⟩ = N b tanh(fb/kT)`. -/
theorem meanExtension_eq (N : ℕ) (b f kT : ℝ) :
    meanExtension N b f kT = N * b * Real.tanh (f * b / kT) := by
  sorry

/-- Small-force spring constant: `d⟨x⟩/df = N b²/kT` at `f = 0`, i.e. the chain is a Hookean
spring of stiffness `kT/(N b²)`. -/
theorem meanExtension_hasDerivAt_zero (N : ℕ) (b kT : ℝ) :
    HasDerivAt (fun f => meanExtension N b f kT) (N * b ^ 2 / kT) 0 := by
  sorry

end Coelestis.SoftMatter
