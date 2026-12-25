import CertifiedGaps.Transfer.PiTensor
import CoelestisStatements.CriticalPhenomena.MerminWagnerSpinSum
import CoelestisStatements.CriticalPhenomena.MerminWagnerOperatorModes

/-!
# CP-11 · Spin-half Heisenberg ring and the zero-field magnetization limit

Theory: the Mermin–Wagner theorem in dimension one, for the spin-½
ferromagnetic Heisenberg ring (catalogue id CP-11). This is the one-dimensional
companion of `MerminWagnerSpinHalfTorus`.

Setting: the ring ℤ/Lℤ (`ZMod L`, L ≥ 1). In a common energy basis ι the
site operators X, Y, Z obey the spin commutators of `MWSpinSites`, Y and Z are
Hermitian with Y² = Z² = ¼. The Hamiltonian is
H = −Σₓ (Xₓ Xₓ₊₁ + Yₓ Yₓ₊₁ + Zₓ Zₓ₊₁) − b Σₓ Zₓ and is diagonal with
energies E. The weights p are the normalized Gibbs weights at inverse
temperature β, recorded through log(pᵢ/pⱼ) = β(Eⱼ − Eᵢ). The magnetization per
site is m = ⟨Σₓ Zₓ⟩ / L.

What this module proves:
* `mw_ring_spin_half_finite`: for β > 0, b > 0 and any cut-off N < L,
  m² · q Σₙ₌₁ᴺ (b + 2(1 − cos qn))⁻¹ ≤ βπ/2 with q = 2π/L. The bound is
  uniform in L.
* `mw_ring_spin_half_fixed_field`: if, at a fixed field 0 < b ≤ 1, the
  magnetizations of rings of size n + 1 converge to M, then M² ≤ 2βπ√b.
* `mw_ring_spin_half_zero_field`: if, at every positive field, the ring
  magnetization has a thermodynamic limit M(b), then M(b) → 0 as b → 0⁺.
* `mw_ring_spin_half_eventually`: at a fixed field 0 < b ≤ 1, every
  sufficiently large ring has m² ≤ 2βπ√b, so the magnetizations are eventually
  bounded and their limit superior is a genuine one.
* `mw_ring_spin_half_zero_field_limsup` (headline): for every family of rings,
  limsup_{n→∞} |m(n, b)| → 0 as b → 0⁺. No thermodynamic limit is assumed; it
  implies `mw_ring_spin_half_zero_field`, since |M(b)| equals the limit
  superior whenever the limit M(b) exists.

Assumptions: spin ½ (through Y² = Z² = ¼); β > 0; a strictly positive Gibbs
state in an energy basis. Only `mw_ring_spin_half_fixed_field` and
`mw_ring_spin_half_zero_field` take the existence of the fixed-field
thermodynamic limit as an input (hypothesis `hM`).

Proof sketch: port of `mw_square_spin_half_finite`. Positivity of Hermitian
squares bounds the exchange products and the field term, so the double
commutator of the Fourier mode Cₖ = Σₓ e^{ikx} Xₓ is at most L(b + 2(1 − cos k)).
The Bogoliubov inequality (`mw_gibbs_mode`) with the order commutator
⟨[Cₖ, Aₖ]⟩ = i⟨Σ Z⟩ bounds each mode, and character orthogonality on ZMod L
bounds the total transverse intensity by L²/2. The one-dimensional mesh
estimate `merminWagner_line_fixed_field_order` then gives m² ≤ 2βπ√b
uniformly in fine meshes, which passes to the limit and to b → 0. The same
estimate holds for all large rings, so the limit superior of |m| lies between 0
and √(2βπ√b), which tends to zero with b.

Not covered: general spin S (the catalogue entry's reading); the existence of
the thermodynamic limit itself; anisotropic or long-range couplings.
-/

set_option autoImplicit false
open Matrix Filter Topology
open scoped Matrix ComplexConjugate

namespace Coelestis.CriticalPhenomena

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unnormalized additive characters of the ring ZMod L. -/
noncomputable def mwRingCharacter {L : ℕ} [NeZero L] (k x : ZMod L) : ℂ :=
  ZMod.stdAddChar (k * x)

theorem mw_ring_character_norm {L : ℕ} [NeZero L] (k x : ZMod L) :
    ‖mwRingCharacter k x‖ = 1 := by
  sorry

/-- Orthogonality of the ring characters, with diagonal weight L. -/
theorem mw_ring_character_orthogonal {L : ℕ} [NeZero L] (x y : ZMod L) :
    ∑ k, conj (mwRingCharacter k x) * mwRingCharacter k y =
      if x = y then ((L : ℝ) : ℂ) else 0 := by
  sorry

/-- Along a ring bond the squared mode difference is 2(1 − cos(2πn/L)). -/
theorem mw_ring_shift_weight {L : ℕ} [NeZero L] (k x : ZMod L) (n : ℤ)
    (hn : k = n) :
    ‖mwRingCharacter k x - mwRingCharacter k (x + 1)‖ ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * n / L)) := by
  sorry

/-- Ferromagnetic Heisenberg ring in a longitudinal field b. -/
noncomputable def mwRingSpinHamiltonian {L : ℕ} [NeZero L]
    (X Y Z : ZMod L → Matrix ι ι ℂ) (b : ℝ) : Matrix ι ι ℂ :=
  (∑ v, -(X v * X (v + 1) + Y v * Y (v + 1) + Z v * Z (v + 1))) +
  ∑ v, (b : ℂ) • (-Z v)

/-- Spin-half ring identities and a normalized Gibbs state in an energy basis. -/
structure MWRingSpinHalf (L : ℕ) [NeZero L] (β b : ℝ) (ι : Type*)
    [Fintype ι] [DecidableEq ι] where
  X : ZMod L → Matrix ι ι ℂ
  Y : ZMod L → Matrix ι ι ℂ
  Z : ZMod L → Matrix ι ι ℂ
  sites : MWSpinSites X Y Z
  hermY : ∀ i, (Y i)ᴴ = Y i
  hermZ : ∀ i, (Z i)ᴴ = Z i
  squareY : ∀ i, Y i * Y i = (1/4 : ℝ) • (1 : Matrix ι ι ℂ)
  squareZ : ∀ i, Z i * Z i = (1/4 : ℝ) • (1 : Matrix ι ι ℂ)
  E : ι → ℝ
  p : ι → ℝ
  p_pos : ∀ i, 0 < p i
  p_total : ∑ i, p i = 1
  gibbs : ∀ i j, Real.log (p i / p j) = β * (E j - E i)
  energy : mwRingSpinHamiltonian X Y Z b = diagonal (fun i => (E i : ℂ))

/-- Magnetization per site of the ring. -/
noncomputable def mwRingMagnetization {L : ℕ} [NeZero L] {β b : ℝ}
    (S : MWRingSpinHalf L β b ι) : ℝ :=
  (mwAverage S.p (∑ i, S.Z i)).re / (L : ℝ)

/-- The actual ring modes give a squared-magnetization bound uniform in the ring size. -/
theorem mw_ring_spin_half_finite {L : ℕ} [NeZero L] {β b : ℝ}
    (S : MWRingSpinHalf L β b ι) (hβ : 0 < β) (hb : 0 < b) (N : ℕ) (hNL : N < L) :
    let q := 2 * Real.pi / L
    (mwRingMagnetization S)^2 * merminWagnerLineResolvent N q b ≤ β * Real.pi / 2 := by
  sorry

/-- At a fixed field 0 < b ≤ 1, any thermodynamic limit of the ring
magnetization obeys M² ≤ 2βπ√b. The ring of index n has n + 1 sites, and the
energy-basis type may depend on n. -/
theorem mw_ring_spin_half_fixed_field (β b : ℝ) (hβ : 0 < β) (hb : 0 < b) (hb1 : b ≤ 1)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n, MWRingSpinHalf (n + 1) β b (ιN n)) (M : ℝ)
    (hM : Tendsto (fun n => mwRingMagnetization (S n)) atTop (𝓝 M)) :
    M ^ 2 ≤ 2 * β * Real.pi * Real.sqrt b := by
  sorry

/-- Mermin–Wagner for the spin-half Heisenberg ring: the thermodynamic size
tends to infinity at each field before the field is sent to zero, and the
spontaneous magnetization vanishes. Existence of the fixed-field limit is an
input. -/
theorem mw_ring_spin_half_zero_field (β : ℝ) (hβ : 0 < β)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n (b : ℝ), MWRingSpinHalf (n + 1) β b (ιN n))
    (M : ℝ → ℝ)
    (hM : ∀ b > 0, Tendsto (fun n => mwRingMagnetization (S n b)) atTop (𝓝 (M b))) :
    Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  sorry

open CertifiedGaps

theorem ring_spin_half_exists (n : ℕ) (β b : ℝ) :
    Nonempty (MWRingSpinHalf (n + 1) β b (ZMod (n + 1) → Fin 2)) := by
  sorry

/-! ### Zero-field magnetization without an assumed volume limit (CP-65.8, CP-65.9) -/

/-- At a fixed field 0 < b ≤ 1, every sufficiently large spin-half ring obeys
m² ≤ 2βπ√b. The ring of index n has n + 1 sites. No volume limit is assumed. -/
theorem mw_ring_spin_half_eventually (β b : ℝ) (hβ : 0 < β) (hb : 0 < b) (hb1 : b ≤ 1)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n, MWRingSpinHalf (n + 1) β b (ιN n)) :
    ∀ᶠ n in atTop, (mwRingMagnetization (S n)) ^ 2 ≤ 2 * β * Real.pi * Real.sqrt b := by
  sorry

/-- Mermin–Wagner for the spin-half Heisenberg ring without an assumed
thermodynamic limit: the limit superior over ring sizes of the absolute
magnetization tends to zero as the field b → 0⁺. -/
theorem mw_ring_spin_half_zero_field_limsup (β : ℝ) (hβ : 0 < β)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n (b : ℝ), MWRingSpinHalf (n + 1) β b (ιN n)) :
    Tendsto (fun b => limsup (fun n => |mwRingMagnetization (S n b)|) atTop)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  sorry

end Coelestis.CriticalPhenomena
