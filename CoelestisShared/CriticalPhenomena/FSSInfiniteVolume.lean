import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Shared definitions for the infinite-volume limit of the torus O(N) Gibbs states (CP-18)

Contract definitions used by both `Coelestis/CriticalPhenomena/FSSInfiniteVolumeLimit.lean` and
its statement. They live here because `fssIVClamp` and the `NeZero` instance embed proofs.

* `fssIVConfig d N`: infinite-volume spin configurations on `ℤ^d`, each of the `N` components in
  `[-1, 1]` (a compact metrizable space).
* `fssIVClamp`: the projection of `ℝ` onto `[-1, 1]`; it is the identity on unit-vector components.
* `fssIVSide n = 2 n + 4`: the even side lengths `L > 2` of the periodic boxes.
* `fssIVTorusSite L z`: the periodic image `(z_i mod L)_i` of a lattice site.
* `fssIVExtend σ ω`: the periodic extension to `ℤ^d` of a torus configuration, read through the
  spin map `σ` and clamped to `[-1, 1]`.
* `fssIVLatticeCoupling β`: the nearest-neighbour coupling on `ℤ^d` (`β` if `v - u = ±e_i`).
* `fssIVNbhd x`: the box `x + {-1, 0, 1}^d`, which contains `x` and its neighbours.
* `fssIVSiteEnergy β x η`: the energy of the bonds at `x`,
  `(1/4) Σ_{u,v ∈ x + {-1,0,1}^d, u = x or v = x} J(u,v) |η_u - η_v|²`, i.e. `(β/2) Σ_{y ~ x} |η_x - η_y|²`.
* `fssIVSingleSite μ₀ σ`: the single-spin measure `μ₀` pushed to `[-1, 1]^N` through the clamped `σ`.
* `fssIVSiteKernel μ₀ σ β x f η`: the single-site Gibbs specification at `x` applied to `f`,
  `∫ f(η^{x←b}) e^{-H_x(η^{x←b})} dν(b) / ∫ e^{-H_x(η^{x←b})} dν(b)`.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- Infinite-volume configurations: `N` spin components in `[-1, 1]` at every site of `ℤ^d`. -/
abbrev fssIVConfig (d N : ℕ) : Type := (Fin d → ℤ) → Fin N → Set.Icc (-1 : ℝ) 1

/-- Projection of a real number onto `[-1, 1]`. -/
noncomputable def fssIVClamp (x : ℝ) : Set.Icc (-1 : ℝ) 1 :=
  Set.projIcc (-1) 1 (by norm_num) x

/-- Side lengths `2 n + 4` (even and larger than `2`) of the periodic boxes. -/
def fssIVSide (n : ℕ) : ℕ := 2 * n + 4

instance fssIVSide_neZero (n : ℕ) : NeZero (fssIVSide n) := ⟨by simp [fssIVSide]⟩

/-- Periodic image of a lattice site of `ℤ^d` in `(ZMod L)^d`. -/
def fssIVTorusSite (L : ℕ) {d : ℕ} (z : Fin d → ℤ) : Fin d → ZMod L := fun i => (z i : ZMod L)

/-- Periodic extension to `ℤ^d` of a torus configuration, read through the spin map `σ`. -/
noncomputable def fssIVExtend {d N L : ℕ} {S : Type*} (σ : S → Fin N → ℝ)
    (ω : (Fin d → ZMod L) → S) : fssIVConfig d N :=
  fun z k => fssIVClamp (σ (ω (fssIVTorusSite L z)) k)

/-- Nearest-neighbour coupling on `ℤ^d`: `β` if `v - u = ±e_i` for some `i`, else `0`. -/
noncomputable def fssIVLatticeCoupling {d : ℕ} (β : ℝ) (u v : Fin d → ℤ) : ℝ :=
  if ∃ i, v - u = Pi.single i 1 ∨ u - v = Pi.single i 1 then β else 0

/-- The box `x + {-1, 0, 1}^d` around a site. -/
def fssIVNbhd {d : ℕ} (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)).image (x + ·)

/-- Energy of the bonds at the site `x`. -/
noncomputable def fssIVSiteEnergy {d N : ℕ} (β : ℝ) (x : Fin d → ℤ) (η : fssIVConfig d N) : ℝ :=
  (1 / 4 : ℝ) * ∑ u ∈ fssIVNbhd x, ∑ v ∈ fssIVNbhd x,
    if u = x ∨ v = x then
      fssIVLatticeCoupling β u v * ∑ k, ((η u k : ℝ) - (η v k : ℝ)) ^ 2
    else 0

/-- The single-spin a priori measure pushed to `[-1, 1]^N`. -/
noncomputable def fssIVSingleSite {N : ℕ} {S : Type*} [MeasurableSpace S] (μ₀ : MeasureTheory.Measure S)
    (σ : S → Fin N → ℝ) : MeasureTheory.Measure (Fin N → Set.Icc (-1 : ℝ) 1) :=
  μ₀.map fun s k => fssIVClamp (σ s k)

/-- The single-site Gibbs specification at `x` applied to an observable `f`. -/
noncomputable def fssIVSiteKernel {d N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : MeasureTheory.Measure S) (σ : S → Fin N → ℝ) (β : ℝ) (x : Fin d → ℤ)
    (f : fssIVConfig d N → ℝ) (η : fssIVConfig d N) : ℝ :=
  (∫ b, f (Function.update η x b) * Real.exp (-fssIVSiteEnergy β x (Function.update η x b))
      ∂fssIVSingleSite μ₀ σ) /
    ∫ b, Real.exp (-fssIVSiteEnergy β x (Function.update η x b)) ∂fssIVSingleSite μ₀ σ

end Coelestis.CriticalPhenomena
