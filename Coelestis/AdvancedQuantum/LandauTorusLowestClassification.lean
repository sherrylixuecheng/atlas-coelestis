import Coelestis.AdvancedQuantum.LandauTorusFluxMultiplicity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# QA-19 · Classification of the lowest magnetic level in Fourier coordinates

For the rectangular magnetic torus, the lowest-level annihilator in each
longitudinal Fourier mode is a first-order scalar differential operator.
Its integrating factor fixes the whole mode from its value at the
oscillator center. Magnetic boundary matching makes those values periodic
by the flux integer. Thus the space of all matched lowest-level mode
profiles has dimension equal to the number of flux quanta. The domain of
the torus Hamiltonian and the identification with its spectral projection
are outside this Fourier-coordinate statement.
-/

set_option autoImplicit false
namespace Coelestis.AdvancedQuantum

/-- The real Gaussian as a complex-valued profile. -/
noncomputable def landauLowestProfile (α c x : ℝ) : ℂ :=
  (Real.exp (-α * (x - c)^2) : ℂ)

private theorem landauLowest_exp_derivative (α c x : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.exp (α * (u - c)^2) : ℂ))
      (↑(2 * α * (x - c) * Real.exp (α * (x - c)^2)) : ℂ) x := by
  have hq : HasDerivAt (fun u : ℝ => α * (u - c)^2) (2 * α * (x - c)) x := by
    convert ((((hasDerivAt_id x).sub_const c).pow 2).const_mul α) using 1 <;>
      simp [id] <;> ring
  simpa only [mul_comm] using hq.exp.ofReal_comp

/-- A solution of the mode annihilation equation is exactly a Gaussian
with amplitude given by the mode's central value. -/
theorem landau_lowest_mode_iff (α c : ℝ) (f : ℝ → ℂ) :
    (∀ x, HasDerivAt f ((↑(-2 * α * (x - c) : ℝ) : ℂ) * f x) x) ↔
      ∀ x, f x = landauLowestProfile α c x * f c := by
  constructor
  · intro hf
    let g : ℝ → ℂ := fun x => (Real.exp (α * (x - c)^2) : ℂ) * f x
    have hg (x : ℝ) : HasDerivAt g 0 x := by
      apply ((landauLowest_exp_derivative α c x).mul (hf x)).congr_deriv
      push_cast
      ring
    intro x
    have hconst : g x = g c :=
      is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt)
        (fun u => (hg u).deriv) x c
    have hc : g c = f c := by simp [g]
    have hcancel : landauLowestProfile α c x *
        (Real.exp (α * (x - c)^2) : ℂ) = 1 := by
      simp only [landauLowestProfile, ← Complex.ofReal_mul, ← Real.exp_add]
      rw [neg_mul, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    calc
      f x = landauLowestProfile α c x * g x := by
        rw [show g x = (Real.exp (α * (x - c)^2) : ℂ) * f x from rfl,
          ← mul_assoc, hcancel, one_mul]
      _ = _ := by rw [hconst, hc]
  · intro hf x
    have hfun : f = fun u => landauLowestProfile α c u * f c := funext hf
    have hD := (landauLowest_exp_derivative (-α) c x).mul_const (f c)
    have hD' : HasDerivAt (fun u => landauLowestProfile α c u * f c)
        ((↑(-2 * α * (x - c) : ℝ) : ℂ) * f x) x := by
      apply hD.congr_deriv
      rw [hf x]
      simp only [landauLowestProfile]
      push_cast
      ring
    simpa only [← hfun] using hD'

/-- Fourier profiles with the lowest-level equation and magnetic boundary matching. -/
def landauTorusLowestModes (α Lx : ℝ) (N : ℕ) (center : ℤ → ℝ) :
    Submodule ℂ (ℤ → ℝ → ℂ) where
  carrier := {f | (∀ j x, f j x = landauLowestProfile α (center j) x * f j (center j)) ∧
    (∀ j x, f (j + (N : ℤ)) (x + Lx) = f j x)}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hfShift⟩ ⟨hg, hgShift⟩
    refine ⟨?_, fun j x => congrArg₂ (· + ·) (hfShift j x) (hgShift j x)⟩
    intro j x
    simpa only [Pi.add_apply, mul_add] using congrArg₂ (· + ·) (hf j x) (hg j x)
  smul_mem' := by
    rintro a f ⟨hf, hfShift⟩
    refine ⟨fun j x => ?_, fun j x => congrArg (a * ·) (hfShift j x)⟩
    change a * f j x = landauLowestProfile α (center j) x * (a * f j (center j))
    rw [hf j x]
    ring

/-- Membership of the Fourier-profile space is the magnetic annihilation
equation together with the Fourier shift boundary condition. -/
theorem mem_landau_torus_lowest_modes (α Lx : ℝ) (N : ℕ) (center : ℤ → ℝ)
    (f : ℤ → ℝ → ℂ) :
    f ∈ landauTorusLowestModes α Lx N center ↔
      (∀ j x, HasDerivAt (f j) ((↑(-2 * α * (x - center j) : ℝ) : ℂ) * f j x) x) ∧
      (∀ j x, f (j + (N : ℤ)) (x + Lx) = f j x) := by
  change ((∀ j x, f j x = landauLowestProfile α (center j) x * f j (center j)) ∧ _) ↔ _
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨fun j => (landau_lowest_mode_iff α (center j) (f j)).mpr (h j), hs⟩
  · rintro ⟨h, hs⟩
    exact ⟨fun j => (landau_lowest_mode_iff α (center j) (f j)).mp (h j), hs⟩

/-- Taking central values gives a linear equivalence with the periodic amplitudes. -/
noncomputable def landauTorusLowestModeEquiv (α Lx : ℝ) (N : ℕ) (center : ℤ → ℝ)
    (hCenter : ∀ j, center (j + (N : ℤ)) = center j + Lx) :
    landauTorusLowestModes α Lx N center ≃ₗ[ℂ] landauTorusCoefficients N where
  toFun f := ⟨fun j => f.val j (center j), fun j => by
    change f.val (j + (N : ℤ)) (center (j + (N : ℤ))) = f.val j (center j)
    rw [hCenter]
    exact f.property.2 j (center j)⟩
  invFun a := ⟨fun j x => landauLowestProfile α (center j) x * a.val j,
      fun j x => by simp [landauLowestProfile],
      fun j x => by
        change landauLowestProfile α (center (j + (N : ℤ))) (x + Lx) * a.val (j + (N : ℤ)) =
          landauLowestProfile α (center j) x * a.val j
        have ha : a.val (j + (N : ℤ)) = a.val j := a.property j
        rw [ha, hCenter]
        unfold landauLowestProfile
        rw [show x + Lx - (center j + Lx) = x - center j by ring]⟩
  left_inv f := Subtype.ext (funext fun j => funext fun x => (f.property.1 j x).symm)
  right_inv a := Subtype.ext (funext fun j => by simp [landauLowestProfile])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- All Fourier-coordinate lowest-level solutions have exactly one complex
degree of freedom per magnetic flux quantum. -/
theorem landau_torus_lowest_dimension (α Lx : ℝ) (N : ℕ) [NeZero N] (center : ℤ → ℝ)
    (hCenter : ∀ j, center (j + (N : ℤ)) = center j + Lx) :
    Module.finrank ℂ (landauTorusLowestModes α Lx N center) = N := by
  exact (landauTorusLowestModeEquiv α Lx N center hCenter).finrank_eq.trans
    (landau_torus_flux_multiplicity N)

end Coelestis.AdvancedQuantum
