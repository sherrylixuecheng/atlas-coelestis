import Coelestis.CriticalPhenomena.MerminWagnerSpinBonds

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

open Matrix
open scoped Matrix

example : MWSpinSites (fun _ : Unit => (0 : Matrix (Fin 2) (Fin 2) ℂ))
    (fun _ => 0) (fun _ => 0) := by
  constructor <;> intros <;> simp [Ring.lie_def]

example : ⁅(!![0,1;1,0] : Matrix (Fin 2) (Fin 2) ℂ),
    (!![0,-Complex.I;Complex.I,0] : Matrix (Fin 2) (Fin 2) ℂ)⁆ =
    (2 * Complex.I) • (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A single spin-1/2 site in the normalization of `MWSpinSites`:
`X = σˣ/2`, `Y = σʸ`, `Z = σᶻ`, so that `⁅X,Y⁆ = iZ` and `⁅X,Z⁆ = -iY`. -/
private noncomputable def spinX : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ => !![0, 1/2; 1/2, 0]
private noncomputable def spinY : Unit → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ => !![0, -Complex.I; Complex.I, 0]
private noncomputable def spinZ : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ => !![1, 0; 0, -1]

/-- Non-vacuity: the spin-1/2 site satisfies every commutator hypothesis with
nonzero matrices. -/
private theorem spinHalf : MWSpinSites spinX spinY spinZ where
  herm _ := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [spinX, Matrix.conjTranspose_apply, Complex.ext_iff]
  xx _ _ := by simp [spinX, Ring.lie_def]
  xy _ := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [spinX, spinY, spinZ, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.ext_iff]
  xz _ := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [spinX, spinY, spinZ, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.ext_iff]
  xy_off i j h := absurd (Subsingleton.elim i j) h
  xz_off i j h := absurd (Subsingleton.elim i j) h

/-- The order commutator for a unit-modulus Fourier weight on the spin-1/2 site. -/
example :=
  mw_order_commutator spinHalf (fun _ : Unit => (1 : ℂ)) (fun _ => by simp)

/-- The longitudinal-field double commutator with Fourier weight `i`. -/
example :=
  mw_field_double spinHalf (fun _ : Unit => Complex.I) ()

/-- The exchange double commutator of the (degenerate) on-site bond. -/
example :=
  mw_bond_double spinHalf (fun _ : Unit => Complex.I) () ()

end Coelestis.CriticalPhenomena
