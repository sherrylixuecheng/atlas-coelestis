import Coelestis.SolidState.SymmetricCentering

set_option autoImplicit false
namespace Coelestis.SolidState

example : basalSwap (1,0,1) = (0,1,1) := rfl

example : orthoP = orthoP ∨ orthoP = orthoI ∨ orthoP = orthoF := by
  apply cubic_half_grid_centering
  · simp [orthoP]
  · intro u hu v hv
    simp only [orthoP, Set.mem_singleton_iff] at hu hv ⊢
    simp [hu, hv]
  · simp [orthoP, show (0 : OrthoParity) = (0,0,0) from rfl]
  · simp [orthoP, show (0 : OrthoParity) = (0,0,0) from rfl]
  · simp [orthoP, show (0 : OrthoParity) = (0,0,0) from rfl]
  · intro u hu
    simp only [orthoP, Set.mem_singleton_iff] at hu ⊢
    subst u
    rfl

end Coelestis.SolidState
