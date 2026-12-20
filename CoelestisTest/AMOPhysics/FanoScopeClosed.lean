import Coelestis.AMOPhysics.FanoScopeClosed

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.AMOPhysics.Test

/- A zero-coupling channel and epsilon = 0 give q = 1 and unit intensity. -/
example :
    fano_scope_closed (fun _ : Unit => 0) (fun _ => 0) Complex.I 0 (-Complex.I)
      (fun _ => 0) 0 1 (1 - Complex.I)
      (by norm_num) (by norm_num) (by intro j; simp)
      (by norm_num [fanoAmplitude, Complex.div_re, Complex.div_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im])
      (by norm_num [Complex.sub_re, Complex.sub_im]) (by norm_num) (by norm_num) =
    (1 / (Complex.I - 0 -
      fanoChannelShift (fun _ : Unit => 0) (fun _ => 0) Complex.I) ∧
      Complex.normSq (-Complex.I) = (1 + 0) ^ 2 / (1 + 0)) := by
  apply fano_scope_closed
  all_goals norm_num [fanoChannelShift, fanoAmplitude, Complex.div_re,
    Complex.div_im, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]

end Coelestis.AMOPhysics.Test
