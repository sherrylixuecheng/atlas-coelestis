import Coelestis.SolidState.SpaceGroupExtensionDefect

set_option autoImplicit false

open Coelestis.SolidState

example : spaceGroupDefect (fun _ : PUnit => (3 : ℤ)) 1 1 = 3 := by
  norm_num [spaceGroupDefect]
