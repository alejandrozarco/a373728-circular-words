import Rosary
open Rosary
/-- no good word of length 23 on 7 letters: the complete list is empty (evaluated by compiled code) -/
theorem none23 : gen 6 23 23 = [] := by native_decide
