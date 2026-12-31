import Good24
import None23
open Rosary
/-- The minimum length of a circular word containing every ordering of the 7 letters 0..6 as a subsequence during one forward traversal is
24. The starting point may depend on the ordering, letters may be skipped, and no position may be used twice. Further symbols are allowed
in the word and do not help. (`Good` and `IsR` in Rosary.lean; OEIS A373728, term for n = 7.)
The lower bound uses `none23`, which is evaluated by compiled code (`native_decide`). -/
theorem r7 : IsR 7 24 := isR word24 good24 rfl none23
