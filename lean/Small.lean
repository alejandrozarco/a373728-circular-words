import Rosary
open Rosary
theorem r2 : IsR 2 2 := isR (n := 1) (L := 1) [0, 1] (by decide +kernel) rfl (by native_decide)
theorem r3 : IsR 3 4 := isR (n := 2) (L := 3) [0, 1, 0, 2] (by decide +kernel) rfl (by native_decide)
theorem r4 : IsR 4 8 := isR (n := 3) (L := 7) [0, 1, 0, 2, 0, 1, 0, 3] (by decide +kernel) rfl (by native_decide)
theorem r5 : IsR 5 12 := isR (n := 4) (L := 11) [0, 1, 0, 2, 3, 4, 0, 1, 0, 4, 3, 2] (by decide +kernel) rfl (by native_decide)
theorem r6 : IsR 6 17 := isR (n := 5) (L := 16) [0, 1, 0, 2, 3, 4, 0, 1, 5, 3, 4, 2, 1, 0, 4, 3, 5] (by decide +kernel) rfl (by native_decide)
