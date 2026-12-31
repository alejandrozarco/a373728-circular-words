import Rosary
open Rosary
/-- all 5040 orderings are found in this word of 24 letters: checked by the kernel alone. The orderings are cut into parts to save memory. -/
def word24 : W := [0, 1, 2, 0, 3, 4, 1, 5, 6, 2, 0, 3, 1, 5, 6, 4, 3, 0, 2, 1, 6, 5, 4, 3]
def part (i : Nat) : Bool := (((perms 7).drop (504 * i)).take 504).all fun p => (List.range word24.length).any fun j => p.isSublist (word24.drop j ++ word24.take j)
theorem part0 : part 0 = true := by decide +kernel
theorem part1 : part 1 = true := by decide +kernel
theorem part2 : part 2 = true := by decide +kernel
theorem part3 : part 3 = true := by decide +kernel
theorem part4 : part 4 = true := by decide +kernel
theorem part5 : part 5 = true := by decide +kernel
theorem part6 : part 6 = true := by decide +kernel
theorem part7 : part 7 = true := by decide +kernel
theorem part8 : part 8 = true := by decide +kernel
theorem part9 : part 9 = true := by decide +kernel

theorem take_all {f : W → Bool} : ∀ (k : Nat) (l : List W), l.length ≤ 504 * k → (∀ i, i < k → ((l.drop (504 * i)).take 504).all f = true) → l.all f = true
  | 0, l, h, _ => by have : l = [] := List.length_eq_zero_iff.1 (by omega)
                     subst this; rfl
  | k + 1, l, h, hp => by
    have h0 := hp 0 (by omega)
    have h1 := take_all k (l.drop 504) (by simp; omega) (fun i hi => by
      have := hp (i + 1) (by omega)
      rw [List.drop_drop]; rwa [show 504 + 504 * i = 504 * (i + 1) by omega])
    rw [← List.take_append_drop 504 l, List.all_append, h1]; simpa using h0
theorem len7 : (perms 7).length = 5040 := by decide +kernel
theorem good24 : goodB 7 word24 = true := by
  refine take_all 10 (perms 7) (by rw [len7]; omega) ?_
  intro i hi
  match i, hi with
  | 0, _ => exact part0
  | 1, _ => exact part1
  | 2, _ => exact part2
  | 3, _ => exact part3
  | 4, _ => exact part4
  | 5, _ => exact part5
  | 6, _ => exact part6
  | 7, _ => exact part7
  | 8, _ => exact part8
  | 9, _ => exact part9
