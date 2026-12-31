import Std.Data.HashSet
/-!
# Circular words containing every ordering of n letters (OEIS A373728)
Core Lean and Std only. `Good n w`: every ordering of 0..n-1 is a subsequence of some rotation of `w`, read once.
-/
namespace Rosary
abbrev W := List Nat

/-- `w` is written around a circle. Every ordering `p` of `0, …, n-1` is a subsequence (not necessarily contiguous) of a rotation
`v ++ u` of `w = u ++ v`: start anywhere, read in the one fixed direction, at most once around. `w` may contain any natural numbers. -/
def Good (n : Nat) (w : W) : Prop :=
  ∀ p : W, p.Perm (List.range n) → ∃ u v, w = u ++ v ∧ p.Sublist (v ++ u)

/-- `r` is the least length of a good word (for `n = 0` this is 0) -/
def IsR (n r : Nat) : Prop := (∃ w, Good n w ∧ w.length = r) ∧ ∀ w, Good n w → r ≤ w.length

/-! ## Symmetries -/
/-- `f` permutes `0..n-1` and fixes everything else -/
def IsRen (n : Nat) (f : Nat → Nat) : Prop := ((List.range n).map f).Perm (List.range n) ∧ ∀ x, n ≤ x → f x = x

inductive Eqv (n : Nat) (a : W) : W → Prop
  | refl : Eqv n a a
  | rot (u v : W) : Eqv n a (u ++ v) → Eqv n a (v ++ u)
  | rev (b : W) : Eqv n a b → Eqv n a b.reverse
  | ren (f : Nat → Nat) (b : W) : IsRen n f → Eqv n a b → Eqv n a (b.map f)

theorem Eqv.trans {n a b c} (h1 : Eqv n a b) (h2 : Eqv n b c) : Eqv n a c := by
  induction h2 with
  | refl => exact h1
  | rot u v _ ih => exact .rot u v ih
  | rev b _ ih => exact .rev b ih
  | ren f b hf _ ih => exact .ren f b hf ih

theorem rot_rot {w u v u' v' : W} (h : w = u ++ v) (h' : w = u' ++ v') :
    ∃ s t, v ++ u = s ++ t ∧ v' ++ u' = t ++ s := by
  subst h
  rcases List.append_eq_append_iff.1 h' with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
  · exact ⟨a, v' ++ u, by simp, by simp⟩
  · exact ⟨v ++ u', a, by simp, by simp⟩

theorem good_rot {n} {u v : W} (h : Good n (u ++ v)) : Good n (v ++ u) := by
  intro p hp
  obtain ⟨a, b, hab, hs⟩ := h p hp
  obtain ⟨s, t, h1, h2⟩ := rot_rot rfl hab
  exact ⟨s, t, h1, h2 ▸ hs⟩

theorem good_rev {n} {w : W} (h : Good n w) : Good n w.reverse := by
  intro p hp
  obtain ⟨a, b, hab, hs⟩ := h p.reverse ((List.reverse_perm p).trans hp)
  refine ⟨b.reverse, a.reverse, by simp [hab], ?_⟩
  have := hs.reverse
  simpa using this

theorem perm_map_inv {f : Nat → Nat} {p m : W} (h : p.Perm m) : ∀ l : W, m = l.map f → ∃ q : W, q.Perm l ∧ q.map f = p := by
  induction h with
  | nil => intro l hl; exact ⟨[], by cases l <;> simp_all, rfl⟩
  | cons x _ ih =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons y l =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨q, hq, e⟩ := ih l hl.2
      exact ⟨y :: q, hq.cons y, by simp [e, hl.1]⟩
  | swap x y l0 =>
    intro l hl
    match l, hl with
    | a :: b :: l, hl =>
      simp only [List.map_cons, List.cons.injEq] at hl
      exact ⟨b :: a :: l, List.Perm.swap a b l, by simp [hl.1, hl.2.1, hl.2.2]⟩
  | trans _ _ ih1 ih2 =>
    intro l hl
    obtain ⟨q, hq, e⟩ := ih2 l hl
    obtain ⟨q', hq', e'⟩ := ih1 q e.symm
    exact ⟨q', hq'.trans hq, e'⟩

theorem good_ren {n f} {w : W} (hf : IsRen n f) (h : Good n w) : Good n (w.map f) := by
  intro p hp
  obtain ⟨q, hq, e⟩ := perm_map_inv (f := f) (hp.trans hf.1.symm) _ rfl
  obtain ⟨a, b, hab, hs⟩ := h q hq
  exact ⟨a.map f, b.map f, by simp [hab], by have := hs.map f; simpa [e] using this⟩

theorem good_eqv {n} {a b : W} (h : Eqv n a b) (g : Good n a) : Good n b := by
  induction h with
  | refl => exact g
  | rot u v _ ih => exact good_rot ih
  | rev b _ ih => exact good_rev ih
  | ren f b hf _ ih => exact good_ren hf ih

theorem isRen_lt {n f} (hf : IsRen n f) {x} (hx : x < n) : f x < n := by
  have : f x ∈ (List.range n).map f := List.mem_map.2 ⟨x, List.mem_range.2 hx, rfl⟩
  exact List.mem_range.1 (hf.1.mem_iff.1 this)

theorem isRen_succ {n f} (hf : IsRen n f) : IsRen (n + 1) f := by
  refine ⟨?_, fun x hx => hf.2 x (by omega)⟩
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, hf.2 n (Nat.le_refl n)]
  exact hf.1.append_right _

/-! ## Deleting the letter `n` -/
abbrev del (n : Nat) (w : W) : W := w.filter (fun x => x != n)

theorem lift {n} {b r : W} (h : Eqv n b r) : ∀ w : W, del n w = b →
    ∃ w', Eqv (n + 1) w w' ∧ del n w' = r ∧ w'.count n = w.count n := by
  induction h with
  | refl => intro w hw; exact ⟨w, .refl, hw, rfl⟩
  | rot u v _ ih =>
    intro w hw
    obtain ⟨w', e, hd, hc⟩ := ih w hw
    obtain ⟨s, t, rfl, hs, ht⟩ := List.filter_eq_append_iff.1 hd
    exact ⟨t ++ s, .rot s t e, by simp [del, hs, ht], by simp only [List.count_append] at hc ⊢; omega⟩
  | rev b _ ih =>
    intro w hw
    obtain ⟨w', e, hd, hc⟩ := ih w hw
    exact ⟨w'.reverse, .rev w' e, by simp [del, List.filter_reverse, ← hd], by simpa using hc⟩
  | ren f b hf _ ih =>
    intro w hw
    obtain ⟨w', e, hd, hc⟩ := ih w hw
    have key : ∀ x, (f x == n) = (x == n) := by
      intro x
      rcases Nat.lt_or_ge x n with hx | hx
      · have := isRen_lt hf hx
        rw [Bool.eq_iff_iff]; simp; omega
      · rw [hf.2 x hx]
    refine ⟨w'.map f, .ren f w' (isRen_succ hf) e, ?_, ?_⟩
    · rw [← hd]; simp only [del, List.filter_map]
      congr 1; apply List.filter_congr; intro x _; simp [bne, key x]
    · rw [← hc]; simp only [List.count, List.countP_map]
      apply List.countP_congr; intro x _; simp [key x]

theorem good_del_aux {n} {w : W} (g : Good (n + 1) w) {q : W} (hq : q.Perm (List.range n)) :
    ∃ s t, w = s ++ n :: t ∧ q.Sublist (del n t ++ del n s) := by
  have hp : (n :: q).Perm (List.range (n + 1)) := by
    rw [List.range_succ]
    exact (hq.cons n).trans (List.perm_append_comm (l₁ := [n]) (l₂ := List.range n))
  have hqn : del n q = q := by
    apply List.filter_eq_self.2
    intro x hx
    have := List.mem_range.1 (hq.mem_iff.1 hx)
    simp; omega
  obtain ⟨u, v, rfl, hs⟩ := g _ hp
  obtain ⟨r1, r2, h1, h2, h3⟩ := List.cons_sublist_iff.1 hs
  obtain ⟨s', t0, rfl⟩ := List.append_of_mem h2
  have h1' : v ++ u = s' ++ (n :: (t0 ++ r2)) := by simp [h1]
  have hq' : q.Sublist (t0 ++ r2) := h3.trans (List.sublist_append_right _ _)
  generalize t0 ++ r2 = t' at h1' hq'
  have fin : ∀ z : W, t'.Sublist z → q.Sublist (del n z) := by
    intro z hz; rw [← hqn]; exact (hq'.trans hz).filter _
  rcases List.append_eq_append_iff.1 h1' with ⟨a, rfl, hu⟩ | ⟨a, rfl, hu⟩
  · -- the letter n was found in u
    refine ⟨a, t' ++ v, by simp [hu], ?_⟩
    have := fin (t' ++ v ++ a) (by rw [List.append_assoc]; exact List.sublist_append_left _ _)
    simpa [del] using this
  · cases a with
    | nil =>
      simp only [List.nil_append] at hu
      refine ⟨[], t' ++ s', by simp [← hu], ?_⟩
      have := fin (t' ++ s') (List.sublist_append_left _ _)
      simpa [del] using this
    | cons y a =>
      simp only [List.cons_append, List.cons.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      refine ⟨u ++ s', a, by simp, ?_⟩
      have := fin (a ++ u ++ s') (List.sublist_append_left _ _)
      simpa [del] using this

theorem good_del {n} {w : W} (g : Good (n + 1) w) : Good n (del n w) := by
  intro q hq
  obtain ⟨s, t, rfl, h⟩ := good_del_aux g hq
  exact ⟨del n s, del n t, by simp [del], h⟩

/-! ## All orderings -/
def insertAll (x : Nat) : W → List W
  | [] => [[x]]
  | a :: l => (x :: a :: l) :: (insertAll x l).map (a :: ·)

def perms : Nat → List W
  | 0 => [[]]
  | n + 1 => (perms n).flatMap (insertAll n)

theorem mem_insertAll {x : Nat} : ∀ {l p : W}, p ∈ insertAll x l ↔ ∃ s t, l = s ++ t ∧ p = s ++ x :: t := by
  intro l
  induction l with
  | nil =>
    intro p; simp only [insertAll, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨s, t, h, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm; rfl
  | cons a l ih =>
    intro p; simp only [insertAll, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨p', hp', rfl⟩)
      · exact ⟨[], a :: l, rfl, rfl⟩
      · obtain ⟨s, t, rfl, rfl⟩ := ih.1 hp'
        exact ⟨a :: s, t, rfl, rfl⟩
    · rintro ⟨s, t, h, rfl⟩
      cases s with
      | nil => left; simp at h; simp [h]
      | cons b s =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr ⟨s ++ x :: t, ih.2 ⟨s, t, rfl, rfl⟩, rfl⟩

theorem mem_perms : ∀ {n : Nat} {p : W}, p ∈ perms n ↔ p.Perm (List.range n) := by
  intro n
  induction n with
  | zero => intro p; simp [perms]
  | succ n ih =>
    intro p
    simp only [perms, List.mem_flatMap, mem_insertAll]
    have hr : (List.range (n + 1)).Perm (n :: List.range n) := by
      rw [List.range_succ]; exact List.perm_append_comm (l₁ := List.range n) (l₂ := [n])
    constructor
    · rintro ⟨q, hq, s, t, rfl, rfl⟩
      exact (List.perm_middle.trans ((ih.1 hq).cons n)).trans hr.symm
    · intro hp
      have hm : n ∈ p := hp.mem_iff.2 (by simp)
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hm
      refine ⟨s ++ t, ih.2 ?_, s, t, rfl, rfl⟩
      exact (List.perm_middle.symm.trans (hp.trans hr)).cons_inv

/-! ## Sets of orderings as bit masks -/
def mask (f : W → Bool) : List W → Nat
  | [] => 0
  | q :: qs => 2 * mask f qs + (f q).toNat

theorem lor_step (a c : Nat) (b d : Bool) : (2 * a + b.toNat) ||| (2 * c + d.toNat) = 2 * (a ||| c) + (b || d).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => cases b <;> cases d <;> simp [Nat.testBit_zero] <;> omega
  | succ i =>
    have e : ∀ (z : Nat) (y : Bool), (2 * z + y.toNat) / 2 = z := by intro z y; cases y <;> simp <;> omega
    rw [Nat.testBit_or]; simp only [Nat.testBit_succ, e]; rw [Nat.testBit_or]

theorem mask_or (f g : W → Bool) : ∀ ps, mask f ps ||| mask g ps = mask (fun q => f q || g q) ps
  | [] => by simp [mask]
  | q :: qs => by simp only [mask, lor_step, mask_or f g qs]

theorem mask_congr {f g : W → Bool} : ∀ {ps}, (∀ q ∈ ps, f q = g q) → mask f ps = mask g ps
  | [], _ => rfl
  | q :: qs, h => by
    simp only [mask, h q (List.mem_cons_self), mask_congr (fun q hq => h q (List.mem_cons_of_mem _ hq))]

/-! ## Putting the letter back -/
/-- for every gap (before each letter of `rest`): the letter, the set of orderings found from that gap once around, and the union of the
sets from there on -/
def cells (ps : List W) : W → W → List (Nat × Nat × Nat)
  | _, [] => []
  | pre, a :: tl =>
    let t := cells ps (pre ++ [a]) tl
    let m := mask (fun q => q.isSublist (a :: tl ++ pre)) ps
    (a, m, m ||| (match t with | [] => 0 | c :: _ => c.2.2)) :: t

/-- `next` continues behind the present letter `a`; up to `k` copies of `x` may be put here -/
def here (full x a m s : Nat) (next : Nat → Nat → W → List W) : Nat → Nat → W → List W
  | 0, S, acc => if S ||| s = full then next 0 S (a :: acc) else []
  | k + 1, S, acc => if S ||| s = full then next (k + 1) S (a :: acc) ++ here full x a m s next k (S ||| m) (x :: acc) else []

def search (full x : Nat) : List (Nat × Nat × Nat) → Nat → Nat → W → List W
  | [], k, S, acc => if k = 0 ∧ S = full then [acc.reverse] else []
  | (a, m, s) :: tl, k, S, acc => here full x a m s (search full x tl) k S acc

def sufP : W → W → W → Bool
  | _, [], _ => false
  | pre, a :: tl, q => q.isSublist (a :: tl ++ pre) || sufP (pre ++ [a]) tl q

theorem cells_suf (ps : List W) : ∀ (rest pre : W),
    (match cells ps pre rest with | [] => 0 | c :: _ => c.2.2) = mask (sufP pre rest) ps := by
  intro rest
  induction rest with
  | nil =>
    intro pre; simp only [cells]
    induction ps with
    | nil => rfl
    | cons q qs ih => rw [mask, ← ih]; simp [sufP]
  | cons a tl ih =>
    intro pre
    simp only [cells, ih (pre ++ [a]), mask_or]; rfl

theorem sufP_of {q : W} : ∀ (r1 r2 pre : W), r2 ≠ [] → q.Sublist (r2 ++ (pre ++ r1)) → sufP pre (r1 ++ r2) q = true := by
  intro r1
  induction r1 with
  | nil =>
    intro r2 pre h hs
    cases r2 with
    | nil => exact absurd rfl h
    | cons a tl => simp only [List.nil_append, sufP, Bool.or_eq_true]; left; simpa using hs
  | cons a r1 ih =>
    intro r2 pre h hs
    simp only [List.cons_append, sufP, Bool.or_eq_true]; right
    exact ih r2 (pre ++ [a]) h (by simpa using hs)

theorem del_ne_nil {x : Nat} : ∀ (t s : W), (∀ z, s ++ x :: t ≠ z ++ [x]) → del x t ≠ [] := by
  intro t
  induction t with
  | nil => intro s h; exact absurd rfl (h s)
  | cons y t ih =>
    intro s h
    by_cases hy : y = x
    · subst hy
      have := ih (s ++ [y]) (by intro z hz; exact h z (by simpa using hz))
      simpa [del] using this
    · simp [del, hy]

theorem search_mem (ps : List W) (x : Nat) : ∀ (t pre acc : W) (F : W → Bool),
    (∀ z, t ≠ z ++ [x]) →
    (∀ q ∈ ps, F q = true ∨ ∃ s t', t = s ++ x :: t' ∧ q.Sublist (del x t' ++ (pre ++ del x s))) →
    acc.reverse ++ t ∈ search (mask (fun _ => true) ps) x (cells ps pre (del x t)) (t.count x) (mask F ps) acc := by
  intro t
  induction t with
  | nil =>
    intro pre acc F _ hc
    have : mask F ps = mask (fun _ => true) ps := mask_congr (by
      intro q hq
      rcases hc q hq with h | ⟨s, t', h, _⟩
      · exact h
      · simp at h)
    simp [del, cells, search, this]
  | cons y t ih =>
    intro pre acc F hne hc
    have hne' : ∀ z, t ≠ z ++ [x] := by intro z hz; exact hne (y :: z) (by simp [hz])
    have prune : mask F ps ||| mask (sufP pre (del x (y :: t))) ps = mask (fun _ => true) ps := by
      rw [mask_or]; apply mask_congr
      intro q hq
      rcases hc q hq with h | ⟨s, t', h, hs⟩
      · simp [h]
      · have h0 : del x t' ≠ [] := del_ne_nil t' s (by rw [← h]; exact hne)
        have := sufP_of (del x s) (del x t') pre h0 hs
        have e : del x (y :: t) = del x s ++ del x t' := by rw [h]; simp [del]
        simp only [e, this, Bool.or_true]
    by_cases hy : y = x
    · subst hy
      have hr : del y (y :: t) = del y t := by simp [del]
      have hn : del y t ≠ [] := del_ne_nil t [] (by simpa using hne)
      rw [hr] at prune ⊢
      have IH := ih pre (y :: acc) (fun q => F q || q.isSublist (del y t ++ pre)) hne' (by
        intro q hq
        rcases hc q hq with h | ⟨s, t', h, hs⟩
        · left; simp [h]
        · cases s with
          | nil =>
            simp only [List.nil_append, List.cons.injEq, true_and] at h; subst h
            left; simp only [Bool.or_eq_true]; right; simpa [del] using hs
          | cons z s =>
            simp only [List.cons_append, List.cons.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            right; exact ⟨s, t', rfl, by simpa [del] using hs⟩)
      rw [← mask_or] at IH
      have hs := cells_suf ps (del y t) pre
      rw [List.count_cons_self]
      cases hd : del y t with
      | nil => exact absurd hd hn
      | cons a tl =>
        rw [hd] at IH prune hs
        simp only [cells] at hs IH ⊢
        simp only [search] at IH ⊢
        rw [here, ite_eq_left (by rw [hs]; exact prune)]
        refine List.mem_append_right _ ?_
        simpa using IH
    · have hr : del x (y :: t) = y :: del x t := by simp [del, hy]
      have IH := ih (pre ++ [y]) (y :: acc) F hne' (by
        intro q hq
        rcases hc q hq with h | ⟨s, t', h, hs⟩
        · exact .inl h
        · cases s with
          | nil => simp only [List.nil_append, List.cons.injEq] at h; exact absurd h.1 hy
          | cons z s =>
            simp only [List.cons_append, List.cons.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            right; exact ⟨s, t', rfl, by simpa [del, hy] using hs⟩)
      have hs := cells_suf ps (y :: del x t) pre
      rw [hr] at prune ⊢
      rw [List.count_cons_of_ne hy]
      simp only [cells] at hs ⊢
      simp only [search]
      have IH' : acc.reverse ++ y :: t ∈ search (mask (fun _ => true) ps) x (cells ps (pre ++ [y]) (del x t)) (t.count x) (mask F ps) (y :: acc) := by
        simpa using IH
      cases hk : t.count x with
      | zero => rw [hk] at IH'; rw [here, ite_eq_left (by rw [hs]; exact prune)]; exact IH'
      | succ k => rw [hk] at IH'; rw [here, ite_eq_left (by rw [hs]; exact prune)]; exact List.mem_append_left _ IH'

/-! ## Normal form -/
def ltW : W → W → Bool
  | a :: l, b :: m => if a < b then true else if b < a then false else ltW l m
  | _, _ => false

def norm (n : Nat) (w : W) : W :=
  let ord := w.eraseDups
  let f := fun x => if x < n then ord.idxOf x else x
  if ((List.range n).map f).isPerm (List.range n) then w.map f else w

def canon (n : Nat) (w : W) : W :=
  (List.range w.length).foldl (fun b i =>
    let r := w.drop i ++ w.take i
    let v := norm n r
    let b := if ltW v b then v else b
    let v' := norm n r.reverse
    if ltW v' b then v' else b) (norm n w)

theorem norm_eqv {n} {a w : W} (h : Eqv n a w) : Eqv n a (norm n w) := by
  unfold norm
  simp only
  split
  · rename_i hp
    exact .ren _ w ⟨List.isPerm_iff.1 hp, fun x hx => by simp; omega⟩ h
  · exact h

theorem pick {P : W → Prop} {c : Prop} [Decidable c] {v b : W} (hv : P v) (hb : P b) : P (if c then v else b) := by
  split
  · exact hv
  · exact hb

theorem canon_eqv (n : Nat) (w : W) : Eqv n w (canon n w) := by
  unfold canon
  generalize List.range w.length = l
  have h0 : Eqv n w (norm n w) := norm_eqv .refl
  revert h0
  generalize norm n w = b
  induction l generalizing b with
  | nil => intro h; exact h
  | cons i l ih =>
    intro h
    have hr : Eqv n w (w.drop i ++ w.take i) := .rot _ _ (by rw [List.take_append_drop]; exact .refl)
    apply ih
    exact pick (P := Eqv n w) (norm_eqv (.rev _ hr)) (pick (norm_eqv hr) h)

/-! ## The complete lists -/
def dedup (l : List W) : List W := (Std.HashSet.ofList l).toList

theorem mem_dedup {l : List W} {w : W} (h : w ∈ l) : w ∈ dedup l := by
  unfold dedup; rw [Std.HashSet.mem_toList, Std.HashSet.mem_ofList]; simpa using h

/-- all words with `c` copies of `n` put into one of the words `r`, that can still be good -/
def grow (ps : List W) (n c : Nat) (r : W) : List W :=
  search (mask (fun _ => true) ps) n (cells ps [] r) c 0 []

/-- a list that contains, up to rotation, reversal and renaming, every good word over the `n + 1` letters `0..n` of length `L` with every
letter at most `M` times (theorem `gen_complete`). It is not proved, and not needed, that the list contains nothing else. -/
def gen : Nat → Nat → Nat → List W
  | 0, L, M => if 1 ≤ L ∧ L ≤ M then [List.replicate L 0] else []
  | n + 1, L, M =>
    let ps := perms (n + 1)
    dedup <| (List.range (min M L + 1)).flatMap fun c =>
      if L ≤ (n + 2) * c then (gen n (L - c) c).flatMap fun r => (grow ps (n + 1) c r).map (canon (n + 2)) else []
theorem length_del (n : Nat) : ∀ w : W, (del n w).length + w.count n = w.length
  | [] => rfl
  | y :: w => by
    have ih := length_del n w
    by_cases h : y = n
    · subst h; simp only [del, List.count_cons_self, List.length_cons] at ih ⊢; simp at ih ⊢; omega
    · rw [List.count_cons_of_ne h]; simp [del, h] at ih ⊢; omega

theorem length_le_mul : ∀ (k c : Nat) (w : W), (∀ x ∈ w, x < k) → (∀ x, w.count x ≤ c) → w.length ≤ k * c := by
  intro k
  induction k with
  | zero =>
    intro c w h _
    cases w with
    | nil => simp
    | cons a w => exact absurd (h a (by simp)) (by omega)
  | succ k ih =>
    intro c w h hc
    have h1 := ih c (del k w) (by
      intro x hx
      have := List.mem_filter.1 hx
      have h2 := h x this.1
      have h3 : x ≠ k := by simpa using this.2
      omega) (fun x => Nat.le_trans (List.Sublist.count_le x List.filter_sublist) (hc x))
    have := length_del k w
    have := hc k
    rw [Nat.succ_mul]; omega

theorem exists_max (g : Nat → Nat) : ∀ k, ∃ a, a < k + 1 ∧ ∀ x, x < k + 1 → g x ≤ g a
  | 0 => ⟨0, by omega, fun x hx => by have : x = 0 := by omega
                                      subst this; exact Nat.le_refl _⟩
  | k + 1 => by
    obtain ⟨a, ha, hm⟩ := exists_max g k
    rcases Nat.le_total (g (k + 1)) (g a) with h | h
    · refine ⟨a, by omega, fun x hx => ?_⟩
      by_cases e : x = k + 1
      · subst e; exact h
      · exact hm x (by omega)
    · refine ⟨k + 1, by omega, fun x hx => ?_⟩
      by_cases e : x = k + 1
      · subst e; exact Nat.le_refl _
      · exact Nat.le_trans (hm x (by omega)) h

def swap (a b x : Nat) : Nat := if x = a then b else if x = b then a else x

theorem swap_swap (a b x : Nat) : swap a b (swap a b x) = x := by unfold swap; split <;> split <;> (try split) <;> omega

theorem swap_ren {a b n : Nat} (ha : a < n) (hb : b < n) : IsRen n (swap a b) := by
  have lt : ∀ x, x < n → swap a b x < n := by intro x hx; unfold swap; split <;> (try split) <;> omega
  refine ⟨?_, by intro x hx; unfold swap; split <;> (try split) <;> omega⟩
  have nd : ((List.range n).map (swap a b)).Nodup := by
    refine List.pairwise_map.2 (List.nodup_range.imp ?_)
    intro x y hne he
    exact hne (by rw [← swap_swap a b x, he, swap_swap])
  refine (List.perm_ext_iff_of_nodup nd List.nodup_range).2 ?_
  intro y
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact lt x hx
  · intro hy; exact ⟨swap a b y, lt y hy, swap_swap a b y⟩

theorem count_swap (a b x : Nat) (w : W) : (w.map (swap a b)).count x = w.count (swap a b x) := by
  simp only [List.count, List.countP_map]
  apply List.countP_congr
  intro y _
  simp only [Function.comp_apply, beq_iff_eq]
  constructor
  · rintro rfl; rw [swap_swap]
  · rintro rfl; rw [swap_swap]

theorem strip (x : Nat) : ∀ (k : Nat) (w : W), w.length = k → ∃ s j, w = s ++ List.replicate j x ∧ ∀ z, s ≠ z ++ [x] := by
  intro k
  induction k with
  | zero => intro w h; exact ⟨[], 0, by simpa using h, by simp⟩
  | succ k ih =>
    intro w h
    by_cases e : ∃ z, w = z ++ [x]
    · obtain ⟨z, rfl⟩ := e
      obtain ⟨s, j, rfl, hs⟩ := ih z (by simpa using h)
      exact ⟨s, j + 1, by simp [List.replicate_succ'], hs⟩
    · exact ⟨w, 0, by simp, fun z hz => e ⟨z, hz⟩⟩

/-- every good word (letters `0..n`, length `L`, no letter more than `M` times) is equivalent to one in the list -/
theorem gen_complete : ∀ (n L M : Nat) (w : W), (∀ x ∈ w, x < n + 1) → w.length = L → (∀ x, w.count x ≤ M) →
    Good (n + 1) w → ∃ r, r ∈ gen n L M ∧ Eqv (n + 1) w r := by
  intro n
  induction n with
  | zero =>
    intro L M w hw hL hM g
    have hr : w = List.replicate L 0 := List.eq_replicate_iff.2 ⟨hL, fun x hx => by have := hw x hx; omega⟩
    obtain ⟨u, v, huv, hs⟩ := g [0] (by simp [List.range_succ])
    have h1 : 1 ≤ L := by have := hs.length_le; rw [← hL, huv]; simp at this ⊢; omega
    have h2 : L ≤ M := by have := hM 0; rw [hr] at this; simpa using this
    exact ⟨w, by simp [gen, h1, h2, hr], .refl⟩
  | succ n ih =>
    intro L M w hw hL hM g
    obtain ⟨a, ha, hmax⟩ := exists_max (fun x => w.count x) (n + 1)
    have hmax' : ∀ x, w.count x ≤ w.count a := by
      intro x
      by_cases hx : x < n + 1 + 1
      · exact hmax x hx
      · have : w.count x = 0 := List.count_eq_zero.2 (fun h => hx (hw x h))
        omega
    have hle := length_le_mul (n + 2) (w.count a) w hw hmax'
    generalize hc : w.count a = c at hmax' hle
    have hcL : c ≤ L := by rw [← hc, ← hL]; exact List.count_le_length
    -- the most frequent letter becomes n + 1
    have hren := swap_ren ha (Nat.lt_succ_self (n + 1))
    have e1 : Eqv (n + 2) w (w.map (swap a (n + 1))) := .ren _ w hren .refl
    generalize hw1 : w.map (swap a (n + 1)) = w1 at e1
    have g1 := good_eqv e1 g
    have c1 : ∀ x, w1.count x = w.count (swap a (n + 1) x) := by intro x; rw [← hw1]; exact count_swap ..
    have c1n : w1.count (n + 1) = c := by
      rw [c1, ← hc]; congr 1; unfold swap; split
      · omega
      · simp
    have l1 : w1.length = L := by rw [← hw1, ← hL]; simp
    have m1 : ∀ x ∈ w1, x < n + 2 := by
      intro x hx; rw [← hw1] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact isRen_lt hren (hw y hy)
    obtain ⟨r, hr, er⟩ := ih (L - c) c (del (n + 1) w1) (by
        intro x hx
        have := List.mem_filter.1 hx
        have h2 := m1 x this.1
        have h3 : x ≠ n + 1 := by simpa using this.2
        omega) (by have := length_del (n + 1) w1; omega)
      (fun x => Nat.le_trans (List.Sublist.count_le x List.filter_sublist) (by rw [c1]; exact hmax' _)) (good_del g1)
    obtain ⟨w2, e2, d2, k2⟩ := lift er w1 rfl
    have g2 := good_eqv e2 g1
    obtain ⟨s, j, hs, hne⟩ := strip (n + 1) w2.length w2 rfl
    -- turn the word so that it does not end in n + 1
    have e3 : Eqv (n + 2) w (List.replicate j (n + 1) ++ s) := .rot _ _ (hs ▸ (e1.trans e2))
    have g3 := good_eqv e3 g
    have d3 : del (n + 1) (List.replicate j (n + 1) ++ s) = r := by rw [← d2, hs]; simp [del]
    have k3 : (List.replicate j (n + 1) ++ s).count (n + 1) = c := by
      rw [← c1n, ← k2, hs]; simp only [List.count_append]; omega
    have hs0 : s ≠ [] := by
      intro h0
      obtain ⟨u, v, huv, hp⟩ := good_del g3 (List.range (n + 1)) (List.Perm.refl _)
      have h4 := hp.length_le
      have h5 : (u ++ v).length = 0 := by rw [← huv, h0]; simp [del]
      rw [List.length_append] at h4 h5; rw [List.length_range] at h4; omega
    have hne3 : ∀ z, List.replicate j (n + 1) ++ s ≠ z ++ [n + 1] := by
      intro z hz
      rcases List.eq_nil_or_concat s with h | ⟨s0, y, h⟩
      · exact hs0 h
      · subst h
        have : List.replicate j (n + 1) ++ s0 ++ [y] = z ++ [n + 1] := by simpa using hz
        have := (List.append_inj' this rfl).2
        simp at this; subst this; exact hne s0 (by simp)
    generalize List.replicate j (n + 1) ++ s = w3 at *
    have hm := search_mem (perms (n + 1)) (n + 1) w3 [] [] (fun _ => false) hne3 (by
      intro q hq
      obtain ⟨s, t, h, hs⟩ := good_del_aux g3 (mem_perms.1 hq)
      exact .inr ⟨s, t, h, by simpa using hs⟩)
    have m0 : ∀ ps : List W, mask (fun _ => false) ps = 0 := by
      intro ps; induction ps with
      | nil => rfl
      | cons q qs ih => simp [mask, ih]
    rw [m0, d3, k3] at hm
    refine ⟨canon (n + 2) w3, ?_, e3.trans (canon_eqv _ _)⟩
    simp only [gen]
    apply mem_dedup
    refine List.mem_flatMap.2 ⟨c, List.mem_range.2 (by have := hM a; omega), ?_⟩
    rw [ite_eq_left (by omega)]
    refine List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨w3, ?_, rfl⟩⟩
    simpa [grow] using hm

/-- an empty list for length `L` means that every good word on `n + 1` letters is longer; other letters in the word do not matter -/
theorem lower {n L : Nat} (h : gen n L L = []) : ∀ w, Good (n + 1) w → L < w.length := by
  intro w g
  refine Nat.lt_of_not_le fun hle => ?_
  let f : W → W := fun w => w.filter (fun x => decide (x < n + 1))
  have hf : (f w).length ≤ w.length := List.length_filter_le _ _
  have g' : Good (n + 1) (f w ++ List.replicate (L - (f w).length) 0) := by
    intro p hp
    obtain ⟨u, v, rfl, hs⟩ := g p hp
    refine ⟨f u, f v ++ List.replicate (L - (f (u ++ v)).length) 0, by simp [f], ?_⟩
    have e : f p = p := List.filter_eq_self.2 (fun x hx => by simpa using hp.mem_iff.1 hx)
    have h1 : (f p).Sublist (f (v ++ u)) := hs.filter _
    rw [e] at h1
    refine h1.trans ?_
    simp only [f, List.filter_append, List.append_assoc]
    exact (List.Sublist.refl _).append (List.sublist_append_right _ _)
  obtain ⟨r, hr, _⟩ := gen_complete n L L _ (by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · simpa using (List.mem_filter.1 hx).2
      · have := List.eq_of_mem_replicate hx; omega) (by simp; omega)
    (fun x => Nat.le_trans List.count_le_length (by simp; omega)) g'
  rw [h] at hr; simp at hr

/-- direct test of a word -/
def goodB (n : Nat) (w : W) : Bool :=
  (perms n).all fun p => (List.range w.length).any fun i => p.isSublist (w.drop i ++ w.take i)

theorem goodB_sound {n w} (h : goodB n w = true) : Good n w := by
  intro p hp
  have := List.all_eq_true.1 h p (mem_perms.2 hp)
  obtain ⟨i, _, hi⟩ := List.any_eq_true.1 this
  exact ⟨w.take i, w.drop i, (List.take_append_drop i w).symm, List.isSublist_iff_sublist.1 hi⟩

theorem isR {n L : Nat} (w : W) (h1 : goodB (n + 1) w = true) (h2 : w.length = L + 1) (h3 : gen n L L = []) : IsR (n + 1) (L + 1) :=
  ⟨⟨w, goodB_sound h1, h2⟩, lower h3⟩
end Rosary
