/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

SliceRankTorusDecay.lean — Standalone Zero-Mathlib Lean 4.35.0 Formalization of:
  1. Constructive Finite-Dimensional Linear Algebra & Pivoted-Basis Orthogonality over F_3
  2. Tao's Diagonal Tensor Slice-Rank Theorem (`slice_rank_diag`)
  3. The Ellenberg–Gijswijt (2017) Cap-Set Theorem (`ellenberg_gijswijt_exact`: |A| <= 3 M(d),
     and `ellenberg_gijswijt_exp`: 1000000^(3d) * |A|^3 <= 27 * 2755105^(3d) for ALL d : Nat)
  4. Universal All-d (Z/3)^d Midpoint-Reducible <-> Cap-Set Equivalence (`reducible_iff_capSet`)
  5. Universal All-d, All-m Discrete d-Torus Midpoint-Reducible Exponential Volume Decay
     (`torus_reducible_exp_decay_all_d`: 1000000^(3d) * |E|^3 <= 27 * 918369^(3d) * (3m)^(3d))
-/

set_option autoImplicit false

namespace SliceRankTorusDecay

/-! ## Section 1: Exact Finite Field `F3 = Fin 3` and List Sums -/

abbrev F3 := Fin 3

def fAdd (a b : F3) : F3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
def fNeg (a : F3) : F3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
def fSub (a b : F3) : F3 := fAdd a (fNeg b)
def fMul (a b : F3) : F3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
def fInv (a : F3) : F3 := a

def fPow (a : F3) : Nat → F3
  | 0 => 1
  | n + 1 => fMul a (fPow a n)

theorem fAdd_comm : ∀ a b : F3, fAdd a b = fAdd b a := by decide
theorem fAdd_assoc : ∀ a b c : F3, fAdd (fAdd a b) c = fAdd a (fAdd b c) := by decide
theorem fAdd_zero : ∀ a : F3, fAdd a 0 = a := by decide
theorem zero_fAdd : ∀ a : F3, fAdd 0 a = a := by decide
theorem fAdd_fNeg : ∀ a : F3, fAdd a (fNeg a) = 0 := by decide
theorem fSub_self : ∀ a : F3, fSub a a = 0 := by decide
theorem fSub_zero : ∀ a : F3, fSub a 0 = a := by decide
theorem fMul_comm : ∀ a b : F3, fMul a b = fMul b a := by decide
theorem fMul_assoc : ∀ a b c : F3, fMul (fMul a b) c = fMul a (fMul b c) := by decide
theorem fMul_one : ∀ a : F3, fMul a 1 = a := by decide
theorem one_fMul : ∀ a : F3, fMul 1 a = a := by decide
theorem fMul_zero : ∀ a : F3, fMul a 0 = 0 := by decide
theorem zero_fMul : ∀ a : F3, fMul 0 a = 0 := by decide
theorem fMul_fAdd : ∀ a b c : F3, fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c) := by decide
theorem fAdd_fMul : ∀ a b c : F3, fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by decide
theorem fMul_fSub : ∀ a b c : F3, fMul a (fSub b c) = fSub (fMul a b) (fMul a c) := by decide
theorem fSub_fMul : ∀ a b c : F3, fMul (fSub a b) c = fSub (fMul a c) (fMul b c) := by decide
theorem fMul_fInv : ∀ a : F3, a ≠ 0 → fMul a (fInv a) = 1 := by decide
theorem fMul_ne_zero : ∀ a b : F3, a ≠ 0 → b ≠ 0 → fMul a b ≠ 0 := by decide
theorem f3_mid_iff_sum_zero : ∀ x y z : F3, fAdd x z = fAdd y y ↔ fAdd (fAdd x y) z = 0 := by decide
theorem f3_sum_zero_diag : ∀ x : F3, fAdd (fAdd x x) x = 0 := by decide
theorem f3_sum_zero_two_eq : ∀ x y z : F3, fAdd (fAdd x y) z = 0 → x = y → x = z := by decide
theorem f3_indicator_sq : ∀ x y z : F3,
    fSub 1 (fMul (fAdd (fAdd x y) z) (fAdd (fAdd x y) z)) =
      if fAdd (fAdd x y) z = 0 then 1 else 0 := by decide

/-- Exact monomial expansion coefficients of `1 - (x + y + z)^2` over `F_3`. -/
def indCoeff (a b c : F3) : F3 :=
  match a.val, b.val, c.val with
  | 0, 0, 0 => 1
  | 2, 0, 0 => 2
  | 0, 2, 0 => 2
  | 0, 0, 2 => 2
  | 1, 1, 0 => 1
  | 1, 0, 1 => 1
  | 0, 1, 1 => 1
  | _, _, _ => 0

theorem indCoeff_support : ∀ a b c : F3, indCoeff a b c ≠ 0 → a.val + b.val + c.val ≤ 2 := by decide

def fSum {α : Type} : List α → (α → F3) → F3
  | [], _ => 0
  | x :: xs, g => fAdd (g x) (fSum xs g)

def natSum {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, g => g x + natSum xs g

theorem f3_indicator_expand : ∀ x y z : F3,
    fSub 1 (fMul (fAdd (fAdd x y) z) (fAdd (fAdd x y) z)) =
      fSum (List.finRange 3) (fun a =>
        fSum (List.finRange 3) (fun b =>
          fSum (List.finRange 3) (fun c =>
            fMul (indCoeff a b c) (fMul (fPow x a.val) (fMul (fPow y b.val) (fPow z c.val)))))) := by
  decide

theorem fSum_zero {α : Type} (xs : List α) : fSum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [fSum, ih, zero_fAdd]

theorem fSum_congr {α : Type} (xs : List α) (f g : α → F3) (h : ∀ x ∈ xs, f x = g x) :
    fSum xs f = fSum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [fSum]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem fSum_add {α : Type} (xs : List α) (f g : α → F3) :
    fSum xs (fun x => fAdd (f x) (g x)) = fAdd (fSum xs f) (fSum xs g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [fSum, ih]
    rw [fAdd_assoc, fAdd_assoc]
    congr 1
    rw [← fAdd_assoc (g x), fAdd_comm (g x) (fSum xs f), fAdd_assoc]

theorem fSum_sub {α : Type} (xs : List α) (f g : α → F3) :
    fSum xs (fun x => fSub (f x) (g x)) = fSub (fSum xs f) (fSum xs g) := by
  induction xs with
  | nil => exact (fSub_self 0).symm
  | cons x xs ih =>
    simp only [fSum, ih]
    have h4 : ∀ a b c d : F3, fAdd (fSub a b) (fSub c d) = fSub (fAdd a c) (fAdd b d) := by decide
    exact h4 (f x) (g x) (fSum xs f) (fSum xs g)

theorem fSum_mul_left {α : Type} (xs : List α) (c : F3) (f : α → F3) :
    fSum xs (fun x => fMul c (f x)) = fMul c (fSum xs f) := by
  induction xs with
  | nil => simp [fSum, fMul_zero]
  | cons x xs ih => simp only [fSum, ih, fMul_fAdd]

theorem fSum_mul_right {α : Type} (xs : List α) (f : α → F3) (c : F3) :
    fSum xs (fun x => fMul (f x) c) = fMul (fSum xs f) c := by
  induction xs with
  | nil => simp [fSum, zero_fMul]
  | cons x xs ih => simp only [fSum, ih, fAdd_fMul]

theorem fSum_append {α : Type} (xs ys : List α) (f : α → F3) :
    fSum (xs ++ ys) f = fAdd (fSum xs f) (fSum ys f) := by
  induction xs with
  | nil => simp [fSum, zero_fAdd]
  | cons x xs ih => simp only [List.cons_append, fSum, ih, fAdd_assoc]

theorem fSum_map {α β : Type} (xs : List α) (h : α → β) (f : β → F3) :
    fSum (xs.map h) f = fSum xs (fun x => f (h x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, fSum, ih]

theorem fSum_flatMap {α β : Type} (xs : List α) (h : α → List β) (f : β → F3) :
    fSum (xs.flatMap h) f = fSum xs (fun a => fSum (h a) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, fSum_append, fSum, ih]

theorem fSum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → F3) :
    fSum xs (fun a => fSum ys (fun b => f a b)) =
    fSum ys (fun b => fSum xs (fun a => f a b)) := by
  induction xs with
  | nil => simp [fSum, fSum_zero]
  | cons x xs ih =>
    simp only [fSum, ih]
    rw [← fSum_add]

theorem fSum_filter {α : Type} (xs : List α) (p : α → Bool) (f : α → F3) :
    fSum (xs.filter p) f = fSum xs (fun x => if p x = true then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, fSum]
    cases hp : p x
    · simp [ih, zero_fAdd]
    · simp [fSum, ih]

theorem fSum_single {α : Type} [DecidableEq α] (xs : List α) (hnd : xs.Nodup)
    (a : α) (ha : a ∈ xs) (g : α → F3) :
    fSum xs (fun x => if x = a then g x else 0) = g a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [fSum]
    by_cases hxa : x = a
    · subst hxa
      have hrest : fSum xs (fun y => if y = x then g y else 0) = 0 := by
        rw [fSum_congr xs _ (fun _ => 0) (fun y hy => by
          have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
          simp [hne])]
        exact fSum_zero xs
      simp [hrest, fAdd_zero]
    · have ha' : a ∈ xs := by
        cases ha with
        | head => exact absurd rfl hxa
        | tail _ hm => exact hm
      simp [hxa, zero_fAdd, ih hnd.2 ha']

theorem fSum_eq_zero_of_all {α : Type} (xs : List α) (f : α → F3) (h : ∀ x ∈ xs, f x = 0) :
    fSum xs f = 0 := by
  rw [fSum_congr xs f (fun _ => 0) h, fSum_zero]

/-! ## Section 2: Constructive Pivoted-Basis Linear Algebra & Tao's Slice-Rank Theorem -/

/-- Find the first element of a list satisfying a predicate, returning a split `xs = pre ++ x :: suf`. -/
private theorem find_split {α : Type} (p : α → Bool) :
    ∀ xs : List α,
      (∀ x ∈ xs, p x = false) ∨
      ∃ pre suf : List α, ∃ x : α, xs = pre ++ x :: suf ∧ p x = true
  | [] => Or.inl (fun _ h => by cases h)
  | x :: xs =>
    match hp : p x with
    | true => Or.inr ⟨[], xs, x, rfl, hp⟩
    | false =>
      match find_split p xs with
      | Or.inl hall => Or.inl (fun y hy => by
          cases hy with
          | head => exact hp
          | tail _ hy' => exact hall y hy')
      | Or.inr ⟨pre, suf, z, heq, hz⟩ =>
          Or.inr ⟨x :: pre, suf, z, by rw [heq]; rfl, hz⟩

/-- Pivoted orthogonal basis invariant: `S` is a list of `(pivot, basisVector)` pairs inside `xs`
    orthogonal to every functional in `rows`, with Kronecker-delta values on each other's pivots. -/
private structure PivotedBasis {α : Type} [DecidableEq α]
    (xs : List α) (rows : List (α → F3)) (S : List (α × (α → F3))) : Prop where
  mem_xs : ∀ pb ∈ S, pb.1 ∈ xs
  nodup_pivots : (S.map Prod.fst).Nodup
  orth : ∀ pb ∈ S, ∀ f ∈ rows, fSum xs (fun x => fMul (pb.2 x) (f x)) = 0
  delta : ∀ pb ∈ S, ∀ qb ∈ S, pb.2 qb.1 = if qb.1 = pb.1 then 1 else 0

private theorem exists_pivoted_basis {α : Type} [DecidableEq α] (xs : List α) (hnd : xs.Nodup) :
    ∀ rows : List (α → F3),
      ∃ S : List (α × (α → F3)), PivotedBasis xs rows S ∧ xs.length ≤ rows.length + S.length
  | [] => by
    refine ⟨xs.map (fun p => (p, fun x => if x = p then 1 else 0)), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro pb hpb
        rcases List.mem_map.mp hpb with ⟨p, hp, rfl⟩; exact hp
      · have hmap : (xs.map (fun p => (p, fun x => if x = p then (1 : F3) else 0))).map Prod.fst = xs := by
          rw [List.map_map]; exact List.map_id'' (fun _ => rfl) xs
        rw [hmap]; exact hnd
      · intro _ _ f hf; cases hf
      · intro pb hpb qb hqb
        rcases List.mem_map.mp hpb with ⟨p, _, rfl⟩
        rcases List.mem_map.mp hqb with ⟨q, _, rfl⟩
        rfl
    · simp
  | f :: rest => by
    obtain ⟨S, hS, hlen⟩ := exists_pivoted_basis xs hnd rest
    let evalF (pb : α × (α → F3)) : F3 := fSum xs (fun x => fMul (pb.2 x) (f x))
    rcases find_split (fun pb => evalF pb != 0) S with hall0 | ⟨pre, suf, pb0, hSeq, hne0⟩
    · -- Every basis vector in S is already orthogonal to f!
      refine ⟨S, ⟨hS.mem_xs, hS.nodup_pivots, ?_, hS.delta⟩, by simp; omega⟩
      intro pb hpb g hg
      cases hg with
      | head =>
        have hbf := hall0 pb hpb
        cases h0 : (evalF pb == 0)
        · simp [bne, h0] at hbf
        · exact beq_iff_eq.mp h0
      | tail _ hg' => exact hS.orth pb hpb g hg'
    · -- Eliminate pb0 using v0 = evalF pb0 != 0!
      have hv0 : evalF pb0 ≠ 0 := by
        intro hz; simp [hz] at hne0
      let restS := pre ++ suf
      let v0inv := fInv (evalF pb0)
      let elim (pb : α × (α → F3)) : α × (α → F3) :=
        (pb.1, fun x => fSub (pb.2 x) (fMul (fMul (evalF pb) v0inv) (pb0.2 x)))
      let S' := restS.map elim
      have hpb0_mem : pb0 ∈ S := by rw [hSeq]; exact List.mem_append.mpr (Or.inr (List.Mem.head _))
      have hrest_sub : ∀ pb ∈ restS, pb ∈ S := by
        intro pb hpb; rw [hSeq]
        rcases List.mem_append.mp hpb with h1 | h2
        · exact List.mem_append.mpr (Or.inl h1)
        · exact List.mem_append.mpr (Or.inr (List.Mem.tail _ h2))
      have hrest_piv_ne : ∀ pb ∈ restS, pb.1 ≠ pb0.1 := by
        intro pb hpb heq
        have hndS := hS.nodup_pivots
        rw [hSeq, List.map_append, List.map_cons, List.nodup_append] at hndS
        rcases hndS with ⟨_, hnd2, hdisj⟩
        rw [List.nodup_cons] at hnd2
        rcases List.mem_append.mp hpb with h1 | h2
        · exact hdisj pb.1 (List.mem_map.mpr ⟨pb, h1, rfl⟩) pb0.1 (List.Mem.head _) heq
        · exact hnd2.1 (heq ▸ List.mem_map.mpr ⟨pb, h2, rfl⟩)
      have hnd_rest : (restS.map Prod.fst).Nodup := by
        have hndS := hS.nodup_pivots
        rw [hSeq, List.map_append, List.map_cons, List.nodup_append] at hndS
        rcases hndS with ⟨h1, h2, hdisj⟩
        rw [List.nodup_cons] at h2
        rw [List.map_append, List.nodup_append]
        exact ⟨h1, h2.2, fun a ha b hb => hdisj a ha b (List.Mem.tail _ hb)⟩
      refine ⟨S', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro pb hpb
        rcases List.mem_map.mp hpb with ⟨q, hq, rfl⟩
        exact hS.mem_xs q (hrest_sub q hq)
      · have hmap_eq : S'.map Prod.fst = restS.map Prod.fst := by
          simp only [S', List.map_map]; apply List.map_congr_left; intro _ _; rfl
        rw [hmap_eq]; exact hnd_rest
      · intro pb hpb g hg
        rcases List.mem_map.mp hpb with ⟨q, hq, rfl⟩
        have hqS := hrest_sub q hq
        have hlin : fSum xs (fun x => fMul ((elim q).2 x) (g x)) =
            fSub (fSum xs (fun x => fMul (q.2 x) (g x)))
                 (fMul (fMul (evalF q) v0inv) (fSum xs (fun x => fMul (pb0.2 x) (g x)))) := by
          have h1 : ∀ x, fMul ((elim q).2 x) (g x) =
              fSub (fMul (q.2 x) (g x)) (fMul (fMul (evalF q) v0inv) (fMul (pb0.2 x) (g x))) := by
            intro x; dsimp only [elim]; rw [fSub_fMul, fMul_assoc]
          rw [fSum_congr xs _ _ (fun x _ => h1 x), fSum_sub, fSum_mul_left]
        rw [hlin]
        cases hg with
        | head =>
          change fSub (evalF q) (fMul (fMul (evalF q) v0inv) (evalF pb0)) = 0
          rw [fMul_assoc, fMul_comm v0inv (evalF pb0), fMul_fInv (evalF pb0) hv0, fMul_one, fSub_self]
        | tail _ hg' =>
          rw [hS.orth q hqS g hg', hS.orth pb0 hpb0_mem g hg', fMul_zero, fSub_zero]
      · intro pb hpb qb hqb
        rcases List.mem_map.mp hpb with ⟨p, hp, rfl⟩
        rcases List.mem_map.mp hqb with ⟨q, hq, rfl⟩
        dsimp only [elim]
        have hq_ne_p0 : q.1 ≠ pb0.1 := hrest_piv_ne q hq
        have hpb0_q : pb0.2 q.1 = 0 := by
          have := hS.delta pb0 hpb0_mem q (hrest_sub q hq)
          simp [hq_ne_p0] at this; exact this
        rw [hpb0_q, fMul_zero, fSub_zero]
        exact hS.delta p (hrest_sub p hp) q (hrest_sub q hq)
      · have hlenS : S.length = restS.length + 1 := by
          rw [hSeq]; simp [restS]; omega
        have hlenS' : S'.length = restS.length := by simp [S']
        simp only [List.length_cons]
        omega

private theorem len_le_countP_of_subset {α : Type} [DecidableEq α]
    (ps xs : List α) (hndP : ps.Nodup) (P : α → Bool)
    (hmem : ∀ p ∈ ps, p ∈ xs) (hP : ∀ p ∈ ps, P p = true) :
    ps.length ≤ xs.countP P := by
  have hsub : ∀ p ∈ ps, p ∈ xs.filter P := fun p hp =>
    List.mem_filter.mpr ⟨hmem p hp, hP p hp⟩
  have hlen : ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
    intro l1
    induction l1 with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro l2 hnd1 hs
      rw [List.nodup_cons] at hnd1
      have ha2 : a ∈ l2 := hs a (List.Mem.head _)
      have hperm := List.perm_cons_erase ha2
      have hs' : ∀ y ∈ as, y ∈ l2.erase a := fun y hy =>
        (List.mem_erase_of_ne (fun h => hnd1.1 (by subst h; exact hy))).mpr (hs y (List.Mem.tail _ hy))
      have hle := ih (l2.erase a) hnd1.2 hs'
      have hl := hperm.length_eq
      simp at hl ⊢; omega
  have h1 := hlen ps (xs.filter P) hndP hsub
  have hcnt : ∀ l : List α, l.countP P = (l.filter P).length := by
    intro l; induction l with | nil => rfl | cons a as ih =>
      simp only [List.countP_cons, List.filter_cons]; cases P a <;> simp [ih]
  rw [hcnt]; exact h1

/-- **Constructive Orthogonality–Support Lemma:** For any duplicate-free finite domain `xs` and any
    `R` linear functionals `rows`, there exists `c : α → F3` orthogonal to every functional in `rows`
    whose support size satisfies `|xs| ≤ R + |supp(c)|`. -/
theorem exists_orth_with_support_ge {α : Type} [DecidableEq α] (xs : List α) (hnd : xs.Nodup)
    (rows : List (α → F3)) :
    ∃ c : α → F3,
      (∀ f ∈ rows, fSum xs (fun x => fMul (c x) (f x)) = 0) ∧
      xs.length ≤ rows.length + xs.countP (fun x => c x != 0) := by
  obtain ⟨S, hS, hlen⟩ := exists_pivoted_basis xs hnd rows
  let c (x : α) : F3 := fSum S (fun pb => pb.2 x)
  refine ⟨c, ?_, ?_⟩
  · intro f hf
    have h1 : ∀ x, fMul (c x) (f x) = fSum S (fun pb => fMul (pb.2 x) (f x)) := by
      intro x; exact (fSum_mul_right S (fun pb => pb.2 x) (f x)).symm
    rw [fSum_congr xs _ _ (fun x _ => h1 x), fSum_swap]
    exact fSum_eq_zero_of_all S _ (fun pb hpb => hS.orth pb hpb f hf)
  · have hc_piv : ∀ p ∈ S.map Prod.fst, (c p != 0) = true := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨qb, hqb, rfl⟩
      have hcp : c qb.1 = 1 := by
        have hcongr : c qb.1 = fSum S (fun pb => if qb.1 = pb.1 then 1 else 0) :=
          fSum_congr S _ _ (fun pb hpb => hS.delta pb hpb qb hqb)
        rw [hcongr]
        have hmap : fSum S (fun pb => if qb.1 = pb.1 then (1 : F3) else 0) =
            fSum (S.map Prod.fst) (fun r => if r = qb.1 then 1 else 0) := by
          rw [fSum_map]
          apply fSum_congr; intro pb _
          by_cases h : pb.1 = qb.1
          · simp [h]
          · have h' : qb.1 ≠ pb.1 := fun heq => h heq.symm
            simp [h, h']
        rw [hmap]
        exact fSum_single (S.map Prod.fst) hS.nodup_pivots qb.1 (List.mem_map.mpr ⟨qb, hqb, rfl⟩) (fun _ => 1)
      rw [hcp]; decide
    have hsub : ∀ p ∈ S.map Prod.fst, p ∈ xs := by
      intro p hp; rcases List.mem_map.mp hp with ⟨qb, hqb, rfl⟩; exact hS.mem_xs qb hqb
    have hle := len_le_countP_of_subset (S.map Prod.fst) xs hS.nodup_pivots (fun x => c x != 0) hsub hc_piv
    simp at hle
    omega

/-- **Support-Rank Bound for Outer-Product Sums:** If a diagonal matrix `diag(c)` on `ys` equals a
    sum of `R` rank-1 outer products, then `|supp(c)| ≤ R`. -/
theorem support_diag_le_outer_sum {α : Type} [DecidableEq α] (ys : List α) (hnd : ys.Nodup)
    (c : α → F3) (terms : List ((α → F3) × (α → F3)))
    (hmat : ∀ y ∈ ys, ∀ z ∈ ys,
      (if y = z then c y else 0) = fSum terms (fun uv => fMul (uv.1 y) (uv.2 z))) :
    ys.countP (fun y => c y != 0) ≤ terms.length := by
  let supp := ys.filter (fun y => c y != 0)
  have hnd_s : supp.Nodup := hnd.filter _
  have hlen_s : supp.length = ys.countP (fun y => c y != 0) := by
    have hcnt : ∀ l : List α, l.countP (fun y => c y != 0) = (l.filter (fun y => c y != 0)).length := by
      intro l; induction l with | nil => rfl | cons a as ih =>
        simp only [List.countP_cons, List.filter_cons]; cases (c a != 0) <;> simp [ih]
    exact (hcnt ys).symm
  rw [← hlen_s]
  rcases Nat.lt_or_ge terms.length supp.length with hgt | hle
  · exfalso
    obtain ⟨d, hd_orth, hd_supp⟩ := exists_orth_with_support_ge supp hnd_s (terms.map Prod.fst)
    rw [List.length_map] at hd_supp
    have hpos : 0 < supp.countP (fun y => d y != 0) := by omega
    have hex : ∀ l : List α, 0 < l.countP (fun y => d y != 0) → ∃ z ∈ l, d z ≠ 0 := by
      intro l
      induction l with
      | nil => intro h; simp at h
      | cons a as ih =>
        intro h; simp only [List.countP_cons] at h
        cases hda : (d a != 0)
        · simp [hda] at h
          rcases h with ⟨z, hz, hdz⟩
          exact ⟨z, List.Mem.tail _ hz, hdz⟩
        · refine ⟨a, List.Mem.head _, fun hz => by simp [hz] at hda⟩
    obtain ⟨z0, hz0_s, hdz0⟩ := hex supp hpos
    have hz0_ys : z0 ∈ ys := (List.mem_filter.mp hz0_s).1
    have hcz0 : c z0 ≠ 0 := by
      have hb := (List.mem_filter.mp hz0_s).2
      intro hz; simp [hz] at hb
    -- LHS: sum_{y in supp} d(y) * (if y = z0 then c y else 0) = d(z0) * c(z0) != 0
    have hlhs : fSum supp (fun y => fMul (d y) (if y = z0 then c y else 0)) = fMul (d z0) (c z0) := by
      have h1 : ∀ y ∈ supp, fMul (d y) (if y = z0 then c y else 0) = if y = z0 then fMul (d y) (c y) else 0 := by
        intro y _; by_cases h : y = z0 <;> simp [h, fMul_zero]
      rw [fSum_congr supp _ _ h1]
      exact fSum_single supp hnd_s z0 hz0_s (fun y => fMul (d y) (c y))
    -- RHS: sum_{y in supp} d(y) * sum_{(u,v) in terms} u(y) v(z0) = 0
    have hrhs : fSum supp (fun y => fMul (d y) (if y = z0 then c y else 0)) = 0 := by
      have h1 : ∀ y ∈ supp, fMul (d y) (if y = z0 then c y else 0) =
          fSum terms (fun uv => fMul (fMul (d y) (uv.1 y)) (uv.2 z0)) := by
        intro y hy
        rw [hmat y (List.mem_filter.mp hy).1 z0 hz0_ys, ← fSum_mul_left]
        apply fSum_congr; intro uv _; rw [fMul_assoc]
      rw [fSum_congr supp _ _ h1, fSum_swap]
      apply fSum_eq_zero_of_all
      intro uv huv
      rw [fSum_mul_right, hd_orth uv.1 (List.mem_map.mpr ⟨uv, huv, rfl⟩), zero_fMul]
    rw [hlhs] at hrhs
    exact fMul_ne_zero (d z0) (c z0) hdz0 hcz0 hrhs
  · exact hle

/-- **Theorem 1 (Tao's Diagonal Tensor Slice-Rank Theorem over `F_3`, Constructive Zero-Mathlib):**
    If the diagonal 3-tensor `δ_{x=y=z}` on a duplicate-free finite set `xs` admits a slice-rank
    decomposition with `(R_1, R_2, R_3)` slices along the three coordinates, then
    `|xs| ≤ R_1 + R_2 + R_3`. -/
theorem slice_rank_diag {α : Type} [DecidableEq α] (xs : List α) (hnd : xs.Nodup)
    (s1 : List ((α → F3) × (α → α → F3)))
    (s2 : List ((α → F3) × (α → α → F3)))
    (s3 : List ((α → F3) × (α → α → F3)))
    (hdiag : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs,
      (if x = y ∧ y = z then (1 : F3) else 0) =
        fAdd (fSum s1 (fun p => fMul (p.1 x) (p.2 y z)))
             (fAdd (fSum s2 (fun p => fMul (p.1 y) (p.2 x z)))
                   (fSum s3 (fun p => fMul (p.1 z) (p.2 x y))))) :
    xs.length ≤ s1.length + s2.length + s3.length := by
  obtain ⟨c, hc_orth, hc_supp⟩ := exists_orth_with_support_ge xs hnd (s1.map Prod.fst)
  rw [List.length_map] at hc_supp
  let terms2 : List ((α → F3) × (α → F3)) :=
    s2.map (fun p => (p.1, fun z => fSum xs (fun x => fMul (c x) (p.2 x z))))
  let terms3 : List ((α → F3) × (α → F3)) :=
    s3.map (fun p => (fun y => fSum xs (fun x => fMul (c x) (p.2 x y)), p.1))
  have hmat : ∀ y ∈ xs, ∀ z ∈ xs,
      (if y = z then c y else 0) = fSum (terms2 ++ terms3) (fun uv => fMul (uv.1 y) (uv.2 z)) := by
    intro y hy z hz
    -- Contract x with c(x) over xs!
    have hlhs : fSum xs (fun x => fMul (c x) (if x = y ∧ y = z then (1 : F3) else 0)) =
        if y = z then c y else 0 := by
      by_cases hyz : y = z
      · subst hyz
        have h1 : ∀ x ∈ xs, fMul (c x) (if x = y ∧ y = y then (1 : F3) else 0) =
            if x = y then c x else 0 := by
          intro x _; by_cases hxy : x = y <;> simp [hxy, fMul_one, fMul_zero]
        rw [fSum_congr xs _ _ h1, fSum_single xs hnd y hy c]; simp
      · have h1 : ∀ x ∈ xs, fMul (c x) (if x = y ∧ y = z then (1 : F3) else 0) = 0 := by
          intro x _; simp [hyz, fMul_zero]
        rw [fSum_eq_zero_of_all xs _ h1]; simp [hyz]
    rw [← hlhs]
    have hstep : ∀ x ∈ xs,
        fMul (c x) (if x = y ∧ y = z then (1 : F3) else 0) =
        fAdd (fMul (c x) (fSum s1 (fun p => fMul (p.1 x) (p.2 y z))))
             (fAdd (fMul (c x) (fSum s2 (fun p => fMul (p.1 y) (p.2 x z))))
                   (fMul (c x) (fSum s3 (fun p => fMul (p.1 z) (p.2 x y))))) := by
      intro x hx; rw [hdiag x hx y hy z hz, fMul_fAdd, fMul_fAdd]
    rw [fSum_congr xs _ _ hstep, fSum_add, fSum_add]
    have hkill1 : fSum xs (fun x => fMul (c x) (fSum s1 (fun p => fMul (p.1 x) (p.2 y z)))) = 0 := by
      have ha : ∀ x ∈ xs, fMul (c x) (fSum s1 (fun p => fMul (p.1 x) (p.2 y z))) =
          fSum s1 (fun p => fMul (fMul (c x) (p.1 x)) (p.2 y z)) := by
        intro x _; rw [← fSum_mul_left]; apply fSum_congr; intro p _; rw [fMul_assoc]
      rw [fSum_congr xs _ _ ha, fSum_swap]
      apply fSum_eq_zero_of_all; intro p hp
      rw [fSum_mul_right, hc_orth p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩), zero_fMul]
    have hpart2 : fSum xs (fun x => fMul (c x) (fSum s2 (fun p => fMul (p.1 y) (p.2 x z)))) =
        fSum terms2 (fun uv => fMul (uv.1 y) (uv.2 z)) := by
      have ha : ∀ x ∈ xs, fMul (c x) (fSum s2 (fun p => fMul (p.1 y) (p.2 x z))) =
          fSum s2 (fun p => fMul (p.1 y) (fMul (c x) (p.2 x z))) := by
        intro x _; rw [← fSum_mul_left]; apply fSum_congr; intro p _
        rw [← fMul_assoc, fMul_comm (c x) (p.1 y), fMul_assoc]
      rw [fSum_congr xs _ _ ha, fSum_swap]
      simp only [terms2, fSum_map]
      apply fSum_congr; intro p _; rw [fSum_mul_left]
    have hpart3 : fSum xs (fun x => fMul (c x) (fSum s3 (fun p => fMul (p.1 z) (p.2 x y)))) =
        fSum terms3 (fun uv => fMul (uv.1 y) (uv.2 z)) := by
      have ha : ∀ x ∈ xs, fMul (c x) (fSum s3 (fun p => fMul (p.1 z) (p.2 x y))) =
          fSum s3 (fun p => fMul (fMul (c x) (p.2 x y)) (p.1 z)) := by
        intro x _; rw [← fSum_mul_left]; apply fSum_congr; intro p _
        rw [fMul_comm (p.1 z) (p.2 x y), ← fMul_assoc]
      rw [fSum_congr xs _ _ ha, fSum_swap]
      simp only [terms3, fSum_map]
      apply fSum_congr; intro p _; rw [fSum_mul_right]
    rw [hkill1, zero_fAdd, hpart2, hpart3, fSum_append]
  have hle := support_diag_le_outer_sum xs hnd c (terms2 ++ terms3) hmat
  have hlen23 : (terms2 ++ terms3).length = s2.length + s3.length := by
    simp [terms2, terms3]
  omega

/-! ## Section 3: Vector Spaces `F_3^d`, Monomial Expansion & Ellenberg–Gijswijt Theorem -/

abbrev Vec (d : Nat) := Fin d → F3

def vecTail {d : Nat} (v : Vec (d + 1)) : Vec d := fun i => v i.succ

def vecCons {d : Nat} (c : F3) (v : Vec d) : Vec (d + 1) := fun i =>
  match i with
  | ⟨0, _⟩ => c
  | ⟨k + 1, hk⟩ => v ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem vecCons_zero {d : Nat} (c : F3) (v : Vec d) : vecCons c v 0 = c := rfl
theorem vecCons_succ {d : Nat} (c : F3) (v : Vec d) (i : Fin d) : vecCons c v i.succ = v i := rfl

theorem vecCons_eta {d : Nat} (v : Vec (d + 1)) : vecCons (v 0) (vecTail v) = v := by
  funext ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k => rfl

theorem vecCons_inj {d : Nat} {c1 c2 : F3} {v1 v2 : Vec d}
    (h : vecCons c1 v1 = vecCons c2 v2) : c1 = c2 ∧ v1 = v2 := by
  refine ⟨congrFun h 0, ?_⟩
  funext i; exact congrFun h i.succ

instance instDecEqVec : ∀ d : Nat, DecidableEq (Vec d)
  | 0 => fun x y => isTrue (by funext i; exact Fin.elim0 i)
  | d + 1 => fun x y =>
    match decEq (x 0) (y 0), instDecEqVec d (vecTail x) (vecTail y) with
    | isTrue h0, isTrue ht => isTrue (by
        rw [← vecCons_eta x, ← vecCons_eta y, h0, ht])
    | isFalse h0, _ => isFalse (fun h => h0 (congrFun h 0))
    | _, isFalse ht => isFalse (fun h => ht (by funext i; exact congrFun h i.succ))

def allVecs : (d : Nat) → List (Vec d)
  | 0 => [fun i => Fin.elim0 i]
  | d + 1 => (List.finRange 3).flatMap (fun c => (allVecs d).map (fun v => vecCons c v))

theorem allVecs_mem : ∀ (d : Nat) (v : Vec d), v ∈ allVecs d
  | 0, v => by
    have hv : v = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    rw [hv]; exact List.Mem.head _
  | d + 1, v => by
    unfold allVecs
    rw [List.mem_flatMap]
    refine ⟨v 0, List.mem_finRange _, List.mem_map.mpr ⟨vecTail v, allVecs_mem d (vecTail v), vecCons_eta v⟩⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_inj hinj hnd.2⟩
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    exact hnd.1 (hinj y x hfy ▸ hy)

private theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (List.Mem.head _),
            ih hnd.2 (fun b hb => hf b (List.Mem.tail _ hb))
              (fun b hb c hc hne => hdisj b (List.Mem.tail _ hb) c (List.Mem.tail _ hc) hne),
            ?_⟩
    intro x hxa y hyas heq
    subst heq
    rcases List.mem_flatMap.mp hyas with ⟨b, hb, hxb⟩
    have hne : a ≠ b := fun h => hnd.1 (h ▸ hb)
    exact hdisj a (List.Mem.head _) b (List.Mem.tail _ hb) hne x hxa hxb

theorem allVecs_nodup : ∀ d : Nat, (allVecs d).Nodup
  | 0 => by simp [allVecs]
  | d + 1 => by
    unfold allVecs
    apply nodup_flatMap (List.nodup_finRange 3)
    · intro c _
      exact nodup_map_inj (fun _ _ h => (vecCons_inj h).2) (allVecs_nodup d)
    · intro a _ b _ hne x hxa hxb
      rcases List.mem_map.mp hxa with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hxb with ⟨v, _, heq⟩
      exact hne (vecCons_inj heq).1.symm

theorem allVecs_length : ∀ d : Nat, (allVecs d).length = 3 ^ d
  | 0 => rfl
  | d + 1 => by
    unfold allVecs
    have hlen : ∀ (cs : List F3),
        (cs.flatMap (fun c => (allVecs d).map (fun v => vecCons c v))).length =
        cs.length * (allVecs d).length := by
      intro cs
      induction cs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
        rw [Nat.succ_mul, Nat.add_comm]
    rw [hlen, List.length_finRange, allVecs_length d, Nat.pow_succ, Nat.mul_comm]

def fProd : (d : Nat) → (Fin d → F3) → F3
  | 0, _ => 1
  | d + 1, f => fMul (f 0) (fProd d (fun i => f i.succ))

def vAdd {d : Nat} (x y : Vec d) : Vec d := fun i => fAdd (x i) (y i)

def expWeight : (d : Nat) → Vec d → Nat
  | 0, _ => 0
  | d + 1, e => (e 0).val + expWeight d (vecTail e)

def lowExps (d : Nat) : List (Vec d) :=
  (allVecs d).filter (fun e => decide (expWeight d e ≤ (2 * d) / 3))

/-- The exact Ellenberg–Gijswijt degree-`(2d/3)` monomial count `M(d)`. -/
def capBoundM (d : Nat) : Nat := (lowExps d).length

def monom (d : Nat) (e x : Vec d) : F3 :=
  fProd d (fun i => fPow (x i) (e i).val)

def polyCoeff (d : Nat) (a b c : Vec d) : F3 :=
  fProd d (fun i => indCoeff (a i) (b i) (c i))

theorem polyCoeff_support : ∀ (d : Nat) (a b c : Vec d),
    polyCoeff d a b c ≠ 0 → expWeight d a + expWeight d b + expWeight d c ≤ 2 * d
  | 0, _, _, _, _ => by simp [expWeight]
  | d + 1, a, b, c, hne => by
    unfold polyCoeff fProd at hne
    dsimp only at hne
    have h0 : indCoeff (a 0) (b 0) (c 0) ≠ 0 := fun hz => by rw [hz, zero_fMul] at hne; exact hne rfl
    have ht : polyCoeff d (vecTail a) (vecTail b) (vecTail c) ≠ 0 := fun hz => by
      change fMul (indCoeff (a 0) (b 0) (c 0)) (polyCoeff d (vecTail a) (vecTail b) (vecTail c)) ≠ 0 at hne
      rw [hz, fMul_zero] at hne; exact hne rfl
    have hle0 := indCoeff_support (a 0) (b 0) (c 0) h0
    have hlet := polyCoeff_support d (vecTail a) (vecTail b) (vecTail c) ht
    simp only [expWeight]; omega

theorem fProd_indicator_expand : ∀ (d : Nat) (x y z : Vec d),
    fProd d (fun i => fSub 1 (fMul (fAdd (fAdd (x i) (y i)) (z i)) (fAdd (fAdd (x i) (y i)) (z i)))) =
    fSum (allVecs d) (fun a =>
      fSum (allVecs d) (fun b =>
        fSum (allVecs d) (fun c =>
          fMul (polyCoeff d a b c) (fMul (monom d a x) (fMul (monom d b y) (monom d c z))))))
  | 0, x, y, z => by
    simp [fProd, allVecs, fSum, polyCoeff, monom, fMul_one, fAdd_zero]
  | d + 1, x, y, z => by
    simp only [fProd]
    change fMul (fSub 1 (fMul (fAdd (fAdd (x 0) (y 0)) (z 0)) (fAdd (fAdd (x 0) (y 0)) (z 0))))
                (fProd d (fun i => fSub 1 (fMul (fAdd (fAdd (vecTail x i) (vecTail y i)) (vecTail z i))
                                                (fAdd (fAdd (vecTail x i) (vecTail y i)) (vecTail z i))))) = _
    rw [f3_indicator_expand (x 0) (y 0) (z 0), fProd_indicator_expand d (vecTail x) (vecTail y) (vecTail z)]
    -- Distribute outer 3-fold sum over Fin 3 with inner 3-fold sum over allVecs d
    let headTerm (a0 b0 c0 : F3) : F3 :=
      fMul (indCoeff a0 b0 c0) (fMul (fPow (x 0) a0.val) (fMul (fPow (y 0) b0.val) (fPow (z 0) c0.val)))
    let tailTerm (at' bt ct : Vec d) : F3 :=
      fMul (polyCoeff d at' bt ct)
        (fMul (monom d at' (vecTail x)) (fMul (monom d bt (vecTail y)) (monom d ct (vecTail z))))
    have hfactor : ∀ (a0 b0 c0 : F3) (at' bt ct : Vec d),
        fMul (headTerm a0 b0 c0) (tailTerm at' bt ct) =
        fMul (polyCoeff (d + 1) (vecCons a0 at') (vecCons b0 bt) (vecCons c0 ct))
             (fMul (monom (d + 1) (vecCons a0 at') x)
                   (fMul (monom (d + 1) (vecCons b0 bt) y)
                         (monom (d + 1) (vecCons c0 ct) z))) := by
      intro a0 b0 c0 at' bt ct
      have hp : polyCoeff (d + 1) (vecCons a0 at') (vecCons b0 bt) (vecCons c0 ct) =
          fMul (indCoeff a0 b0 c0) (polyCoeff d at' bt ct) := rfl
      have hmx : monom (d + 1) (vecCons a0 at') x = fMul (fPow (x 0) a0.val) (monom d at' (vecTail x)) := rfl
      have hmy : monom (d + 1) (vecCons b0 bt) y = fMul (fPow (y 0) b0.val) (monom d bt (vecTail y)) := rfl
      have hmz : monom (d + 1) (vecCons c0 ct) z = fMul (fPow (z 0) c0.val) (monom d ct (vecTail z)) := rfl
      rw [hp, hmx, hmy, hmz]
      dsimp only [headTerm, tailTerm]
      have hrearr : ∀ u1 u2 u3 u4 v1 v2 v3 v4 : F3,
          fMul (fMul u1 (fMul u2 (fMul u3 u4))) (fMul v1 (fMul v2 (fMul v3 v4))) =
          fMul (fMul u1 v1) (fMul (fMul u2 v2) (fMul (fMul u3 v3) (fMul u4 v4))) := by
        intro u1 u2 u3 u4 v1 v2 v3 v4
        have hswap2 : ∀ p q r s : F3, fMul (fMul p q) (fMul r s) = fMul (fMul p r) (fMul q s) := by decide
        rw [hswap2 u1 (fMul u2 (fMul u3 u4)) v1 (fMul v2 (fMul v3 v4)),
            hswap2 u2 (fMul u3 u4) v2 (fMul v3 v4),
            hswap2 u3 u4 v3 v4]
      exact hrearr _ _ _ _ _ _ _ _
    -- Expand product of two 3-fold sums into a single 3-fold sum over `allVecs (d + 1)`
    have hmul_sum : ∀ {α β : Type} (xs : List α) (ys : List β) (f : α → F3) (g : β → F3),
        fMul (fSum xs f) (fSum ys g) = fSum xs (fun x => fSum ys (fun y => fMul (f x) (g y))) := by
      intro α β xs ys f g
      rw [← fSum_mul_right]
      apply fSum_congr; intro x _; rw [← fSum_mul_left]
    change fMul (fSum (List.finRange 3) (fun a0 => fSum (List.finRange 3) (fun b0 => fSum (List.finRange 3) (fun c0 => headTerm a0 b0 c0))))
                (fSum (allVecs d) (fun at' => fSum (allVecs d) (fun bt => fSum (allVecs d) (fun ct => tailTerm at' bt ct)))) =
           fSum ((List.finRange 3).flatMap (fun a0 => (allVecs d).map (fun at' => vecCons a0 at'))) (fun a =>
             fSum ((List.finRange 3).flatMap (fun b0 => (allVecs d).map (fun bt => vecCons b0 bt))) (fun b =>
               fSum ((List.finRange 3).flatMap (fun c0 => (allVecs d).map (fun ct => vecCons c0 ct))) (fun c =>
                 fMul (polyCoeff (d + 1) a b c) (fMul (monom (d + 1) a x) (fMul (monom (d + 1) b y) (monom (d + 1) c z))))))
    rw [hmul_sum, fSum_flatMap]
    apply fSum_congr; intro a0 _
    rw [fSum_map]
    apply fSum_congr; intro at' _
    rw [hmul_sum, fSum_flatMap]
    apply fSum_congr; intro b0 _
    rw [fSum_map]
    apply fSum_congr; intro bt _
    rw [hmul_sum, fSum_flatMap]
    apply fSum_congr; intro c0 _
    rw [fSum_map]
    apply fSum_congr; intro ct _
    exact hfactor a0 b0 c0 at' bt ct

private theorem ite_T {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by split <;> first | rfl | contradiction

private theorem ite_F {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := by split <;> first | rfl | contradiction

/-- Clean non-`conv` product-of-sums helper for `fProd_indicator_expand`. -/
theorem fProd_indicator_eq_delta : ∀ (d : Nat) (x y z : Vec d),
    fProd d (fun i => fSub 1 (fMul (fAdd (fAdd (x i) (y i)) (z i)) (fAdd (fAdd (x i) (y i)) (z i)))) =
    if (∀ i : Fin d, fAdd (fAdd (x i) (y i)) (z i) = 0) then 1 else 0
  | 0, _, _, _ => by
    have h : ∀ i : Fin 0, fAdd (fAdd (0 : F3) 0) 0 = 0 := fun i => Fin.elim0 i
    simp [fProd]
  | d + 1, x, y, z => by
    simp only [fProd]
    change fMul (fSub 1 (fMul (fAdd (fAdd (x 0) (y 0)) (z 0)) (fAdd (fAdd (x 0) (y 0)) (z 0))))
                (fProd d (fun i => fSub 1 (fMul (fAdd (fAdd (vecTail x i) (vecTail y i)) (vecTail z i))
                                                (fAdd (fAdd (vecTail x i) (vecTail y i)) (vecTail z i))))) = _
    rw [f3_indicator_sq, fProd_indicator_eq_delta d (vecTail x) (vecTail y) (vecTail z)]
    by_cases h0 : fAdd (fAdd (x 0) (y 0)) (z 0) = 0
    · by_cases ht : ∀ i : Fin d, fAdd (fAdd (vecTail x i) (vecTail y i)) (vecTail z i) = 0
      · have hall : ∀ i : Fin (d + 1), fAdd (fAdd (x i) (y i)) (z i) = 0 := by
          intro ⟨k, hk⟩
          cases k with
          | zero => exact h0
          | succ k => exact ht ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        rw [ite_T h0, ite_T ht, ite_T hall, fMul_one]
      · have hnot : ¬ (∀ i : Fin (d + 1), fAdd (fAdd (x i) (y i)) (z i) = 0) :=
          fun hall => ht (fun i => hall i.succ)
        rw [ite_T h0, ite_F ht, ite_F hnot, fMul_zero]
    · have hnot : ¬ (∀ i : Fin (d + 1), fAdd (fAdd (x i) (y i)) (z i) = 0) :=
        fun hall => h0 (hall 0)
      rw [ite_F h0, ite_F hnot, zero_fMul]

/-- A subset `A ⊆ F_3^d` is a cap set if `x + z = 2y` implies `x = y` (equivalently `x + y + z = 0`
    implies `x = y = z`). -/
def CapSet {d : Nat} (A : Vec d → Prop) : Prop :=
  ∀ x y p : Vec d, A x → A y → A p → vAdd x y = vAdd p p → x = y

/-- **Theorem 2 (Ellenberg–Gijswijt Cap-Set Theorem, Exact Degree-`(2d/3)` Slice-Rank Bound):**
    For EVERY dimension `d : Nat` and EVERY duplicate-free cap set `A : List (Vec d)`,
    `|A| ≤ 3 * capBoundM d`. -/
theorem ellenberg_gijswijt_exact (d : Nat) (A : List (Vec d)) (hnd : A.Nodup)
    (hCap : CapSet (fun v => v ∈ A)) :
    A.length ≤ 3 * capBoundM d := by
  let D := (2 * d) / 3
  let s1 : List ((Vec d → F3) × (Vec d → Vec d → F3)) :=
    (lowExps d).map (fun a =>
      (fun x => monom d a x,
       fun y z => fSum (allVecs d) (fun b => fSum (allVecs d) (fun c =>
         fMul (polyCoeff d a b c) (fMul (monom d b y) (monom d c z))))))
  let s2 : List ((Vec d → F3) × (Vec d → Vec d → F3)) :=
    (lowExps d).map (fun b =>
      (fun y => monom d b y,
       fun x z => fSum (allVecs d) (fun a =>
         if expWeight d a ≤ D then 0
         else fSum (allVecs d) (fun c =>
           fMul (polyCoeff d a b c) (fMul (monom d a x) (monom d c z))))))
  let s3 : List ((Vec d → F3) × (Vec d → Vec d → F3)) :=
    (lowExps d).map (fun c =>
      (fun z => monom d c z,
       fun x y => fSum (allVecs d) (fun a =>
         if expWeight d a ≤ D then 0
         else fSum (allVecs d) (fun b =>
           if expWeight d b ≤ D then 0
           else fMul (polyCoeff d a b c) (fMul (monom d a x) (monom d b y))))))
  have hslice_all : ∀ x y z : Vec d,
      fProd d (fun i => fSub 1 (fMul (fAdd (fAdd (x i) (y i)) (z i)) (fAdd (fAdd (x i) (y i)) (z i)))) =
      fAdd (fSum s1 (fun p => fMul (p.1 x) (p.2 y z)))
           (fAdd (fSum s2 (fun p => fMul (p.1 y) (p.2 x z)))
                 (fSum s3 (fun p => fMul (p.1 z) (p.2 x y)))) := by
    intro x y z
    rw [fProd_indicator_expand d x y z]
    let term (a b c : Vec d) : F3 :=
      fMul (polyCoeff d a b c) (fMul (monom d a x) (fMul (monom d b y) (monom d c z)))
    have hs1 : fSum s1 (fun p => fMul (p.1 x) (p.2 y z)) =
        fSum (allVecs d) (fun a => if expWeight d a ≤ D then
          fSum (allVecs d) (fun b => fSum (allVecs d) (fun c => term a b c)) else 0) := by
      simp only [s1, lowExps, fSum_map, fSum_filter]
      apply fSum_congr; intro a _
      by_cases ha : expWeight d a ≤ D
      · have had : decide (expWeight d a ≤ 2 * d / 3) = true := decide_eq_true ha
        simp only [had, ha, ↓reduceIte]
        rw [← fSum_mul_left]
        apply fSum_congr; intro b _
        rw [← fSum_mul_left]
        apply fSum_congr; intro c _
        dsimp only [term]
        have h3 : ∀ u v w : F3, fMul u (fMul v w) = fMul v (fMul u w) := by decide
        exact h3 (monom d a x) (polyCoeff d a b c) (fMul (monom d b y) (monom d c z))
      · have had : decide (expWeight d a ≤ 2 * d / 3) = false := decide_eq_false ha
        simp only [had, ha, Bool.false_eq_true, ↓reduceIte]
    have hs2 : fSum s2 (fun p => fMul (p.1 y) (p.2 x z)) =
        fSum (allVecs d) (fun a => if expWeight d a ≤ D then 0 else
          fSum (allVecs d) (fun b => if expWeight d b ≤ D then
            fSum (allVecs d) (fun c => term a b c) else 0)) := by
      simp only [s2, lowExps, fSum_map, fSum_filter]
      have hpull : fSum (allVecs d) (fun b =>
          if decide (expWeight d b ≤ 2 * d / 3) = true then
            fMul (monom d b y) (fSum (allVecs d) (fun a => if expWeight d a ≤ D then 0
              else fSum (allVecs d) (fun c => fMul (polyCoeff d a b c) (fMul (monom d a x) (monom d c z)))))
          else 0) =
          fSum (allVecs d) (fun b => fSum (allVecs d) (fun a =>
            if expWeight d a ≤ D then 0 else if expWeight d b ≤ D then
              fSum (allVecs d) (fun c => term a b c) else 0)) := by
        apply fSum_congr; intro b _
        by_cases hb : expWeight d b ≤ D
        · have hbd : decide (expWeight d b ≤ 2 * d / 3) = true := decide_eq_true hb
          simp only [hbd, hb, ↓reduceIte]
          rw [← fSum_mul_left]
          apply fSum_congr; intro a _
          by_cases ha : expWeight d a ≤ D
          · simp [ha, fMul_zero]
          · simp only [ha, ↓reduceIte]
            rw [← fSum_mul_left]
            apply fSum_congr; intro c _
            dsimp only [term]
            have h4 : ∀ u v w t : F3, fMul u (fMul v (fMul w t)) = fMul v (fMul w (fMul u t)) := by decide
            exact h4 (monom d b y) (polyCoeff d a b c) (monom d a x) (monom d c z)
        · have hbd : decide (expWeight d b ≤ 2 * d / 3) = false := decide_eq_false hb
          simp only [hbd, hb, Bool.false_eq_true, ↓reduceIte]
          symm; apply fSum_eq_zero_of_all; intro a _
          by_cases ha : expWeight d a ≤ D <;> simp [ha]
      rw [hpull, fSum_swap]
      apply fSum_congr; intro a _
      by_cases ha : expWeight d a ≤ D
      · simp only [ha, ↓reduceIte]; exact fSum_zero _
      · simp only [ha, ↓reduceIte]
    have hs3 : fSum s3 (fun p => fMul (p.1 z) (p.2 x y)) =
        fSum (allVecs d) (fun a => if expWeight d a ≤ D then 0 else
          fSum (allVecs d) (fun b => if expWeight d b ≤ D then 0 else
            fSum (allVecs d) (fun c => if expWeight d c ≤ D then term a b c else 0))) := by
      simp only [s3, lowExps, fSum_map, fSum_filter]
      have hpull : fSum (allVecs d) (fun c =>
          if decide (expWeight d c ≤ 2 * d / 3) = true then
            fMul (monom d c z) (fSum (allVecs d) (fun a => if expWeight d a ≤ D then 0
              else fSum (allVecs d) (fun b => if expWeight d b ≤ D then 0
                else fMul (polyCoeff d a b c) (fMul (monom d a x) (monom d b y)))))
          else 0) =
          fSum (allVecs d) (fun c => fSum (allVecs d) (fun a => fSum (allVecs d) (fun b =>
            if expWeight d a ≤ D then 0 else if expWeight d b ≤ D then 0 else
              if expWeight d c ≤ D then term a b c else 0))) := by
        apply fSum_congr; intro c _
        by_cases hc : expWeight d c ≤ D
        · have hcd : decide (expWeight d c ≤ 2 * d / 3) = true := decide_eq_true hc
          simp only [hcd, hc, ↓reduceIte]
          rw [← fSum_mul_left]
          apply fSum_congr; intro a _
          by_cases ha : expWeight d a ≤ D
          · simp only [ha, ↓reduceIte, fMul_zero]; symm; exact fSum_zero _
          · simp only [ha, ↓reduceIte]
            rw [← fSum_mul_left]
            apply fSum_congr; intro b _
            by_cases hb : expWeight d b ≤ D
            · simp [hb, fMul_zero]
            · simp only [hb, ↓reduceIte]
              dsimp only [term]
              have h4 : ∀ u v w t : F3, fMul u (fMul v (fMul w t)) = fMul v (fMul w (fMul t u)) := by decide
              exact h4 (monom d c z) (polyCoeff d a b c) (monom d a x) (monom d b y)
        · have hcd : decide (expWeight d c ≤ 2 * d / 3) = false := decide_eq_false hc
          simp only [hcd, hc, Bool.false_eq_true, ↓reduceIte]
          symm; apply fSum_eq_zero_of_all; intro a _
          apply fSum_eq_zero_of_all; intro b _
          by_cases ha : expWeight d a ≤ D <;> by_cases hb : expWeight d b ≤ D <;> simp [ha, hb]
      rw [hpull, fSum_swap]
      apply fSum_congr; intro a _
      by_cases ha : expWeight d a ≤ D
      · simp only [ha, ↓reduceIte]; apply fSum_eq_zero_of_all; intro c _; exact fSum_zero _
      · simp only [ha, ↓reduceIte]
        rw [fSum_swap]
        apply fSum_congr; intro b _
        by_cases hb : expWeight d b ≤ D
        · simp only [hb, ↓reduceIte]; exact fSum_zero _
        · simp only [hb, ↓reduceIte]
    rw [hs1, hs2, hs3, ← fSum_add, ← fSum_add]
    apply fSum_congr; intro a _
    by_cases ha : expWeight d a ≤ D
    · rw [ite_T ha, ite_T ha, ite_T ha, fAdd_zero, fAdd_zero]
    · rw [ite_F ha, ite_F ha, ite_F ha, zero_fAdd, ← fSum_add]
      apply fSum_congr; intro b _
      by_cases hb : expWeight d b ≤ D
      · rw [ite_T hb, ite_T hb, fAdd_zero]
      · rw [ite_F hb, ite_F hb, zero_fAdd]
        apply fSum_congr; intro c _
        by_cases hc : expWeight d c ≤ D
        · rw [ite_T hc]
        · rw [ite_F hc]
          have hpc0 : polyCoeff d a b c = 0 := by
            cases h : (polyCoeff d a b c == 0)
            · exfalso
              have hne : polyCoeff d a b c ≠ 0 := fun hz => by simp [hz] at h
              have hle := polyCoeff_support d a b c hne
              omega
            · exact beq_iff_eq.mp h
          change fMul (polyCoeff d a b c) (fMul (monom d a x) (fMul (monom d b y) (monom d c z))) = 0
          rw [hpc0, zero_fMul]
  have hdiag : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      (if x = y ∧ y = z then (1 : F3) else 0) =
        fAdd (fSum s1 (fun p => fMul (p.1 x) (p.2 y z)))
             (fAdd (fSum s2 (fun p => fMul (p.1 y) (p.2 x z)))
                   (fSum s3 (fun p => fMul (p.1 z) (p.2 x y)))) := by
    intro x hx y hy z hz
    rw [← hslice_all x y z, fProd_indicator_eq_delta d x y z]
    have hiff : (x = y ∧ y = z) ↔ (∀ i : Fin d, fAdd (fAdd (x i) (y i)) (z i) = 0) := by
      constructor
      · rintro ⟨rfl, rfl⟩ i; exact f3_sum_zero_diag (x i)
      · intro hall
        have hmid : vAdd x z = vAdd y y := by
          funext i; exact (f3_mid_iff_sum_zero (x i) (y i) (z i)).mpr (hall i)
        have hxz : x = z := hCap x z y hx hz hy hmid
        subst hxz
        have hmid2 : vAdd x y = vAdd x x := by
          funext i
          have hi := hall i
          have h2 : ∀ a b : F3, fAdd (fAdd a b) a = 0 → fAdd a b = fAdd a a := by decide
          exact h2 (x i) (y i) hi
        have hxy : x = y := hCap x y x hx hy hx hmid2
        exact ⟨hxy, hxy.symm⟩
    by_cases h1 : x = y ∧ y = z
    · have h2 := hiff.mp h1
      rw [ite_T h1, ite_T h2]
    · have h2 : ¬(∀ i : Fin d, fAdd (fAdd (x i) (y i)) (z i) = 0) := fun h => h1 (hiff.mpr h)
      rw [ite_F h1, ite_F h2]
  have hle := slice_rank_diag A hnd s1 s2 s3 hdiag
  have hlen1 : s1.length = capBoundM d := by simp [s1, capBoundM]
  have hlen2 : s2.length = capBoundM d := by simp [s2, capBoundM]
  have hlen3 : s3.length = capBoundM d := by simp [s3, capBoundM]
  omega

/-! ## Section 4: Exact Weighted Generating Function & All-`d` Exponential Bound -/

theorem natSum_add {α : Type} (xs : List α) (f g : α → Nat) :
    natSum xs (fun x => f x + g x) = natSum xs f + natSum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [natSum, ih]; omega

theorem natSum_append {α : Type} (xs ys : List α) (f : α → Nat) :
    natSum (xs ++ ys) f = natSum xs f + natSum ys f := by
  induction xs with
  | nil => simp [natSum]
  | cons x xs ih => simp only [List.cons_append, natSum, ih]; omega

theorem natSum_map {α β : Type} (xs : List α) (h : α → β) (f : β → Nat) :
    natSum (xs.map h) f = natSum xs (fun x => f (h x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, natSum, ih]

theorem natSum_flatMap {α β : Type} (xs : List α) (h : α → List β) (f : β → Nat) :
    natSum (xs.flatMap h) f = natSum xs (fun a => natSum (h a) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, natSum_append, natSum, ih]

theorem natSum_mul_left {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    natSum xs (fun x => c * f x) = c * natSum xs f := by
  induction xs with
  | nil => simp [natSum]
  | cons x xs ih => simp only [natSum, ih, Nat.mul_add]

theorem natSum_const {α : Type} (xs : List α) (c : Nat) :
    natSum xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [natSum]
  | cons x xs ih => simp only [natSum, List.length_cons, ih, Nat.succ_mul]; omega

theorem natSum_le_natSum {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    natSum xs f ≤ natSum xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [natSum]
    exact Nat.add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem natSum_filter_le {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    natSum (xs.filter p) f ≤ natSum xs f := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.filter_cons, natSum]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, natSum]; omega

theorem expWeight_le_two_mul : ∀ (d : Nat) (e : Vec d), expWeight d e ≤ 2 * d
  | 0, _ => Nat.le_refl 0
  | d + 1, e => by
    have h0 : (e 0).val ≤ 2 := by have := (e 0).isLt; omega
    have ht := expWeight_le_two_mul d (vecTail e)
    simp only [expWeight]; omega

theorem sum_trinomial_weights (p q : Nat) : ∀ d : Nat,
    natSum (allVecs d) (fun e => p ^ (expWeight d e) * q ^ (2 * d - expWeight d e)) =
    (q ^ 2 + p * q + p ^ 2) ^ d
  | 0 => by simp [allVecs, natSum, expWeight]
  | d + 1 => by
    unfold allVecs
    rw [natSum_flatMap]
    have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
    rw [hfin3]
    simp only [natSum, natSum_map]
    have hbranch : ∀ (c : F3),
        natSum (allVecs d) (fun v => p ^ (expWeight (d + 1) (vecCons c v)) *
          q ^ (2 * (d + 1) - expWeight (d + 1) (vecCons c v))) =
        (p ^ c.val * q ^ (2 - c.val)) *
          natSum (allVecs d) (fun v => p ^ (expWeight d v) * q ^ (2 * d - expWeight d v)) := by
      intro c
      rw [← natSum_mul_left]
      have hcongr : ∀ v ∈ allVecs d,
          p ^ (expWeight (d + 1) (vecCons c v)) * q ^ (2 * (d + 1) - expWeight (d + 1) (vecCons c v)) =
          (p ^ c.val * q ^ (2 - c.val)) * (p ^ (expWeight d v) * q ^ (2 * d - expWeight d v)) := by
        intro v _
        have hw := expWeight_le_two_mul d v
        have hc : c.val ≤ 2 := by have := c.isLt; omega
        have he1 : expWeight (d + 1) (vecCons c v) = c.val + expWeight d v := rfl
        have he2 : 2 * (d + 1) - (c.val + expWeight d v) = (2 - c.val) + (2 * d - expWeight d v) := by omega
        rw [he1, he2, Nat.pow_add, Nat.pow_add]
        grind
      have hsame : ∀ (l : List (Vec d)) (f g : Vec d → Nat), (∀ v ∈ l, f v = g v) → natSum l f = natSum l g := by
        intro l f g h
        induction l with
        | nil => rfl
        | cons a as ih => simp only [natSum, h a (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb))]
      exact hsame (allVecs d) _ _ hcongr
    rw [hbranch 0, hbranch 1, hbranch 2, sum_trinomial_weights p q d]
    have h0 : p ^ (0 : F3).val * q ^ (2 - (0 : F3).val) = q ^ 2 := by simp [Nat.pow_succ]
    have h1 : p ^ (1 : F3).val * q ^ (2 - (1 : F3).val) = p * q := by simp [Nat.pow_succ]
    have h2 : p ^ (2 : F3).val * q ^ (2 - (2 : F3).val) = p ^ 2 := by simp [Nat.pow_succ]
    rw [h0, h1, h2, Nat.pow_succ]
    grind

private theorem pow_weight_mono {p q n w1 w2 : Nat} (hpq : p ≤ q) (hw : w1 ≤ w2) (hn : w2 ≤ n) :
    p ^ w2 * q ^ (n - w2) ≤ p ^ w1 * q ^ (n - w1) := by
  have he1 : p ^ w2 = p ^ w1 * p ^ (w2 - w1) := by
    rw [← Nat.pow_add, show w1 + (w2 - w1) = w2 by omega]
  have he2 : q ^ (n - w1) = q ^ (w2 - w1) * q ^ (n - w2) := by
    rw [← Nat.pow_add, show (w2 - w1) + (n - w2) = n - w1 by omega]
  rw [he1, he2]
  have hpm : p ^ (w2 - w1) ≤ q ^ (w2 - w1) := Nat.pow_le_pow_left hpq _
  calc p ^ w1 * p ^ (w2 - w1) * q ^ (n - w2)
      = p ^ w1 * (p ^ (w2 - w1) * q ^ (n - w2)) := by rw [Nat.mul_assoc]
    _ ≤ p ^ w1 * (q ^ (w2 - w1) * q ^ (n - w2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpm)

/-- **Universal Weighted Chernoff Bound for `M(d)`:** For every `d : Nat` and every `p ≤ q`,
    `M(d)^3 * (p^2 * q^4)^d ≤ (q^2 + p*q + p^2)^(3*d)`. -/
theorem capBoundM_cube_le (p q d : Nat) (hpq : p ≤ q) :
    (capBoundM d) ^ 3 * (p ^ 2 * q ^ 4) ^ d ≤ (q ^ 2 + p * q + p ^ 2) ^ (3 * d) := by
  let D := (2 * d) / 3
  have hD_le : D ≤ 2 * d := by omega
  have h1 : capBoundM d * (p ^ D * q ^ (2 * d - D)) ≤ (q ^ 2 + p * q + p ^ 2) ^ d := by
    calc capBoundM d * (p ^ D * q ^ (2 * d - D))
        = natSum (lowExps d) (fun _ => p ^ D * q ^ (2 * d - D)) := (natSum_const (lowExps d) _).symm
      _ ≤ natSum (lowExps d) (fun e => p ^ (expWeight d e) * q ^ (2 * d - expWeight d e)) := by
          apply natSum_le_natSum
          intro e he
          have hwe : expWeight d e ≤ D := decide_eq_true_eq.mp (List.mem_filter.mp he).2
          exact pow_weight_mono hpq hwe hD_le
      _ ≤ natSum (allVecs d) (fun e => p ^ (expWeight d e) * q ^ (2 * d - expWeight d e)) :=
          natSum_filter_le (allVecs d) _ _
      _ = (q ^ 2 + p * q + p ^ 2) ^ d := sum_trinomial_weights p q d
  have hcube : (capBoundM d * (p ^ D * q ^ (2 * d - D))) ^ 3 ≤ ((q ^ 2 + p * q + p ^ 2) ^ d) ^ 3 :=
    Nat.pow_le_pow_left h1 3
  have h3D_le : 3 * D ≤ 2 * d := by omega
  have hpow_le : (p ^ 2 * q ^ 4) ^ d ≤ (p ^ D * q ^ (2 * d - D)) ^ 3 := by
    have hL : (p ^ 2 * q ^ 4) ^ d = p ^ (2 * d) * q ^ (6 * d - 2 * d) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      have h4 : 6 * d - 2 * d = 4 * d := by omega
      rw [h4]
    have hR : (p ^ D * q ^ (2 * d - D)) ^ 3 = p ^ (3 * D) * q ^ (6 * d - 3 * D) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      have h1' : D * 3 = 3 * D := Nat.mul_comm D 3
      have h2' : (2 * d - D) * 3 = 6 * d - 3 * D := by omega
      rw [h1', h2']
    rw [hL, hR]
    exact pow_weight_mono hpq h3D_le (by omega)
  have hrhs : ((q ^ 2 + p * q + p ^ 2) ^ d) ^ 3 = (q ^ 2 + p * q + p ^ 2) ^ (3 * d) := by
    rw [← Nat.pow_mul, Nat.mul_comm d 3]
  calc (capBoundM d) ^ 3 * (p ^ 2 * q ^ 4) ^ d
      ≤ (capBoundM d) ^ 3 * (p ^ D * q ^ (2 * d - D)) ^ 3 := Nat.mul_le_mul_left _ hpow_le
    _ = (capBoundM d * (p ^ D * q ^ (2 * d - D))) ^ 3 := (Nat.mul_pow _ _ 3).symm
    _ ≤ ((q ^ 2 + p * q + p ^ 2) ^ d) ^ 3 := hcube
    _ = (q ^ 2 + p * q + p ^ 2) ^ (3 * d) := hrhs

/-- Exact single-step base-comparison certificate (`2.75510462... < 2.755105` at `p = 593, q = 1000`). -/
theorem eg_cap_base_cert :
    (1000000 ^ 3) * (1000 ^ 2 + 593 * 1000 + 593 ^ 2) ^ 3 ≤
    (2755105 ^ 3) * (593 ^ 2 * 1000 ^ 4) := by decide

/-- Exact single-step torus-density base certificate (`0.91836820... < 0.918369` at `p = 593, q = 1000`). -/
theorem eg_torus_base_cert :
    (1000000 ^ 3) * (1000 ^ 2 + 593 * 1000 + 593 ^ 2) ^ 3 ≤
    (918369 ^ 3) * (27 * (593 ^ 2 * 1000 ^ 4)) := by decide

/-- **Theorem 3 (Ellenberg–Gijswijt All-`d` Exponential Cap-Set Bound `|A| ≤ 3 * (2.755105)^d`):**
    Exact integer form verified unconditionally for EVERY `d : Nat` and EVERY cap set `A ⊆ F_3^d`:
    `1000000^(3*d) * |A|^3 ≤ 27 * 2755105^(3*d)`. -/
theorem ellenberg_gijswijt_exp (d : Nat) (A : List (Vec d)) (hnd : A.Nodup)
    (hCap : CapSet (fun v => v ∈ A)) :
    1000000 ^ (3 * d) * A.length ^ 3 ≤ 27 * 2755105 ^ (3 * d) := by
  let S := 1000 ^ 2 + 593 * 1000 + 593 ^ 2
  let W := 593 ^ 2 * 1000 ^ 4
  have hWpos : 0 < W ^ d := Nat.pow_pos (by decide)
  have hA := ellenberg_gijswijt_exact d A hnd hCap
  have hA3 : A.length ^ 3 ≤ 27 * (capBoundM d) ^ 3 := by
    have h1 := Nat.pow_le_pow_left hA 3
    rw [Nat.mul_pow] at h1
    exact h1
  have hM := capBoundM_cube_le 593 1000 d (by decide)
  have hbase : (1000000 ^ 3 * S ^ 3) ^ d ≤ (2755105 ^ 3 * W) ^ d :=
    Nat.pow_le_pow_left eg_cap_base_cert d
  have hmul : (1000000 ^ (3 * d) * A.length ^ 3) * W ^ d ≤ (27 * 2755105 ^ (3 * d)) * W ^ d := by
    calc (1000000 ^ (3 * d) * A.length ^ 3) * W ^ d
        ≤ (1000000 ^ (3 * d) * (27 * (capBoundM d) ^ 3)) * W ^ d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA3)
      _ = 27 * (1000000 ^ (3 * d) * ((capBoundM d) ^ 3 * W ^ d)) := by grind
      _ ≤ 27 * (1000000 ^ (3 * d) * S ^ (3 * d)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM)
      _ = 27 * (1000000 ^ 3 * S ^ 3) ^ d := by
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      _ ≤ 27 * (2755105 ^ 3 * W) ^ d := Nat.mul_le_mul_left _ hbase
      _ = (27 * 2755105 ^ (3 * d)) * W ^ d := by
          rw [Nat.mul_pow, ← Nat.pow_mul]; grind
  exact Nat.le_of_mul_le_mul_right hmul hWpos

/-! ## Section 5: Universal All-`d` Reducible <-> Cap-Set Equivalence & All-`d`, All-`m` Torus Decay -/

def MidFree {d : Nat} (B : Vec d → Prop) (p : Vec d) : Prop :=
  ∀ x y : Vec d, B x → B y → vAdd x y = vAdd p p → x = y

def Reducible {d : Nat} (E : Vec d → Prop) : Prop :=
  ∀ B : Vec d → Prop, (∀ x, B x → E x) → (∃ x, B x) → ∃ p, B p ∧ MidFree B p

/-- **Theorem 4 (Universal All-`d` Midpoint-Reducible <-> Cap-Set Equivalence, Constructive):** -/
theorem reducible_iff_capSet {d : Nat} (E : Vec d → Prop) : Reducible E ↔ CapSet E := by
  constructor
  · intro hRed x y p hx hy hp hmid
    let B : Vec d → Prop := fun q => q = x ∨ q = y ∨ q = p
    have hsub : ∀ q, B q → E q := by
      rintro q (rfl | rfl | rfl) <;> assumption
    obtain ⟨w, hwB, hwFree⟩ := hRed B hsub ⟨p, Or.inr (Or.inr rfl)⟩
    have hsym : ∀ a b c : F3, fAdd a b = fAdd c c → fAdd a c = fAdd b b ∧ fAdd b c = fAdd a a := by decide
    rcases hwB with hwx | hwy | hwp
    · subst hwx
      have hmid_x : vAdd y p = vAdd w w := by funext i; exact (hsym (w i) (y i) (p i) (congrFun hmid i)).2
      have hyp := hwFree y p (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hmid_x
      subst hyp; funext i
      have h1 := congrFun hmid i
      have h2 : ∀ a b : F3, fAdd a b = fAdd b b → a = b := by decide
      exact h2 (w i) (y i) h1
    · subst hwy
      have hmid_y : vAdd x p = vAdd w w := by funext i; exact (hsym (x i) (w i) (p i) (congrFun hmid i)).1
      have hxp := hwFree x p (Or.inl rfl) (Or.inr (Or.inr rfl)) hmid_y
      subst hxp; funext i
      have h1 := congrFun hmid i
      have h2 : ∀ a b : F3, fAdd a b = fAdd a a → a = b := by decide
      exact h2 (x i) (w i) h1
    · subst hwp; exact hwFree x y (Or.inl rfl) (Or.inr (Or.inl rfl)) hmid
  · intro hCap B hsub ⟨x0, hx0⟩
    exact ⟨x0, hx0, fun x y hx hy hmid => hCap x y x0 (hsub x hx) (hsub y hy) (hsub x0 hx0) hmid⟩

abbrev TorusVec (d m : Nat) := Fin d → Fin (3 * m)
abbrev ShiftVec (d m : Nat) := Fin d → Fin m

def tAdd {d m : Nat} (hm : 0 < m) (x y : TorusVec d m) : TorusVec d m :=
  fun i => ⟨((x i).val + (y i).val) % (3 * m), Nat.mod_lt _ (by omega)⟩

def TorusMidFree {d m : Nat} (hm : 0 < m) (B : TorusVec d m → Prop) (p : TorusVec d m) : Prop :=
  ∀ x y : TorusVec d m, B x → B y → tAdd hm x y = tAdd hm p p → x = y

def TorusReducible {d m : Nat} (hm : 0 < m) (E : TorusVec d m → Prop) : Prop :=
  ∀ B : TorusVec d m → Prop, (∀ x, B x → E x) → (∃ x, B x) → ∃ p, B p ∧ TorusMidFree hm B p

private theorem coset_lt_3m {m r v : Nat} (hr : r < m) (hv : v < 3) : r + m * v < 3 * m := by
  have hv2 : v ≤ 2 := by omega
  have hmv : m * v ≤ m * 2 := Nat.mul_le_mul_left m hv2
  omega

def cosetEmb {d m : Nat} (r : ShiftVec d m) (v : Vec d) : TorusVec d m :=
  fun i => ⟨(r i).val + m * (v i).val, coset_lt_3m (r i).isLt (v i).isLt⟩

theorem cosetEmb_inj {d m : Nat} (r : ShiftVec d m) {x y : Vec d}
    (h : cosetEmb r x = cosetEmb r y) : x = y := by
  funext i
  have hi := congrArg Fin.val (congrFun h i)
  simp only [cosetEmb] at hi
  have hr := (r i).isLt
  have h1 : m * (x i).val = m * (y i).val := by omega
  have hm : 0 < m := by omega
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm h1)

theorem cosetEmb_mid {d m : Nat} (hm : 0 < m) (r : ShiftVec d m) {x y p : Vec d}
    (h : vAdd x y = vAdd p p) :
    tAdd hm (cosetEmb r x) (cosetEmb r y) = tAdd hm (cosetEmb r p) (cosetEmb r p) := by
  funext i
  have hi := congrArg Fin.val (congrFun h i)
  simp only [vAdd, fAdd] at hi
  apply Fin.ext
  simp only [tAdd, cosetEmb]
  have hmul : (m * ((x i).val + (y i).val)) % (3 * m) = (m * ((p i).val + (p i).val)) % (3 * m) := by
    rw [Nat.mul_comm 3 m, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hi]
  have h1 : (r i).val + m * (x i).val + ((r i).val + m * (y i).val) =
      2 * (r i).val + m * ((x i).val + (y i).val) := by grind
  have h2 : (r i).val + m * (p i).val + ((r i).val + m * (p i).val) =
      2 * (r i).val + m * ((p i).val + (p i).val) := by grind
  rw [h1, h2, Nat.add_mod, hmul, ← Nat.add_mod]

theorem torus_coset_capSet {d m : Nat} (hm : 0 < m) (E : TorusVec d m → Prop)
    (hRed : TorusReducible hm E) (r : ShiftVec d m) :
    CapSet (fun v : Vec d => E (cosetEmb r v)) := by
  apply (reducible_iff_capSet _).mp
  intro B hsub ⟨x0, hx0⟩
  let B' : TorusVec d m → Prop := fun q => ∃ v : Vec d, B v ∧ cosetEmb r v = q
  have hsub' : ∀ q, B' q → E q := by rintro q ⟨v, hv, rfl⟩; exact hsub v hv
  obtain ⟨q, ⟨p, hpB, rfl⟩, hqFree⟩ := hRed B' hsub' ⟨cosetEmb r x0, x0, hx0, rfl⟩
  refine ⟨p, hpB, fun x y hx hy hmid => ?_⟩
  exact cosetEmb_inj r (hqFree (cosetEmb r x) (cosetEmb r y) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (cosetEmb_mid hm r hmid))

def allFinVecs (k : Nat) : (d : Nat) → List (Fin d → Fin k)
  | 0 => [fun i => Fin.elim0 i]
  | d + 1 => (List.finRange k).flatMap (fun c => (allFinVecs k d).map (fun v i =>
      match i with
      | ⟨0, _⟩ => c
      | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩))

theorem allFinVecs_length (k : Nat) : ∀ d : Nat, (allFinVecs k d).length = k ^ d
  | 0 => rfl
  | d + 1 => by
    unfold allFinVecs
    have hlen : ∀ (cs : List (Fin k)),
        (cs.flatMap (fun c => (allFinVecs k d).map (fun (v : Fin d → Fin k) (i : Fin (d + 1)) =>
          match i with
          | ⟨0, _⟩ => c
          | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩))).length =
        cs.length * (allFinVecs k d).length := by
      intro cs
      induction cs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
        rw [Nat.succ_mul, Nat.add_comm]
    rw [hlen, List.length_finRange, allFinVecs_length k d, Nat.pow_succ, Nat.mul_comm]

theorem torus_coset_card_le {d m : Nat} (hm : 0 < m) (E : TorusVec d m → Bool)
    (hRed : TorusReducible hm (fun q => E q = true)) (r : ShiftVec d m) :
    ((allVecs d).filter (fun v => E (cosetEmb r v))).length ≤ 3 * capBoundM d := by
  let A := (allVecs d).filter (fun v => E (cosetEmb r v))
  have hnd : A.Nodup := (allVecs_nodup d).filter _
  have hCap : CapSet (fun v => v ∈ A) := by
    have hCR := torus_coset_capSet hm (fun q => E q = true) hRed r
    intro x y p hx hy hp hmid
    exact hCR x y p (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2 (List.mem_filter.mp hp).2 hmid
  exact ellenberg_gijswijt_exact d A hnd hCap

/-- Total cardinality of `E` over the discrete `d`-torus `(Z/(3m)Z)^d`, decomposed across all `m^d`
    cosets `r + m*(Z/3)^d`. -/
def torusCard {d m : Nat} (E : TorusVec d m → Bool) : Nat :=
  natSum (allFinVecs m d) (fun r => ((allVecs d).filter (fun v => E (cosetEmb r v))).length)

theorem torusCard_eq_countP_allTorus {d m : Nat} (_hm : 0 < m) (E : TorusVec d m → Bool) :
    torusCard E = (allFinVecs (3 * m) d).countP E := by
  induction d with
  | zero =>
    unfold torusCard allFinVecs allVecs natSum
    have h0 : cosetEmb (d := 0) (m := m) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) =
              fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    simp only [List.filter_cons, List.filter_nil, h0, List.countP_cons, List.countP_nil]
    cases E (fun i => Fin.elim0 i) <;> rfl
  | succ d ih =>
    -- Split coordinate 0 as q0 = r0 + m * v0 (r0 < m, v0 < 3)
    unfold torusCard allFinVecs
    have hcountP_flatMap : ∀ {α β : Type} (xs : List α) (h : α → List β) (P : β → Bool),
        (xs.flatMap h).countP P = natSum xs (fun a => (h a).countP P) := by
      intro α β xs h P
      induction xs with
      | nil => rfl
      | cons a as iha => simp only [List.flatMap_cons, List.countP_append, natSum, iha]
    rw [hcountP_flatMap, natSum_flatMap]
    -- Every q0 ∈ Fin (3m) uniquely decomposes as r0 + m * v0!
    let tCons (c : Fin (3 * m)) (v : TorusVec d m) : TorusVec (d + 1) m := fun i =>
      match i with | ⟨0, _⟩ => c | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    let sCons (c : Fin m) (v : ShiftVec d m) : ShiftVec (d + 1) m := fun i =>
      match i with | ⟨0, _⟩ => c | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    have hlen_filter : ∀ (r0 : Fin m) (rt : ShiftVec d m),
        ((allVecs (d + 1)).filter (fun v => E (cosetEmb (sCons r0 rt) v))).length =
        natSum (List.finRange 3) (fun v0 =>
          ((allVecs d).filter (fun vt =>
            E (tCons ⟨r0.val + m * v0.val, coset_lt_3m r0.isLt v0.isLt⟩
                     (cosetEmb rt vt)))).length) := by
      intro r0 rt
      have hcnt_eq : ∀ {α : Type} (l : List α) (P : α → Bool), (l.filter P).length = l.countP P := by
        intro α l P; induction l with | nil => rfl | cons a as ihl =>
          simp only [List.filter_cons, List.countP_cons]; cases P a <;> simp [ihl]
      rw [hcnt_eq]
      change ((List.finRange 3).flatMap (fun v0 => (allVecs d).map (fun vt => vecCons v0 vt))).countP
               (fun v => E (cosetEmb (sCons r0 rt) v)) = _
      rw [hcountP_flatMap]
      have hcongr : ∀ v0 ∈ List.finRange 3,
          ((allVecs d).map (fun vt => vecCons v0 vt)).countP (fun v => E (cosetEmb (sCons r0 rt) v)) =
          ((allVecs d).filter (fun vt =>
            E (tCons ⟨r0.val + m * v0.val, coset_lt_3m r0.isLt v0.isLt⟩
                     (cosetEmb rt vt)))).length := by
        intro v0 _
        rw [List.countP_map, hcnt_eq]
        congr 1; funext vt
        exact congrArg E (funext fun ⟨j, hj⟩ => by cases j <;> rfl)
      have hsame : ∀ (l : List F3) (f g : F3 → Nat), (∀ x ∈ l, f x = g x) → natSum l f = natSum l g := by
        intro l f g h; induction l with | nil => rfl | cons a as ihl =>
          simp only [natSum, h a (List.Mem.head _), ihl (fun b hb => h b (List.Mem.tail _ hb))]
      exact hsame (List.finRange 3) _ _ hcongr
    have hstep1 : natSum (List.finRange m) (fun r0 =>
        natSum ((allFinVecs m d).map (sCons r0)) (fun r =>
          ((allVecs (d + 1)).filter (fun v => E (cosetEmb r v))).length)) =
        natSum (List.finRange m) (fun r0 =>
          natSum (List.finRange 3) (fun v0 =>
            (allFinVecs (3 * m) d).countP (fun qt =>
              E (tCons ⟨r0.val + m * v0.val, coset_lt_3m r0.isLt v0.isLt⟩ qt)))) := by
      have hsame : ∀ {α : Type} (l : List α) (f g : α → Nat), (∀ x ∈ l, f x = g x) → natSum l f = natSum l g := by
        intro α l f g h; induction l with | nil => rfl | cons a as ihl =>
          simp only [natSum, h a (List.Mem.head _), ihl (fun b hb => h b (List.Mem.tail _ hb))]
      apply hsame; intro r0 _
      rw [natSum_map]
      rw [hsame (allFinVecs m d) _ _ (fun rt _ => hlen_filter r0 rt)]
      -- Swap natSum over allFinVecs m d and List.finRange 3
      have hswap : ∀ {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat),
          natSum la (fun a => natSum lb (fun b => f a b)) =
          natSum lb (fun b => natSum la (fun a => f a b)) := by
        intro α β la lb f
        induction la with
        | nil =>
          have hz : ∀ l : List β, natSum l (fun _ => 0) = 0 := by
            intro l; induction l with | nil => rfl | cons _ _ ihz => simp [natSum, ihz]
          simp [natSum, hz]
        | cons a as iha => simp only [natSum, iha, ← natSum_add]
      rw [hswap]
      apply hsame; intro v0 _
      exact ih (fun qt => E (tCons ⟨r0.val + m * v0.val, coset_lt_3m r0.isLt v0.isLt⟩ qt))
    rw [hstep1]
    -- Show sum_{r0 < m} sum_{v0 < 3} F(r0 + m*v0) = sum_{q0 < 3m} F(q0)
    have hsplit3m : ∀ (F : Fin (3 * m) → Nat),
        natSum (List.finRange m) (fun r0 => natSum (List.finRange 3) (fun v0 =>
          F ⟨r0.val + m * v0.val, coset_lt_3m r0.isLt v0.isLt⟩)) =
        natSum (List.finRange (3 * m)) F := by
      intro F
      have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
      rw [show natSum (List.finRange m) (fun r0 => natSum (List.finRange 3) (fun v0 =>
            F ⟨r0.val + m * v0.val, coset_lt_3m r0.isLt v0.isLt⟩)) =
          natSum (List.finRange m) (fun r0 =>
            F ⟨r0.val, by have := r0.isLt; omega⟩ +
            F ⟨r0.val + m, by have := r0.isLt; omega⟩ +
            F ⟨r0.val + 2 * m, by have := r0.isLt; omega⟩) by
        have hsame : ∀ (l : List (Fin m)) (f g : Fin m → Nat), (∀ x ∈ l, f x = g x) → natSum l f = natSum l g := by
          intro l f g h; induction l with | nil => rfl | cons a as ihl =>
            simp only [natSum, h a (List.Mem.head _), ihl (fun b hb => h b (List.Mem.tail _ hb))]
        apply hsame; intro r0 _
        rw [hfin3]; simp only [natSum]
        have h0 : (⟨r0.val + m * (0 : F3).val, coset_lt_3m r0.isLt (0 : F3).isLt⟩ : Fin (3 * m)) = ⟨r0.val, by have := r0.isLt; omega⟩ := by apply Fin.ext; simp
        have h1 : (⟨r0.val + m * (1 : F3).val, coset_lt_3m r0.isLt (1 : F3).isLt⟩ : Fin (3 * m)) = ⟨r0.val + m, by have := r0.isLt; omega⟩ := by apply Fin.ext; simp
        have h2 : (⟨r0.val + m * (2 : F3).val, coset_lt_3m r0.isLt (2 : F3).isLt⟩ : Fin (3 * m)) = ⟨r0.val + 2 * m, by have := r0.isLt; omega⟩ := by apply Fin.ext; simp [Nat.mul_comm]
        rw [h0, h1, h2]; omega]
      rw [natSum_add, natSum_add]
      have hnat_fin : ∀ (n : Nat) (G : Fin n → Nat),
          natSum (List.finRange n) G =
          natSum (List.range n) (fun k => if hk : k < n then G ⟨k, hk⟩ else 0) := by
        intro n G
        have hgen : ∀ (l : List Nat) (hl : ∀ x ∈ l, x < n),
            natSum (l.pmap (fun i hi => (⟨i, hi⟩ : Fin n)) hl) G =
            natSum l (fun i => if hi : i < n then G ⟨i, hi⟩ else 0) := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons a as iha =>
            intro hl
            have ha : a < n := hl a (List.Mem.head _)
            simp only [List.pmap, natSum, ha, ↓reduceDIte]
            rw [iha (fun b hb => hl b (List.Mem.tail _ hb))]
        have hfin_eq : List.finRange n =
            (List.range n).pmap (fun i hi => (⟨i, hi⟩ : Fin n)) (fun _ hi => List.mem_range.mp hi) := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2; simp
        rw [hfin_eq]
        exact hgen (List.range n) (fun _ hi => List.mem_range.mp hi)
      rw [hnat_fin (3 * m) F, hnat_fin m, hnat_fin m, hnat_fin m]
      have hrange_add : ∀ (a b : Nat) (G : Nat → Nat),
          natSum (List.range (a + b)) G = natSum (List.range a) G + natSum (List.range b) (fun k => G (a + k)) := by
        intro a b G
        induction b with
        | zero => simp [natSum]
        | succ b ihb =>
          rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, natSum_append, ihb]
          rw [List.range_succ, natSum_append]
          simp [natSum]; omega
      let G3 (k : Nat) : Nat := if hk : k < 3 * m then F ⟨k, hk⟩ else 0
      have h3m_split : natSum (List.range (3 * m)) G3 =
          natSum (List.range m) G3 + natSum (List.range m) (fun k => G3 (m + k)) +
          natSum (List.range m) (fun k => G3 ((m + m) + k)) := by
        rw [show List.range (3 * m) = List.range ((m + m) + m) by congr 1; omega]
        rw [hrange_add (m + m) m G3, hrange_add m m G3]
      change _ = natSum (List.range (3 * m)) G3
      rw [h3m_split]
      have hsame : ∀ (l : List Nat) (f g : Nat → Nat), (∀ x ∈ l, f x = g x) → natSum l f = natSum l g := by
        intro l f g h; induction l with | nil => rfl | cons a as ihl =>
          simp only [natSum, h a (List.Mem.head _), ihl (fun b hb => h b (List.Mem.tail _ hb))]
      have hB1 : natSum (List.range m) (fun k => if hk : k < m then F ⟨k, by omega⟩ else 0) =
          natSum (List.range m) G3 := by
        apply hsame; intro k hk
        have hkm := List.mem_range.mp hk
        have hkm3 : k < 3 * m := by omega
        simp [G3, hkm, hkm3]
      have hB2 : natSum (List.range m) (fun k => if hk : k < m then F ⟨k + m, by omega⟩ else 0) =
          natSum (List.range m) (fun k => G3 (m + k)) := by
        apply hsame; intro k hk
        have hkm := List.mem_range.mp hk
        have hkm3 : m + k < 3 * m := by omega
        simp only [G3, hkm, hkm3, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      have hB3 : natSum (List.range m) (fun k => if hk : k < m then F ⟨k + 2 * m, by omega⟩ else 0) =
          natSum (List.range m) (fun k => G3 ((m + m) + k)) := by
        apply hsame; intro k hk
        have hkm := List.mem_range.mp hk
        have hkm3 : (m + m) + k < 3 * m := by omega
        simp only [G3, hkm, hkm3, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hB1, hB2, hB3]
    rw [hsplit3m (fun q0 => (allFinVecs (3 * m) d).countP (fun qt => E (tCons q0 qt)))]
    have hsame : ∀ (l : List (Fin (3 * m))) (f g : Fin (3 * m) → Nat),
        (∀ x ∈ l, f x = g x) → natSum l f = natSum l g := by
      intro l f g h; induction l with | nil => rfl | cons a as ihl =>
        simp only [natSum, h a (List.Mem.head _), ihl (fun b hb => h b (List.Mem.tail _ hb))]
    apply hsame; intro q0 _
    rw [List.countP_map]; rfl

/-- **Theorem 5 (Universal All-`d`, All-`m` Discrete `d`-Torus Midpoint-Reducible Exponential Volume Decay):**
    For EVERY dimension `d : Nat`, EVERY grid resolution `m > 0`, and EVERY midpoint-reducible
    subset `E ⊆ (Z/(3m)Z)^d`, its total cardinality `|E| = (allFinVecs (3*m) d).countP E` satisfies
    `1000000^(3*d) * |E|^3 ≤ 27 * 918369^(3*d) * (3 * m)^(3*d)`
    (i.e. `|E| / (3*m)^d ≤ 3 * (0.918369)^d`, decaying exponentially to `0` as `d → ∞`). -/
theorem torus_reducible_exp_decay_all_d (d m : Nat) (hm : 0 < m)
    (E : TorusVec d m → Bool) (hRed : TorusReducible hm (fun q => E q = true)) :
    1000000 ^ (3 * d) * ((allFinVecs (3 * m) d).countP E) ^ 3 ≤
      27 * 918369 ^ (3 * d) * (3 * m) ^ (3 * d) := by
  rw [← torusCard_eq_countP_allTorus hm E]
  have hE_le : torusCard E ≤ m ^ d * (3 * capBoundM d) := by
    unfold torusCard
    calc natSum (allFinVecs m d) (fun r => ((allVecs d).filter (fun v => E (cosetEmb r v))).length)
        ≤ natSum (allFinVecs m d) (fun _ => 3 * capBoundM d) :=
          natSum_le_natSum _ _ _ (fun r _ => torus_coset_card_le hm E hRed r)
      _ = (allFinVecs m d).length * (3 * capBoundM d) := natSum_const _ _
      _ = m ^ d * (3 * capBoundM d) := by rw [allFinVecs_length m d]
  have hE3 : (torusCard E) ^ 3 ≤ 27 * m ^ (3 * d) * (capBoundM d) ^ 3 := by
    have h1 := Nat.pow_le_pow_left hE_le 3
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm d 3] at h1
    have h3 : (3 : Nat) ^ 3 = 27 := by decide
    rw [h3] at h1
    calc (torusCard E) ^ 3 ≤ m ^ (3 * d) * (27 * (capBoundM d) ^ 3) := h1
      _ = 27 * m ^ (3 * d) * (capBoundM d) ^ 3 := by grind
  let S := 1000 ^ 2 + 593 * 1000 + 593 ^ 2
  let W := 593 ^ 2 * 1000 ^ 4
  have hWpos : 0 < W ^ d := Nat.pow_pos (by decide)
  have hM := capBoundM_cube_le 593 1000 d (by decide)
  have hbase : (1000000 ^ 3 * S ^ 3) ^ d ≤ (918369 ^ 3 * (27 * W)) ^ d :=
    Nat.pow_le_pow_left eg_torus_base_cert d
  have h3m_pow : (3 * m) ^ (3 * d) = 27 ^ d * m ^ (3 * d) := by
    rw [Nat.mul_pow]
    have h27 : (3 : Nat) ^ (3 * d) = 27 ^ d := by rw [Nat.pow_mul]
    rw [h27]
  have hmul : (1000000 ^ (3 * d) * (torusCard E) ^ 3) * W ^ d ≤
      (27 * 918369 ^ (3 * d) * (3 * m) ^ (3 * d)) * W ^ d := by
    calc (1000000 ^ (3 * d) * (torusCard E) ^ 3) * W ^ d
        ≤ (1000000 ^ (3 * d) * (27 * m ^ (3 * d) * (capBoundM d) ^ 3)) * W ^ d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hE3)
      _ = 27 * m ^ (3 * d) * (1000000 ^ (3 * d) * ((capBoundM d) ^ 3 * W ^ d)) := by grind
      _ ≤ 27 * m ^ (3 * d) * (1000000 ^ (3 * d) * S ^ (3 * d)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM)
      _ = 27 * m ^ (3 * d) * (1000000 ^ 3 * S ^ 3) ^ d := by
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      _ ≤ 27 * m ^ (3 * d) * (918369 ^ 3 * (27 * W)) ^ d :=
          Nat.mul_le_mul_left _ hbase
      _ = (27 * 918369 ^ (3 * d) * (27 ^ d * m ^ (3 * d))) * W ^ d := by
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
          grind
      _ = (27 * 918369 ^ (3 * d) * (3 * m) ^ (3 * d)) * W ^ d := by rw [h3m_pow]
  exact Nat.le_of_mul_le_mul_right hmul hWpos

/-- Concrete low-dimension exact values of `capBoundM d` (`d = 0..4`). -/
theorem capBoundM_small :
    capBoundM 0 = 1 ∧ capBoundM 1 = 1 ∧ capBoundM 2 = 3 ∧ capBoundM 3 = 10 ∧ capBoundM 4 = 15 := by
  decide

end SliceRankTorusDecay
