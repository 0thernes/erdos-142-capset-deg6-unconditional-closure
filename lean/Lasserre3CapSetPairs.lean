import Lasserre3CapSetCert

/-!
# Complete 540-Pair Layered Canonical Verification for the All-`n` Degree-6 Cap-Set SoS Barrier

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
Lean 4.35.0 kernel verification of the exact 7-family integer identity

  `K_fast5 I J = 432 * muByOrbit (classifyFast5 (unionDedup I J))`

across all 540 layered canonical pairs `(I, J)` in `F_3^5` (`|I| ≤ |J| ≤ 3`).
Because every pair of line-free sets of size `≤ 3` in any `F_3^n` (`n : Nat`) embeds
affinely into one of these 540 layered canonical configurations (`Lasserre3CapSetBarrier`),
this finite verification implies exact moment matching for every dimension `n : Nat`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace Lasserre3CapSetPairs

open Lasserre3CapSetCert

def pow3P : Nat → Nat
  | 0 => 1
  | n + 1 => 3 * pow3P n

def f3Add5 (x y : Nat) : Nat :=
  let a0 := (x % 3 + y % 3) % 3; let x1 := x / 3; let y1 := y / 3
  let a1 := (x1 % 3 + y1 % 3) % 3; let x2 := x1 / 3; let y2 := y1 / 3
  let a2 := (x2 % 3 + y2 % 3) % 3; let x3 := x2 / 3; let y3 := y2 / 3
  let a3 := (x3 % 3 + y3 % 3) % 3; let x4 := x3 / 3; let y4 := y3 / 3
  let a4 := (x4 % 3 + y4 % 3) % 3
  a0 + 3 * (a1 + 3 * (a2 + 3 * (a3 + 3 * a4)))

def f3Neg5 (x : Nat) : Nat :=
  let a0 := (3 - x % 3) % 3; let x1 := x / 3
  let a1 := (3 - x1 % 3) % 3; let x2 := x1 / 3
  let a2 := (3 - x2 % 3) % 3; let x3 := x2 / 3
  let a3 := (3 - x3 % 3) % 3; let x4 := x3 / 3
  let a4 := (3 - x4 % 3) % 3
  a0 + 3 * (a1 + 3 * (a2 + 3 * (a3 + 3 * a4)))

def f3Sub5 (x y : Nat) : Nat := f3Add5 x (f3Neg5 y)
def f3Third5 (x y : Nat) : Nat := f3Neg5 (f3Add5 x y)

def insertSortedP (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSortedP x ys

def unionDedupP (I J : List Nat) : List Nat :=
  (I ++ J).foldr insertSortedP []

def packWt (wt : Nat) : Nat :=
  1 + (if wt == 4 then 1000 else 0) + (if wt == 5 then 1000000 else 0)

def kerFastTail : List Nat → Nat → Nat → Nat → Nat
  | [], sMod, accVec, wt => if sMod == 0 && accVec == 0 then packWt wt else 0
  | [u], sMod, accVec, wt =>
    if sMod == 0 then (if accVec == 0 then packWt wt else 0)
    else if sMod == 1 then (if accVec == u then packWt (wt + 1) else 0)
    else (if f3Add5 accVec u == 0 then packWt (wt + 1) else 0)
  | u :: us, sMod, accVec, wt =>
    kerFastTail us sMod accVec wt +
    kerFastTail us ((sMod + 1) % 3) (f3Add5 accVec u) (wt + 1) +
    kerFastTail us ((sMod + 2) % 3) (f3Add5 accVec (f3Neg5 u)) (wt + 1)

def kerFast : List Nat → Nat
  | [] => 1
  | u :: us => kerFast us + 2 * kerFastTail us 1 u 1

def hasLine5Aux : List Nat → Bool
  | [] => false
  | a :: rest => rest.any (fun b => rest.any (fun c => b < c && f3Third5 a b == c)) || hasLine5Aux rest

def hasLine5 (U : List Nat) : Bool := hasLine5Aux U

def classifyFast5 (U : List Nat) : Nat :=
  let k := U.length
  if hasLine5 U then 17
  else if k ≤ 2 then k
  else if k == 3 then 3
  else if k ≤ 6 then
    let pk := kerFast U
    let tot := pk % 1000
    let w4 := (pk / 1000) % 1000
    let w5 := pk / 1000000
    if k == 4 then (if w4 > 0 then 4 else 5)
    else if k == 5 then (if w4 > 0 then 7 else if tot > 1 then 6 else 8)
    else
      if tot ≥ 9 then (if w4 == 4 then 9 else 10)
      else if tot == 1 then 16
      else if w4 > 0 then 12
      else if w5 > 0 then 13
      else 14
  else 17

def ptOrbF32P : Nat → Nat
  | 0 | 1 | 3 => 3
  | 2 | 6 | 8 => 4
  | 4 | 5 | 7 => 5
  | _ => 6

def dirOrbF32P : Nat → Nat
  | 1 | 2 | 3 | 5 | 6 | 7 => 1
  | 4 | 8 => 2
  | _ => 3

def sort3P (a b c : Nat) : Nat × Nat × Nat :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  if c ≤ x then (c, x, y)
  else if c ≤ y then (x, c, y)
  else (x, y, c)

def sumListP {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumListP xs f

def ptsOfRow5 : List Nat → List (Nat × Nat)
  | [a] => [(a, 0)]
  | [a, b] => [(a, 1), (b, 1), (f3Third5 a b, 2)]
  | [a, b, c] =>
    let u := f3Sub5 b a; let v := f3Sub5 c a
    let u2 := f3Neg5 u; let v2 := f3Neg5 v
    let au2 := f3Add5 a u2; let av2 := f3Add5 a v2
    [(a, 0), (b, 1), (au2, 2), (c, 3), (f3Add5 c u, 4), (f3Add5 c u2, 5),
     (av2, 6), (f3Add5 av2 u, 7), (f3Add5 av2 u2, 8)]
  | _ => []

def dirsOfRow5 : List Nat → List (Nat × Nat)
  | [a, b] => let u := f3Sub5 b a; [(u, 1), (f3Neg5 u, 2)]
  | [a, b, c] =>
    let u := f3Sub5 b a; let v := f3Sub5 c a
    let u2 := f3Neg5 u; let v2 := f3Neg5 v
    [(u, 1), (u2, 2), (v, 3), (f3Add5 u v, 4), (f3Add5 u2 v, 5),
     (v2, 6), (f3Add5 u v2, 7), (f3Add5 u2 v2, 8)]
  | _ => []

def ptIdxOf (k sz : Nat) : Nat :=
  if sz == 1 then 0 else if sz == 2 then k else ptOrbF32P k

def dirIdxOf (k sz : Nat) : Nat :=
  if sz == 2 then 0 else dirOrbF32P k

def opIdxOf (ku kw sz : Nat) : Nat :=
  if sz == 2 then
    if ku == 1 && kw == 1 then 0 else if ku == 1 && kw == 2 then 1 else 2
  else 3 + opOrbit ku kw

def idxRL5 (I : List Nat) (a b : Nat) : Nat :=
  match I with
  | [x, y] =>
    let t := f3Third5 a b
    if (x == a && y == b) || (x == b && y == a) then 0
    else if (x == a && y == t) || (x == t && y == a) then 1
    else if (x == b && y == t) || (x == t && y == b) then 2
    else 3
  | _ => 3

def K_fast5 (I J : List Nat) : Int :=
  let szI := I.length; let szJ := J.length
  let pJ := ptsOfRow5 J
  let dJ := dirsOfRow5 J
  let tGlob := 432 * M_Glob szI szJ
  let commonPts : List (Nat × Nat × Nat) :=
    match I with
    | [0, 1, 3] => pJ.foldr (fun (y, kj) acc => if y < 9 then (y, y, kj) :: acc else acc) []
    | [0, 1] => pJ.foldr (fun (y, kj) acc => if y < 3 then (y, if y == 2 then 2 else 1, kj) :: acc else acc) []
    | [0] => pJ.foldr (fun (y, kj) acc => if y == 0 then (0, 0, kj) :: acc else acc) []
    | _ => []
  let tPt := 432 * sumListP commonPts (fun (_, ki, kj) => M_Pt (ptIdxOf ki szI) (ptIdxOf kj szJ))
  let commonDirs : List (Nat × Nat × Nat) :=
    match I with
    | [0, 1, 3] => dJ.foldr (fun (y, kj) acc => if y < 9 then (y, y, kj) :: acc else acc) []
    | [0, 1] => dJ.foldr (fun (y, kj) acc => if y == 1 || y == 2 then (y, y, kj) :: acc else acc) []
    | _ => []
  let tDir := 216 * sumListP commonDirs (fun (_, ki, kj) => M_Dir (dirIdxOf ki szI) (dirIdxOf kj szJ))
  let tOp : Int := if szI ≤ 1 || szJ ≤ 1 then 0 else
    432 * sumListP commonPts (fun (xu, kiu, kju) => sumListP commonPts (fun (xw, kiw, kjw) =>
      if xu = xw then 0 else M_Op (opIdxOf kiu kiw szI) (opIdxOf kju kjw szJ)))
  let tFl : Int := if szI == 3 && szJ == 3 && commonDirs.length == 8 then
    216 * sumListP commonDirs (fun (_, kiu, kju) =>
      M_Fl (if kiu == 4 || kiu == 8 then 1 else 0) (if kju == 4 || kju == 8 then 1 else 0))
    else 0
  let tRL : Int := if szI == 2 && szJ == 2 && commonPts.length == 3 then
    72 * sumListP commonPts (fun (xa, _, _) => sumListP commonPts (fun (xb, _, _) =>
      if xa = xb then 0 else M_RL (idxRL5 I xa xb) (idxRL5 J xa xb)))
    else 0
  let tRP : Int := match I, J with
    | [0, 1, 3], [j0, j1, j2] =>
      if j0 < 9 && j1 < 9 && j2 < 9 then
        let (s0, s1, s2) := sort3P j0 j1 j2
        432 * M_RP 0 (triF32Idx s0 s1 s2)
      else 0
    | _, _ => 0
  tGlob + tPt + tDir + tOp + tFl + tRL + tRP

def checkOneFast5 (I J : List Nat) : Bool :=
  decide (K_fast5 I J = 432 * muByOrbit (classifyFast5 (unionDedupP I J)))

def isValidRow5 (S : List Nat) : Bool :=
  S.length ≤ 3 && !hasLine5 S &&
  match S with
  | [] | [_] => true
  | [a, b] => a != b
  | [a, b, c] => a != b && a != c && b != c
  | _ => false

/-- Exact characterization of layered canonical `J` tuples in `F_3^5`. -/
def isLayeredJ5 : Nat → Nat → List Nat → Bool
  | _, _, [] => true
  | r, lo, x :: xs =>
    if lo ≤ x && x < pow3P r then isLayeredJ5 r (x + 1) xs
    else if r < 5 && x == pow3P r then isLayeredJ5 (r + 1) (x + 1) xs
    else false

def checkRangeAux (lo hi : Nat) (f : Nat → Bool) : Bool :=
  checkAll1 (hi - lo) (fun t => f (lo + t))

theorem checkRangeAux_spec {lo hi : Nat} {f : Nat → Bool}
    (h : checkRangeAux lo hi f = true) : ∀ x, lo ≤ x → x < hi → f x = true := by
  intro x hlo hhi
  have ht : x - lo < hi - lo := by omega
  have h1 := checkAll1_spec h (x - lo) ht
  have heq : lo + (x - lo) = x := by omega
  rw [heq] at h1
  exact h1

def checkLayeredRecFast (I : List Nat) (r : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, cur => if isValidRow5 cur then checkOneFast5 I cur else true
  | k + 1, lo, cur =>
    checkRangeAux lo (pow3P r) (fun x =>
      if cur.contains x then true
      else checkLayeredRecFast I r k (x + 1) (cur ++ [x])) &&
    (if r < 5 then
      let nxt := pow3P r
      checkLayeredRecFast I (r + 1) k (nxt + 1) (cur ++ [nxt])
    else true)

theorem nodup_of_isValidRow5 {S : List Nat} (h : isValidRow5 S = true) : S.Nodup := by
  unfold isValidRow5 at h
  match S with
  | [] => exact List.nodup_nil
  | [_] => simp
  | [a, b] =>
    simp only [List.length_cons, List.length_nil, Bool.and_eq_true, bne_iff_ne] at h
    simp [h.2]
  | [a, b, c] =>
    simp only [List.length_cons, List.length_nil, Bool.and_eq_true, bne_iff_ne] at h
    simp [h.2.1.1, h.2.1.2, h.2.2]
  | _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_cons, Bool.and_false] at h
    cases h

private theorem contains_false_of_nodup_append {cur rest : List Nat} {x : Nat}
    (hnd : (cur ++ x :: rest).Nodup) : cur.contains x = false := by
  rw [List.nodup_append] at hnd
  cases h : cur.contains x with
  | false => rfl
  | true =>
    have hmem : x ∈ cur := List.contains_iff_mem.mp h
    exact absurd rfl (hnd.2.2 x hmem x (by simp))

theorem checkLayeredRecFast_spec (I : List Nat) :
    ∀ k r lo cur,
      checkLayeredRecFast I r k lo cur = true →
      ∀ rest : List Nat,
        rest.length = k →
        isLayeredJ5 r lo rest = true →
        isValidRow5 (cur ++ rest) = true →
        checkOneFast5 I (cur ++ rest) = true := by
  intro k
  induction k with
  | zero =>
    intro r lo cur hchk rest hlen _ hval
    cases rest with
    | nil =>
      simp only [List.append_nil] at hval ⊢
      unfold checkLayeredRecFast at hchk
      rw [hval] at hchk
      exact hchk
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro r lo cur hchk rest hlen hlay hval
    cases rest with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      unfold checkLayeredRecFast at hchk
      rw [Bool.and_eq_true] at hchk
      unfold isLayeredJ5 at hlay
      have hnd : (cur ++ x :: xs).Nodup := nodup_of_isValidRow5 hval
      have hx_not : cur.contains x = false := contains_false_of_nodup_append hnd
      have happ : cur ++ x :: xs = (cur ++ [x]) ++ xs := by simp [List.append_assoc]
      rw [happ] at hval ⊢
      by_cases h1 : (lo ≤ x && x < pow3P r) = true
      · rw [ite_eq_left h1] at hlay
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
        have hstep := checkRangeAux_spec hchk.1 x h1.1 h1.2
        rw [hx_not] at hstep
        simp only [Bool.false_eq_true, ite_false] at hstep
        exact ih r (x + 1) (cur ++ [x]) hstep xs hlen hlay hval
      · rw [ite_eq_right h1] at hlay
        by_cases h2 : (r < 5 && x == pow3P r) = true
        · rw [ite_eq_left h2] at hlay
          rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
          have hstep := hchk.2
          rw [ite_eq_left h2.1] at hstep
          rw [← h2.2] at hstep
          exact ih (r + 1) (x + 1) (cur ++ [x]) hstep xs hlen hlay hval
        · rw [ite_eq_right h2] at hlay
          cases hlay

theorem chk_part0 :
    (checkOneFast5 [] [] && checkOneFast5 [] [0] && checkOneFast5 [] [0, 1] && checkOneFast5 [] [0, 1, 3] &&
     checkLayeredRecFast [0] 0 1 0 [] && checkLayeredRecFast [0] 0 2 0 [] && checkLayeredRecFast [0] 0 3 0 [] &&
     checkLayeredRecFast [0, 1] 1 2 0 [] && checkLayeredRecFast [0, 1] 1 3 0 []) = true := by decide

theorem chk_tri_0 : checkLayeredRecFast [0, 1, 3] 2 2 1 [0] = true := by decide
theorem chk_tri_1 : checkLayeredRecFast [0, 1, 3] 2 2 2 [1] = true := by decide
theorem chk_tri_2 : checkLayeredRecFast [0, 1, 3] 2 2 3 [2] = true := by decide
theorem chk_tri_3 : checkLayeredRecFast [0, 1, 3] 2 2 4 [3] = true := by decide
theorem chk_tri_4 : checkLayeredRecFast [0, 1, 3] 2 2 5 [4] = true := by decide
theorem chk_tri_5 : checkLayeredRecFast [0, 1, 3] 2 2 6 [5] = true := by decide
theorem chk_tri_6 : checkLayeredRecFast [0, 1, 3] 2 2 7 [6] = true := by decide
theorem chk_tri_7 : checkLayeredRecFast [0, 1, 3] 2 2 8 [7] = true := by decide
theorem chk_tri_8 : checkLayeredRecFast [0, 1, 3] 2 2 9 [8] = true := by decide
theorem chk_tri_9_a : checkRangeAux 10 14 (fun y => checkLayeredRecFast [0, 1, 3] 3 1 (y + 1) [9, y]) = true := by decide
theorem chk_tri_9_b : checkRangeAux 14 19 (fun y => checkLayeredRecFast [0, 1, 3] 3 1 (y + 1) [9, y]) = true := by decide
theorem chk_tri_9_c : checkRangeAux 19 27 (fun y => checkLayeredRecFast [0, 1, 3] 3 1 (y + 1) [9, y]) = true := by decide
theorem chk_tri_9_27 : checkLayeredRecFast [0, 1, 3] 4 1 28 [9, 27] = true := by decide

theorem chk_tri_all : checkLayeredRecFast [0, 1, 3] 2 3 0 [] = true := by
  unfold checkLayeredRecFast
  rw [Bool.and_eq_true]
  constructor
  · -- Range 0..8
    unfold checkRangeAux
    have h0 : ∀ x, x < 9 → checkLayeredRecFast [0, 1, 3] 2 2 (x + 1) [x] = true := by
      intro x hx
      match x with
      | 0 => exact chk_tri_0
      | 1 => exact chk_tri_1
      | 2 => exact chk_tri_2
      | 3 => exact chk_tri_3
      | 4 => exact chk_tri_4
      | 5 => exact chk_tri_5
      | 6 => exact chk_tri_6
      | 7 => exact chk_tri_7
      | 8 => exact chk_tri_8
    have hall : ∀ d, d ≤ 9 → checkAll1 d (fun t =>
        if ([] : List Nat).contains (0 + t) then true else checkLayeredRecFast [0, 1, 3] 2 2 (0 + t + 1) ([] ++ [0 + t])) = true := by
      intro d hd
      induction d with
      | zero => rfl
      | succ m ih =>
        unfold checkAll1
        rw [Bool.and_eq_true]
        refine ⟨?_, ih (by omega)⟩
        simpa using h0 m (by omega)
    exact hall 9 (Nat.le_refl 9)
  · -- Branch x = 9 (r = 3, lo = 10, cur = [9])
    have h9 : checkLayeredRecFast [0, 1, 3] 3 2 10 [9] = true := by
      unfold checkLayeredRecFast
      rw [Bool.and_eq_true]
      constructor
      · unfold checkRangeAux
        have hall : ∀ d, d ≤ 17 → checkAll1 d (fun t =>
            if ([9] : List Nat).contains (10 + t) then true
            else checkLayeredRecFast [0, 1, 3] 3 1 (10 + t + 1) ([9] ++ [10 + t])) = true := by
          intro d hd
          induction d with
          | zero => rfl
          | succ m ih =>
            unfold checkAll1
            rw [Bool.and_eq_true]
            refine ⟨?_, ih (by omega)⟩
            dsimp only
            have hne : ([9] : List Nat).contains (10 + m) = false := by
              rw [List.contains_eq_mem]; simp only [List.mem_singleton]; exact decide_eq_false (by omega)
            rw [hne]; simp only [Bool.false_eq_true, ite_false, List.cons_append, List.nil_append]
            by_cases h1 : 10 + m < 14
            · exact checkRangeAux_spec chk_tri_9_a (10 + m) (by omega) h1
            · by_cases h2 : 10 + m < 19
              · exact checkRangeAux_spec chk_tri_9_b (10 + m) (by omega) h2
              · exact checkRangeAux_spec chk_tri_9_c (10 + m) (by omega) (by omega)
        exact hall 17 (Nat.le_refl 17)
      · exact chk_tri_9_27
    exact h9

/-- **MASTER 540-PAIR COMPLETENESS THEOREM**:
    Every layered canonical pair `(I, J)` in `F_3^5` satisfies the exact 7-family integer identity
    `K_fast5 I J = 432 * muByOrbit (classifyFast5 (unionDedupP I J))`! -/
theorem all540_fast_spec (I J : List Nat)
    (hIJ : (I = [] ∧ (J = [] ∨ J = [0] ∨ J = [0, 1] ∨ J = [0, 1, 3])) ∨
           (I = [0] ∧ isValidRow5 J = true ∧ (J.length = 1 ∨ J.length = 2 ∨ J.length = 3) ∧ isLayeredJ5 0 0 J = true) ∨
           (I = [0, 1] ∧ isValidRow5 J = true ∧ (J.length = 2 ∨ J.length = 3) ∧ isLayeredJ5 1 0 J = true) ∨
           (I = [0, 1, 3] ∧ isValidRow5 J = true ∧ J.length = 3 ∧ isLayeredJ5 2 0 J = true)) :
    K_fast5 I J = 432 * muByOrbit (classifyFast5 (unionDedupP I J)) := by
  have hp := chk_part0
  simp only [Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h03⟩, h11⟩, h12⟩, h13⟩, h22⟩, h23⟩
  apply of_decide_eq_true
  change checkOneFast5 I J = true
  rcases hIJ with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, hv, hlen, hlay⟩ | ⟨rfl, hv, hlen, hlay⟩ | ⟨rfl, hv, hlen, hlay⟩
  · exact h00
  · exact h01
  · exact h02
  · exact h03
  · rcases hlen with h1 | h2 | h3
    · exact checkLayeredRecFast_spec [0] 1 0 0 [] h11 J h1 hlay hv
    · exact checkLayeredRecFast_spec [0] 2 0 0 [] h12 J h2 hlay hv
    · exact checkLayeredRecFast_spec [0] 3 0 0 [] h13 J h3 hlay hv
  · rcases hlen with h2 | h3
    · exact checkLayeredRecFast_spec [0, 1] 2 1 0 [] h22 J h2 hlay hv
    · exact checkLayeredRecFast_spec [0, 1] 3 1 0 [] h23 J h3 hlay hv
  · exact checkLayeredRecFast_spec [0, 1, 3] 3 2 0 [] chk_tri_all J hlen hlay hv

end Lasserre3CapSetPairs
