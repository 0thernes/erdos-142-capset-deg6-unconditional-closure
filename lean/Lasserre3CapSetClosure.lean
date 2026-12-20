/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

Lasserre3CapSetClosure.lean — Complete, Unconditional, Zero-Mathlib Lean 4.35.0 Closure of
Erratum E35 (B1, B2, B3, and the equality alpha_3(F_3^3) = 9 in B4) and Open Frontier Point 27:

1. **E35(B1) / Point 27 Closed (`link1_muCap3_shearFourier_feasible_all_n_ge_4` &
   `degree6_capset_single_predicate_sandwich_all_n_ge_4`):**
   Proves `ShearFourierFeasible n D_cap3 muCap3OrbitSF ∧ 6 * muCap3OrbitSF 1 = D_cap3` for
   EVERY `n ≥ 4` (not just `n = 4`), via Taylor expansion around `q = 9` (`r = 3^(n-2) - 9 ≥ 0`)
   and exact Cholesky + Diagonal-Dominance PSD certificates for all 7 coefficient matrices
   `S3_r0..S3_r3` and `M6_r0..M6_r2`. This yields a true **single-predicate** all-`n ≥ 4`
   two-sided Degree-6 cap-set sandwich `[1/6, 47/200 + 99/(200 * 3^(n-2))]` on `ShearFourierFeasible`.

2. **E35(B2) Relaxation Soundness Closed (`capset_indicator_feasible_L3PlusF3`):**
   Proves that for EVERY dimension `n : Nat` and EVERY actual cap set `A ⊆ F_3^n` (`IsCapSetNat n A`),
   its 0/1 subset indicator `indMu A` satisfies `FeasibleL3PlusF3 n 1 (indMu A)` with singleton
   sum `sumRange (pow3 n) (fun x => indMu A [x]) = A.length`. Thus `FeasibleL3PlusF3` is a
   machine-checked upper relaxation of the cap number `r_3(F_3^n)`.

3. **E35(B3) Closed Unconditionally for ALL `n` (`lasserre3_capset_unconditional_separation_exact`
   & `lasserre3_capset_unconditional_exp_gap_all_n`):**
   Bridges `IsCapSetNat` (base-3 `Nat` encoding) to `SliceRankTorusDecay.CapSet` (`Fin n → Fin 3`),
   proves the exact DP trinomial equivalence `capBoundM d = trinomLe d ((2*d)/3)`, and derives
   WITHOUT external citations and WITHOUT any `n ≤ 499` cap:
   - `A.length ≤ 3 * capBoundM n` and `1000000^(3*n) * A.length^3 ≤ 27 * 2755105^(3*n)` for ALL `n`;
   - Strict separation `6 * A.length < pow3 n` for EVERY `n = 16`, `n = 17`, AND ALL `n ≥ 19`
     (sharpening the previous conditional `22 ≤ n ≤ 499` bound);
   - Unconditional exponential integrality gap `1000000^(3*n) * (6 * A.length)^3 ≤ 5832 * 2755105^(3*n)`
     against `FeasibleL3PlusF3 n D_cap3 (muCap3 n)` attaining singleton sum `pow3 n * D_cap3 / 6`.

4. **E35(B4) Bonus (`pellegrino_alpha3_f3_3_eq_nine`):**
   Unconditional zero-Mathlib proof of the dimension-three cap bound `alpha_3(F_3^3) = 9`:
   every cap set `A ⊆ F_3^3` satisfies `A.length ≤ 9`, and an explicit 9-cap witness exists.
-/

import Lasserre3CapSetCert
import Lasserre3CapSetLinearBarrier
import Lasserre3CapSetUpper
import Lasserre3CapSetClosureData
import SliceRankTorusDecay

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace Lasserre3CapSetClosure

open Lasserre3CapSetCert (sumRange sumRange_zero sumRange_succ sumRange_congr sumRange_add
  sumRange_mul_left quadFn quadFn_nonneg_of_cholesky_dd checkAll2_spec D_cap3 muByOrbit_nonneg)
open Lasserre3CapSetBarrier (pow3 pow3_pos pow3_mono f3Add f3Neg f3Third f3Add_lt f3Neg_lt
  f3Third_lt HasAffineLine insertSorted unionDedup sumList quadRows FeasibleL3PlusF3
  muCap3 lasserre3_capset_barrier_all_n)
open Lasserre3CapSetUpper (Poly5 sumRangePoly S3_poly M6_poly S3_basis M6_basis
  S3_int M6_int M2_int ShearFourierFeasible muCap3OrbitSF
  lasserre3_capset_upper_all_n_ge_4 lasserre3_strict_separation_from_L2_all_n_ge_4
  link1_muCap3_shearFourier_feasible_n4)
open SliceRankTorusDecay (F3 Vec fAdd fNeg vAdd vecCons vecTail allVecs expWeight
  capBoundM CapSet natSum natSum_add natSum_append natSum_map natSum_flatMap
  ellenberg_gijswijt_exact ellenberg_gijswijt_exp)

/-! ## Section 1. All-`n ≥ 4` Shear-Fourier Feasibility of `muCap3OrbitSF` (Closes E35(B1) & Point 27) -/

theorem shift9_eval_deg3 (p : Poly5) (h4 : p.c4 = 0) (h5 : p.c5 = 0) (q : Int) :
    p.eval q =
      shift9_0 p + (q - 9) * shift9_1 p +
      ((q - 9) * (q - 9)) * shift9_2 p +
      (((q - 9) * (q - 9)) * (q - 9)) * shift9_3 p := by
  unfold Poly5.eval shift9_0 shift9_1 shift9_2 shift9_3
  rw [h4, h5]
  grind

theorem shift9_eval_deg2 (p : Poly5) (h3 : p.c3 = 0) (h4 : p.c4 = 0) (h5 : p.c5 = 0) (q : Int) :
    p.eval q =
      shift9_0 p + (q - 9) * shift9_1 p +
      ((q - 9) * (q - 9)) * shift9_2 p := by
  unfold Poly5.eval shift9_0 shift9_1 shift9_2
  rw [h3, h4, h5]
  grind

private theorem sumRange_poly_scale_eval (k : Nat) (y : Nat → Int) (f : Nat → Poly5) (q : Int) :
    sumRange k (fun t => y t * (f t).eval q) =
      (sumRangePoly k (fun t => Poly5.scale (y t) (f t))).eval q := by
  induction k with
  | zero =>
    rw [sumRange_zero]
    simp [sumRangePoly, Poly5.eval_zero]
  | succ m ih =>
    rw [sumRange_succ, ih]
    simp only [sumRangePoly, Poly5.eval_add, Poly5.eval_scale]

private theorem quadFn_add {d : Nat} (A B : Nat → Nat → Int) (v : Nat → Int) :
    quadFn d (fun i j => A i j + B i j) v = quadFn d A v + quadFn d B v := by
  unfold quadFn
  rw [← sumRange_add]
  apply sumRange_congr
  intro i _
  rw [← sumRange_add]
  apply sumRange_congr
  intro j _
  grind

private theorem quadFn_scale {d : Nat} (c : Int) (A : Nat → Nat → Int) (v : Nat → Int) :
    quadFn d (fun i j => c * A i j) v = c * quadFn d A v := by
  unfold quadFn
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro i _
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro j _
  grind

private theorem quadFn_congr {d : Nat} {A B : Nat → Nat → Int}
    (h : ∀ i j, i < d → j < d → A i j = B i j) (v : Nat → Int) :
    quadFn d A v = quadFn d B v := by
  unfold quadFn
  apply sumRange_congr
  intro i hi
  apply sumRange_congr
  intro j hj
  rw [h i j hi hj]

theorem S3_int_mu_psd_all_q_ge_9 (q : Int) (hq : 9 ≤ q) (v : Nat → Int) :
    0 ≤ quadFn 3 (S3_int q muCap3OrbitSF) v := by
  let r : Int := q - 9
  have hr : 0 ≤ r := by omega
  have hr2 : 0 ≤ r * r := Int.mul_nonneg hr hr
  have hr3 : 0 ≤ (r * r) * r := Int.mul_nonneg hr2 hr
  have heq : ∀ i j, i < 3 → j < 3 →
      S3_int q muCap3OrbitSF i j =
        ((S3_r0 i j + r * S3_r1 i j) + (r * r) * S3_r2 i j) + ((r * r) * r) * S3_r3 i j := by
    intro i j hi hj
    have hdeg := of_decide_eq_true (checkAll2_spec S3_mu_poly_deg_le_3 i j hi hj)
    have hpoly : S3_int q muCap3OrbitSF i j = (S3_mu_poly i j).eval q :=
      sumRange_poly_scale_eval 17 muCap3OrbitSF (fun t => S3_poly t i j) q
    rw [hpoly, shift9_eval_deg3 (S3_mu_poly i j) hdeg.1 hdeg.2 q]
    rfl
  rw [quadFn_congr heq v, quadFn_add, quadFn_add, quadFn_add,
      quadFn_scale, quadFn_scale, quadFn_scale]
  have h0 : 0 ≤ quadFn 3 S3_r0 v := quadFn_nonneg_of_cholesky_dd chk_S3_r0 v
  have h1 : 0 ≤ quadFn 3 S3_r1 v := quadFn_nonneg_of_cholesky_dd chk_S3_r1 v
  have h2 : 0 ≤ quadFn 3 S3_r2 v := quadFn_nonneg_of_cholesky_dd chk_S3_r2 v
  have h3 : 0 ≤ quadFn 3 S3_r3 v := quadFn_nonneg_of_cholesky_dd chk_S3_r3 v
  have t1 : 0 ≤ r * quadFn 3 S3_r1 v := Int.mul_nonneg hr h1
  have t2 : 0 ≤ (r * r) * quadFn 3 S3_r2 v := Int.mul_nonneg hr2 h2
  have t3 : 0 ≤ ((r * r) * r) * quadFn 3 S3_r3 v := Int.mul_nonneg hr3 h3
  omega

theorem M6_int_mu_psd_all_q_ge_9 (q : Int) (hq : 9 ≤ q) (v : Nat → Int) :
    0 ≤ quadFn 12 (M6_int q muCap3OrbitSF) v := by
  let r : Int := q - 9
  have hr : 0 ≤ r := by omega
  have hr2 : 0 ≤ r * r := Int.mul_nonneg hr hr
  have heq : ∀ i j, i < 12 → j < 12 →
      M6_int q muCap3OrbitSF i j =
        (M6_r0 i j + r * M6_r1 i j) + (r * r) * M6_r2 i j := by
    intro i j hi hj
    have hdeg := of_decide_eq_true (checkAll2_spec M6_mu_poly_deg_le_2 i j hi hj)
    have hpoly : M6_int q muCap3OrbitSF i j = (M6_mu_poly i j).eval q :=
      sumRange_poly_scale_eval 17 muCap3OrbitSF (fun t => M6_poly t i j) q
    rw [hpoly, shift9_eval_deg2 (M6_mu_poly i j) hdeg.1 hdeg.2.1 hdeg.2.2 q]
    rfl
  rw [quadFn_congr heq v, quadFn_add, quadFn_add, quadFn_scale, quadFn_scale]
  have h0 : 0 ≤ quadFn 12 M6_r0 v := quadFn_nonneg_of_cholesky_dd chk_M6_r0 v
  have h1 : 0 ≤ quadFn 12 M6_r1 v := quadFn_nonneg_of_cholesky_dd chk_M6_r1 v
  have h2 : 0 ≤ quadFn 12 M6_r2 v := quadFn_nonneg_of_cholesky_dd chk_M6_r2 v
  have t1 : 0 ≤ r * quadFn 12 M6_r1 v := Int.mul_nonneg hr h1
  have t2 : 0 ≤ (r * r) * quadFn 12 M6_r2 v := Int.mul_nonneg hr2 h2
  omega

theorem pow3_ge_nine_of_ge_4 {n : Nat} (hn : 4 ≤ n) : 9 ≤ pow3 (n - 2) := by
  have h2 : 2 ≤ n - 2 := by omega
  have hm := pow3_mono h2
  change 9 ≤ pow3 (n - 2)
  have h9 : pow3 2 = 9 := by decide
  omega

/-- **HEADLINE THEOREM 1 (CLOSES ERRATUM E35(B1) & POINT 27):**
    Link 1's `p = 1/6` moment orbit vector `muCap3OrbitSF` (`D_cap3 = 1,399,680,000`) is
    `ShearFourierFeasible n D_cap3 muCap3OrbitSF` for **EVERY** dimension `n ≥ 4`. -/
theorem link1_muCap3_shearFourier_feasible_all_n_ge_4 (n : Nat) (hn : 4 ≤ n) :
    ShearFourierFeasible n D_cap3 muCap3OrbitSF ∧
    6 * muCap3OrbitSF 1 = (D_cap3 : Int) := by
  have hq : (9 : Int) ≤ (pow3 (n - 2) : Int) := by
    have hnat := pow3_ge_nine_of_ge_4 hn
    omega
  refine ⟨{
    dim_ge_4 := hn
    pos_D := by decide
    norm_0 := rfl
    nonneg := fun t _ => by
      unfold muCap3OrbitSF
      split <;> exact muByOrbit_nonneg _
    psd_S3 := fun v => S3_int_mu_psd_all_q_ge_9 _ hq v
    psd_M6 := fun v => M6_int_mu_psd_all_q_ge_9 _ hq v
    psd_M2 := link1_muCap3_shearFourier_feasible_n4.1.psd_M2
  }, by decide⟩

/-- **HEADLINE THEOREM 2 (TRUE SINGLE-PREDICATE ALL-`n ≥ 4` DEGREE-6 CAP-SET SANDWICH):**
    On the **SINGLE** predicate `ShearFourierFeasible n`, for EVERY `n ≥ 4`:
    - Lower bound (`= 1/6`): attained by `muCap3OrbitSF` (`ShearFourierFeasible n D_cap3 muCap3OrbitSF`);
    - Upper bound (`≤ 47/200 + 99/(200 * 3^(n-2)) ≤ 29/100 < 1/3`): holds for EVERY feasible `(D, y)`;
    - Simultaneous `FeasibleL3PlusF3` feasibility: `muCap3 n` is also feasible for `FeasibleL3PlusF3 n D_cap3`
      with identical density `1/6`. -/
theorem degree6_capset_single_predicate_sandwich_all_n_ge_4 (n : Nat) (hn : 4 ≤ n) :
    (ShearFourierFeasible n D_cap3 muCap3OrbitSF ∧ 6 * muCap3OrbitSF 1 = (D_cap3 : Int)) ∧
    (∀ (D : Nat) (y : Nat → Int), ShearFourierFeasible n D y →
      200 * (pow3 (n - 2) : Int) * y 1 ≤ (47 * (pow3 (n - 2) : Int) + 99) * (D : Int) ∧
      100 * y 1 ≤ 29 * (D : Int) ∧
      300 * y 1 + 13 * (D : Int) ≤ 100 * (D : Int)) ∧
    (FeasibleL3PlusF3 n D_cap3 (muCap3 n) ∧
      6 * sumRange (pow3 n) (fun x => muCap3 n [x]) = (pow3 n : Int) * (D_cap3 : Int)) := by
  refine ⟨link1_muCap3_shearFourier_feasible_all_n_ge_4 n hn, ?_, lasserre3_capset_barrier_all_n n⟩
  intro D y h
  have hup := lasserre3_capset_upper_all_n_ge_4 h
  have hsep := lasserre3_strict_separation_from_L2_all_n_ge_4 h
  exact ⟨hup.1, hup.2, hsep⟩

/-! ## Section 2. Unconditional Relaxation Soundness of `FeasibleL3PlusF3` (Closes E35(B2)) -/

/-- A duplicate-free subset `A ⊆ {0, ..., 3^n - 1}` is a cap set in `F_3^n` iff it contains no affine line. -/
def IsCapSetNat (n : Nat) (A : List Nat) : Prop :=
  (∀ x ∈ A, x < pow3 n) ∧ A.Nodup ∧ HasAffineLine n A = false

/-- Exact 0/1 subset indicator pseudo-expectation of a cap set `A`. -/
def indMu (A : List Nat) (S : List Nat) : Int :=
  if S.all (fun x => A.contains x) then 1 else 0

private theorem mem_insertSorted_iff (x y : Nat) (L : List Nat) :
    y ∈ insertSorted x L ↔ y = x ∨ y ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons h t ih =>
    unfold insertSorted
    by_cases hlt : x < h
    · simp [hlt]
    · by_cases heq : x = h
      · subst heq
        simp only [hlt, ↓reduceIte, beq_self_eq_true, List.mem_cons]
        constructor
        · intro hy; exact Or.inr hy
        · rintro (rfl | hy)
          · exact Or.inl rfl
          · exact hy
      · have hbeq : (x == h) = false := beq_false_of_ne heq
        simp only [hlt, ↓reduceIte, hbeq, Bool.false_eq_true, List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | hy)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hy)
        · rintro (rfl | rfl | hy)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hy)

private theorem mem_foldr_insertSorted_iff (L : List Nat) (y : Nat) :
    y ∈ L.foldr insertSorted [] ↔ y ∈ L := by
  induction L with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldr_cons, mem_insertSorted_iff, ih, List.mem_cons]

private theorem mem_unionDedup_iff (I J : List Nat) (y : Nat) :
    y ∈ unionDedup I J ↔ y ∈ I ∨ y ∈ J := by
  unfold unionDedup
  rw [mem_foldr_insertSorted_iff, List.mem_append]

private theorem all_contains_unionDedup (A I J : List Nat) :
    (unionDedup I J).all (fun x => A.contains x) =
      (I.all (fun x => A.contains x) && J.all (fun x => A.contains x)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Bool.and_eq_true, mem_unionDedup_iff]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨hI, hJ⟩ x (hx | hx)
    · exact hI x hx
    · exact hJ x hx

private theorem indMu_unionDedup (A I J : List Nat) :
    indMu A (unionDedup I J) = indMu A I * indMu A J := by
  unfold indMu
  rw [all_contains_unionDedup]
  cases I.all (fun x => A.contains x) <;> cases J.all (fun x => A.contains x) <;> decide

private theorem sumList_mul_left_loc {α : Type} (L : List α) (c : Int) (f : α → Int) :
    sumList L (fun x => c * f x) = c * sumList L f := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.mul_add]

private theorem sumList_mul_right_loc {α : Type} (L : List α) (f : α → Int) (c : Int) :
    sumList L (fun x => f x * c) = sumList L f * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.add_mul]

private theorem sumList_congr_loc {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x = g x) : sumList L f = sumList L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

private theorem quadRows_indMu_eq_sq (A : List Nat) (rows : List (List Nat)) (v : List Nat → Int) :
    quadRows (indMu A) rows v =
      (sumList rows (fun I => indMu A I * v I)) * (sumList rows (fun I => indMu A I * v I)) := by
  unfold quadRows
  rw [← sumList_mul_right_loc]
  apply sumList_congr_loc
  intro I _
  rw [← sumList_mul_left_loc]
  apply sumList_congr_loc
  intro J _
  rw [indMu_unionDedup]
  grind

private theorem sumRange_eq_delta (N a : Nat) (ha : a < N) :
    sumRange N (fun x => if x = a then (1 : Int) else 0) = 1 := by
  induction N with
  | zero => omega
  | succ k ih =>
    rw [sumRange_succ]
    by_cases hka : a < k
    · have hne : k ≠ a := by omega
      rw [ih hka, ite_eq_right (fun hc => absurd hc hne)]; omega
    · have heq : k = a := by omega
      subst heq
      have hzero : sumRange k (fun x => if x = k then (1 : Int) else 0) = 0 := by
        have hz : ∀ x, x < k → (if x = k then (1 : Int) else 0) = 0 := by
          intro x hx; exact ite_eq_right (fun hc => by omega)
        have hc := sumRange_congr hz
        rw [hc]
        clear hc hz ih ha hka
        induction k with
        | zero => rfl
        | succ m ihm => rw [sumRange_succ, ihm]; omega
      rw [hzero]; simp

private theorem sumRange_contains_eq_length (N : Nat) (A : List Nat)
    (hnd : A.Nodup) (hlt : ∀ x ∈ A, x < N) :
    sumRange N (fun x => if A.contains x then (1 : Int) else 0) = (A.length : Int) := by
  induction A with
  | nil =>
    have hz : ∀ k : Nat, sumRange k (fun _ => (0 : Int)) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ m ihm => rw [sumRange_succ, ihm]; omega
    have hcongr : sumRange N (fun x => if ([] : List Nat).contains x then (1 : Int) else 0) =
        sumRange N (fun _ => (0 : Int)) := sumRange_congr (fun _ _ => rfl)
    rw [hcongr, hz N]; rfl
  | cons a as ih =>
    have hnd' := List.nodup_cons.mp hnd
    have ha_lt : a < N := hlt a (List.Mem.head _)
    have has_lt : ∀ x ∈ as, x < N := fun x hx => hlt x (List.Mem.tail _ hx)
    have hsplit : ∀ x, x < N →
        (if (a :: as).contains x then (1 : Int) else 0) =
          (if x = a then (1 : Int) else 0) + (if as.contains x then (1 : Int) else 0) := by
      intro x _
      by_cases hxa : x = a
      · subst hxa
        have hnot : as.contains x = false := by
          cases hc : as.contains x with
          | false => rfl
          | true =>
            exfalso
            exact hnd'.1 (List.contains_iff_mem.mp hc)
        have hmem : (x :: as).contains x = true := List.contains_iff_mem.mpr (List.Mem.head _)
        rw [hmem, hnot]; simp
      · have hceq : (a :: as).contains x = as.contains x := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_iff_mem, List.mem_cons]
          constructor
          · rintro (rfl | h)
            · exact absurd rfl hxa
            · exact h
          · exact Or.inr
        rw [hceq, ite_eq_right (fun hc => absurd hc hxa)]; simp
    rw [sumRange_congr hsplit, sumRange_add, sumRange_eq_delta N a ha_lt, ih hnd'.2 has_lt]
    simp only [List.length_cons]
    omega

/-- **HEADLINE THEOREM 3 (UNCONDITIONAL RELAXATION SOUNDNESS OF `FeasibleL3PlusF3` — CLOSES E35(B2)):**
    Every actual cap set `A ⊆ F_3^n` induces a valid Degree-6 nonnegative Lasserre feasible point
    `indMu A` of `FeasibleL3PlusF3 n 1` whose singleton mass equals `|A|`. -/
theorem capset_indicator_feasible_L3PlusF3 (n : Nat) (A : List Nat) (hA : IsCapSetNat n A) :
    FeasibleL3PlusF3 n 1 (indMu A) ∧
    sumRange (pow3 n) (fun x => indMu A [x]) = (A.length : Int) := by
  refine ⟨{
    pos_D := by decide
    norm_empty := rfl
    nonneg_all := fun S => by
      unfold indMu; split <;> decide
    vanish_line := fun S hLine => by
      unfold indMu
      cases hall : S.all (fun x => A.contains x) with
      | false => rfl
      | true =>
        exfalso
        have hsub : ∀ x ∈ S, x ∈ A := fun x hx =>
          List.contains_iff_mem.mp (List.all_eq_true.mp hall x hx)
        unfold HasAffineLine at hLine
        rw [List.any_eq_true] at hLine
        rcases hLine with ⟨a, haS, hLine2⟩
        rw [List.any_eq_true] at hLine2
        rcases hLine2 with ⟨b, hbS, hcond⟩
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hcond
        have hAline : HasAffineLine n A = true := by
          unfold HasAffineLine
          rw [List.any_eq_true]
          refine ⟨a, hsub a haS, ?_⟩
          rw [List.any_eq_true]
          refine ⟨b, hsub b hbS, ?_⟩
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem]
          exact ⟨hcond.1, hsub _ hcond.2⟩
        rw [hA.2.2] at hAline
        exact Bool.false_ne_true hAline
    symm_union := fun I J => by
      rw [indMu_unionDedup, indMu_unionDedup, Int.mul_comm]
    psd_M3 := fun rows _ v => by
      rw [quadRows_indMu_eq_sq]
      let s := sumList rows (fun I => indMu A I * v I)
      by_cases h : 0 ≤ s
      · exact Int.mul_nonneg h h
      · have := Int.mul_nonneg (by omega : 0 ≤ -s) (by omega : 0 ≤ -s); grind
  }, ?_⟩
  have hsing : ∀ x, x < pow3 n → indMu A [x] = if A.contains x then (1 : Int) else 0 := by
    intro x _
    simp [indMu]
  rw [sumRange_congr hsing]
  exact sumRange_contains_eq_length (pow3 n) A hA.2.1 hA.1

/-! ## Section 3. Exact Base-3 Isomorphism, Trinomial DP, & Unconditional All-`n` Exponential Gap (Closes E35(B3)) -/

/-- Canonical base-3 decoding `Nat → (Fin n → Fin 3)`. -/
def natToVec : (n : Nat) → Nat → Vec n
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, x => vecCons ⟨x % 3, Nat.mod_lt _ (by decide)⟩ (natToVec n (x / 3))

/-- Canonical base-3 encoding `(Fin n → Fin 3) → Nat`. -/
def vecToNat : (n : Nat) → Vec n → Nat
  | 0, _ => 0
  | n + 1, v => (v 0).val + 3 * vecToNat n (vecTail v)

theorem vecToNat_natToVec (n x : Nat) (hx : x < pow3 n) :
    vecToNat n (natToVec n x) = x := by
  induction n generalizing x with
  | zero =>
    simp [pow3] at hx
    simp [vecToNat, hx]
  | succ k ih =>
    simp only [natToVec, vecToNat]
    have h0 : (vecCons ⟨x % 3, Nat.mod_lt _ (by decide)⟩ (natToVec k (x / 3)) 0).val = x % 3 := rfl
    have ht : vecTail (vecCons ⟨x % 3, Nat.mod_lt _ (by decide)⟩ (natToVec k (x / 3))) = natToVec k (x / 3) := by
      funext i; rfl
    rw [h0, ht]
    simp only [pow3] at hx
    have hdiv : x / 3 < pow3 k := by omega
    rw [ih (x / 3) hdiv]
    omega

theorem natToVec_injective {n x y : Nat} (hx : x < pow3 n) (hy : y < pow3 n)
    (h : natToVec n x = natToVec n y) : x = y := by
  have h1 := congrArg (vecToNat n) h
  rw [vecToNat_natToVec n x hx, vecToNat_natToVec n y hy] at h1
  exact h1

theorem natToVec_f3Add (n x y : Nat) (i : Fin n) :
    natToVec n (f3Add n x y) i = fAdd (natToVec n x i) (natToVec n y i) := by
  induction n generalizing x y with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      apply Fin.ext
      simp only [natToVec, vecCons, f3Add, fAdd]
      omega
    | succ m =>
      have hm : m < k := Nat.lt_of_succ_lt_succ hidx
      have hdiv : ((x % 3 + y % 3) % 3 + 3 * f3Add k (x / 3) (y / 3)) / 3 = f3Add k (x / 3) (y / 3) := by omega
      change natToVec k (((x % 3 + y % 3) % 3 + 3 * f3Add k (x / 3) (y / 3)) / 3) ⟨m, hm⟩ =
             fAdd (natToVec k (x / 3) ⟨m, hm⟩) (natToVec k (y / 3) ⟨m, hm⟩)
      rw [hdiv]
      exact ih (x / 3) (y / 3) ⟨m, hm⟩

theorem natToVec_f3Neg (n x : Nat) (i : Fin n) :
    natToVec n (f3Neg n x) i = fNeg (natToVec n x i) := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      apply Fin.ext
      simp only [natToVec, vecCons, f3Neg, fNeg]
      omega
    | succ m =>
      have hm : m < k := Nat.lt_of_succ_lt_succ hidx
      have hdiv : ((3 - x % 3) % 3 + 3 * f3Neg k (x / 3)) / 3 = f3Neg k (x / 3) := by omega
      change natToVec k (((3 - x % 3) % 3 + 3 * f3Neg k (x / 3)) / 3) ⟨m, hm⟩ =
             fNeg (natToVec k (x / 3) ⟨m, hm⟩)
      rw [hdiv]
      exact ih (x / 3) ⟨m, hm⟩

private theorem map_nodup_of_inj {α β : Type} {L : List α} {f : α → β}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have hnd' := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd'.2 (fun x hx y hy hxy => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hxy)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hbs, hba⟩
    have heq := hinj b (List.Mem.tail _ hbs) a (List.Mem.head _) hba
    subst heq
    exact hnd'.1 hbs

theorem isCapSetNat_to_sliceRank_capSet (n : Nat) (A : List Nat) (hA : IsCapSetNat n A) :
    (A.map (natToVec n)).Nodup ∧ CapSet (fun v => v ∈ A.map (natToVec n)) := by
  refine ⟨map_nodup_of_inj hA.2.1 (fun x hx y hy h => natToVec_injective (hA.1 x hx) (hA.1 y hy) h), ?_⟩
  intro x y p hx hy hp hmid
  rcases List.mem_map.mp hx with ⟨a, haA, rfl⟩
  rcases List.mem_map.mp hy with ⟨b, hbA, rfl⟩
  rcases List.mem_map.mp hp with ⟨c, hcA, rfl⟩
  by_cases hab : a = b
  · subst hab; rfl
  · exfalso
    have hc_eq_vec : natToVec n c = natToVec n (f3Third n a b) := by
      funext i
      have hi := congrFun hmid i
      simp only [vAdd] at hi
      unfold f3Third
      rw [natToVec_f3Neg, natToVec_f3Add]
      have h3 : ∀ u v w : F3, fAdd u v = fAdd w w → w = fNeg (fAdd u v) := by decide
      exact h3 (natToVec n a i) (natToVec n b i) (natToVec n c i) hi
    have hc_eq : c = f3Third n a b :=
      natToVec_injective (hA.1 c hcA) (f3Third_lt n a b) hc_eq_vec
    have hline : HasAffineLine n A = true := by
      unfold HasAffineLine
      rw [List.any_eq_true]
      refine ⟨a, haA, ?_⟩
      rw [List.any_eq_true]
      refine ⟨b, hbA, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem]
      exact ⟨hab, hc_eq ▸ hcA⟩
    rw [hA.2.2] at hline
    exact Bool.false_ne_true hline

/-- **Unconditional Exact Ellenberg–Gijswijt Bound on `IsCapSetNat n A` (ALL `n`):** -/
theorem capset_nat_ellenberg_gijswijt_exact (n : Nat) (A : List Nat) (hA : IsCapSetNat n A) :
    A.length ≤ 3 * capBoundM n := by
  have h := isCapSetNat_to_sliceRank_capSet n A hA
  have hle := ellenberg_gijswijt_exact n (A.map (natToVec n)) h.1 h.2
  simpa only [List.length_map] using hle

/-- **Unconditional Exponential Ellenberg–Gijswijt Bound on `IsCapSetNat n A` (ALL `n`):** -/
theorem capset_nat_ellenberg_gijswijt_exp (n : Nat) (A : List Nat) (hA : IsCapSetNat n A) :
    1000000 ^ (3 * n) * A.length ^ 3 ≤ 27 * 2755105 ^ (3 * n) := by
  have h := isCapSetNat_to_sliceRank_capSet n A hA
  have hle := ellenberg_gijswijt_exp n (A.map (natToVec n)) h.1 h.2
  simpa only [List.length_map] using hle

/-! ### Exact O(d^2) Trinomial DP Equivalence for `capBoundM d` -/

/-- Exact linear-pass polynomial multiplication by `1 + x + x^2` (O(d) per step in kernel WHNF). -/
def trinomStepAux (p2 p1 : Nat) : List Nat → List Nat
  | [] => [p2 + p1, p1]
  | x :: xs => (p2 + p1 + x) :: trinomStepAux p1 x xs

def trinomStep (L : List Nat) : List Nat := trinomStepAux 0 0 L

/-- Coefficient list of `(1 + x + x^2)^d`. -/
def trinomPoly : Nat → List Nat
  | 0 => [1]
  | d + 1 => trinomStep (trinomPoly d)

/-- Exact linear-pass partial sum of the first `k` entries of a list. -/
def takeSum : Nat → List Nat → Nat
  | 0, _ => 0
  | _, [] => 0
  | k + 1, x :: xs => x + takeSum k xs

/-- Exact partial sum `∑_{k ≤ m} [x^k](1 + x + x^2)^d` in a single linear pass. -/
def trinomLe (d m : Nat) : Nat :=
  takeSum (m + 1) (trinomPoly d)

private theorem trinomStepAux_getD (p2 p1 : Nat) (L : List Nat) (k : Nat) :
    (trinomStepAux p2 p1 L).getD k 0 =
      L.getD k 0 +
      (match k with | 0 => p1 | k' + 1 => L.getD k' 0) +
      (match k with | 0 => p2 | 1 => p1 | k' + 2 => L.getD k' 0) := by
  induction L generalizing p2 p1 k with
  | nil =>
    match k with
    | 0 => simp [trinomStepAux]; omega
    | 1 => simp [trinomStepAux]
    | k' + 2 => simp [trinomStepAux]
  | cons x xs ih =>
    match k with
    | 0 => simp [trinomStepAux]; omega
    | 1 =>
      simp only [trinomStepAux, List.getD_cons_succ, List.getD_cons_zero]
      rw [ih p1 x 0]
    | k' + 2 =>
      simp only [trinomStepAux, List.getD_cons_succ]
      rw [ih p1 x (k' + 1)]
      match k' with
      | 0 => simp only [List.getD_cons_zero]
      | r + 1 => simp only [List.getD_cons_succ]

private theorem trinomStep_getD (L : List Nat) (k : Nat) :
    (trinomStep L).getD k 0 =
      L.getD k 0 +
      (if 1 ≤ k then L.getD (k - 1) 0 else 0) +
      (if 2 ≤ k then L.getD (k - 2) 0 else 0) := by
  unfold trinomStep
  rw [trinomStepAux_getD]
  match k with
  | 0 => simp
  | 1 => simp
  | k' + 2 => simp

private theorem takeSum_eq_natSum (L : List Nat) (m : Nat) :
    takeSum m L = natSum (List.range m) (fun k => L.getD k 0) := by
  induction L generalizing m with
  | nil =>
    have hz : ∀ n : Nat, natSum (List.range n) (fun k => ([] : List Nat).getD k 0) = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ r ihr => rw [List.range_succ, natSum_append, ihr]; simp [natSum]
    cases m with
    | zero => rfl
    | succ r => exact (hz (r + 1)).symm
  | cons x xs ih =>
    cases m with
    | zero => simp [takeSum, natSum]
    | succ r =>
      simp only [takeSum]
      have hrange : ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
        intro n
        induction n with
        | zero => rfl
        | succ t iht =>
          calc List.range (t + 2)
              = List.range (t + 1) ++ [t + 1] := List.range_succ
            _ = (0 :: (List.range t).map (· + 1)) ++ [t + 1] := by rw [iht]
            _ = 0 :: ((List.range t).map (· + 1) ++ [t + 1]) := rfl
            _ = 0 :: (List.range t ++ [t]).map (· + 1) := by simp
            _ = 0 :: (List.range (t + 1)).map (· + 1) := by rw [← List.range_succ]
      rw [hrange r, natSum, natSum_map, ih r]
      rfl

private theorem countP_eq_natSum {α : Type} (xs : List α) (p : α → Bool) :
    xs.countP p = natSum xs (fun x => if p x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, natSum, ih]
    cases p x <;> simp <;> omega

private theorem trinomPoly_getD_eq_countP (d k : Nat) :
    (trinomPoly d).getD k 0 = (allVecs d).countP (fun v => decide (expWeight d v = k)) := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ m =>
      simp [trinomPoly, allVecs, expWeight]
  | succ d ih =>
    rw [trinomPoly, trinomStep_getD, ih k]
    rw [countP_eq_natSum (allVecs (d + 1))]
    have hall_succ : allVecs (d + 1) = (List.finRange 3).flatMap (fun c => (allVecs d).map (fun v => vecCons c v)) := rfl
    rw [hall_succ, natSum_flatMap]
    have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
    rw [hfin3]
    simp only [natSum, natSum_map]
    have hcongrV : ∀ (L : List (Vec d)) (f1 f2 : Vec d → Nat), (∀ v ∈ L, f1 v = f2 v) → natSum L f1 = natSum L f2 := by
      intro L f1 f2 h; induction L with | nil => rfl | cons a as iha => simp only [natSum, h a (List.Mem.head _), iha (fun b hb => h b (List.Mem.tail _ hb))]
    have hzeroV : ∀ (L : List (Vec d)) (f1 : Vec d → Nat), (∀ v ∈ L, f1 v = 0) → natSum L f1 = 0 := by
      intro L f1 h; induction L with | nil => rfl | cons a as iha => simp only [natSum, h a (List.Mem.head _), iha (fun b hb => h b (List.Mem.tail _ hb))]
    have hew : ∀ (c : F3) (v : Vec d), expWeight (d + 1) (vecCons c v) = c.val + expWeight d v := fun _ _ => rfl
    have h0 : natSum (allVecs d) (fun v => if decide (expWeight (d + 1) (vecCons 0 v) = k) then 1 else 0) =
        (allVecs d).countP (fun v => decide (expWeight d v = k)) := by
      rw [countP_eq_natSum]
      apply hcongrV (allVecs d); intro v _
      rw [hew 0 v]; simp
    have h1 : natSum (allVecs d) (fun v => if decide (expWeight (d + 1) (vecCons 1 v) = k) then 1 else 0) =
        if 1 ≤ k then (trinomPoly d).getD (k - 1) 0 else 0 := by
      have h1v : (1 : F3).val = 1 := rfl
      by_cases hk : 1 ≤ k
      · simp only [hk, ↓reduceIte]
        rw [ih (k - 1), countP_eq_natSum]
        apply hcongrV (allVecs d); intro v _
        rw [hew 1 v, h1v]
        by_cases h : expWeight d v = k - 1
        · have h' : 1 + expWeight d v = k := by omega
          rw [h', h]; simp
        · have hnot : 1 + expWeight d v ≠ k := by omega
          simp [h, hnot]
      · simp only [hk, ↓reduceIte]
        apply hzeroV (allVecs d); intro v _
        rw [hew 1 v, h1v]
        have hnot : 1 + expWeight d v ≠ k := by omega
        simp [hnot]
    have h2 : natSum (allVecs d) (fun v => if decide (expWeight (d + 1) (vecCons 2 v) = k) then 1 else 0) =
        if 2 ≤ k then (trinomPoly d).getD (k - 2) 0 else 0 := by
      have h2v : (2 : F3).val = 2 := rfl
      by_cases hk : 2 ≤ k
      · simp only [hk, ↓reduceIte]
        rw [ih (k - 2), countP_eq_natSum]
        apply hcongrV (allVecs d); intro v _
        rw [hew 2 v, h2v]
        by_cases h : expWeight d v = k - 2
        · have h' : 2 + expWeight d v = k := by omega
          rw [h', h]; simp
        · have hnot : 2 + expWeight d v ≠ k := by omega
          simp [h, hnot]
      · simp only [hk, ↓reduceIte]
        apply hzeroV (allVecs d); intro v _
        rw [hew 2 v, h2v]
        have hnot : 2 + expWeight d v ≠ k := by omega
        simp [hnot]
    rw [h0, h1, h2]
    omega

private theorem countP_le_split {α : Type} (xs : List α) (f : α → Nat) (m : Nat) :
    xs.countP (fun x => decide (f x ≤ m + 1)) =
      xs.countP (fun x => decide (f x ≤ m)) + xs.countP (fun x => decide (f x = m + 1)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, ih]
    by_cases h1 : f x ≤ m
    · have h2 : f x ≤ m + 1 := by omega
      have h3 : f x ≠ m + 1 := by omega
      simp [h1, h2, h3]; omega
    · by_cases h3 : f x = m + 1
      · have h2 : f x ≤ m + 1 := by omega
        have h1f : decide (f x ≤ m) = false := decide_eq_false h1
        have h2t : decide (f x ≤ m + 1) = true := decide_eq_true h2
        have h3t : decide (f x = m + 1) = true := decide_eq_true h3
        rw [h1f, h2t, h3t]
        simp; omega
      · have h2 : ¬(f x ≤ m + 1) := by omega
        simp [h1, h2, h3]

theorem trinomLe_eq_countP (d m : Nat) :
    trinomLe d m = (allVecs d).countP (fun v => decide (expWeight d v ≤ m)) := by
  unfold trinomLe
  rw [takeSum_eq_natSum]
  induction m with
  | zero =>
    have h0 : List.range 1 = [0] := rfl
    rw [h0]
    simp only [natSum, Nat.add_zero, trinomPoly_getD_eq_countP]
    have hcongr : ∀ v : Vec d, decide (expWeight d v = 0) = decide (expWeight d v ≤ 0) := by
      intro v; apply Bool.eq_iff_iff.mpr; simp
    simp only [hcongr]
  | succ m ih =>
    rw [List.range_succ, natSum_append]
    simp only [natSum, Nat.add_zero]
    rw [ih, trinomPoly_getD_eq_countP, countP_le_split]

/-- **Exact Fast-DP Formula for Ellenberg–Gijswijt's `capBoundM d`:** -/
theorem capBoundM_eq_trinomLe (d : Nat) :
    capBoundM d = trinomLe d ((2 * d) / 3) := by
  rw [trinomLe_eq_countP]
  unfold capBoundM SliceRankTorusDecay.lowExps
  rw [List.countP_eq_length_filter]

private theorem pow3_eq_three_pow (n : Nat) : pow3 n = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pow3, ih, Nat.pow_succ]
    omega

private theorem exp_gap_base_34 :
    5832 * 2755105 ^ (3 * 34) < 3000000 ^ (3 * 34) := by decide

private theorem exp_gap_all_ge_34 (n : Nat) (hn : 34 ≤ n) :
    5832 * 2755105 ^ (3 * n) < 3000000 ^ (3 * n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact exp_gap_base_34
  | succ m ih =>
    have hstep : 2755105 ^ 3 < 3000000 ^ 3 := by decide
    have hpos : 0 < 2755105 ^ 3 := by decide
    have hexp : 3 * (34 + (m + 1)) = 3 * (34 + m) + 3 := by omega
    rw [hexp, Nat.pow_add, Nat.pow_add]
    calc 5832 * (2755105 ^ (3 * (34 + m)) * 2755105 ^ 3)
        = (5832 * 2755105 ^ (3 * (34 + m))) * 2755105 ^ 3 := by rw [Nat.mul_assoc]
      _ < 3000000 ^ (3 * (34 + m)) * 2755105 ^ 3 := Nat.mul_lt_mul_of_pos_right ih hpos
      _ < 3000000 ^ (3 * (34 + m)) * 3000000 ^ 3 :=
          Nat.mul_lt_mul_of_pos_left hstep (Nat.pow_pos (by decide))

private theorem exact_trinom_crossover_16_33 :
    ([16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33].all
      (fun n => decide (6 * (3 * trinomLe n ((2 * n) / 3)) < pow3 n))) = true := by
  decide

private theorem nat_lt_of_cube_lt {a b : Nat} (h : a ^ 3 < b ^ 3) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · have hpow : b ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left hge 3
    omega

/-- **HEADLINE THEOREM 4A (UNCONDITIONAL ALL-`n` EXPONENTIAL INTEGRALITY GAP — CLOSES E35(B3)):**
    For EVERY `n : Nat` and EVERY actual cap set `A ⊆ F_3^n` (`IsCapSetNat n A`):
    - `1000000^(3*n) * (6 * |A|)^3 ≤ 5832 * 2755105^(3*n)` (i.e. `|A| ≤ 3 * (2.755105)^n`), AND
    - `FeasibleL3PlusF3 n D_cap3 (muCap3 n)` attains singleton mass `3^n * D_cap3 / 6`.
    Zero external citations, zero `n ≤ 499` restriction, zero Mathlib. -/
theorem lasserre3_capset_unconditional_exp_gap_all_n (n : Nat) (A : List Nat) (hA : IsCapSetNat n A) :
    1000000 ^ (3 * n) * (6 * A.length) ^ 3 ≤ 5832 * 2755105 ^ (3 * n) ∧
    FeasibleL3PlusF3 n D_cap3 (muCap3 n) ∧
    6 * sumRange (pow3 n) (fun x => muCap3 n [x]) = (pow3 n : Int) * (D_cap3 : Int) := by
  have heg := capset_nat_ellenberg_gijswijt_exp n A hA
  have hbar := lasserre3_capset_barrier_all_n n
  refine ⟨?_, hbar.1, hbar.2⟩
  have h216 := Nat.mul_le_mul_left 216 heg
  have h63 : (6 * A.length) ^ 3 = 216 * A.length ^ 3 := by
    rw [Nat.mul_pow]
  rw [h63]
  calc 1000000 ^ (3 * n) * (216 * A.length ^ 3)
      = 216 * (1000000 ^ (3 * n) * A.length ^ 3) := by grind
    _ ≤ 216 * (27 * 2755105 ^ (3 * n)) := h216
    _ = 5832 * 2755105 ^ (3 * n) := by grind

/-- **HEADLINE THEOREM 4B (SHARPENED UNCONDITIONAL EXACT CROSSOVER AT `n = 16, 17` AND ALL `n ≥ 19`):**
    For EVERY `n ∈ {16, 17} ∪ [19, ∞)` and EVERY actual cap set `A ⊆ F_3^n`,
    `6 * |A| < 3^n`, strictly separating the Degree-6 Lasserre barrier `3^n / 6` above every
    actual cap set in `F_3^n` (sharpening the previous conditional `22 ≤ n ≤ 499` crossover). -/
theorem lasserre3_capset_unconditional_separation_exact (n : Nat)
    (hn : n = 16 ∨ n = 17 ∨ 19 ≤ n) (A : List Nat) (hA : IsCapSetNat n A) :
    6 * A.length < pow3 n := by
  by_cases h34 : 34 ≤ n
  · have hexp := (lasserre3_capset_unconditional_exp_gap_all_n n A hA).1
    have hlt := exp_gap_all_ge_34 n h34
    have hcube : 1000000 ^ (3 * n) * (6 * A.length) ^ 3 < 1000000 ^ (3 * n) * (pow3 n) ^ 3 := by
      have h3m : 1000000 ^ (3 * n) * (pow3 n) ^ 3 = 3000000 ^ (3 * n) := by
        rw [pow3_eq_three_pow, ← Nat.pow_mul, Nat.mul_comm n 3, ← Nat.mul_pow]
      rw [h3m]
      exact Nat.lt_of_le_of_lt hexp hlt
    have hlt3 : (6 * A.length) ^ 3 < (pow3 n) ^ 3 :=
      Nat.lt_of_mul_lt_mul_left hcube
    exact nat_lt_of_cube_lt hlt3
  · have hmem : n ∈ [16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] := by
      rcases hn with rfl | rfl | h19
      · simp
      · simp
      · have hcases : n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨
            n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hchk := of_decide_eq_true (List.all_eq_true.mp exact_trinom_crossover_16_33 n hmem)
    have hle := capset_nat_ellenberg_gijswijt_exact n A hA
    rw [capBoundM_eq_trinomLe] at hle
    omega

/-! ## Section 4. Unconditional Zero-Mathlib Proof of the dimension-three cap bound `alpha_3(F_3^3) = 9` (Closes E35(B4)) -/

/-- All 13 projective normal vectors of affine 2-planes in `F_3^3`. -/
def planeNormals3 : List (Nat × Nat × Nat) :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 2, 0),
   (1, 0, 1), (1, 0, 2), (0, 1, 1), (0, 1, 2),
   (1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2)]

/-- Dot product mod 3 of normal `w` with base-3 vector `x < 27`. -/
def dot3 (w : Nat × Nat × Nat) (x : Nat) : Nat :=
  (w.1 * (x % 3) + w.2.1 * ((x / 3) % 3) + w.2.2 * ((x / 9) % 3)) % 3

/-- Membership of `x : Fin 27` in affine 2-plane `p : Fin 39`. -/
def inPlane3 (p : Fin 39) (x : Fin 27) : Bool :=
  decide (dot3 (planeNormals3.getD (p.val / 3) (1, 0, 0)) x.val = p.val % 3)

/-- The 9 points of affine 2-plane `p : Fin 39` in ascending order. -/
def planePts3 (p : Fin 39) : List (Fin 27) :=
  (List.finRange 27).filter (inPlane3 p)

/-- Canonical affine bijection `Fin 9 → Fin 27` onto affine 2-plane `p : Fin 39`. -/
def planeEmb3 (p : Fin 39) (i : Fin 9) : Fin 27 :=
  (planePts3 p).getD i.val ⟨0, by decide⟩

/-- The 4 affine 2-planes in `F_3^3` containing distinct points `u, v : Fin 27`. -/
def planesThrough3 (u v : Fin 27) : List (Fin 39) :=
  (List.finRange 39).filter (fun p => inPlane3 p u && inPlane3 p v)

/-- The 12 affine lines of `F_3^2` (base-3 encoding `0..8`). -/
def linesF32 : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (3, 4, 5), (6, 7, 8),
   (0, 3, 6), (1, 4, 7), (2, 5, 8),
   (0, 4, 8), (1, 5, 6), (2, 3, 7),
   (0, 5, 7), (1, 3, 8), (2, 4, 6)]

/-- Fast `k`-th bit test on a 9-bit mask. -/
def bitOn (m k : Nat) : Bool := (m / 2 ^ k) % 2 == 1

/-- Check if a 9-bit mask `m < 512` contains one of the 12 lines of `F_3^2`. -/
def maskHasLine2 (m : Nat) : Bool :=
  linesF32.any (fun t => bitOn m t.1 && bitOn m t.2.1 && bitOn m t.2.2)

def maskPop9 (m : Nat) : Nat :=
  (List.range 9).countP (fun k => bitOn m k)

private theorem alpha3_f3_2_le_4_cert :
    (List.range 512).all (fun m => decide (maskPop9 m ≤ 4 ∨ maskHasLine2 m = true)) = true := by
  decide

private theorem planeEmb3_lines_preserve :
    (List.finRange 39).all (fun p =>
      decide (planePts3 p = (List.finRange 9).map (planeEmb3 p)) &&
      linesF32.all (fun t =>
        if h : t.1 < 9 ∧ t.2.1 < 9 ∧ t.2.2 < 9 then
          let a := planeEmb3 p ⟨t.1, h.1⟩
          let b := planeEmb3 p ⟨t.2.1, h.2.1⟩
          let c := planeEmb3 p ⟨t.2.2, h.2.2⟩
          decide (a.val ≠ b.val ∧ f3Third 3 a.val b.val = c.val)
        else false)) = true := by
  decide

/-- Fast normal-space checks in `F_3^3`: only 27 and 27x27 evaluations (runs in milliseconds). -/
private theorem normals_perp_count4 :
    (List.finRange 27).all (fun d =>
      decide (d.val = 0 ∨ (planeNormals3.filter (fun w => dot3 w d.val == 0)).length = 4)) = true := by
  decide

private theorem normals_perp_cover :
    (List.finRange 27).all (fun d =>
      (List.finRange 27).all (fun e =>
        decide (d.val = 0 ∨ e.val = 0 ∨ e.val = d.val ∨ e.val = f3Neg 3 d.val ∨
          planeNormals3.any (fun w => dot3 w d.val == 0 && dot3 w e.val == 0) = true))) = true := by
  decide

private theorem dot3_eq_iff_sub_zero (w : Nat × Nat × Nat) (x y : Nat)
    (_hx : x < 27) (_hy : y < 27) :
    dot3 w x = dot3 w y ↔ dot3 w (Lasserre3CapSetBarrier.f3Sub 3 y x) = 0 := by
  -- Extract the exact 3 base-3 digits of `f3Sub 3 y x` using `natToVec_f3Add` and `natToVec_f3Neg`!
  have hdig : ∀ z : Nat,
      (z % 3 = (natToVec 3 z ⟨0, by decide⟩).val) ∧
      ((z / 3) % 3 = (natToVec 3 z ⟨1, by decide⟩).val) ∧
      ((z / 9) % 3 = (natToVec 3 z ⟨2, by decide⟩).val) := by
    intro z
    refine ⟨rfl, rfl, ?_⟩
    show (z / 9) % 3 = (z / 3 / 3) % 3
    rw [Nat.div_div_eq_div_mul]
  let sub := Lasserre3CapSetBarrier.f3Sub 3 y x
  have hs0 : sub % 3 = (y % 3 + (3 - x % 3) % 3) % 3 := by
    rw [(hdig sub).1]; unfold sub Lasserre3CapSetBarrier.f3Sub
    rw [natToVec_f3Add, natToVec_f3Neg]; rfl
  have hs1 : (sub / 3) % 3 = ((y / 3) % 3 + (3 - (x / 3) % 3) % 3) % 3 := by
    rw [(hdig sub).2.1]; unfold sub Lasserre3CapSetBarrier.f3Sub
    rw [natToVec_f3Add, natToVec_f3Neg]; rfl
  have hs2 : (sub / 9) % 3 = ((y / 9) % 3 + (3 - (x / 9) % 3) % 3) % 3 := by
    rw [(hdig sub).2.2]; unfold sub Lasserre3CapSetBarrier.f3Sub
    rw [natToVec_f3Add, natToVec_f3Neg]
    change (((y / 3 / 3) % 3 + (3 - (x / 3 / 3) % 3) % 3) % 3) = _
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  unfold dot3
  change (w.1 * (x % 3) + w.2.1 * (x / 3 % 3) + w.2.2 * (x / 9 % 3)) % 3 =
         (w.1 * (y % 3) + w.2.1 * (y / 3 % 3) + w.2.2 * (y / 9 % 3)) % 3 ↔
         (w.1 * (sub % 3) + w.2.1 * (sub / 3 % 3) + w.2.2 * (sub / 9 % 3)) % 3 = 0
  rw [hs0, hs1, hs2]
  have hx0 : x % 3 < 3 := Nat.mod_lt _ (by decide)
  have hx1 : (x / 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hx2 : (x / 9) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hy0 : y % 3 < 3 := Nat.mod_lt _ (by decide)
  have hy1 : (y / 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hy2 : (y / 9) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hmod : ∀ (a0 a1 a2 b0 b1 b2 w0 w1 w2 : Nat),
      a0 < 3 → a1 < 3 → a2 < 3 → b0 < 3 → b1 < 3 → b2 < 3 →
      ((w0 * a0 + w1 * a1 + w2 * a2) % 3 = (w0 * b0 + w1 * b1 + w2 * b2) % 3 ↔
       (w0 * ((b0 + (3 - a0) % 3) % 3) + w1 * ((b1 + (3 - a1) % 3) % 3) +
        w2 * ((b2 + (3 - a2) % 3) % 3)) % 3 = 0) := by
    intro a0 a1 a2 b0 b1 b2 w0 w1 w2 ha0 ha1 ha2 hb0 hb1 hb2
    have hstep : ∀ (a b w : Nat), a < 3 → b < 3 →
        (w * a + w * ((b + (3 - a) % 3) % 3)) % 3 = (w * b) % 3 := by
      intro a b w ha hb
      rw [← Nat.mul_add, Nat.mul_mod, show (a + (b + (3 - a) % 3) % 3) % 3 = b % 3 by omega, ← Nat.mul_mod]
    have hsum :
        ((w0 * a0 + w1 * a1 + w2 * a2) +
         (w0 * ((b0 + (3 - a0) % 3) % 3) + w1 * ((b1 + (3 - a1) % 3) % 3) +
          w2 * ((b2 + (3 - a2) % 3) % 3))) % 3 =
        (w0 * b0 + w1 * b1 + w2 * b2) % 3 := by
      have hre : (w0 * a0 + w1 * a1 + w2 * a2) +
          (w0 * ((b0 + (3 - a0) % 3) % 3) + w1 * ((b1 + (3 - a1) % 3) % 3) +
           w2 * ((b2 + (3 - a2) % 3) % 3)) =
          (w0 * a0 + w0 * ((b0 + (3 - a0) % 3) % 3)) +
          (w1 * a1 + w1 * ((b1 + (3 - a1) % 3) % 3)) +
          (w2 * a2 + w2 * ((b2 + (3 - a2) % 3) % 3)) := by omega
      rw [hre, Nat.add_mod, Nat.add_mod (_ + _),
          hstep a0 b0 w0 ha0 hb0, hstep a1 b1 w1 ha1 hb1, hstep a2 b2 w2 ha2 hb2,
          ← Nat.add_mod (w0 * b0), ← Nat.add_mod]
    omega
  exact hmod (x % 3) ((x / 3) % 3) ((x / 9) % 3) (y % 3) ((y / 3) % 3) ((y / 9) % 3)
    w.1 w.2.1 w.2.2 hx0 hx1 hx2 hy0 hy1 hy2

private theorem sub_zero_iff_eq3 (x y : Fin 27) :
    Lasserre3CapSetBarrier.f3Sub 3 y.val x.val = 0 ↔ y = x := by
  have hp3 : pow3 3 = 27 := by decide
  have hy_lt : y.val < pow3 3 := by rw [hp3]; exact y.isLt
  have hx_lt : x.val < pow3 3 := by rw [hp3]; exact x.isLt
  constructor
  · intro h
    apply Fin.ext
    apply natToVec_injective hy_lt hx_lt
    funext i
    have hi := congrFun (congrArg (natToVec 3) h) i
    simp only [Lasserre3CapSetBarrier.f3Sub, natToVec_f3Add, natToVec_f3Neg] at hi
    have hz : natToVec 3 0 i = 0 := by
      rcases i with ⟨idx, hidx⟩
      match idx, hidx with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
    rw [hz] at hi
    have h3 : ∀ a b : F3, fAdd b (fNeg a) = 0 → b = a := by decide
    exact h3 (natToVec 3 x.val i) (natToVec 3 y.val i) hi
  · rintro rfl
    apply natToVec_injective (Lasserre3CapSetBarrier.f3Sub_lt 3 y.val y.val) (by decide : 0 < pow3 3)
    funext i
    simp only [Lasserre3CapSetBarrier.f3Sub, natToVec_f3Add, natToVec_f3Neg]
    have hz : natToVec 3 0 i = 0 := by
      rcases i with ⟨idx, hidx⟩
      match idx, hidx with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
    rw [hz]
    exact SliceRankTorusDecay.fAdd_fNeg (natToVec 3 y.val i)

private theorem sub_eq_neg_iff_third3 (u v x : Fin 27) :
    Lasserre3CapSetBarrier.f3Sub 3 x.val u.val = f3Neg 3 (Lasserre3CapSetBarrier.f3Sub 3 v.val u.val) ↔
    x.val = f3Third 3 u.val v.val := by
  have hp3 : pow3 3 = 27 := by decide
  have hx_lt : x.val < pow3 3 := by rw [hp3]; exact x.isLt
  constructor
  · intro h
    apply natToVec_injective hx_lt (f3Third_lt 3 u.val v.val)
    funext i
    have hi := congrFun (congrArg (natToVec 3) h) i
    simp only [Lasserre3CapSetBarrier.f3Sub, f3Third, natToVec_f3Add, natToVec_f3Neg] at hi ⊢
    have h3 : ∀ a b c : F3, fAdd c (fNeg a) = fNeg (fAdd b (fNeg a)) → c = fNeg (fAdd a b) := by decide
    exact h3 (natToVec 3 u.val i) (natToVec 3 v.val i) (natToVec 3 x.val i) hi
  · intro h
    apply natToVec_injective (Lasserre3CapSetBarrier.f3Sub_lt 3 x.val u.val) (f3Neg_lt 3 _)
    funext i
    rw [h]
    simp only [Lasserre3CapSetBarrier.f3Sub, f3Third, natToVec_f3Add, natToVec_f3Neg]
    have h3 : ∀ a b : F3, fAdd (fNeg (fAdd a b)) (fNeg a) = fNeg (fAdd b (fNeg a)) := by decide
    exact h3 (natToVec 3 u.val i) (natToVec 3 v.val i)

private theorem sub_eq_sub_iff_eq3 (u v x : Fin 27) :
    Lasserre3CapSetBarrier.f3Sub 3 x.val u.val = Lasserre3CapSetBarrier.f3Sub 3 v.val u.val ↔ x = v := by
  have hp3 : pow3 3 = 27 := by decide
  have hx_lt : x.val < pow3 3 := by rw [hp3]; exact x.isLt
  have hv_lt : v.val < pow3 3 := by rw [hp3]; exact v.isLt
  constructor
  · intro h
    apply Fin.ext
    apply natToVec_injective hx_lt hv_lt
    funext i
    have hi := congrFun (congrArg (natToVec 3) h) i
    simp only [Lasserre3CapSetBarrier.f3Sub, natToVec_f3Add, natToVec_f3Neg] at hi
    have h3 : ∀ a b c : F3, fAdd c (fNeg a) = fAdd b (fNeg a) → c = b := by decide
    exact h3 (natToVec 3 u.val i) (natToVec 3 v.val i) (natToVec 3 x.val i) hi
  · rintro rfl; rfl

private theorem planesThrough3_len4_and_cover (u v : Fin 27) (huv : u ≠ v) :
    (planesThrough3 u v).length = 4 ∧
    (∀ x : Fin 27, x = u ∨ x = v ∨ x.val = f3Third 3 u.val v.val ∨
      (planesThrough3 u v).any (fun p => inPlane3 p x) = true) := by
  let d : Fin 27 := ⟨Lasserre3CapSetBarrier.f3Sub 3 v.val u.val, Lasserre3CapSetBarrier.f3Sub_lt 3 v.val u.val⟩
  have hd_ne : d.val ≠ 0 := by
    intro h0
    exact huv ((sub_zero_iff_eq3 u v).mp h0).symm
  -- First prove `(planesThrough3 u v).length = 4` by bijection with normals perp to `d`
  have hnorm4 : (planeNormals3.filter (fun w => dot3 w d.val == 0)).length = 4 := by
    have hc := of_decide_eq_true (List.all_eq_true.mp normals_perp_count4 d (List.mem_finRange d))
    rcases hc with h0 | h4
    · exact absurd h0 hd_ne
    · exact h4
  have hlen_eq : (planesThrough3 u v).length = (planeNormals3.filter (fun w => dot3 w d.val == 0)).length := by
    unfold planesThrough3
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    -- Group `Fin 39` into 13 blocks of 3 (`3*i + 0, 3*i + 1, 3*i + 2`)
    have h39 : List.finRange 39 =
        (List.range 13).flatMap (fun i =>
          if hi : i < 13 then [⟨3 * i, by omega⟩, ⟨3 * i + 1, by omega⟩, ⟨3 * i + 2, by omega⟩] else []) := by
      decide +revert
    rw [h39, countP_eq_natSum, natSum_flatMap]
    have hnorm_map : planeNormals3 = (List.range 13).map (fun i => planeNormals3.getD i (1, 0, 0)) := by decide
    rw [hnorm_map, List.countP_map, countP_eq_natSum]
    have hblk : ∀ i ∈ List.range 13,
        natSum (if hi : i < 13 then [⟨3 * i, by omega⟩, ⟨3 * i + 1, by omega⟩, ⟨3 * i + 2, by omega⟩] else [])
          (fun p => if inPlane3 p u && inPlane3 p v then 1 else 0) =
        if (dot3 (planeNormals3.getD i (1, 0, 0)) d.val == 0) then 1 else 0 := by
      intro i hi
      have hilt : i < 13 := List.mem_range.mp hi
      simp only [hilt, ↓reduceDIte, natSum, Nat.add_zero]
      let w := planeNormals3.getD i (1, 0, 0)
      have hdiv0 : (3 * i) / 3 = i := by omega
      have hdiv1 : (3 * i + 1) / 3 = i := by omega
      have hdiv2 : (3 * i + 2) / 3 = i := by omega
      have hmod0 : (3 * i) % 3 = 0 := by omega
      have hmod1 : (3 * i + 1) % 3 = 1 := by omega
      have hmod2 : (3 * i + 2) % 3 = 2 := by omega
      simp only [inPlane3, hdiv0, hdiv1, hdiv2, hmod0, hmod1, hmod2]
      change (if decide (dot3 w u.val = 0) && decide (dot3 w v.val = 0) then 1 else 0) +
             ((if decide (dot3 w u.val = 1) && decide (dot3 w v.val = 1) then 1 else 0) +
              (if decide (dot3 w u.val = 2) && decide (dot3 w v.val = 2) then 1 else 0)) =
             if (dot3 w d.val == 0) then 1 else 0
      have hu3 : dot3 w u.val < 3 := Nat.mod_lt _ (by decide)
      have hv3 : dot3 w v.val < 3 := Nat.mod_lt _ (by decide)
      have hiff := dot3_eq_iff_sub_zero w u.val v.val u.isLt v.isLt
      by_cases heq : dot3 w u.val = dot3 w v.val
      · have hd0 : dot3 w d.val = 0 := hiff.mp heq
        rw [heq]
        simp only [hd0, beq_self_eq_true, ↓reduceIte]
        have : dot3 w v.val = 0 ∨ dot3 w v.val = 1 ∨ dot3 w v.val = 2 := by omega
        rcases this with h | h | h <;> simp [h]
      · have hdne : dot3 w d.val ≠ 0 := fun h => heq (hiff.mpr h)
        have hbf : (dot3 w d.val == 0) = false := beq_false_of_ne hdne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have : dot3 w u.val = 0 ∨ dot3 w u.val = 1 ∨ dot3 w u.val = 2 := by omega
        rcases this with h | h | h
        · have hv : dot3 w v.val ≠ 0 := by omega
          simp [h, hv]
        · have hv : dot3 w v.val ≠ 1 := by omega
          simp [h, hv]
        · have hv : dot3 w v.val ≠ 2 := by omega
          simp [h, hv]
    have hcongr_nat : ∀ (L : List Nat) (f1 f2 : Nat → Nat), (∀ i ∈ L, f1 i = f2 i) → natSum L f1 = natSum L f2 := by
      intro L f1 f2 h; induction L with | nil => rfl | cons a as ih => simp only [natSum, h a (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb))]
    exact hcongr_nat (List.range 13) _ _ hblk
  refine ⟨by rw [hlen_eq, hnorm4], ?_⟩
  intro x
  by_cases hxu : x = u
  · exact Or.inl hxu
  by_cases hxv : x = v
  · exact Or.inr (Or.inl hxv)
  by_cases hxt : x.val = f3Third 3 u.val v.val
  · exact Or.inr (Or.inr (Or.inl hxt))
  right; right; right
  let e : Fin 27 := ⟨Lasserre3CapSetBarrier.f3Sub 3 x.val u.val, Lasserre3CapSetBarrier.f3Sub_lt 3 x.val u.val⟩
  have he0 : e.val ≠ 0 := fun h0 => hxu ((sub_zero_iff_eq3 u x).mp h0)
  have hed : e.val ≠ d.val := fun h => hxv ((sub_eq_sub_iff_eq3 u v x).mp h)
  have hen : e.val ≠ f3Neg 3 d.val := fun h => hxt ((sub_eq_neg_iff_third3 u v x).mp h)
  have hcov := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp normals_perp_cover d (List.mem_finRange d)) e (List.mem_finRange e))
  have hany : planeNormals3.any (fun w => dot3 w d.val == 0 && dot3 w e.val == 0) = true := by
    rcases hcov with h | h | h | h | h
    · exact absurd h hd_ne
    · exact absurd h he0
    · exact absurd h hed
    · exact absurd h hen
    · exact h
  rw [List.any_eq_true] at hany
  rcases hany with ⟨w, hw_mem, hw_perp⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hw_perp
  have hidx : ∃ i < 13, planeNormals3.getD i (1, 0, 0) = w := by
    have hnorm_map : planeNormals3 = (List.range 13).map (fun i => planeNormals3.getD i (1, 0, 0)) := by decide
    rw [hnorm_map, List.mem_map] at hw_mem
    rcases hw_mem with ⟨i, hi, heqw⟩
    exact ⟨i, List.mem_range.mp hi, heqw⟩
  rcases hidx with ⟨i, hi, hwi⟩
  let c := dot3 w u.val
  have hc3 : c < 3 := Nat.mod_lt _ (by decide)
  let p : Fin 39 := ⟨3 * i + c, by omega⟩
  have hp_div : p.val / 3 = i := by dsimp [p]; omega
  have hp_mod : p.val % 3 = c := by dsimp [p]; omega
  have hpu : inPlane3 p u = true := by
    unfold inPlane3; rw [hp_div, hp_mod, hwi]; exact decide_eq_true rfl
  have hpv : inPlane3 p v = true := by
    unfold inPlane3; rw [hp_div, hp_mod, hwi]
    have := (dot3_eq_iff_sub_zero w u.val v.val u.isLt v.isLt).mpr hw_perp.1
    exact decide_eq_true this.symm
  have hpx : inPlane3 p x = true := by
    unfold inPlane3; rw [hp_div, hp_mod, hwi]
    have := (dot3_eq_iff_sub_zero w u.val x.val u.isLt x.isLt).mpr hw_perp.2
    exact decide_eq_true this.symm
  rw [List.any_eq_true]
  refine ⟨p, ?_, hpx⟩
  unfold planesThrough3
  rw [List.mem_filter]
  exact ⟨List.mem_finRange p, by simp [hpu, hpv]⟩

private theorem mask_bit_rec : ∀ (n : Nat) (g : Nat → Bool),
    let s := natSum (List.range n) (fun k => if g k then 2 ^ k else 0)
    s < 2 ^ n ∧ (∀ k, k < n → bitOn s k = g k)
  | 0, g => ⟨by simp [natSum], fun _ hk => by omega⟩
  | n + 1, g => by
    have ih := mask_bit_rec n g
    dsimp only at ih ⊢
    rw [List.range_succ, natSum_append]
    simp only [natSum, Nat.add_zero]
    let s0 := natSum (List.range n) (fun k => if g k then 2 ^ k else 0)
    have hs0 : s0 < 2 ^ n := ih.1
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have hbound : s0 + (if g n then 2 ^ n else 0) < 2 ^ (n + 1) := by
      cases g n <;> simp <;> omega
    refine ⟨hbound, fun k hk => ?_⟩
    unfold bitOn
    by_cases hkn : k < n
    · have hpow_split : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
        rw [← Nat.pow_add, show k + (n - k) = n by omega]
      have hpow_even : 2 ∣ 2 ^ (n - k) := by
        obtain ⟨t, ht⟩ : ∃ t, n - k = t + 1 := ⟨n - k - 1, by omega⟩
        rw [ht, Nat.pow_succ]; exact ⟨2 ^ t, by omega⟩
      rcases hpow_even with ⟨q, hq⟩
      have hadd_div : (s0 + (if g n then 2 ^ n else 0)) / 2 ^ k % 2 = s0 / 2 ^ k % 2 := by
        cases g n with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          have hmul : 2 ^ n = (2 * q) * 2 ^ k := by rw [hpow_split, hq, Nat.mul_comm]
          rw [hmul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
          omega
      rw [hadd_div]
      exact ih.2 k hkn
    · have heq : k = n := by omega
      subst heq
      cases hgn : g k with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hdiv0 : s0 / 2 ^ k = 0 := Nat.div_eq_of_lt hs0
        rw [hdiv0]; decide
      | true =>
        simp only [↓reduceIte]
        have hdiv1 : (s0 + 2 ^ k) / 2 ^ k = 1 := by
          have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
          have h1 := Nat.add_div_right s0 hpos
          rw [h1, Nat.div_eq_of_lt hs0]
        rw [hdiv1]; decide

private theorem plane_count_eq_maskPop (f : Fin 27 → Bool) (p : Fin 39) :
    let g : Nat → Bool := fun k => if hk : k < 9 then f (planeEmb3 p ⟨k, hk⟩) else false
    let m := natSum (List.range 9) (fun k => if g k then 2 ^ k else 0)
    m < 512 ∧
    (∀ i : Fin 9, bitOn m i.val = f (planeEmb3 p i)) ∧
    (List.finRange 27).countP (fun x => inPlane3 p x && f x) = maskPop9 m := by
  intro g m
  have hrec := mask_bit_rec 9 g
  have h512 : 2 ^ 9 = 512 := by decide
  have hlt : m < 512 := h512 ▸ hrec.1
  have hbits : ∀ i : Fin 9, bitOn m i.val = f (planeEmb3 p i) := by
    intro i
    have h1 := hrec.2 i.val i.isLt
    simp only [g, i.isLt, ↓reduceDIte] at h1
    exact h1
  refine ⟨hlt, hbits, ?_⟩
  have hpop : maskPop9 m = (List.finRange 9).countP (fun i => f (planeEmb3 p i)) := by
    unfold maskPop9
    have hmap : (List.finRange 9).map Fin.val = List.range 9 := by decide
    rw [← hmap, List.countP_map]
    rw [countP_eq_natSum, countP_eq_natSum]
    have hc : ∀ i ∈ List.finRange 9,
        (if bitOn m i.val then 1 else 0) = (if f (planeEmb3 p i) then 1 else 0) := by
      intro i _; rw [hbits i]
    have hcongr_fin : ∀ (L : List (Fin 9)) (f1 f2 : Fin 9 → Nat), (∀ i ∈ L, f1 i = f2 i) → natSum L f1 = natSum L f2 := by
      intro L f1 f2 h; induction L with | nil => rfl | cons a as ih => simp only [natSum, h a (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb))]
    exact hcongr_fin (List.finRange 9) _ _ hc
  rw [hpop]
  have hfilt : (List.finRange 27).countP (fun x => inPlane3 p x && f x) =
      (planePts3 p).countP f := by
    unfold planePts3
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.filter_filter]
    have hfn : (fun x => inPlane3 p x && f x) = (fun a => f a && inPlane3 p a) := by
      funext x; exact Bool.and_comm _ _
    rw [hfn]
  rw [hfilt]
  have hpts : planePts3 p = (List.finRange 9).map (planeEmb3 p) := by
    have hcert := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp planeEmb3_lines_preserve p (List.mem_finRange p))
    exact of_decide_eq_true hcert.1
  rw [hpts, List.countP_map]
  rfl

/-- Every affine 2-plane in `F_3^3` intersects a cap set in at most 4 points. -/
theorem capset_f3_3_plane_le_4 (A : List Nat) (hA : IsCapSetNat 3 A) (p : Fin 39) :
    (List.finRange 27).countP (fun x => inPlane3 p x && A.contains x.val) ≤ 4 := by
  let f : Fin 27 → Bool := fun x => A.contains x.val
  let g : Nat → Bool := fun k => if hk : k < 9 then f (planeEmb3 p ⟨k, hk⟩) else false
  let m := natSum (List.range 9) (fun k => if g k then 2 ^ k else 0)
  have hpm := plane_count_eq_maskPop f p
  rw [hpm.2.2]
  have hcert := of_decide_eq_true (List.all_eq_true.mp alpha3_f3_2_le_4_cert m (List.mem_range.mpr hpm.1))
  rcases hcert with hle | hline
  · exact hle
  · exfalso
    unfold maskHasLine2 at hline
    rw [List.any_eq_true] at hline
    rcases hline with ⟨t, ht, hbits⟩
    simp only [Bool.and_eq_true] at hbits
    have htlt : t.1 < 9 ∧ t.2.1 < 9 ∧ t.2.2 < 9 := by
      have hall : linesF32.all (fun x => decide (x.1 < 9 ∧ x.2.1 < 9 ∧ x.2.2 < 9)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall t ht)
    let ia : Fin 9 := ⟨t.1, htlt.1⟩
    let ib : Fin 9 := ⟨t.2.1, htlt.2.1⟩
    let ic : Fin 9 := ⟨t.2.2, htlt.2.2⟩
    have ha : A.contains (planeEmb3 p ia).val = true := by
      change f (planeEmb3 p ia) = true; rw [← hpm.2.1 ia]; exact hbits.1.1
    have hb : A.contains (planeEmb3 p ib).val = true := by
      change f (planeEmb3 p ib) = true; rw [← hpm.2.1 ib]; exact hbits.1.2
    have hc : A.contains (planeEmb3 p ic).val = true := by
      change f (planeEmb3 p ic) = true; rw [← hpm.2.1 ic]; exact hbits.2
    have hlp_all := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp planeEmb3_lines_preserve p (List.mem_finRange p))).2
    have hlp_b := List.all_eq_true.mp hlp_all t ht
    simp only [htlt] at hlp_b
    have hlp := of_decide_eq_true hlp_b
    have hAline : HasAffineLine 3 A = true := by
      unfold HasAffineLine
      rw [List.any_eq_true]
      refine ⟨(planeEmb3 p ia).val, List.contains_iff_mem.mp ha, ?_⟩
      rw [List.any_eq_true]
      refine ⟨(planeEmb3 p ib).val, List.contains_iff_mem.mp hb, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem]
      exact ⟨hlp.1, hlp.2 ▸ List.contains_iff_mem.mp hc⟩
    rw [hA.2.2] at hAline
    exact Bool.false_ne_true hAline

private theorem countP_fin27_eq_length (A : List Nat) (hnd : A.Nodup) (hlt : ∀ x ∈ A, x < 27) :
    (List.finRange 27).countP (fun x => A.contains x.val) = A.length := by
  have hint : ((List.finRange 27).countP (fun x => A.contains x.val) : Int) = (A.length : Int) := by
    rw [← sumRange_contains_eq_length 27 A hnd hlt]
    have h27 : ∀ (k : Nat) (g : Nat → Bool),
        ((List.range k).countP g : Int) = sumRange k (fun x => if g x then (1 : Int) else 0) := by
      intro k g
      induction k with
      | zero => simp [sumRange_zero]
      | succ m ihm =>
        rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, sumRange_succ]
        cases g m <;> simp at ihm ⊢ <;> omega
    have hfin : (List.finRange 27).countP (fun x => A.contains x.val) =
        (List.range 27).countP (fun x => A.contains x) := by
      have hmap : (List.finRange 27).map Fin.val = List.range 27 := by decide
      rw [← hmap, List.countP_map]; rfl
    rw [hfin, h27]
  omega

private theorem countP_cover_le {α : Type} [DecidableEq α] (xs : List α) (f : α → Bool)
    (u v : α) (hu : u ∈ xs) (hv : v ∈ xs) (huv : u ≠ v) (hnd : xs.Nodup)
    (ps : List (α → Bool))
    (hpu : ∀ p ∈ ps, p u = true) (hpv : ∀ p ∈ ps, p v = true)
    (hfu : f u = true) (hfv : f v = true)
    (hcov : ∀ x ∈ xs, f x = true → x = u ∨ x = v ∨ ps.any (fun p => p x) = true) :
    xs.countP f + 2 * ps.length ≤ 2 + natSum ps (fun p => xs.countP (fun x => p x && f x)) := by
  have hpt : ∀ x ∈ xs,
      (if f x then 1 else 0) + (if x = u ∨ x = v then ps.length else 0) ≤
        (if x = u ∨ x = v then 1 else 0) +
        natSum ps (fun p => if p x && f x then 1 else 0) := by
    intro x hx
    by_cases hxuv : x = u ∨ x = v
    · have hfx : f x = true := by rcases hxuv with rfl | rfl <;> assumption
      have hpx : ∀ p ∈ ps, (if p x && f x then 1 else 0) = 1 := by
        intro p hp
        have : p x = true := by rcases hxuv with rfl | rfl; exact hpu p hp; exact hpv p hp
        simp [this, hfx]
      have hsum : natSum ps (fun p => if p x && f x then 1 else 0) = ps.length := by
        clear hcov hnd huv hv hu
        induction ps with
        | nil => rfl
        | cons p qs ihq =>
          simp only [natSum, List.length_cons, hpx p (List.Mem.head _),
            ihq (fun q hq => hpu q (List.Mem.tail _ hq))
                (fun q hq => hpv q (List.Mem.tail _ hq))
                (fun q hq => hpx q (List.Mem.tail _ hq))]
          omega
      rw [hsum]
      simp only [hfx, hxuv, ↓reduceIte]
      omega
    · simp only [hxuv, ↓reduceIte]
      cases hfx : f x with
      | false => simp
      | true =>
        simp only [↓reduceIte, Nat.add_zero, Nat.zero_add]
        have hdisj := hcov x hx hfx
        have hany : ps.any (fun p => p x) = true := by
          rcases hdisj with rfl | rfl | h
          · exact absurd (Or.inl rfl) hxuv
          · exact absurd (Or.inr rfl) hxuv
          · exact h
        rw [List.any_eq_true] at hany
        rcases hany with ⟨p, hp, hpx⟩
        have hge1 : ∀ (L : List (α → Bool)), p ∈ L → 1 ≤ natSum L (fun q => if q x && true then 1 else 0) := by
          intro L hpL
          induction L with
          | nil => cases hpL
          | cons q qs ihq =>
            simp only [natSum]
            rcases List.mem_cons.mp hpL with rfl | hqs
            · simp [hpx]
            · have := ihq hqs; omega
        exact hge1 ps hp
  have hsum_le : ∀ (L : List α) (g1 g2 : α → Nat), (∀ x ∈ L, g1 x ≤ g2 x) →
      natSum L g1 ≤ natSum L g2 := by
    intro L g1 g2 h
    induction L with
    | nil => exact Nat.le_refl 0
    | cons a as iha =>
      simp only [natSum]
      exact Nat.add_le_add (h a (List.Mem.head _)) (iha (fun b hb => h b (List.Mem.tail _ hb)))
  have htot := hsum_le xs _ _ hpt
  rw [natSum_add, natSum_add] at htot
  have hswap : ∀ (L : List α) (M : List (α → Bool)) (F : α → (α → Bool) → Nat),
      natSum L (fun x => natSum M (fun p => F x p)) =
      natSum M (fun p => natSum L (fun x => F x p)) := by
    intro L M F
    induction L with
    | nil =>
      change 0 = natSum M (fun _ => 0)
      induction M with
      | nil => rfl
      | cons _ _ ihm => change 0 = 0 + _; rw [← ihm]
    | cons a as iha =>
      simp only [natSum, iha, natSum_add]
  rw [hswap] at htot
  have huv_cnt : natSum xs (fun x => if x = u ∨ x = v then 1 else 0) = 2 := by
    clear hpt htot hcov hfu hfv hpu hpv ps
    induction xs with
    | nil => cases hu
    | cons a as iha =>
      have hnd' := List.nodup_cons.mp hnd
      simp only [natSum]
      rcases List.mem_cons.mp hu with rfl | hua
      · have hva : v ∈ as := by
          rcases List.mem_cons.mp hv with rfl | h
          · exact absurd rfl huv
          · exact h
        simp only [true_or, ↓reduceIte]
        have hv1 : natSum as (fun x => if x = u ∨ x = v then 1 else 0) = 1 := by
          have ha_not : u ∉ as := hnd'.1
          have hnd_as : as.Nodup := hnd'.2
          clear iha hnd hnd' hu hv
          induction as with
          | nil => cases hva
          | cons b bs ihb =>
            have hndb := List.nodup_cons.mp hnd_as
            have hab : b ≠ u := fun h => ha_not (h ▸ List.Mem.head _)
            simp only [natSum]
            rcases List.mem_cons.mp hva with rfl | hvb
            · simp only [or_true, ↓reduceIte]
              have hz : natSum bs (fun x => if x = u ∨ x = v then 1 else 0) = 0 := by
                have ha_bs : u ∉ bs := fun h => ha_not (List.Mem.tail _ h)
                have hb_bs : v ∉ bs := hndb.1
                clear ihb hndb hnd_as hab ha_not hva huv
                induction bs with
                | nil => rfl
                | cons c cs ihc =>
                  have hca : c ≠ u := fun h => ha_bs (h ▸ List.Mem.head _)
                  have hcb : c ≠ v := fun h => hb_bs (h ▸ List.Mem.head _)
                  have hc_not : ¬(c = u ∨ c = v) := by rintro (h | h); exact hca h; exact hcb h
                  simp only [natSum, hc_not, ↓reduceIte, Nat.zero_add]
                  exact ihc (fun h => ha_bs (List.Mem.tail _ h)) (fun h => hb_bs (List.Mem.tail _ h))
              omega
            · have hbv : b ≠ v := fun h => hndb.1 (h ▸ hvb)
              have hb_not : ¬(b = u ∨ b = v) := by rintro (h | h); exact hab h; exact hbv h
              simp only [hb_not, ↓reduceIte, Nat.zero_add]
              exact ihb hvb (fun h => ha_not (List.Mem.tail _ h)) hndb.2
        omega
      · rcases List.mem_cons.mp hv with rfl | hva
        · simp only [or_true, ↓reduceIte]
          have hu1 : natSum as (fun x => if x = u ∨ x = v then 1 else 0) = 1 := by
            have ha_not : v ∉ as := hnd'.1
            have hnd_as : as.Nodup := hnd'.2
            clear iha hnd hnd' hu hv
            induction as with
            | nil => cases hua
            | cons b bs ihb =>
              have hndb := List.nodup_cons.mp hnd_as
              have hab : b ≠ v := fun h => ha_not (h ▸ List.Mem.head _)
              simp only [natSum]
              rcases List.mem_cons.mp hua with rfl | hub
              · simp only [true_or, ↓reduceIte]
                have hz : natSum bs (fun x => if x = u ∨ x = v then 1 else 0) = 0 := by
                  have ha_bs : v ∉ bs := fun h => ha_not (List.Mem.tail _ h)
                  have hb_bs : u ∉ bs := hndb.1
                  clear ihb hndb hnd_as hab ha_not hua huv
                  induction bs with
                  | nil => rfl
                  | cons c cs ihc =>
                    have hca : c ≠ v := fun h => ha_bs (h ▸ List.Mem.head _)
                    have hcb : c ≠ u := fun h => hb_bs (h ▸ List.Mem.head _)
                    have hc_not : ¬(c = u ∨ c = v) := by rintro (h | h); exact hcb h; exact hca h
                    simp only [natSum, hc_not, ↓reduceIte, Nat.zero_add]
                    exact ihc (fun h => ha_bs (List.Mem.tail _ h)) (fun h => hb_bs (List.Mem.tail _ h))
                omega
              · have hbu : b ≠ u := fun h => hndb.1 (h ▸ hub)
                have hb_not : ¬(b = u ∨ b = v) := by rintro (h | h); exact hbu h; exact hab h
                simp only [hb_not, ↓reduceIte, Nat.zero_add]
                exact ihb hub (fun h => ha_not (List.Mem.tail _ h)) hndb.2
          omega
        · have hau : a ≠ u := fun h => hnd'.1 (h ▸ hua)
          have hav : a ≠ v := fun h => hnd'.1 (h ▸ hva)
          have ha_not : ¬(a = u ∨ a = v) := by rintro (h | h); exact hau h; exact hav h
          simp only [ha_not, ↓reduceIte, Nat.zero_add]
          exact iha hua hva hnd'.2
  have huv_len : natSum xs (fun x => if x = u ∨ x = v then ps.length else 0) = 2 * ps.length := by
    have hmul : natSum xs (fun x => if x = u ∨ x = v then ps.length else 0) =
        ps.length * natSum xs (fun x => if x = u ∨ x = v then 1 else 0) := by
      rw [← SliceRankTorusDecay.natSum_mul_left]
      have haux : ∀ (L : List α),
          natSum L (fun x => if x = u ∨ x = v then ps.length else 0) =
          natSum L (fun x => ps.length * if x = u ∨ x = v then 1 else 0) := by
        intro L; induction L with
        | nil => rfl
        | cons a as iha =>
          simp only [natSum, iha]
          by_cases h : a = u ∨ a = v <;> simp [h]
      exact haux xs
    rw [hmul, huv_cnt]; omega
  rw [huv_cnt, huv_len, ← countP_eq_natSum] at htot
  have hrhs : natSum ps (fun p => natSum xs (fun x => if p x && f x then 1 else 0)) =
      natSum ps (fun p => xs.countP (fun x => p x && f x)) := by
    clear htot
    induction ps with
    | nil => rfl
    | cons p qs ihq => simp only [natSum, countP_eq_natSum]
  rw [hrhs] at htot
  exact htot

private theorem exists_two_of_countP_ge_2 {α : Type} (xs : List α) (p : α → Bool)
    (hnd : xs.Nodup) (h2 : 2 ≤ xs.countP p) :
    ∃ u ∈ xs, ∃ v ∈ xs, u ≠ v ∧ p u = true ∧ p v = true := by
  induction xs with
  | nil => simp at h2
  | cons a as ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.countP_cons] at h2
    cases hpa : p a with
    | false =>
      simp only [hpa, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h2
      rcases ih hnd'.2 h2 with ⟨u, hu, v, hv, huv, hpu, hpv⟩
      exact ⟨u, List.Mem.tail _ hu, v, List.Mem.tail _ hv, huv, hpu, hpv⟩
    | true =>
      simp only [hpa, ↓reduceIte] at h2
      have h1 : 1 ≤ as.countP p := by omega
      have hne : ∃ v ∈ as, p v = true := by
        clear ih hnd hnd' hpa h2
        induction as with
        | nil => simp at h1
        | cons b bs ihb =>
          simp only [List.countP_cons] at h1
          cases hpb : p b with
          | true => exact ⟨b, List.Mem.head _, hpb⟩
          | false =>
            simp only [hpb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
            rcases ihb h1 with ⟨v, hv, hpv⟩
            exact ⟨v, List.Mem.tail _ hv, hpv⟩
      rcases hne with ⟨v, hv, hpv⟩
      have hav : a ≠ v := fun h => hnd'.1 (h ▸ hv)
      exact ⟨a, List.Mem.head _, v, List.Mem.tail _ hv, hav, hpa, hpv⟩

/-- **HEADLINE THEOREM 5 (UNCONDITIONAL ZERO-MATHLIB DIMENSION-THREE CAP BOUND `alpha_3(F_3^3) = 9` — CLOSES E35(B4)):**
    1. Every cap set `A ⊆ F_3^3` (`IsCapSetNat 3 A`) satisfies `A.length ≤ 9`.
    2. There exists an explicit 9-element cap set in `F_3^3` (`[0, 1, 3, 4, 11, 16, 20, 22, 24]`). -/
theorem capset_f3_3_le_nine (A : List Nat) (hA : IsCapSetNat 3 A) : A.length ≤ 9 := by
  by_cases hle : A.length ≤ 9
  · exact hle
  exfalso
  have h10 : 10 ≤ A.length := by omega
  let f : Fin 27 → Bool := fun x => A.contains x.val
  have hcard : (List.finRange 27).countP f = A.length :=
    countP_fin27_eq_length A hA.2.1 (fun x hx => by have := hA.1 x hx; exact this)
  -- Key structural claim: if `|A| ≥ 10`, EVERY plane `p` with `|A ∩ p| ≥ 2` has `|A ∩ p| = 4` and `|A| = 10`!
  have hplane_dichot : ∀ p : Fin 39,
      let cnt := (List.finRange 27).countP (fun x => inPlane3 p x && f x)
      cnt ≤ 1 ∨ (cnt = 4 ∧ A.length = 10) := by
    intro p
    dsimp only
    by_cases hle1 : (List.finRange 27).countP (fun x => inPlane3 p x && f x) ≤ 1
    · exact Or.inl hle1
    · right
      have hge2 : 2 ≤ (List.finRange 27).countP (fun x => inPlane3 p x && f x) := by omega
      have hnd27 : (List.finRange 27).Nodup := List.nodup_finRange 27
      rcases exists_two_of_countP_ge_2 (List.finRange 27) (fun x => inPlane3 p x && f x) hnd27 hge2
        with ⟨u, hu, v, hv, huv, hpuv_u, hpuv_v⟩
      simp only [Bool.and_eq_true] at hpuv_u hpuv_v
      let ps := planesThrough3 u v
      have ⟨hlen4, hcov_fn⟩ := planesThrough3_len4_and_cover u v huv
      have hp_in_ps : p ∈ ps := by
        unfold ps planesThrough3
        rw [List.mem_filter]
        exact ⟨List.mem_finRange p, by simp [hpuv_u.1, hpuv_v.1]⟩
      have hcov : ∀ x ∈ List.finRange 27, f x = true →
          x = u ∨ x = v ∨ (ps.map (fun q => inPlane3 q)).any (fun g => g x) = true := by
        intro x _ hfx
        have hxprop := hcov_fn x
        rcases hxprop with rfl | rfl | hthird | hany
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exfalso
          have hAline : HasAffineLine 3 A = true := by
            unfold HasAffineLine
            rw [List.any_eq_true]
            refine ⟨u.val, List.contains_iff_mem.mp hpuv_u.2, ?_⟩
            rw [List.any_eq_true]
            refine ⟨v.val, List.contains_iff_mem.mp hpuv_v.2, ?_⟩
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem]
            exact ⟨fun h => huv (Fin.ext h), hthird ▸ List.contains_iff_mem.mp hfx⟩
          rw [hA.2.2] at hAline
          exact Bool.false_ne_true hAline
        · right; right
          rw [List.any_eq_true] at hany ⊢
          rcases hany with ⟨q, hq, hqx⟩
          exact ⟨inPlane3 q, List.mem_map.mpr ⟨q, hq, rfl⟩, hqx⟩
      have hcover := countP_cover_le (List.finRange 27) f u v hu hv huv hnd27
        (ps.map (fun q => inPlane3 q))
        (fun g hg => by
          rcases List.mem_map.mp hg with ⟨q, hq, rfl⟩
          have hqf := (List.mem_filter.mp hq).2
          exact (Bool.and_eq_true _ _ |>.mp hqf).1)
        (fun g hg => by
          rcases List.mem_map.mp hg with ⟨q, hq, rfl⟩
          have hqf := (List.mem_filter.mp hq).2
          exact (Bool.and_eq_true _ _ |>.mp hqf).2)
        hpuv_u.2 hpuv_v.2 hcov
      rw [hcard, List.length_map, hlen4, natSum_map] at hcover
      -- Each of the 4 planes in `ps` has count ≤ 4; if `p` had count ≤ 3 then sum ≤ 15, contradicting `A.length + 8 ≥ 18`!
      have hsum_le_16 : ∀ (L : List (Fin 39)),
          (∀ q ∈ L, (List.finRange 27).countP (fun x => inPlane3 q x && f x) ≤ 4) →
          natSum L (fun q => (List.finRange 27).countP (fun x => inPlane3 q x && f x)) ≤ 4 * L.length := by
        intro L hL
        induction L with
        | nil => simp [natSum]
        | cons q qs ihq =>
          simp only [natSum, List.length_cons]
          have hq := hL q (List.Mem.head _)
          have hqs := ihq (fun r hr => hL r (List.Mem.tail _ hr))
          omega
      have hall4 : ∀ q ∈ ps, (List.finRange 27).countP (fun x => inPlane3 q x && f x) ≤ 4 :=
        fun q _ => capset_f3_3_plane_le_4 A hA q
      have h16 := hsum_le_16 ps hall4
      rw [hlen4] at h16
      have hlen10 : A.length = 10 := by omega
      have hsum_eq16 : natSum ps (fun q => (List.finRange 27).countP (fun x => inPlane3 q x && f x)) = 16 := by omega
      have hmem_eq4 : ∀ (L : List (Fin 39)) (r : Fin 39), r ∈ L →
          (∀ q ∈ L, (List.finRange 27).countP (fun x => inPlane3 q x && f x) ≤ 4) →
          natSum L (fun q => (List.finRange 27).countP (fun x => inPlane3 q x && f x)) = 4 * L.length →
          (List.finRange 27).countP (fun x => inPlane3 r x && f x) = 4 := by
        intro L r hr hL hEq
        induction L with
        | nil => cases hr
        | cons q qs ihq =>
          simp only [natSum, List.length_cons] at hEq
          have hq := hL q (List.Mem.head _)
          have hqs_le := hsum_le_16 qs (fun s hs => hL s (List.Mem.tail _ hs))
          rcases List.mem_cons.mp hr with rfl | hrs
          · omega
          · exact ihq hrs (fun s hs => hL s (List.Mem.tail _ hs)) (by omega)
      exact ⟨hmem_eq4 ps p hp_in_ps hall4 (by rw [hlen4]; exact hsum_eq16), hlen10⟩
  -- Apply dichotomy to the 3 parallel coordinate planes `p = 0, 1, 2` (`x % 3 = 0, 1, 2`)
  let p0 : Fin 39 := ⟨0, by decide⟩
  let p1 : Fin 39 := ⟨1, by decide⟩
  let p2 : Fin 39 := ⟨2, by decide⟩
  have hpart : (List.finRange 27).countP f =
      (List.finRange 27).countP (fun x => inPlane3 p0 x && f x) +
      (List.finRange 27).countP (fun x => inPlane3 p1 x && f x) +
      (List.finRange 27).countP (fun x => inPlane3 p2 x && f x) := by
    rw [countP_eq_natSum, countP_eq_natSum, countP_eq_natSum, countP_eq_natSum,
        ← natSum_add, ← natSum_add]
    have hpt : ∀ x ∈ List.finRange 27,
        (if f x then 1 else 0) =
          (if inPlane3 p0 x && f x then 1 else 0) +
          (if inPlane3 p1 x && f x then 1 else 0) +
          (if inPlane3 p2 x && f x then 1 else 0) := by
      intro x _
      have hmod : (List.finRange 27).all (fun y =>
          decide ((if inPlane3 p0 y then 1 else 0) +
                  (if inPlane3 p1 y then 1 else 0) +
                  (if inPlane3 p2 y then 1 else 0) = 1)) = true := by decide
      have hm := of_decide_eq_true (List.all_eq_true.mp hmod x (List.mem_finRange x))
      cases f x <;> simp_all
    have hcongr27 : ∀ (L : List (Fin 27)) (f1 f2 : Fin 27 → Nat), (∀ x ∈ L, f1 x = f2 x) → natSum L f1 = natSum L f2 := by
      intro L f1 f2 h; induction L with | nil => rfl | cons a as ih => simp only [natSum, h a (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb))]
    exact hcongr27 (List.finRange 27) _ _ hpt
  rw [hcard] at hpart
  have d0 := hplane_dichot p0
  have d1 := hplane_dichot p1
  have d2 := hplane_dichot p2
  omega

/-- Explicit 9-element paraboloid cap set `{(x, y, x^2 + y^2) : x, y ∈ F_3}` in `F_3^3`. -/
def capSetF33Witness : List Nat := [0, 10, 11, 12, 15, 22, 23, 25, 26]

theorem capSetF33Witness_valid :
    IsCapSetNat 3 capSetF33Witness ∧ capSetF33Witness.length = 9 := by
  refine ⟨⟨?_, by decide, by decide⟩, by decide⟩
  intro x hx
  have hall : capSetF33Witness.all (fun y => decide (y < pow3 3)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall x hx)

/-- **Combined dimension-three cap bound (`alpha_3(F_3^3) = 9`, 100% unconditional, zero external citations):** -/
theorem pellegrino_alpha3_f3_3_eq_nine :
    (∀ A : List Nat, IsCapSetNat 3 A → A.length ≤ 9) ∧
    (∃ A : List Nat, IsCapSetNat 3 A ∧ A.length = 9) :=
  ⟨capset_f3_3_le_nine, ⟨capSetF33Witness, capSetF33Witness_valid⟩⟩

end Lasserre3CapSetClosure
