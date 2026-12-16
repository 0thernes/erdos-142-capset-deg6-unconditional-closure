/-!
# Exact Integer Certificates & Universal Cholesky-Diagonal-Dominance PSD Engine for Degree-6 Cap-Set SoS

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-import, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
Lean 4.35.0 certificate module providing:
1. A reusable integer Cholesky + diagonal-dominance PSD verifier (`quadFn_nonneg_of_cholesky_dd`)
   requiring zero rational division or big-integer pivot blowup.
2. All 6 small Gram matrix PSD proofs (`X_global 4x4`, `X_point 6x6`, `X_dir 3x3`, `X_ordpair 18x18`,
   `X_flag 2x2`, `R_L 3x3`) at exact denominator `D = 1,399,680,000` (`p = 1/6`).
3. Exact 9-point `F_3^2` Fourier-Parseval block-diagonalization of the `72x72` local 2-plane residual
   `R_P` (encoded via its exact `8×8×9` translation kernel `K_tab`) into one `8x8` and four `16x16`
   strictly positive-definite real integer blocks (`psd_RP`).
4. Canonical `F_3^2` triangle & ordered-pair orbit tables and the 549 canonical `F_3^5` pair orbits.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace Lasserre3CapSetCert

/-! ## Section 1. Elementary `sumRange` Arithmetic & Universal Integer PSD Engine -/

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumRange_succ, sumRange_succ,
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_nonneg {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumRange n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    rw [sumRange_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

theorem sumRange_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange_succ, sumRange_succ, ih, Int.mul_add]

theorem sumRange_mul_right (c : Int) (n : Nat) (f : Nat → Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange_succ, sumRange_succ, ih, Int.add_mul]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    induction n with
    | zero => rfl
    | succ k ih => rw [sumRange_succ, ← ih]; omega
  | succ k ih =>
    rw [sumRange_succ, ih, ← sumRange_add]
    exact sumRange_congr (fun j _ => (sumRange_succ k (fun i => f i j)).symm)

theorem sumRange_eq_zero {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumRange_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
    omega

theorem sumRange_single {n k : Nat} (hk : k < n) (c : Int) :
    sumRange n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [sumRange_succ]
    by_cases hkm : k = m
    · subst hkm
      have hz : sumRange k (fun i => if i = k then c else 0) = 0 :=
        sumRange_eq_zero (fun i hi => ite_eq_right (by omega))
      rw [hz, ite_eq_left rfl]; omega
    · have hk' : k < m := by omega
      rw [ih hk', ite_eq_right (fun h => hkm h.symm)]; omega

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h1 := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at h1
    exact h1

theorem mul_nonneg_cancel_left {c a : Int} (hc : 0 < c) (h : 0 ≤ c * a) : 0 ≤ a := by
  by_cases ha : 0 ≤ a
  · exact ha
  · have hneg : 0 < -a := by omega
    have hpos : 0 < c * (-a) := Int.mul_pos hc hneg
    rw [Int.mul_neg] at hpos
    omega

def iabs (x : Int) : Int := if 0 ≤ x then x else -x

theorem amgm_weighted (a x y : Int) :
    0 ≤ iabs a * (x * x) + iabs a * (y * y) + 2 * a * x * y := by
  unfold iabs
  split
  · rename_i ha
    have hsq : 0 ≤ (x + y) * (x + y) := sq_nonneg (x + y)
    have hmul : 0 ≤ a * ((x + y) * (x + y)) := Int.mul_nonneg ha hsq
    have h1 : (x + y) * (x + y) = x * x + y * y + 2 * x * y := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
      have : 2 * x * y = x * y + x * y := by rw [Int.two_mul, Int.add_mul]
      omega
    have h2 : a * (2 * x * y) = 2 * a * x * y := by
      calc a * (2 * x * y) = a * (2 * (x * y)) := by rw [Int.mul_assoc 2 x y]
        _ = (a * 2) * (x * y) := by rw [← Int.mul_assoc]
        _ = (2 * a) * (x * y) := by rw [Int.mul_comm a 2]
        _ = 2 * a * x * y := by rw [← Int.mul_assoc]
    rw [h1, Int.mul_add, Int.mul_add, h2] at hmul
    omega
  · rename_i ha
    have hna : 0 ≤ -a := by omega
    have hsq : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
    have hmul : 0 ≤ (-a) * ((x - y) * (x - y)) := Int.mul_nonneg hna hsq
    have h1 : (x - y) * (x - y) = x * x + y * y - 2 * x * y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
      have : 2 * x * y = x * y + x * y := by rw [Int.two_mul, Int.add_mul]
      omega
    have h2 : (-a) * (2 * x * y) = -(2 * a * x * y) := by
      calc (-a) * (2 * x * y) = -(a * (2 * x * y)) := by rw [Int.neg_mul]
        _ = -(a * (2 * (x * y))) := by rw [Int.mul_assoc 2 x y]
        _ = -((a * 2) * (x * y)) := by rw [← Int.mul_assoc]
        _ = -((2 * a) * (x * y)) := by rw [Int.mul_comm a 2]
        _ = -(2 * a * x * y) := by rw [← Int.mul_assoc]
    rw [h1, Int.mul_sub, Int.mul_add, h2] at hmul
    omega

def quadFn (d : Nat) (M : Nat → Nat → Int) (v : Nat → Int) : Int :=
  sumRange d (fun i => sumRange d (fun j => M i j * v i * v j))

def offAbsRowSum (d : Nat) (M : Nat → Nat → Int) (i : Nat) : Int :=
  sumRange d (fun j => if j = i then 0 else iabs (M i j))

theorem quadFn_nonneg_of_diagDom {d : Nat} {M : Nat → Nat → Int}
    (hsym : ∀ i j, i < d → j < d → M i j = M j i)
    (hdd : ∀ i, i < d → offAbsRowSum d M i ≤ M i i)
    (v : Nat → Int) : 0 ≤ quadFn d M v := by
  have hterm1 : 0 ≤ sumRange d (fun i => 2 * (M i i - offAbsRowSum d M i) * (v i * v i)) :=
    sumRange_nonneg (fun i hi => by
      have hd := hdd i hi
      exact Int.mul_nonneg (by omega) (sq_nonneg (v i)))
  have hterm2 : 0 ≤ sumRange d (fun i => sumRange d (fun j =>
      if j = i then 0 else iabs (M i j) * (v i * v i) + iabs (M i j) * (v j * v j) + 2 * M i j * v i * v j)) :=
    sumRange_nonneg (fun i _ => sumRange_nonneg (fun j _ => by
      split
      · exact Int.le_refl 0
      · exact amgm_weighted (M i j) (v i) (v j)))
  have hsplit2 :
      sumRange d (fun i => sumRange d (fun j =>
        if j = i then 0 else iabs (M i j) * (v i * v i) + iabs (M i j) * (v j * v j) + 2 * M i j * v i * v j)) =
      sumRange d (fun i => sumRange d (fun j => if j = i then 0 else iabs (M i j) * (v i * v i))) +
      sumRange d (fun i => sumRange d (fun j => if j = i then 0 else iabs (M i j) * (v j * v j))) +
      sumRange d (fun i => sumRange d (fun j => if j = i then 0 else 2 * M i j * v i * v j)) := by
    rw [← sumRange_add, ← sumRange_add]
    exact sumRange_congr (fun i _ => by
      rw [← sumRange_add, ← sumRange_add]
      exact sumRange_congr (fun j _ => by split <;> omega))
  have hA :
      sumRange d (fun i => sumRange d (fun j => if j = i then 0 else iabs (M i j) * (v i * v i))) =
      sumRange d (fun i => offAbsRowSum d M i * (v i * v i)) :=
    sumRange_congr (fun i _ => by
      unfold offAbsRowSum
      rw [← sumRange_mul_right]
      exact sumRange_congr (fun j _ => by split <;> simp))
  have hB :
      sumRange d (fun i => sumRange d (fun j => if j = i then 0 else iabs (M i j) * (v j * v j))) =
      sumRange d (fun j => offAbsRowSum d M j * (v j * v j)) := by
    rw [sumRange_swap]
    exact sumRange_congr (fun j hj => by
      unfold offAbsRowSum
      rw [← sumRange_mul_right]
      exact sumRange_congr (fun i hi => by
        by_cases hji : j = i
        · rw [ite_eq_left hji, ite_eq_left hji.symm]; simp
        · have hij : i ≠ j := fun h => hji h.symm
          rw [ite_eq_right hji, ite_eq_right hij, hsym i j hi hj]))
  have hC :
      2 * quadFn d M v =
      sumRange d (fun i => 2 * M i i * (v i * v i)) +
      sumRange d (fun i => sumRange d (fun j => if j = i then 0 else 2 * M i j * v i * v j)) := by
    unfold quadFn
    rw [← sumRange_mul_left, ← sumRange_add]
    exact sumRange_congr (fun i hi => by
      rw [← sumRange_mul_left]
      have hdiag : sumRange d (fun j => if j = i then 2 * M i i * (v i * v i) else 0) =
          2 * M i i * (v i * v i) := sumRange_single hi _
      rw [← hdiag, ← sumRange_add]
      exact sumRange_congr (fun j _ => by
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left rfl, ite_eq_left rfl]
          have : 2 * (M j j * v j * v j) = 2 * M j j * (v j * v j) := by
            rw [Int.mul_assoc (M j j), ← Int.mul_assoc 2 (M j j)]
          omega
        · rw [ite_eq_right hji, ite_eq_right hji]
          have : 2 * (M i j * v i * v j) = 2 * M i j * v i * v j := by
            rw [← Int.mul_assoc 2 (M i j * v i), ← Int.mul_assoc 2 (M i j)]
          omega))
  have hAB :
      sumRange d (fun i => 2 * (M i i - offAbsRowSum d M i) * (v i * v i)) +
      sumRange d (fun i => offAbsRowSum d M i * (v i * v i)) +
      sumRange d (fun j => offAbsRowSum d M j * (v j * v j)) =
      sumRange d (fun i => 2 * M i i * (v i * v i)) := by
    rw [← sumRange_add, ← sumRange_add]
    exact sumRange_congr (fun i _ => by
      rw [Int.mul_sub, Int.sub_mul]
      have : 2 * offAbsRowSum d M i * (v i * v i) =
          offAbsRowSum d M i * (v i * v i) + offAbsRowSum d M i * (v i * v i) := by
        rw [Int.two_mul, Int.add_mul]
      omega)
  have h2q : 0 ≤ 2 * quadFn d M v := by
    rw [hC, ← hAB]; rw [hsplit2, hA, hB] at hterm2; omega
  omega

def utuFn (d : Nat) (U : Nat → Nat → Int) (i j : Nat) : Int :=
  sumRange d (fun k => U k i * U k j)

theorem quadFn_utu_nonneg (d : Nat) (U : Nat → Nat → Int) (w : Nat → Int) :
    0 ≤ quadFn d (utuFn d U) w := by
  have heq : quadFn d (utuFn d U) w =
      sumRange d (fun k => (sumRange d (fun i => U k i * w i)) *
                           (sumRange d (fun j => U k j * w j))) := by
    unfold quadFn utuFn
    have h1 : sumRange d (fun i => sumRange d (fun j =>
        sumRange d (fun k => U k i * U k j) * w i * w j)) =
      sumRange d (fun i => sumRange d (fun j =>
        sumRange d (fun k => (U k i * w i) * (U k j * w j)))) :=
      sumRange_congr (fun i _ => sumRange_congr (fun j _ => by
        rw [← sumRange_mul_right, ← sumRange_mul_right]
        exact sumRange_congr (fun k _ => by
          rw [Int.mul_assoc (U k i), Int.mul_comm (U k j) (w i),
              ← Int.mul_assoc, Int.mul_assoc (U k i * w i)])))
    rw [h1]
    have h2 : sumRange d (fun i => sumRange d (fun j =>
        sumRange d (fun k => (U k i * w i) * (U k j * w j)))) =
      sumRange d (fun k => sumRange d (fun i => sumRange d (fun j =>
        (U k i * w i) * (U k j * w j)))) := by
      have hs1 : sumRange d (fun i => sumRange d (fun j =>
          sumRange d (fun k => (U k i * w i) * (U k j * w j)))) =
        sumRange d (fun i => sumRange d (fun k => sumRange d (fun j =>
          (U k i * w i) * (U k j * w j)))) :=
        sumRange_congr (fun i _ => sumRange_swap d d _)
      rw [hs1, sumRange_swap]
    rw [h2]
    exact sumRange_congr (fun k _ => by
      have h3 : sumRange d (fun i => sumRange d (fun j =>
          (U k i * w i) * (U k j * w j))) =
        sumRange d (fun i => (U k i * w i) * sumRange d (fun j => U k j * w j)) :=
        sumRange_congr (fun i _ => sumRange_mul_left _ d _)
      rw [h3, sumRange_mul_right])
  rw [heq]
  exact sumRange_nonneg (fun k _ => sq_nonneg _)

def checkAll1 : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && checkAll1 n p

theorem checkAll1_spec {d : Nat} {p : Nat → Bool}
    (h : checkAll1 d p = true) : ∀ i, i < d → p i = true := by
  induction d with
  | zero => intro i hi; omega
  | succ k ih =>
    unfold checkAll1 at h
    rw [Bool.and_eq_true] at h
    intro i hi
    by_cases hik : i = k
    · subst hik; exact h.1
    · exact ih h.2 i (by omega)

def checkAll2 (d : Nat) (p : Nat → Nat → Bool) : Bool :=
  checkAll1 d (fun i => checkAll1 d (fun j => p i j))

theorem checkAll2_spec {d : Nat} {p : Nat → Nat → Bool}
    (h : checkAll2 d p = true) : ∀ i j, i < d → j < d → p i j = true :=
  fun i j hi hj => checkAll1_spec (checkAll1_spec h i hi) j hj

def prodRange : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodRange n f * f n

theorem prodRange_pos {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 < f i) :
    0 < prodRange n f := by
  induction n with
  | zero => simp [prodRange]
  | succ k ih =>
    rw [prodRange]
    exact Int.mul_pos (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

def prodExcept (n : Nat) (f : Nat → Int) (i : Nat) : Int :=
  prodRange n (fun j => if j = i then 1 else f j)

theorem prodExcept_mul_self {n i : Nat} (hi : i < n) (f : Nat → Int) :
    prodExcept n f i * f i = prodRange n f := by
  unfold prodExcept
  induction n with
  | zero => omega
  | succ k ih =>
    rw [prodRange, prodRange]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl, Int.mul_one]
      have aux : ∀ m, m ≤ i → prodRange m (fun j => if j = i then 1 else f j) = prodRange m f := by
        intro m hm
        induction m with
        | zero => rfl
        | succ t iht => rw [prodRange, prodRange, iht (by omega), ite_eq_right (by omega)]
      rw [aux i (Nat.le_refl _)]
    · have hi' : i < k := by omega
      rw [ite_eq_right (fun h => hik h.symm), Int.mul_assoc, Int.mul_comm (f k) (f i), ← Int.mul_assoc, ih hi']

/-- Ultra-fast cached-Delta Cholesky + Diagonal Dominance verifier:
    `utuFn` is evaluated ONLY ONCE per `(i, j)` (never recomputed inside `offAbsRowSum`!). -/
def verifyCholeskyDD (d : Nat) (g s : Int) (sc : Nat → Int)
    (M Ms U Del : Nat → Nat → Int) : Bool :=
  decide (0 < g) && decide (0 < s) &&
  checkAll1 d (fun i => decide (0 < sc i)) &&
  checkAll2 d (fun i j => decide (Ms i j * g = M i j * sc i * sc j)) &&
  checkAll2 d (fun i j => decide (Del i j = s * s * Ms i j - utuFn d U i j)) &&
  checkAll2 d (fun i j => decide (Del i j = Del j i)) &&
  checkAll1 d (fun i => decide (offAbsRowSum d Del i ≤ Del i i))

theorem quadFn_nonneg_of_cholesky_dd {d : Nat} {g s : Int} {sc : Nat → Int}
    {M Ms U Del : Nat → Nat → Int}
    (hchk : verifyCholeskyDD d g s sc M Ms U Del = true)
    (v : Nat → Int) : 0 ≤ quadFn d M v := by
  unfold verifyCholeskyDD at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hg, hs⟩, hsc_b⟩, hscale_b⟩, hdel_eq_b⟩, hsym_b⟩, hdd_b⟩
  have hsc : ∀ i, i < d → 0 < sc i := fun i hi => of_decide_eq_true (checkAll1_spec hsc_b i hi)
  have hscale : ∀ i j, i < d → j < d → Ms i j * g = M i j * sc i * sc j :=
    fun i j hi hj => of_decide_eq_true (checkAll2_spec hscale_b i j hi hj)
  have hdel_eq : ∀ i j, i < d → j < d → Del i j = s * s * Ms i j - utuFn d U i j :=
    fun i j hi hj => of_decide_eq_true (checkAll2_spec hdel_eq_b i j hi hj)
  have hsym : ∀ i j, i < d → j < d → Del i j = Del j i :=
    fun i j hi hj => of_decide_eq_true (checkAll2_spec hsym_b i j hi hj)
  have hdd : ∀ i, i < d → offAbsRowSum d Del i ≤ Del i i :=
    fun i hi => of_decide_eq_true (checkAll1_spec hdd_b i hi)
  let P : Int := prodRange d sc
  have hP : 0 < P := prodRange_pos hsc
  let w : Nat → Int := fun i => prodExcept d sc i * v i
  have hutu : 0 ≤ quadFn d (utuFn d U) w := quadFn_utu_nonneg d U w
  have hdel : 0 ≤ quadFn d Del w := quadFn_nonneg_of_diagDom hsym hdd w
  have hsum : quadFn d (utuFn d U) w + quadFn d Del w = s * s * quadFn d Ms w := by
    unfold quadFn
    rw [← sumRange_add, ← sumRange_mul_left]
    exact sumRange_congr (fun i hi => by
      rw [← sumRange_add, ← sumRange_mul_left]
      exact sumRange_congr (fun j hj => by
        rw [hdel_eq i j hi hj, Int.sub_mul, Int.sub_mul]
        have : s * s * (Ms i j * w i * w j) = s * s * Ms i j * w i * w j := by
          rw [← Int.mul_assoc (s * s) (Ms i j * w i), ← Int.mul_assoc (s * s) (Ms i j)]
        omega))
  have hMs_nn : 0 ≤ s * s * quadFn d Ms w := by rw [← hsum]; omega
  have hMs_eq : g * quadFn d Ms w = P * P * quadFn d M v := by
    unfold quadFn
    rw [← sumRange_mul_left, ← sumRange_mul_left]
    exact sumRange_congr (fun i hi => by
      rw [← sumRange_mul_left, ← sumRange_mul_left]
      exact sumRange_congr (fun j hj => by
        have hscij := hscale i j hi hj
        have hpi : prodExcept d sc i * sc i = P := prodExcept_mul_self hi sc
        have hpj : prodExcept d sc j * sc j = P := prodExcept_mul_self hj sc
        calc g * (Ms i j * w i * w j)
            = (Ms i j * g) * (prodExcept d sc i * v i) * (prodExcept d sc j * v j) := by
                simp only [w]
                rw [Int.mul_comm g, Int.mul_assoc (Ms i j), Int.mul_assoc (Ms i j),
                    Int.mul_comm (prodExcept d sc i * v i * (prodExcept d sc j * v j)) g,
                    ← Int.mul_assoc, ← Int.mul_assoc]
          _ = (M i j * sc i * sc j) * (prodExcept d sc i * v i) * (prodExcept d sc j * v j) := by
                rw [hscij]
          _ = (prodExcept d sc i * sc i) * (prodExcept d sc j * sc j) * (M i j * v i * v j) := by
                let qi := prodExcept d sc i; let qj := prodExcept d sc j
                let si := sc i; let sj := sc j; let m := M i j
                show m * si * sj * (qi * v i) * (qj * v j) = (qi * si) * (qj * sj) * (m * v i * v j)
                have hA : m * si * sj * (qi * v i) = (qi * si) * (m * v i) * sj := by
                  calc m * si * sj * (qi * v i)
                      = (m * si) * (qi * v i) * sj := by rw [Int.mul_assoc (m * si) sj, Int.mul_comm sj (qi * v i), ← Int.mul_assoc]
                    _ = (qi * si) * (m * v i) * sj := by
                        congr 1
                        calc (m * si) * (qi * v i)
                            = m * (si * qi * v i) := by rw [Int.mul_assoc, ← Int.mul_assoc si qi]
                          _ = m * (qi * si * v i) := by rw [Int.mul_comm si qi]
                          _ = (qi * si) * (m * v i) := by rw [← Int.mul_assoc, Int.mul_comm m (qi * si), Int.mul_assoc]
                rw [hA]
                calc (qi * si) * (m * v i) * sj * (qj * v j)
                    = (qi * si) * ((m * v i) * (sj * (qj * v j))) := by rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
                  _ = (qi * si) * ((qj * sj) * (m * v i * v j)) := by
                      congr 1
                      calc (m * v i) * (sj * (qj * v j))
                          = (m * v i) * ((qj * sj) * v j) := by rw [← Int.mul_assoc sj qj, Int.mul_comm sj qj]
                        _ = (qj * sj) * (m * v i * v j) := by rw [← Int.mul_assoc, Int.mul_comm (m * v i) (qj * sj), Int.mul_assoc]
                  _ = (qi * si) * (qj * sj) * (m * v i * v j) := by rw [← Int.mul_assoc]
          _ = P * P * (M i j * v i * v j) := by rw [hpi, hpj]))
  have h1 : 0 ≤ g * (s * s * quadFn d Ms w) := Int.mul_nonneg (by omega) hMs_nn
  have h2 : g * (s * s * quadFn d Ms w) = (s * s) * (g * quadFn d Ms w) := by
    rw [← Int.mul_assoc, Int.mul_comm g (s * s), Int.mul_assoc]
  rw [h2, hMs_eq] at h1
  have h3 : s * s * (P * P * quadFn d M v) = (s * s * (P * P)) * quadFn d M v := by
    rw [← Int.mul_assoc (s * s) (P * P)]
  rw [h3] at h1
  exact mul_nonneg_cancel_left (Int.mul_pos (Int.mul_pos hs hs) (Int.mul_pos hP hP)) h1

/-- **Frobenius Inner Product of Two PSD Matrices is Nonnegative** (reusable for Link 2 Dual Proofs!):
    If `W` is certified PSD by `verifyCholeskyDD` and `M` is symmetric PSD (`∀ v, 0 ≤ quadFn d M v`),
    then `0 ≤ ∑_{i < d} ∑_{j < d} W i j * M i j`. -/
theorem frob_nonneg_of_cholesky_dd {d : Nat} {g s : Int} {sc : Nat → Int}
    {W Ws U Del M : Nat → Nat → Int}
    (hchk : verifyCholeskyDD d g s sc W Ws U Del = true)
    (hMsym : ∀ i j, i < d → j < d → M i j = M j i)
    (hMpsd : ∀ v : Nat → Int, 0 ≤ quadFn d M v) :
    0 ≤ sumRange d (fun i => sumRange d (fun j => W i j * M i j)) := by
  unfold verifyCholeskyDD at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hg, hs⟩, hsc_b⟩, hscale_b⟩, hdel_eq_b⟩, hsym_b⟩, hdd_b⟩
  have hsc : ∀ i, i < d → 0 < sc i := fun i hi => of_decide_eq_true (checkAll1_spec hsc_b i hi)
  have hscale : ∀ i j, i < d → j < d → Ws i j * g = W i j * sc i * sc j :=
    fun i j hi hj => of_decide_eq_true (checkAll2_spec hscale_b i j hi hj)
  have hdel_eq : ∀ i j, i < d → j < d → Del i j = s * s * Ws i j - utuFn d U i j :=
    fun i j hi hj => of_decide_eq_true (checkAll2_spec hdel_eq_b i j hi hj)
  have hsym : ∀ i j, i < d → j < d → Del i j = Del j i :=
    fun i j hi hj => of_decide_eq_true (checkAll2_spec hsym_b i j hi hj)
  have hdd : ∀ i, i < d → offAbsRowSum d Del i ≤ Del i i :=
    fun i hi => of_decide_eq_true (checkAll1_spec hdd_b i hi)
  let P : Int := prodRange d sc
  have hP : 0 < P := prodRange_pos hsc
  -- Define scaled PSD matrix Ms_M i j = prodExcept i * prodExcept j * M i j!
  let M' : Nat → Nat → Int := fun i j => prodExcept d sc i * prodExcept d sc j * M i j
  have hM'psd : ∀ v : Nat → Int, 0 ≤ quadFn d M' v := by
    intro v
    have hq := hMpsd (fun i => prodExcept d sc i * v i)
    have heq : quadFn d M' v = quadFn d M (fun i => prodExcept d sc i * v i) := by
      unfold quadFn M'
      exact sumRange_congr (fun i _ => sumRange_congr (fun j _ => by
        let pi := prodExcept d sc i; let pj := prodExcept d sc j; let m := M i j
        show pi * pj * m * v i * v j = m * (pi * v i) * (pj * v j)
        calc pi * pj * m * v i * v j
            = (m * (pi * pj)) * (v i * v j) := by rw [Int.mul_comm (pi * pj) m, Int.mul_assoc (m * (pi * pj))]
          _ = m * (pi * (pj * (v i * v j))) := by rw [Int.mul_assoc m, Int.mul_assoc pi]
          _ = m * (pi * (v i * (pj * v j))) := by rw [← Int.mul_assoc pj (v i), Int.mul_comm pj (v i), Int.mul_assoc (v i)]
          _ = m * (pi * v i) * (pj * v j) := by rw [← Int.mul_assoc pi (v i), ← Int.mul_assoc m]))
    rw [heq]; exact hq
  -- 1. <U^T U, M'> = ∑_k quadFn d M' (U k) ≥ 0!
  have hutu_f : 0 ≤ sumRange d (fun i => sumRange d (fun j => utuFn d U i j * M' i j)) := by
    have heq : sumRange d (fun i => sumRange d (fun j => utuFn d U i j * M' i j)) =
        sumRange d (fun k => quadFn d M' (fun i => U k i)) := by
      unfold utuFn quadFn
      have h1 : sumRange d (fun i => sumRange d (fun j => sumRange d (fun k => U k i * U k j) * M' i j)) =
          sumRange d (fun i => sumRange d (fun j => sumRange d (fun k => M' i j * U k i * U k j))) :=
        sumRange_congr (fun i _ => sumRange_congr (fun j _ => by
          rw [← sumRange_mul_right]
          exact sumRange_congr (fun k _ => by
            rw [Int.mul_comm (U k i * U k j) (M' i j), ← Int.mul_assoc])))
      rw [h1]
      have hs1 := sumRange_congr (n := d) (fun i _ => sumRange_swap d d (fun j k => M' i j * U k i * U k j))
      rw [hs1, sumRange_swap]
    rw [heq]
    exact sumRange_nonneg (fun k _ => hM'psd (fun i => U k i))
  -- 2. <Del, M'> ≥ 0 (since Del is symmetric diag-dom and M' is PSD -> M' i i ≥ 0 and |a|*(M'ii+M'jj) + 2*a*M'ij ≥ 0!)
  have hM'diag : ∀ i, i < d → 0 ≤ M' i i := by
    intro i hi
    have hq := hM'psd (fun k => if k = i then 1 else 0)
    have heq : quadFn d M' (fun k => if k = i then 1 else 0) = M' i i := by
      unfold quadFn
      have hi1 : sumRange d (fun a => sumRange d (fun b =>
          M' a b * (if a = i then 1 else 0) * (if b = i then 1 else 0))) =
        sumRange d (fun a => if a = i then M' i i else 0) :=
        sumRange_congr (fun a _ => by
          by_cases ha : a = i
          · subst ha
            have hb : sumRange d (fun b => M' a b * (if a = a then 1 else 0) * (if b = a then 1 else 0)) =
                sumRange d (fun b => if b = a then M' a a else 0) :=
              sumRange_congr (fun b _ => by
                by_cases hba : b = a
                · subst hba; simp
                · simp [hba])
            rw [hb, sumRange_single hi, ite_eq_left rfl]
          · simp only [ite_eq_right ha, Int.mul_zero, Int.zero_mul]
            exact sumRange_eq_zero (fun _ _ => rfl))
      rw [hi1, sumRange_single hi]
    rw [← heq]; exact hq
  have hM'pair : ∀ a i j, i < d → j < d → i ≠ j →
      0 ≤ iabs a * M' i i + iabs a * M' j j + 2 * a * M' i j := by
    intro a i j hi hj hij
    have hM'sym : M' i j = M' j i := by
      simp only [M', hMsym i j hi hj]; rw [Int.mul_comm (prodExcept d sc i) (prodExcept d sc j)]
    have eval_pm : ∀ (sgn : Int), sgn * sgn = 1 →
        0 ≤ M' i i + M' j j + 2 * sgn * M' i j := by
      intro sgn hsgn
      let e : Nat → Int := fun k => if k = i then 1 else if k = j then sgn else 0
      have hq := hM'psd e
      have heq : quadFn d M' e = M' i i + M' j j + 2 * sgn * M' i j := by
        unfold quadFn
        have inner : ∀ r, r < d →
            sumRange d (fun c => M' r c * e r * e c) =
            (M' r i + sgn * M' r j) * e r := by
          intro r _
          have hs : sumRange d (fun c => M' r c * e r * e c) =
              sumRange d (fun c => if c = i then M' r i * e r else 0) +
              sumRange d (fun c => if c = j then sgn * M' r j * e r else 0) := by
            rw [← sumRange_add]
            exact sumRange_congr (fun c _ => by
              simp only [e]
              by_cases hci : c = i
              · subst hci; simp [hij]
              · by_cases hcj : c = j
                · subst hcj; simp [hci]
                  rw [Int.mul_comm sgn (M' r c), Int.mul_assoc (M' r c), Int.mul_comm (e r) sgn, ← Int.mul_assoc]
                · simp [hci, hcj])
          rw [hs, sumRange_single hi, sumRange_single hj, Int.add_mul]
        rw [sumRange_congr inner]
        have hs2 : sumRange d (fun r => (M' r i + sgn * M' r j) * e r) =
            sumRange d (fun r => if r = i then M' i i + sgn * M' i j else 0) +
            sumRange d (fun r => if r = j then (M' j i + sgn * M' j j) * sgn else 0) := by
          rw [← sumRange_add]
          exact sumRange_congr (fun r _ => by
            simp only [e]
            by_cases hri : r = i
            · subst hri; simp [hij]
            · by_cases hrj : r = j
              · subst hrj; simp [hri]
              · simp [hri, hrj])
        rw [hs2, sumRange_single hi, sumRange_single hj, Int.add_mul, ← hM'sym]
        have hsq1 : sgn * M' j j * sgn = M' j j := by
          rw [Int.mul_comm sgn (M' j j), Int.mul_assoc, hsgn, Int.mul_one]
        have h2s : sgn * M' i j + M' i j * sgn = 2 * sgn * M' i j := by
          rw [Int.mul_comm (M' i j) sgn, Int.two_mul, Int.add_mul]
        omega
      rw [← heq]; exact hq
    unfold iabs
    split
    · rename_i ha
      have hp := Int.mul_nonneg ha (eval_pm 1 rfl)
      rw [Int.mul_add, Int.mul_add] at hp
      have : a * (2 * 1 * M' i j) = 2 * a * M' i j := by
        rw [Int.mul_one, ← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
      omega
    · rename_i ha
      have hp := Int.mul_nonneg (show 0 ≤ -a by omega) (eval_pm (-1) rfl)
      rw [Int.mul_add, Int.mul_add] at hp
      have : (-a) * (2 * (-1) * M' i j) = 2 * a * M' i j := by
        have h2n : (2 : Int) * (-1) = -2 := rfl
        rw [h2n, ← Int.mul_assoc, Int.neg_mul_neg, Int.mul_comm a 2]
      omega
  have hdel_f : 0 ≤ sumRange d (fun i => sumRange d (fun j => Del i j * M' i j)) := by
    have ht1 : 0 ≤ sumRange d (fun i => 2 * (Del i i - offAbsRowSum d Del i) * M' i i) :=
      sumRange_nonneg (fun i hi => Int.mul_nonneg (by have := hdd i hi; omega) (hM'diag i hi))
    have ht2 : 0 ≤ sumRange d (fun i => sumRange d (fun j =>
        if j = i then 0 else iabs (Del i j) * M' i i + iabs (Del i j) * M' j j + 2 * Del i j * M' i j)) :=
      sumRange_nonneg (fun i hi => sumRange_nonneg (fun j hj => by
        by_cases hji : j = i
        · rw [ite_eq_left hji]; exact Int.le_refl 0
        · rw [ite_eq_right hji]; exact hM'pair (Del i j) i j hi hj (fun h => hji h.symm)))
    have hsplit :
        sumRange d (fun i => sumRange d (fun j =>
          if j = i then 0 else iabs (Del i j) * M' i i + iabs (Del i j) * M' j j + 2 * Del i j * M' i j)) =
        sumRange d (fun i => offAbsRowSum d Del i * M' i i) +
        sumRange d (fun j => offAbsRowSum d Del j * M' j j) +
        sumRange d (fun i => sumRange d (fun j => if j = i then 0 else 2 * Del i j * M' i j)) := by
      have hs : sumRange d (fun i => sumRange d (fun j =>
          if j = i then 0 else iabs (Del i j) * M' i i + iabs (Del i j) * M' j j + 2 * Del i j * M' i j)) =
        sumRange d (fun i => sumRange d (fun j => if j = i then 0 else iabs (Del i j) * M' i i)) +
        sumRange d (fun i => sumRange d (fun j => if j = i then 0 else iabs (Del i j) * M' j j)) +
        sumRange d (fun i => sumRange d (fun j => if j = i then 0 else 2 * Del i j * M' i j)) := by
        rw [← sumRange_add, ← sumRange_add]
        exact sumRange_congr (fun i _ => by rw [← sumRange_add, ← sumRange_add]; exact sumRange_congr (fun j _ => by split <;> omega))
      rw [hs]
      congr 1; congr 1
      · exact sumRange_congr (fun i _ => by unfold offAbsRowSum; rw [← sumRange_mul_right]; exact sumRange_congr (fun j _ => by split <;> simp))
      · rw [sumRange_swap]
        exact sumRange_congr (fun j hj => by
          unfold offAbsRowSum; rw [← sumRange_mul_right]
          exact sumRange_congr (fun i hi => by
            by_cases hji : j = i
            · rw [ite_eq_left hji, ite_eq_left hji.symm]; simp
            · rw [ite_eq_right hji, ite_eq_right (fun h => hji h.symm), hsym i j hi hj]))
    have h2eq : 2 * sumRange d (fun i => sumRange d (fun j => Del i j * M' i j)) =
        sumRange d (fun i => 2 * (Del i i - offAbsRowSum d Del i) * M' i i) +
        sumRange d (fun i => offAbsRowSum d Del i * M' i i) +
        sumRange d (fun j => offAbsRowSum d Del j * M' j j) +
        sumRange d (fun i => sumRange d (fun j => if j = i then 0 else 2 * Del i j * M' i j)) := by
      have hAB : sumRange d (fun i => 2 * (Del i i - offAbsRowSum d Del i) * M' i i) +
          sumRange d (fun i => offAbsRowSum d Del i * M' i i) +
          sumRange d (fun j => offAbsRowSum d Del j * M' j j) =
          sumRange d (fun i => 2 * Del i i * M' i i) := by
        rw [← sumRange_add, ← sumRange_add]
        exact sumRange_congr (fun i _ => by
          rw [Int.mul_sub, Int.sub_mul]
          have : 2 * offAbsRowSum d Del i * M' i i = offAbsRowSum d Del i * M' i i + offAbsRowSum d Del i * M' i i := by
            rw [Int.two_mul, Int.add_mul]
          omega)
      rw [hAB, ← sumRange_mul_left, ← sumRange_add]
      exact sumRange_congr (fun i hi => by
        rw [← sumRange_mul_left]
        have hd : sumRange d (fun j => if j = i then 2 * Del i i * M' i i else 0) = 2 * Del i i * M' i i :=
          sumRange_single hi _
        rw [← hd, ← sumRange_add]
        exact sumRange_congr (fun j _ => by
          by_cases hji : j = i
          · subst hji; rw [ite_eq_left rfl, ite_eq_left rfl, ← Int.mul_assoc]; omega
          · rw [ite_eq_right hji, ite_eq_right hji, ← Int.mul_assoc]; omega))
    rw [hsplit] at ht2
    have h2nn : 0 ≤ 2 * sumRange d (fun i => sumRange d (fun j => Del i j * M' i j)) := by rw [h2eq]; omega
    omega
  -- Combine <U^T U + Del, M'> = s^2 * <Ws, M'> and scale by g to cancel P^2 * s^2!
  have hcomb : sumRange d (fun i => sumRange d (fun j => utuFn d U i j * M' i j)) +
      sumRange d (fun i => sumRange d (fun j => Del i j * M' i j)) =
      s * s * sumRange d (fun i => sumRange d (fun j => Ws i j * M' i j)) := by
    rw [← sumRange_add, ← sumRange_mul_left]
    exact sumRange_congr (fun i hi => by
      rw [← sumRange_add, ← sumRange_mul_left]
      exact sumRange_congr (fun j hj => by
        rw [hdel_eq i j hi hj, Int.sub_mul, ← Int.mul_assoc (s * s)]; omega))
  have hWs_nn : 0 ≤ s * s * sumRange d (fun i => sumRange d (fun j => Ws i j * M' i j)) := by rw [← hcomb]; omega
  have hWs_eq : g * sumRange d (fun i => sumRange d (fun j => Ws i j * M' i j)) =
      P * P * sumRange d (fun i => sumRange d (fun j => W i j * M i j)) := by
    rw [← sumRange_mul_left, ← sumRange_mul_left]
    exact sumRange_congr (fun i hi => by
      rw [← sumRange_mul_left, ← sumRange_mul_left]
      exact sumRange_congr (fun j hj => by
        have hscij := hscale i j hi hj
        have hpi : prodExcept d sc i * sc i = P := prodExcept_mul_self hi sc
        have hpj : prodExcept d sc j * sc j = P := prodExcept_mul_self hj sc
        let qi := prodExcept d sc i; let qj := prodExcept d sc j
        let si := sc i; let sj := sc j
        show g * (Ws i j * (qi * qj * M i j)) = P * P * (W i j * M i j)
        calc g * (Ws i j * (qi * qj * M i j))
            = (Ws i j * g) * (qi * qj * M i j) := by rw [← Int.mul_assoc, Int.mul_comm g (Ws i j)]
          _ = (W i j * si * sj) * (qi * qj * M i j) := by rw [hscij]
          _ = (qi * si) * (qj * sj) * (W i j * M i j) := by
                calc (W i j * si * sj) * (qi * qj * M i j)
                    = (W i j * (si * sj)) * ((qi * qj) * M i j) := by rw [Int.mul_assoc (W i j)]
                  _ = ((si * sj) * (qi * qj)) * (W i j * M i j) := by
                        rw [Int.mul_comm (W i j) (si * sj), Int.mul_assoc (si * sj),
                            ← Int.mul_assoc (W i j) (qi * qj), Int.mul_comm (W i j) (qi * qj),
                            Int.mul_assoc (qi * qj), ← Int.mul_assoc (si * sj)]
                  _ = (qi * si) * (qj * sj) * (W i j * M i j) := by
                        congr 1
                        calc (si * sj) * (qi * qj)
                            = si * (sj * (qi * qj)) := by rw [Int.mul_assoc]
                          _ = si * (qi * (sj * qj)) := by rw [← Int.mul_assoc sj qi, Int.mul_comm sj qi, Int.mul_assoc qi]
                          _ = (qi * si) * (qj * sj) := by rw [← Int.mul_assoc si qi, Int.mul_comm si qi, Int.mul_comm sj qj]
          _ = P * P * (W i j * M i j) := by rw [hpi, hpj]))
  have h1 : 0 ≤ g * (s * s * sumRange d (fun i => sumRange d (fun j => Ws i j * M' i j))) :=
    Int.mul_nonneg (by omega) hWs_nn
  have h2 : g * (s * s * sumRange d (fun i => sumRange d (fun j => Ws i j * M' i j))) =
      (s * s) * (g * sumRange d (fun i => sumRange d (fun j => Ws i j * M' i j))) := by
    rw [← Int.mul_assoc, Int.mul_comm g (s * s), Int.mul_assoc]
  rw [h2, hWs_eq, ← Int.mul_assoc (s * s) (P * P)] at h1
  exact mul_nonneg_cancel_left (Int.mul_pos (Int.mul_pos hs hs) (Int.mul_pos hP hP)) h1


/-! ## Section 2. Exact Link 1 Moment Vector & 6 Small PSD Gram Matrices (`p = 1/6`, `D = 1,399,680,000`) -/

def D_cap3 : Nat := 1399680000
def muByOrbit : Nat → Int
  | 0 => 1399680000
  | 1 => 233280000
  | 2 => 39795222
  | 3 => 6831462
  | 4 => 1672530
  | 5 => 1177644
  | 6 => 178728
  | 7 => 287106
  | 8 => 203810
  | 9 => 55200
  | 10 => 99084
  | 11 => 99084
  | 12 => 49816
  | 13 => 31064
  | 14 => 37350
  | 15 => 37350
  | 16 => 35500
  | _ => 0

theorem muByOrbit_nonneg : ∀ oid, 0 ≤ muByOrbit oid := by
  intro oid; unfold muByOrbit
  match oid with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => decide
  | _ + 17 => exact Int.le_refl 0

def M_Glob : Nat → Nat → Int
  | 0, j => match j with | 0 => 1399680000 | 1 => 233280000 | 2 => 39795222 | 3 => 6831462 | _ => 0
  | 1, j => match j with | 0 => 233280000 | 1 => 39795222 | 2 => 6831462 | 3 => 1177644 | _ => 0
  | 2, j => match j with | 0 => 39795222 | 1 => 6831462 | 2 => 1177644 | 3 => 203810 | _ => 0
  | 3, j => match j with | 0 => 6831462 | 1 => 1177644 | 2 => 203810 | 3 => 35500 | _ => 0
  | _, _ => 0

def Ms_Glob : Nat → Nat → Int
  | 0, j => match j with | 0 => 6480000 | 1 => 6480000 | 2 => 6632537 | 3 => 6831462 | _ => 0
  | 1, j => match j with | 0 => 6480000 | 1 => 6632537 | 2 => 6831462 | 3 => 7065864 | _ => 0
  | 2, j => match j with | 0 => 6632537 | 1 => 6831462 | 2 => 7065864 | 3 => 7337160 | _ => 0
  | 3, j => match j with | 0 => 6831462 | 1 => 7065864 | 2 => 7337160 | 3 => 7668000 | _ => 0
  | _, _ => 0

def U_Glob : Nat → Nat → Int
  | 0, j => match j with | 0 => 50908 | 1 => 50915 | 2 => 52114 | 3 => 53677 | _ => 0
  | 1, j => match j with | 1 => 7762 | 2 => 10201 | 3 => 12027 | _ => 0
  | 2, j => match j with | 2 => 2459 | 3 => 6042 | _ => 0
  | 3, j => match j with | 3 => 2107 | _ => 0
  | _, _ => 0

def Del_Glob : Nat → Nat → Int
  | 0, j => match j with | 0 => 375536 | 1 => 19180 | 2 => -4712 | 3 => -3916 | _ => 0
  | 1, j => match j with | 0 => 19180 | 1 => 428931 | 2 => 20328 | 3 => 27571 | _ => 0
  | 2, j => match j with | 0 => -4712 | 1 => 20328 | 2 => 369522 | 3 => -3883 | _ => 0
  | 3, j => match j with | 0 => -3916 | 1 => 27571 | 2 => -3883 | 3 => 385729 | _ => 0
  | _, _ => 0

def sc_Glob : Nat → Int
  | 0 => 1
  | 1 => 6
  | 2 => 36
  | 3 => 216
  | _ => 0

theorem psd_Glob_chk : verifyCholeskyDD 4 216 20 sc_Glob M_Glob Ms_Glob U_Glob Del_Glob = true := by decide
theorem psd_Glob (v : Nat → Int) : 0 ≤ quadFn 4 M_Glob v :=
  quadFn_nonneg_of_cholesky_dd psd_Glob_chk v

def M_Pt : Nat → Nat → Int
  | 0, j => match j with | 0 => 193484778 | 1 => 32963760 | 2 => -6831462 | 3 => 5653818 | 4 => -1177644 | 5 => 494886 | _ => 0
  | 1, j => match j with | 0 => 32963760 | 1 => 5653818 | 2 => -1177644 | 3 => 973834 | 4 => -203810 | 5 => 83296 | _ => 0
  | 2, j => match j with | 0 => -6831462 | 1 => -1177644 | 2 => 494886 | 3 => -203810 | 4 => 83296 | 5 => -25082 | _ => 0
  | 3, j => match j with | 0 => 5653818 | 1 => 973834 | 2 => -203810 | 3 => 168310 | 4 => -35500 | 5 => 14316 | _ => 0
  | 4, j => match j with | 0 => -1177644 | 1 => -203810 | 2 => 83296 | 3 => -35500 | 4 => 14316 | 5 => -4436 | _ => 0
  | 5, j => match j with | 0 => 494886 | 1 => 83296 | 2 => -25082 | 3 => 14316 | 4 => -4436 | 5 => 1850 | _ => 0
  | _, _ => 0

def Ms_Pt : Nat → Nat → Int
  | 0, j => match j with | 0 => 32247463 | 1 => 32963760 | 2 => -6831462 | 3 => 33922908 | 4 => -7065864 | 5 => 2969316 | _ => 0
  | 1, j => match j with | 0 => 32963760 | 1 => 33922908 | 2 => -7065864 | 3 => 35058024 | 4 => -7337160 | 5 => 2998656 | _ => 0
  | 2, j => match j with | 0 => -6831462 | 1 => -7065864 | 2 => 2969316 | 3 => -7337160 | 4 => 2998656 | 5 => -902952 | _ => 0
  | 3, j => match j with | 0 => 33922908 | 1 => 35058024 | 2 => -7337160 | 3 => 36354960 | 4 => -7668000 | 5 => 3092256 | _ => 0
  | 4, j => match j with | 0 => -7065864 | 1 => -7337160 | 2 => 2998656 | 3 => -7668000 | 4 => 3092256 | 5 => -958176 | _ => 0
  | 5, j => match j with | 0 => 2969316 | 1 => 2998656 | 2 => -902952 | 3 => 3092256 | 4 => -958176 | 5 => 399600 | _ => 0
  | _, _ => 0

def U_Pt : Nat → Nat → Int
  | 0, j => match j with | 0 => 113572 | 1 => 116098 | 2 => -24060 | 3 => 119477 | 4 => -24886 | 5 => 10458 | _ => 0
  | 1, j => match j with | 1 => 9479 | 2 => -3478 | 3 => 16052 | 4 => -4815 | 5 => -1550 | _ => 0
  | 2, j => match j with | 2 => 24419 | 3 => -179 | 4 => 23914 | 5 => -4707 | _ => 0
  | 3, j => match j with | 3 => 3030 | 4 => -4071 | 5 => 3780 | _ => 0
  | 4, j => match j with | 4 => 2346 | 5 => -1072 | _ => 0
  | 5, j => match j with | 5 => 3165 | _ => 0
  | _, _ => 0

def Del_Pt : Nat → Nat → Int
  | 0, j => match j with | 0 => 386016 | 1 => 21944 | 2 => -42480 | 3 => -78644 | 4 => 7192 | 5 => -9576 | _ => 0
  | 1, j => match j with | 0 => 21944 | 1 => 566155 | 2 => -59758 | 3 => 11946 | 4 => -7787 | 5 => 1966 | _ => 0
  | 2, j => match j with | 0 => -42480 | 1 => -59758 | 2 => 458755 | 3 => -47523 | 4 => 2704 | 5 => -11987 | _ => 0
  | 3, j => match j with | 0 => -78644 | 1 => 11946 | 2 => -47523 | 3 => 350826 | 4 => 10738 | 5 => -3419 | _ => 0
  | 4, j => match j with | 0 => 7192 | 1 => -7787 | 2 => 2704 | 3 => 10738 | 4 => 449026 | 5 => -9372 | _ => 0
  | 5, j => match j with | 0 => -9576 | 1 => 1966 | 2 => -11987 | 3 => -3419 | 4 => -9372 | 5 => 457078 | _ => 0
  | _, _ => 0

def sc_Pt : Nat → Int
  | 0 => 6
  | 1 => 36
  | 2 => 36
  | 3 => 216
  | 4 => 216
  | 5 => 216
  | _ => 0

theorem psd_Pt_chk : verifyCholeskyDD 6 216 20 sc_Pt M_Pt Ms_Pt U_Pt Del_Pt = true := by decide
theorem psd_Pt (v : Nat → Int) : 0 ≤ quadFn 6 M_Pt v :=
  quadFn_nonneg_of_cholesky_dd psd_Pt_chk v

def M_Dir : Nat → Nat → Int
  | 0, j => match j with | 0 => 494886 | 1 => 83296 | 2 => -25082 | _ => 0
  | 1, j => match j with | 0 => 83296 | 1 => 14316 | 2 => -4436 | _ => 0
  | 2, j => match j with | 0 => -25082 | 1 => -4436 | 2 => 1850 | _ => 0
  | _, _ => 0

def Ms_Dir : Nat → Nat → Int
  | 0, j => match j with | 0 => 82481 | 1 => 83296 | 2 => -25082 | _ => 0
  | 1, j => match j with | 0 => 83296 | 1 => 85896 | 2 => -26616 | _ => 0
  | 2, j => match j with | 0 => -25082 | 1 => -26616 | 2 => 11100 | _ => 0
  | _, _ => 0

def U_Dir : Nat → Nat → Int
  | 0, j => match j with | 0 => 5732 | 1 => 5812 | 2 => -1750 | _ => 0
  | 1, j => match j with | 1 => 664 | 2 => -713 | _ => 0
  | 2, j => match j with | 2 => 857 | _ => 0
  | _, _ => 0

def Del_Dir : Nat → Nat → Int
  | 0, j => match j with | 0 => 136576 | 1 => 4016 | 2 => -1800 | _ => 0
  | 1, j => match j with | 0 => 4016 | 1 => 138160 | 2 => -1968 | _ => 0
  | 2, j => match j with | 0 => -1800 | 1 => -1968 | 2 => 134682 | _ => 0
  | _, _ => 0

def sc_Dir : Nat → Int
  | 0 => 36
  | 1 => 216
  | 2 => 216
  | _ => 0

theorem psd_Dir_chk : verifyCholeskyDD 3 7776 20 sc_Dir M_Dir Ms_Dir U_Dir Del_Dir = true := by decide
theorem psd_Dir (v : Nat → Int) : 0 ≤ quadFn 3 M_Dir v :=
  quadFn_nonneg_of_cholesky_dd psd_Dir_chk v

def M_Op : Nat → Nat → Int
  | 0, j => match j with | 0 => 4389336 | 1 => -829440 | 2 => -827064 | 3 => 752004 | 4 => -142140 | 5 => 59112 | 6 => 58752 | 7 => -152802 | 8 => -142596 | 9 => -151344 | 10 => -41232 | 11 => 25674 | 12 => 23988 | 13 => 60480 | 14 => 59652 | 15 => -42516 | 16 => -41064 | 17 => 23040 | _ => 0
  | 1, j => match j with | 0 => -829440 | 1 => 4385448 | 2 => -829008 | 3 => -142236 | 4 => 752292 | 5 => -154692 | 6 => 58824 | 7 => 57276 | 8 => -142020 | 9 => 24120 | 10 => 23508 | 11 => -42156 | 12 => -154800 | 13 => 23832 | 14 => -42120 | 15 => -41292 | 16 => 58284 | 17 => 59328 | _ => 0
  | 2, j => match j with | 0 => -827064 | 1 => -829008 | 2 => 4385016 | 3 => -142308 | 4 => -142020 | 5 => 24876 | 6 => -41760 | 7 => 25740 | 8 => 752400 | 9 => 58464 | 10 => -41076 | 11 => -41616 | 12 => 58716 | 13 => -154800 | 14 => 59040 | 15 => 23616 | 16 => 58824 | 17 => -155232 | _ => 0
  | 3, j => match j with | 0 => 752004 | 1 => -142236 | 2 => -142308 | 3 => 129480 | 4 => -24549 | 5 => 9726 | 6 => 9894 | 7 => -26640 | 8 => -24486 | 9 => -26688 | 10 => -7158 | 11 => 4158 | 12 => 4236 | 13 => 9600 | 14 => 9786 | 15 => -7026 | 16 => -7206 | 17 => 4476 | _ => 0
  | 4, j => match j with | 0 => -142140 | 1 => 752292 | 2 => -142020 | 3 => -24549 | 4 => 129498 | 5 => -26616 | 6 => 9822 | 7 => 10086 | 8 => -24528 | 9 => 4176 | 10 => 4368 | 11 => -7116 | 12 => -26436 | 13 => 4464 | 14 => -7074 | 15 => -7146 | 16 => 9954 | 17 => 9810 | _ => 0
  | 5, j => match j with | 0 => 59112 | 1 => -154692 | 2 => 24876 | 3 => 9726 | 4 => -26616 | 5 => 10494 | 6 => -3060 | 7 => -3120 | 8 => 4260 | 9 => -2388 | 10 => -2190 | 11 => 1974 | 12 => 5028 | 13 => 3291 | 14 => -126 | 15 => -48 | 16 => -2058 | 17 => -1710 | _ => 0
  | 6, j => match j with | 0 => 58752 | 1 => 58824 | 2 => -41760 | 3 => 9894 | 4 => 9822 | 5 => -3060 | 6 => 10962 | 7 => -2826 | 8 => -7194 | 9 => -2022 | 10 => -1878 | 11 => -1986 | 12 => -1980 | 13 => -186 | 14 => 2889 | 15 => -186 | 16 => 3132 | 17 => -186 | _ => 0
  | 7, j => match j with | 0 => -152802 | 1 => 57276 | 2 => 25740 | 3 => -26640 | 4 => 10086 | 5 => -3120 | 6 => -2826 | 7 => 10932 | 8 => 4008 | 9 => 6084 | 10 => 2544 | 11 => -1752 | 12 => -2052 | 13 => -1974 | 14 => -1956 | 15 => 54 | 16 => 198 | 17 => 3036 | _ => 0
  | 8, j => match j with | 0 => -142596 | 1 => -142020 | 2 => 752400 | 3 => -24486 | 4 => -24528 | 5 => 4260 | 6 => -7194 | 7 => 4008 | 8 => 129468 | 9 => 9912 | 10 => -7278 | 11 => -7224 | 12 => 9966 | 13 => -26628 | 14 => 9798 | 15 => 4284 | 16 => 9846 | 17 => -26430 | _ => 0
  | 9, j => match j with | 0 => -151344 | 1 => 24120 | 2 => 58464 | 3 => -26688 | 4 => 4176 | 5 => -2388 | 6 => -2022 | 7 => 6084 | 8 => 9912 | 9 => 11178 | 10 => 474 | 11 => -1416 | 12 => 3066 | 13 => -2814 | 14 => -2850 | 15 => 2130 | 16 => 198 | 17 => -2100 | _ => 0
  | 10, j => match j with | 0 => -41232 | 1 => 23508 | 2 => -41076 | 3 => -7158 | 4 => 4368 | 5 => -2190 | 6 => -1878 | 7 => 2544 | 8 => -7278 | 9 => 474 | 10 => 3075 | 11 => 162 | 12 => -2064 | 13 => 132 | 14 => 138 | 15 => -18 | 16 => -2076 | 17 => 1914 | _ => 0
  | 11, j => match j with | 0 => 25674 | 1 => -42156 | 2 => -41616 | 3 => 4158 | 4 => -7116 | 5 => 1974 | 6 => -1986 | 7 => -1752 | 8 => -7224 | 9 => -1416 | 10 => 162 | 11 => 3606 | 12 => -246 | 13 => 2208 | 14 => -1884 | 15 => -174 | 16 => 18 | 17 => -426 | _ => 0
  | 12, j => match j with | 0 => 23988 | 1 => -154800 | 2 => 58716 | 3 => 4236 | 4 => -26436 | 5 => 5028 | 6 => -1980 | 7 => -2052 | 8 => 9966 | 9 => 3066 | 10 => -2064 | 11 => -246 | 12 => 10920 | 13 => -1506 | 14 => 42 | 15 => 2538 | 16 => -3072 | 17 => -3096 | _ => 0
  | 13, j => match j with | 0 => 60480 | 1 => 23832 | 2 => -154800 | 3 => 9600 | 4 => 4464 | 5 => 3291 | 6 => -186 | 7 => -1974 | 8 => -26628 | 9 => -2814 | 10 => 132 | 11 => 2208 | 12 => -1506 | 13 => 10704 | 14 => -3048 | 15 => -2094 | 16 => -1800 | 17 => 4788 | _ => 0
  | 14, j => match j with | 0 => 59652 | 1 => -42120 | 2 => 59040 | 3 => 9786 | 4 => -7074 | 5 => -126 | 6 => 2889 | 7 => -1956 | 8 => 9798 | 9 => -2850 | 10 => 138 | 11 => -1884 | 12 => 42 | 13 => -3048 | 14 => 10902 | 15 => -1854 | 16 => 3372 | 17 => -1914 | _ => 0
  | 15, j => match j with | 0 => -42516 | 1 => -41292 | 2 => 23616 | 3 => -7026 | 4 => -7146 | 5 => -48 | 6 => -186 | 7 => 54 | 8 => 4284 | 9 => 2130 | 10 => -18 | 11 => -174 | 12 => 2538 | 13 => -2094 | 14 => -1854 | 15 => 2712 | 16 => -2052 | 17 => -2214 | _ => 0
  | 16, j => match j with | 0 => -41064 | 1 => 58284 | 2 => 58824 | 3 => -7206 | 4 => 9954 | 5 => -2058 | 6 => 3132 | 7 => 198 | 8 => 9846 | 9 => 198 | 10 => -2076 | 11 => 18 | 12 => -3072 | 13 => -1800 | 14 => 3372 | 15 => -2052 | 16 => 10776 | 17 => -3204 | _ => 0
  | 17, j => match j with | 0 => 23040 | 1 => 59328 | 2 => -155232 | 3 => 4476 | 4 => 9810 | 5 => -1710 | 6 => -186 | 7 => 3036 | 8 => -26430 | 9 => -2100 | 10 => 1914 | 11 => -426 | 12 => -3096 | 13 => 4788 | 14 => -1914 | 15 => -2214 | 16 => -3204 | 17 => 11052 | _ => 0
  | _, _ => 0

def Ms_Op : Nat → Nat → Int
  | 0, j => match j with | 0 => 121926 | 1 => -23040 | 2 => -22974 | 3 => 125334 | 4 => -23690 | 5 => 9852 | 6 => 9792 | 7 => -25467 | 8 => -23766 | 9 => -25224 | 10 => -6872 | 11 => 4279 | 12 => 3998 | 13 => 10080 | 14 => 9942 | 15 => -7086 | 16 => -6844 | 17 => 3840 | _ => 0
  | 1, j => match j with | 0 => -23040 | 1 => 121818 | 2 => -23028 | 3 => -23706 | 4 => 125382 | 5 => -25782 | 6 => 9804 | 7 => 9546 | 8 => -23670 | 9 => 4020 | 10 => 3918 | 11 => -7026 | 12 => -25800 | 13 => 3972 | 14 => -7020 | 15 => -6882 | 16 => 9714 | 17 => 9888 | _ => 0
  | 2, j => match j with | 0 => -22974 | 1 => -23028 | 2 => 121806 | 3 => -23718 | 4 => -23670 | 5 => 4146 | 6 => -6960 | 7 => 4290 | 8 => 125400 | 9 => 9744 | 10 => -6846 | 11 => -6936 | 12 => 9786 | 13 => -25800 | 14 => 9840 | 15 => 3936 | 16 => 9804 | 17 => -25872 | _ => 0
  | 3, j => match j with | 0 => 125334 | 1 => -23706 | 2 => -23718 | 3 => 129480 | 4 => -24549 | 5 => 9726 | 6 => 9894 | 7 => -26640 | 8 => -24486 | 9 => -26688 | 10 => -7158 | 11 => 4158 | 12 => 4236 | 13 => 9600 | 14 => 9786 | 15 => -7026 | 16 => -7206 | 17 => 4476 | _ => 0
  | 4, j => match j with | 0 => -23690 | 1 => 125382 | 2 => -23670 | 3 => -24549 | 4 => 129498 | 5 => -26616 | 6 => 9822 | 7 => 10086 | 8 => -24528 | 9 => 4176 | 10 => 4368 | 11 => -7116 | 12 => -26436 | 13 => 4464 | 14 => -7074 | 15 => -7146 | 16 => 9954 | 17 => 9810 | _ => 0
  | 5, j => match j with | 0 => 9852 | 1 => -25782 | 2 => 4146 | 3 => 9726 | 4 => -26616 | 5 => 10494 | 6 => -3060 | 7 => -3120 | 8 => 4260 | 9 => -2388 | 10 => -2190 | 11 => 1974 | 12 => 5028 | 13 => 3291 | 14 => -126 | 15 => -48 | 16 => -2058 | 17 => -1710 | _ => 0
  | 6, j => match j with | 0 => 9792 | 1 => 9804 | 2 => -6960 | 3 => 9894 | 4 => 9822 | 5 => -3060 | 6 => 10962 | 7 => -2826 | 8 => -7194 | 9 => -2022 | 10 => -1878 | 11 => -1986 | 12 => -1980 | 13 => -186 | 14 => 2889 | 15 => -186 | 16 => 3132 | 17 => -186 | _ => 0
  | 7, j => match j with | 0 => -25467 | 1 => 9546 | 2 => 4290 | 3 => -26640 | 4 => 10086 | 5 => -3120 | 6 => -2826 | 7 => 10932 | 8 => 4008 | 9 => 6084 | 10 => 2544 | 11 => -1752 | 12 => -2052 | 13 => -1974 | 14 => -1956 | 15 => 54 | 16 => 198 | 17 => 3036 | _ => 0
  | 8, j => match j with | 0 => -23766 | 1 => -23670 | 2 => 125400 | 3 => -24486 | 4 => -24528 | 5 => 4260 | 6 => -7194 | 7 => 4008 | 8 => 129468 | 9 => 9912 | 10 => -7278 | 11 => -7224 | 12 => 9966 | 13 => -26628 | 14 => 9798 | 15 => 4284 | 16 => 9846 | 17 => -26430 | _ => 0
  | 9, j => match j with | 0 => -25224 | 1 => 4020 | 2 => 9744 | 3 => -26688 | 4 => 4176 | 5 => -2388 | 6 => -2022 | 7 => 6084 | 8 => 9912 | 9 => 11178 | 10 => 474 | 11 => -1416 | 12 => 3066 | 13 => -2814 | 14 => -2850 | 15 => 2130 | 16 => 198 | 17 => -2100 | _ => 0
  | 10, j => match j with | 0 => -6872 | 1 => 3918 | 2 => -6846 | 3 => -7158 | 4 => 4368 | 5 => -2190 | 6 => -1878 | 7 => 2544 | 8 => -7278 | 9 => 474 | 10 => 3075 | 11 => 162 | 12 => -2064 | 13 => 132 | 14 => 138 | 15 => -18 | 16 => -2076 | 17 => 1914 | _ => 0
  | 11, j => match j with | 0 => 4279 | 1 => -7026 | 2 => -6936 | 3 => 4158 | 4 => -7116 | 5 => 1974 | 6 => -1986 | 7 => -1752 | 8 => -7224 | 9 => -1416 | 10 => 162 | 11 => 3606 | 12 => -246 | 13 => 2208 | 14 => -1884 | 15 => -174 | 16 => 18 | 17 => -426 | _ => 0
  | 12, j => match j with | 0 => 3998 | 1 => -25800 | 2 => 9786 | 3 => 4236 | 4 => -26436 | 5 => 5028 | 6 => -1980 | 7 => -2052 | 8 => 9966 | 9 => 3066 | 10 => -2064 | 11 => -246 | 12 => 10920 | 13 => -1506 | 14 => 42 | 15 => 2538 | 16 => -3072 | 17 => -3096 | _ => 0
  | 13, j => match j with | 0 => 10080 | 1 => 3972 | 2 => -25800 | 3 => 9600 | 4 => 4464 | 5 => 3291 | 6 => -186 | 7 => -1974 | 8 => -26628 | 9 => -2814 | 10 => 132 | 11 => 2208 | 12 => -1506 | 13 => 10704 | 14 => -3048 | 15 => -2094 | 16 => -1800 | 17 => 4788 | _ => 0
  | 14, j => match j with | 0 => 9942 | 1 => -7020 | 2 => 9840 | 3 => 9786 | 4 => -7074 | 5 => -126 | 6 => 2889 | 7 => -1956 | 8 => 9798 | 9 => -2850 | 10 => 138 | 11 => -1884 | 12 => 42 | 13 => -3048 | 14 => 10902 | 15 => -1854 | 16 => 3372 | 17 => -1914 | _ => 0
  | 15, j => match j with | 0 => -7086 | 1 => -6882 | 2 => 3936 | 3 => -7026 | 4 => -7146 | 5 => -48 | 6 => -186 | 7 => 54 | 8 => 4284 | 9 => 2130 | 10 => -18 | 11 => -174 | 12 => 2538 | 13 => -2094 | 14 => -1854 | 15 => 2712 | 16 => -2052 | 17 => -2214 | _ => 0
  | 16, j => match j with | 0 => -6844 | 1 => 9714 | 2 => 9804 | 3 => -7206 | 4 => 9954 | 5 => -2058 | 6 => 3132 | 7 => 198 | 8 => 9846 | 9 => 198 | 10 => -2076 | 11 => 18 | 12 => -3072 | 13 => -1800 | 14 => 3372 | 15 => -2052 | 16 => 10776 | 17 => -3204 | _ => 0
  | 17, j => match j with | 0 => 3840 | 1 => 9888 | 2 => -25872 | 3 => 4476 | 4 => 9810 | 5 => -1710 | 6 => -186 | 7 => 3036 | 8 => -26430 | 9 => -2100 | 10 => 1914 | 11 => -426 | 12 => -3096 | 13 => 4788 | 14 => -1914 | 15 => -2214 | 16 => -3204 | 17 => 11052 | _ => 0
  | _, _ => 0

def U_Op : Nat → Nat → Int
  | 0, j => match j with | 0 => 349173 | 1 => -65984 | 2 => -65795 | 3 => 358945 | 4 => -67846 | 5 => 28215 | 6 => 28043 | 7 => -72935 | 8 => -68064 | 9 => -72239 | 10 => -19681 | 11 => 12255 | 12 => 11450 | 13 => 28868 | 14 => 28473 | 15 => -20294 | 16 => -19601 | 17 => 10997 | _ => 0
  | 1, j => match j with | 1 => 342724 | 2 => -79859 | 3 => -62 | 4 => 352777 | 5 => -69794 | 6 => 34005 | 7 => 13811 | 8 => -82169 | 9 => -2179 | 10 => 7643 | 11 => -18141 | 12 => -73075 | 13 => 17147 | 14 => -15001 | 15 => -23987 | 16 => 24570 | 17 => 30969 | _ => 0
  | 2, j => match j with | 2 => 333310 | 3 => -318 | 4 => 115 | 5 => 1286 | 6 => -7198 | 7 => 1783 | 8 => 343104 | 9 => 14452 | 10 => -22593 | 11 => -22737 | 12 => 14112 | 13 => -67598 | 14 => 31549 | 15 => 2056 | 16 => 31432 | 17 => -68031 | _ => 0
  | 3, j => match j with | 3 => 25180 | 4 => -6916 | 5 => -16109 | 6 => -6840 | 7 => -18223 | 8 => 1951 | 9 => -29929 | 10 => -3987 | 11 => -9893 | 12 => 5007 | 13 => -31078 | 14 => -16884 | 15 => 10226 | 16 => -6312 | 17 => 20207 | _ => 0
  | 4, j => match j with | 4 => 19780 | 5 => -9677 | 6 => -16083 | 7 => 7035 | 8 => -9334 | 9 => -8353 | 10 => 15751 | 11 => 2496 | 12 => 7732 | 13 => 8402 | 14 => 1487 | 15 => 498 | 16 => -4588 | 17 => -11186 | _ => 0
  | 5, j => match j with | 5 => 66840 | 6 => -25949 | 7 => -4877 | 8 => -818 | 9 => -16208 | 10 => -14722 | 11 => 3832 | 12 => -3859 | 13 => 49983 | 14 => -34030 | 15 => -14702 | 16 => 349 | 17 => 6671 | _ => 0
  | 6, j => match j with | 6 => 89356 | 7 => -15394 | 8 => -2007 | 9 => -6465 | 10 => -21315 | 11 => -20195 | 12 => 3848 | 13 => -9465 | 14 => 20739 | 15 => 10185 | 16 => 33177 | 17 => -21328 | _ => 0
  | 7, j => match j with | 7 => 69080 | 8 => -5308 | 9 => 2235 | 10 => 6658 | 11 => -15303 | 12 => -2252 | 13 => -7415 | 14 => 1546 | 15 => -12023 | 16 => -17332 | 17 => 53312 | _ => 0
  | 8, j => match j with | 8 => 15343 | 9 => -11496 | 10 => -6674 | 11 => -10131 | 12 => -3000 | 13 => 3962 | 14 => -16441 | 15 => 10149 | 16 => -20150 | 17 => 19979 | _ => 0
  | 9, j => match j with | 9 => 65837 | 10 => -16105 | 11 => -10140 | 12 => 55854 | 13 => 3597 | 14 => -36219 | 15 => 13113 | 16 => -27624 | 17 => 5122 | _ => 0
  | 10, j => match j with | 10 => 28833 | 11 => -19204 | 12 => -4974 | 13 => -18956 | 14 => 23335 | 15 => 7107 | 16 => -57017 | 17 => 4091 | _ => 0
  | 11, j => match j with | 11 => 35644 | 12 => -24193 | 13 => -13568 | 14 => -41279 | 15 => 6634 | 16 => 5382 | 17 => -17547 | _ => 0
  | 12, j => match j with | 12 => 37246 | 13 => 1669 | 14 => -23329 | 15 => 8170 | 16 => -7113 | 17 => -11169 | _ => 0
  | 13, j => match j with | 13 => 27363 | 14 => 290 | 15 => 8097 | 16 => -12319 | 17 => -11578 | _ => 0
  | 14, j => match j with | 14 => 51128 | 15 => -25110 | 16 => 51173 | 17 => 14971 | _ => 0
  | 15, j => match j with | 15 => 3850 | 16 => -5268 | 17 => 6604 | _ => 0
  | 16, j => match j with | 16 => 6012 | 17 => 2140 | _ => 0
  | 17, j => match j with | 17 => 13544 | _ => 0
  | _, _ => 0

def Del_Op : Nat → Nat → Int
  | 0, j => match j with | 0 => 4216071 | 1 => -168768 | 2 => -162465 | 3 => 97515 | 4 => -8642 | 5 => 83805 | 6 => 141561 | 7 => -67245 | 8 => 111072 | 9 => -91653 | 10 => 73813 | 11 => -115115 | 12 => -30850 | 13 => 73836 | 14 => -2829 | 15 => 116862 | 16 => 139973 | 17 => 144519 | _ => 0
  | 1, j => match j with | 0 => -168768 | 1 => 4371568 | 2 => 178636 | 3 => -124232 | 4 => 104988 | 5 => -182584 | 6 => 59692 | 7 => 95796 | 8 => 153380 | 9 => 177420 | 10 => -70636 | 11 => -9996 | 12 => 73100 | 13 => 137684 | 14 => -34844 | 15 => -158708 | 16 => -81064 | 17 => -193508 | _ => 0
  | 2, j => match j with | 0 => -162465 | 1 => 178636 | 2 => 4001994 | 3 => -172403 | 4 => 160223 | 5 => 90219 | 6 => -140140 | 7 => -117406 | 8 => -199291 | 9 => 26114 | 10 => -76228 | 11 => 65076 | 12 => -14395 | 13 => -198287 | 14 => -181014 | 15 => -106923 | 16 => -112085 | 17 => 113596 | _ => 0
  | 3, j => match j with | 0 => 97515 | 1 => -124232 | 2 => -172403 | 3 => 4349607 | 4 => 36094 | 5 => 73165 | 6 => 155911 | 7 => -68009 | 8 => 118894 | 9 => -99287 | 10 => 78497 | 11 => -120343 | 12 => -39544 | 13 => 86730 | 14 => 655 | 15 => 105764 | 16 => 135821 | 17 => 155795 | _ => 0
  | 4, j => match j with | 0 => -8642 | 1 => 104988 | 2 => 160223 | 3 => 36094 | 4 => 4215874 | 5 => -153846 | 6 => 67563 | 7 => 61230 | 8 => 125845 | 9 => 145285 | 10 => -82414 | 11 => 4174 | 12 => 82547 | 13 => 157871 | 14 => -23804 | 15 => -168689 | 16 => -98168 | 17 => -214194 | _ => 0
  | 5, j => match j with | 0 => 83805 | 1 => -182584 | 2 => 90219 | 3 => 73165 | 4 => -153846 | 5 => 4327733 | 6 => -21238 | 7 => -4911 | 8 => 69491 | 9 => -58535 | 10 => 3879 | 11 => -11422 | 12 => 9555 | 13 => -14942 | 14 => 53040 | 15 => 33976 | 16 => 53999 | 17 => 35898 | _ => 0
  | 6, j => match j with | 0 => 141561 | 1 => 59692 | 2 => -140140 | 3 => 155911 | 4 => 67563 | 5 => -21238 | 6 => 4145096 | 7 => -1240 | 8 => -124483 | 9 => -29843 | 10 => 43869 | 11 => 12850 | 12 => 23758 | 13 => 119790 | 14 => -39325 | 15 => -56219 | 16 => -55166 | 17 => 25135 | _ => 0
  | 7, j => match j with | 0 => -67245 | 1 => 95796 | 2 => -117406 | 3 => -68009 | 4 => 61230 | 5 => -4911 | 6 => -1240 | 7 => 4187246 | 8 => -156954 | 9 => -20450 | 10 => -28219 | 11 => 2422 | 12 => 14749 | 13 => 46214 | 14 => -38802 | 15 => -44237 | 16 => -2086 | 17 => -3445 | _ => 0
  | 8, j => match j with | 0 => 111072 | 1 => 153380 | 2 => -199291 | 3 => 118894 | 4 => 125845 | 5 => 69491 | 6 => -124483 | 7 => -156954 | 8 => 3982884 | 9 => -22869 | 10 => -84729 | 11 => 65866 | 12 => -7034 | 13 => -232914 | 14 => -151587 | 15 => -122169 | 16 => -149827 | 17 => 159693 | _ => 0
  | 9, j => match j with | 0 => -91653 | 1 => 177420 | 2 => 26114 | 3 => -99287 | 4 => 145285 | 5 => -58535 | 6 => -29843 | 7 => -20450 | 8 => -22869 | 9 => 4241585 | 10 => -42146 | 11 => -11889 | 12 => 15470 | 13 => -29268 | 14 => -63953 | 15 => -5766 | 16 => 10520 | 17 => -36411 | _ => 0
  | 10, j => match j with | 0 => 73813 | 1 => -70636 | 2 => -76228 | 3 => 78497 | 4 => -82414 | 5 => 3879 | 6 => 43869 | 7 => -28219 | 8 => -84729 | 9 => -42146 | 10 => 4158308 | 11 => 22981 | 12 => -7982 | 13 => 9827 | 14 => -5359 | 15 => 7424 | 16 => -5241 | 17 => -5799 | _ => 0
  | 11, j => match j with | 0 => -115115 | 1 => -9996 | 2 => 65076 | 3 => -120343 | 4 => 4174 | 5 => -11422 | 6 => 12850 | 7 => 2422 | 8 => 65866 | 9 => -11889 | 10 => 22981 | 11 => 4197289 | 12 => -56754 | 13 => -68291 | 14 => 49981 | 15 => 66926 | 16 => 14106 | 17 => -47881 | _ => 0
  | 12, j => match j with | 0 => -30850 | 1 => 73100 | 2 => -14395 | 3 => -39544 | 4 => 82547 | 5 => 9555 | 6 => 23758 | 7 => 14749 | 8 => -7034 | 9 => 15470 | 10 => -7982 | 11 => -56754 | 12 => 4193212 | 13 => -50360 | 14 => -66156 | 15 => 27449 | 16 => 40309 | 17 => 70806 | _ => 0
  | 13, j => match j with | 0 => 73836 | 1 => 137684 | 2 => -198287 | 3 => 86730 | 4 => 157871 | 5 => -14942 | 6 => 119790 | 7 => 46214 | 8 => -232914 | 9 => -29268 | 10 => 9827 | 11 => -68291 | 12 => -50360 | 13 => 4249193 | 14 => 62478 | 15 => 12411 | 16 => 86658 | 17 => 74451 | _ => 0
  | 14, j => match j with | 0 => -2829 | 1 => -34844 | 2 => -181014 | 3 => 655 | 4 => -23804 | 5 => 53040 | 6 => -39325 | 7 => -38802 | 8 => -151587 | 9 => -63953 | 10 => -5359 | 11 => 49981 | 12 => -66156 | 13 => 62478 | 14 => 4101874 | 15 => -19251 | 16 => 5818 | 17 => 43237 | _ => 0
  | 15, j => match j with | 0 => 116862 | 1 => -158708 | 2 => -106923 | 3 => 105764 | 4 => -168689 | 5 => 33976 | 6 => -56219 | 7 => -44237 | 8 => -122169 | 9 => -5766 | 10 => 7424 | 11 => 66926 | 12 => 27449 | 13 => 12411 | 14 => -19251 | 15 => 4178337 | 16 => -26867 | 17 => -389 | _ => 0
  | 16, j => match j with | 0 => 139973 | 1 => -81064 | 2 => -112085 | 3 => 135821 | 4 => -98168 | 5 => 53999 | 6 => -55166 | 7 => -2086 | 8 => -149827 | 9 => 10520 | 10 => -5241 | 11 => 14106 | 12 => 40309 | 13 => 86658 | 14 => 5818 | 15 => -26867 | 16 => 4084317 | 17 => -5855 | _ => 0
  | 17, j => match j with | 0 => 144519 | 1 => -193508 | 2 => 113596 | 3 => 155795 | 4 => -214194 | 5 => 35898 | 6 => 25135 | 7 => -3445 | 8 => 159693 | 9 => -36411 | 10 => -5799 | 11 => -47881 | 12 => 70806 | 13 => 74451 | 14 => 43237 | 15 => -389 | 16 => -5855 | 17 => 4176802 | _ => 0
  | _, _ => 0

def sc_Op : Nat → Int
  | 0 => 36
  | 1 => 36
  | 2 => 36
  | 3 => 216
  | 4 => 216
  | 5 => 216
  | 6 => 216
  | 7 => 216
  | 8 => 216
  | 9 => 216
  | 10 => 216
  | 11 => 216
  | 12 => 216
  | 13 => 216
  | 14 => 216
  | 15 => 216
  | 16 => 216
  | 17 => 216
  | _ => 0

theorem psd_Op_chk : verifyCholeskyDD 18 46656 1000 sc_Op M_Op Ms_Op U_Op Del_Op = true := by decide
theorem psd_Op (v : Nat → Int) : 0 ≤ quadFn 18 M_Op v :=
  quadFn_nonneg_of_cholesky_dd psd_Op_chk v

def M_Fl : Nat → Nat → Int
  | 0, j => match j with | 0 => 4278 | 1 => -4308 | _ => 0
  | 1, j => match j with | 0 => -4308 | 1 => 5952 | _ => 0
  | _, _ => 0

def Ms_Fl : Nat → Nat → Int
  | 0, j => match j with | 0 => 713 | 1 => -718 | _ => 0
  | 1, j => match j with | 0 => -718 | 1 => 992 | _ => 0
  | _, _ => 0

def U_Fl : Nat → Nat → Int
  | 0, j => match j with | 0 => 511 | 1 => -562 | _ => 0
  | 1, j => match j with | 1 => 238 | _ => 0
  | _, _ => 0

def Del_Fl : Nat → Nat → Int
  | 0, j => match j with | 0 => 24079 | 1 => -18 | _ => 0
  | 1, j => match j with | 0 => -18 | 1 => 24312 | _ => 0
  | _, _ => 0

def sc_Fl : Nat → Int
  | 0 => 216
  | 1 => 216
  | _ => 0

theorem psd_Fl_chk : verifyCholeskyDD 2 279936 20 sc_Fl M_Fl Ms_Fl U_Fl Del_Fl = true := by decide
theorem psd_Fl (v : Nat → Int) : 0 ≤ quadFn 2 M_Fl v :=
  quadFn_nonneg_of_cholesky_dd psd_Fl_chk v

def M_RL : Nat → Nat → Int
  | 0, j => match j with | 0 => 570 | 1 => -36 | 2 => -36 | _ => 0
  | 1, j => match j with | 0 => -36 | 1 => 570 | 2 => -36 | _ => 0
  | 2, j => match j with | 0 => -36 | 1 => -36 | 2 => 570 | _ => 0
  | _, _ => 0

def Ms_RL : Nat → Nat → Int
  | 0, j => match j with | 0 => 95 | 1 => -6 | 2 => -6 | _ => 0
  | 1, j => match j with | 0 => -6 | 1 => 95 | 2 => -6 | _ => 0
  | 2, j => match j with | 0 => -6 | 1 => -6 | 2 => 95 | _ => 0
  | _, _ => 0

def U_RL : Nat → Nat → Int
  | 0, j => match j with | 0 => 146 | 1 => -16 | 2 => -16 | _ => 0
  | 1, j => match j with | 1 => 145 | 2 => -18 | _ => 0
  | 2, j => match j with | 2 => 144 | _ => 0
  | _, _ => 0

def Del_RL : Nat → Nat → Int
  | 0, j => match j with | 0 => 16684 | 1 => -64 | 2 => -64 | _ => 0
  | 1, j => match j with | 0 => -64 | 1 => 16719 | 2 => -46 | _ => 0
  | 2, j => match j with | 0 => -64 | 1 => -46 | 2 => 16684 | _ => 0
  | _, _ => 0

def sc_RL : Nat → Int
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | _ => 0

theorem psd_RL_chk : verifyCholeskyDD 3 6 20 sc_RL M_RL Ms_RL U_RL Del_RL = true := by decide
theorem psd_RL (v : Nat → Int) : 0 ≤ quadFn 3 M_RL v :=
  quadFn_nonneg_of_cholesky_dd psd_RL_chk v


/-! ## Section 3. Exact `72×72` Local 2-Plane Residual `R_P` via `8×8×9` `K_tab` Fourier-Parseval -/

def gP_cap3 : Int := 6
def K_tab_RP : Nat → Nat → Nat → Int
  | 0, 0, d => match d with | 0 => 566706 | 1 => -25764 | 2 => -25764 | 3 => -25764 | 4 => 10855 | 5 => -25764 | 6 => -25764 | 7 => -25764 | 8 => 10855 | _ => 0
  | 0, 1, d => match d with | 0 => 35984 | 1 => -29490 | 2 => -29490 | 3 => -25764 | 4 => 10855 | 5 => 10855 | 6 => -103839 | 7 => 17175 | 8 => 17175 | _ => 0
  | 0, 2, d => match d with | 0 => 35984 | 1 => 17175 | 2 => 10855 | 3 => -103839 | 4 => 10855 | 5 => -29490 | 6 => -25764 | 7 => -29490 | 8 => 17175 | _ => 0
  | 0, 3, d => match d with | 0 => -103839 | 1 => 35984 | 2 => -25764 | 3 => 17175 | 4 => -29490 | 5 => 10855 | 6 => 17175 | 7 => -29490 | 8 => 10855 | _ => 0
  | 0, 4, d => match d with | 0 => 35984 | 1 => 35984 | 2 => 2688 | 3 => 9815 | 4 => 2688 | 5 => 2688 | 6 => 9815 | 7 => 35984 | 8 => 9815 | _ => 0
  | 0, 5, d => match d with | 0 => -103839 | 1 => -29490 | 2 => 10855 | 3 => 17175 | 4 => -29490 | 5 => -25764 | 6 => 17175 | 7 => 35984 | 8 => 10855 | _ => 0
  | 0, 6, d => match d with | 0 => 35984 | 1 => -103839 | 2 => -25764 | 3 => 17175 | 4 => 10855 | 5 => -29490 | 6 => 10855 | 7 => -29490 | 8 => 17175 | _ => 0
  | 0, 7, d => match d with | 0 => -103839 | 1 => 17175 | 2 => 17175 | 3 => -29490 | 4 => -29490 | 5 => 35984 | 6 => 10855 | 7 => -25764 | 8 => 10855 | _ => 0
  | 1, 0, d => match d with | 0 => 35984 | 1 => -29490 | 2 => -29490 | 3 => -103839 | 4 => 17175 | 5 => 17175 | 6 => -25764 | 7 => 10855 | 8 => 10855 | _ => 0
  | 1, 1, d => match d with | 0 => 566706 | 1 => -25764 | 2 => -25764 | 3 => -25764 | 4 => -25764 | 5 => 10855 | 6 => -25764 | 7 => 10855 | 8 => -25764 | _ => 0
  | 1, 2, d => match d with | 0 => 35984 | 1 => 17175 | 2 => 10855 | 3 => -25764 | 4 => -29490 | 5 => 17175 | 6 => -103839 | 7 => 10855 | 8 => -29490 | _ => 0
  | 1, 3, d => match d with | 0 => 35984 | 1 => 35984 | 2 => 2688 | 3 => 9815 | 4 => 35984 | 5 => 9815 | 6 => 9815 | 7 => 2688 | 8 => 2688 | _ => 0
  | 1, 4, d => match d with | 0 => -103839 | 1 => 35984 | 2 => -25764 | 3 => 17175 | 4 => -29490 | 5 => 10855 | 6 => 17175 | 7 => -29490 | 8 => 10855 | _ => 0
  | 1, 5, d => match d with | 0 => -103839 | 1 => -29490 | 2 => 10855 | 3 => 17175 | 4 => 35984 | 5 => 10855 | 6 => 17175 | 7 => -29490 | 8 => -25764 | _ => 0
  | 1, 6, d => match d with | 0 => -29490 | 1 => -29490 | 2 => 35984 | 3 => -103839 | 4 => 17175 | 5 => 17175 | 6 => 10855 | 7 => -25764 | 8 => 10855 | _ => 0
  | 1, 7, d => match d with | 0 => 17175 | 1 => 10855 | 2 => -29490 | 3 => 35984 | 4 => -103839 | 5 => -25764 | 6 => 10855 | 7 => -29490 | 8 => 17175 | _ => 0
  | 2, 0, d => match d with | 0 => 35984 | 1 => 10855 | 2 => 17175 | 3 => -25764 | 4 => 17175 | 5 => -29490 | 6 => -103839 | 7 => -29490 | 8 => 10855 | _ => 0
  | 2, 1, d => match d with | 0 => 35984 | 1 => 10855 | 2 => 17175 | 3 => -103839 | 4 => -29490 | 5 => 10855 | 6 => -25764 | 7 => 17175 | 8 => -29490 | _ => 0
  | 2, 2, d => match d with | 0 => 566706 | 1 => 10855 | 2 => 10855 | 3 => -25764 | 4 => -25764 | 5 => -25764 | 6 => -25764 | 7 => -25764 | 8 => -25764 | _ => 0
  | 2, 3, d => match d with | 0 => -103839 | 1 => -29490 | 2 => 10855 | 3 => 17175 | 4 => 35984 | 5 => 10855 | 6 => 17175 | 7 => -29490 | 8 => -25764 | _ => 0
  | 2, 4, d => match d with | 0 => -103839 | 1 => -29490 | 2 => 10855 | 3 => 17175 | 4 => -29490 | 5 => -25764 | 6 => 17175 | 7 => 35984 | 8 => 10855 | _ => 0
  | 2, 5, d => match d with | 0 => 35984 | 1 => 2688 | 2 => 9815 | 3 => 9815 | 4 => 35984 | 5 => 2688 | 6 => 9815 | 7 => 35984 | 8 => 2688 | _ => 0
  | 2, 6, d => match d with | 0 => -25764 | 1 => 17175 | 2 => -29490 | 3 => -29490 | 4 => 10855 | 5 => -103839 | 6 => 17175 | 7 => 35984 | 8 => 10855 | _ => 0
  | 2, 7, d => match d with | 0 => -29490 | 1 => 10855 | 2 => -103839 | 3 => -25764 | 4 => 17175 | 5 => -29490 | 6 => 17175 | 7 => 35984 | 8 => 10855 | _ => 0
  | 3, 0, d => match d with | 0 => -103839 | 1 => -25764 | 2 => 35984 | 3 => 17175 | 4 => 10855 | 5 => -29490 | 6 => 17175 | 7 => 10855 | 8 => -29490 | _ => 0
  | 3, 1, d => match d with | 0 => 35984 | 1 => 2688 | 2 => 35984 | 3 => 9815 | 4 => 2688 | 5 => 2688 | 6 => 9815 | 7 => 9815 | 8 => 35984 | _ => 0
  | 3, 2, d => match d with | 0 => -103839 | 1 => 10855 | 2 => -29490 | 3 => 17175 | 4 => -25764 | 5 => -29490 | 6 => 17175 | 7 => 10855 | 8 => 35984 | _ => 0
  | 3, 3, d => match d with | 0 => 566706 | 1 => -25764 | 2 => -25764 | 3 => -25764 | 4 => -25764 | 5 => 10855 | 6 => -25764 | 7 => 10855 | 8 => -25764 | _ => 0
  | 3, 4, d => match d with | 0 => 35984 | 1 => -29490 | 2 => -29490 | 3 => -25764 | 4 => 10855 | 5 => 10855 | 6 => -103839 | 7 => 17175 | 8 => 17175 | _ => 0
  | 3, 5, d => match d with | 0 => 35984 | 1 => 10855 | 2 => 17175 | 3 => -103839 | 4 => -29490 | 5 => 10855 | 6 => -25764 | 7 => 17175 | 8 => -29490 | _ => 0
  | 3, 6, d => match d with | 0 => -25764 | 1 => -103839 | 2 => 35984 | 3 => -29490 | 4 => 10855 | 5 => 17175 | 6 => 17175 | 7 => -29490 | 8 => 10855 | _ => 0
  | 3, 7, d => match d with | 0 => 17175 | 1 => 17175 | 2 => -103839 | 3 => 35984 | 4 => -29490 | 5 => -29490 | 6 => 10855 | 7 => -25764 | 8 => 10855 | _ => 0
  | 4, 0, d => match d with | 0 => 35984 | 1 => 2688 | 2 => 35984 | 3 => 9815 | 4 => 9815 | 5 => 35984 | 6 => 9815 | 7 => 2688 | 8 => 2688 | _ => 0
  | 4, 1, d => match d with | 0 => -103839 | 1 => -25764 | 2 => 35984 | 3 => 17175 | 4 => 10855 | 5 => -29490 | 6 => 17175 | 7 => 10855 | 8 => -29490 | _ => 0
  | 4, 2, d => match d with | 0 => -103839 | 1 => 10855 | 2 => -29490 | 3 => 17175 | 4 => 10855 | 5 => 35984 | 6 => 17175 | 7 => -25764 | 8 => -29490 | _ => 0
  | 4, 3, d => match d with | 0 => 35984 | 1 => -29490 | 2 => -29490 | 3 => -103839 | 4 => 17175 | 5 => 17175 | 6 => -25764 | 7 => 10855 | 8 => 10855 | _ => 0
  | 4, 4, d => match d with | 0 => 566706 | 1 => -25764 | 2 => -25764 | 3 => -25764 | 4 => 10855 | 5 => -25764 | 6 => -25764 | 7 => -25764 | 8 => 10855 | _ => 0
  | 4, 5, d => match d with | 0 => 35984 | 1 => 10855 | 2 => 17175 | 3 => -25764 | 4 => 17175 | 5 => -29490 | 6 => -103839 | 7 => -29490 | 8 => 10855 | _ => 0
  | 4, 6, d => match d with | 0 => 35984 | 1 => -29490 | 2 => -29490 | 3 => 17175 | 4 => 17175 | 5 => -103839 | 6 => 10855 | 7 => -25764 | 8 => 10855 | _ => 0
  | 4, 7, d => match d with | 0 => -29490 | 1 => 10855 | 2 => 17175 | 3 => -25764 | 4 => -103839 | 5 => 35984 | 6 => 17175 | 7 => -29490 | 8 => 10855 | _ => 0
  | 5, 0, d => match d with | 0 => -103839 | 1 => 10855 | 2 => -29490 | 3 => 17175 | 4 => 10855 | 5 => 35984 | 6 => 17175 | 7 => -25764 | 8 => -29490 | _ => 0
  | 5, 1, d => match d with | 0 => -103839 | 1 => 10855 | 2 => -29490 | 3 => 17175 | 4 => -25764 | 5 => -29490 | 6 => 17175 | 7 => 10855 | 8 => 35984 | _ => 0
  | 5, 2, d => match d with | 0 => 35984 | 1 => 9815 | 2 => 2688 | 3 => 9815 | 4 => 2688 | 5 => 35984 | 6 => 9815 | 7 => 2688 | 8 => 35984 | _ => 0
  | 5, 3, d => match d with | 0 => 35984 | 1 => 17175 | 2 => 10855 | 3 => -25764 | 4 => -29490 | 5 => 17175 | 6 => -103839 | 7 => 10855 | 8 => -29490 | _ => 0
  | 5, 4, d => match d with | 0 => 35984 | 1 => 17175 | 2 => 10855 | 3 => -103839 | 4 => 10855 | 5 => -29490 | 6 => -25764 | 7 => -29490 | 8 => 17175 | _ => 0
  | 5, 5, d => match d with | 0 => 566706 | 1 => 10855 | 2 => 10855 | 3 => -25764 | 4 => -25764 | 5 => -25764 | 6 => -25764 | 7 => -25764 | 8 => -25764 | _ => 0
  | 5, 6, d => match d with | 0 => -29490 | 1 => 17175 | 2 => -25764 | 3 => -103839 | 4 => 10855 | 5 => -29490 | 6 => 10855 | 7 => 35984 | 8 => 17175 | _ => 0
  | 5, 7, d => match d with | 0 => -103839 | 1 => 10855 | 2 => -29490 | 3 => -29490 | 4 => 17175 | 5 => -25764 | 6 => 10855 | 7 => 35984 | 8 => 17175 | _ => 0
  | 6, 0, d => match d with | 0 => 35984 | 1 => -25764 | 2 => -103839 | 3 => 10855 | 4 => 17175 | 5 => -29490 | 6 => 17175 | 7 => -29490 | 8 => 10855 | _ => 0
  | 6, 1, d => match d with | 0 => -29490 | 1 => 35984 | 2 => -29490 | 3 => 10855 | 4 => 10855 | 5 => -25764 | 6 => -103839 | 7 => 17175 | 8 => 17175 | _ => 0
  | 6, 2, d => match d with | 0 => -25764 | 1 => -29490 | 2 => 17175 | 3 => 17175 | 4 => 10855 | 5 => 35984 | 6 => -29490 | 7 => -103839 | 8 => 10855 | _ => 0
  | 6, 3, d => match d with | 0 => -25764 | 1 => 35984 | 2 => -103839 | 3 => 17175 | 4 => 10855 | 5 => -29490 | 6 => -29490 | 7 => 17175 | 8 => 10855 | _ => 0
  | 6, 4, d => match d with | 0 => 35984 | 1 => -29490 | 2 => -29490 | 3 => 10855 | 4 => 10855 | 5 => -25764 | 6 => 17175 | 7 => -103839 | 8 => 17175 | _ => 0
  | 6, 5, d => match d with | 0 => -29490 | 1 => -25764 | 2 => 17175 | 3 => 10855 | 4 => 17175 | 5 => 35984 | 6 => -103839 | 7 => -29490 | 8 => 10855 | _ => 0
  | 6, 6, d => match d with | 0 => 566706 | 1 => -25764 | 2 => -25764 | 3 => 10855 | 4 => -25764 | 5 => -25764 | 6 => 10855 | 7 => -25764 | 8 => -25764 | _ => 0
  | 6, 7, d => match d with | 0 => 35984 | 1 => 9815 | 2 => 9815 | 3 => 2688 | 4 => 35984 | 5 => 35984 | 6 => 9815 | 7 => 2688 | 8 => 2688 | _ => 0
  | 7, 0, d => match d with | 0 => -103839 | 1 => 17175 | 2 => 17175 | 3 => 10855 | 4 => 10855 | 5 => -25764 | 6 => -29490 | 7 => 35984 | 8 => -29490 | _ => 0
  | 7, 1, d => match d with | 0 => 17175 | 1 => -29490 | 2 => 10855 | 3 => 10855 | 4 => 17175 | 5 => -29490 | 6 => 35984 | 7 => -25764 | 8 => -103839 | _ => 0
  | 7, 2, d => match d with | 0 => -29490 | 1 => -103839 | 2 => 10855 | 3 => 17175 | 4 => 10855 | 5 => 35984 | 6 => -25764 | 7 => -29490 | 8 => 17175 | _ => 0
  | 7, 3, d => match d with | 0 => 17175 | 1 => -103839 | 2 => 17175 | 3 => 10855 | 4 => 10855 | 5 => -25764 | 6 => 35984 | 7 => -29490 | 8 => -29490 | _ => 0
  | 7, 4, d => match d with | 0 => -29490 | 1 => 17175 | 2 => 10855 | 3 => 17175 | 4 => 10855 | 5 => -29490 | 6 => -25764 | 7 => 35984 | 8 => -103839 | _ => 0
  | 7, 5, d => match d with | 0 => -103839 | 1 => -29490 | 2 => 10855 | 3 => 10855 | 4 => 17175 | 5 => 35984 | 6 => -29490 | 7 => -25764 | 8 => 17175 | _ => 0
  | 7, 6, d => match d with | 0 => 35984 | 1 => 9815 | 2 => 9815 | 3 => 9815 | 4 => 2688 | 5 => 2688 | 6 => 2688 | 7 => 35984 | 8 => 35984 | _ => 0
  | 7, 7, d => match d with | 0 => 566706 | 1 => -25764 | 2 => -25764 | 3 => 10855 | 4 => -25764 | 5 => -25764 | 6 => 10855 | 7 => -25764 | 8 => -25764 | _ => 0
  | _, _, _ => 0

def triOrb : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 1
  | 7 => 2
  | 8 => 0
  | 9 => 4
  | 10 => 5
  | 11 => 3
  | 12 => 3
  | 13 => 4
  | 14 => 6
  | 15 => 7
  | 16 => 5
  | 17 => 6
  | 18 => 7
  | 19 => 7
  | 20 => 6
  | 21 => 0
  | 22 => 1
  | 23 => 2
  | 24 => 2
  | 25 => 0
  | 26 => 1
  | 27 => 5
  | 28 => 3
  | 29 => 4
  | 30 => 4
  | 31 => 5
  | 32 => 6
  | 33 => 7
  | 34 => 3
  | 35 => 7
  | 36 => 6
  | 37 => 6
  | 38 => 7
  | 39 => 1
  | 40 => 2
  | 41 => 0
  | 42 => 5
  | 43 => 3
  | 44 => 7
  | 45 => 6
  | 46 => 4
  | 47 => 6
  | 48 => 7
  | 49 => 6
  | 50 => 7
  | 51 => 2
  | 52 => 0
  | 53 => 1
  | 54 => 0
  | 55 => 1
  | 56 => 2
  | 57 => 1
  | 58 => 2
  | 59 => 0
  | 60 => 3
  | 61 => 4
  | 62 => 5
  | 63 => 2
  | 64 => 0
  | 65 => 1
  | 66 => 4
  | 67 => 5
  | 68 => 3
  | 69 => 5
  | 70 => 3
  | 71 => 4
  | _ => 0

def triShift : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 6
  | 7 => 6
  | 8 => 6
  | 9 => 6
  | 10 => 6
  | 11 => 6
  | 12 => 1
  | 13 => 7
  | 14 => 0
  | 15 => 0
  | 16 => 4
  | 17 => 2
  | 18 => 4
  | 19 => 2
  | 20 => 7
  | 21 => 2
  | 22 => 8
  | 23 => 5
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 3
  | 29 => 3
  | 30 => 1
  | 31 => 7
  | 32 => 1
  | 33 => 5
  | 34 => 4
  | 35 => 3
  | 36 => 3
  | 37 => 5
  | 38 => 7
  | 39 => 2
  | 40 => 8
  | 41 => 5
  | 42 => 1
  | 43 => 7
  | 44 => 1
  | 45 => 8
  | 46 => 4
  | 47 => 4
  | 48 => 8
  | 49 => 6
  | 50 => 6
  | 51 => 2
  | 52 => 8
  | 53 => 5
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 7
  | 58 => 7
  | 59 => 7
  | 60 => 2
  | 61 => 8
  | 62 => 5
  | 63 => 4
  | 64 => 4
  | 65 => 4
  | 66 => 2
  | 67 => 8
  | 68 => 5
  | 69 => 2
  | 70 => 8
  | 71 => 5
  | _ => 0


def subF32 (s1 s2 : Nat) : Nat :=
  ((s1 % 3 + 3 - s2 % 3) % 3) + 3 * ((s1 / 3 + 3 - s2 / 3) % 3)

def M_RP_div (i j : Nat) : Int :=
  K_tab_RP (triOrb i) (triOrb j) (subF32 (triShift j) (triShift i))

def M_RP_K0 : Nat → Nat → Int
  | 0, j => match j with | 0 => 433832 | 1 => -96539 | 2 => -96539 | 3 => -96539 | 4 => 145461 | 5 => -96539 | 6 => -96539 | 7 => -96539 | _ => 0
  | 1, j => match j with | 0 => -96539 | 1 => 433832 | 2 => -96539 | 3 => 145461 | 4 => -96539 | 5 => -96539 | 6 => -96539 | 7 => -96539 | _ => 0
  | 2, j => match j with | 0 => -96539 | 1 => -96539 | 2 => 433832 | 3 => -96539 | 4 => -96539 | 5 => 145461 | 6 => -96539 | 7 => -96539 | _ => 0
  | 3, j => match j with | 0 => -96539 | 1 => 145461 | 2 => -96539 | 3 => 433832 | 4 => -96539 | 5 => -96539 | 6 => -96539 | 7 => -96539 | _ => 0
  | 4, j => match j with | 0 => 145461 | 1 => -96539 | 2 => -96539 | 3 => -96539 | 4 => 433832 | 5 => -96539 | 6 => -96539 | 7 => -96539 | _ => 0
  | 5, j => match j with | 0 => -96539 | 1 => -96539 | 2 => 145461 | 3 => -96539 | 4 => -96539 | 5 => 433832 | 6 => -96539 | 7 => -96539 | _ => 0
  | 6, j => match j with | 0 => -96539 | 1 => -96539 | 2 => -96539 | 3 => -96539 | 4 => -96539 | 5 => -96539 | 6 => 433832 | 7 => 145461 | _ => 0
  | 7, j => match j with | 0 => -96539 | 1 => -96539 | 2 => -96539 | 3 => -96539 | 4 => -96539 | 5 => -96539 | 6 => 145461 | 7 => 433832 | _ => 0
  | _, _ => 0

def U_RP_K0 : Nat → Nat → Int
  | 0, j => match j with | 0 => 65864 | 1 => -14657 | 2 => -14657 | 3 => -14657 | 4 => 22085 | 5 => -14657 | 6 => -14657 | 7 => -14657 | _ => 0
  | 1, j => match j with | 1 => 64212 | 2 => -18380 | 3 => 19307 | 4 => -9993 | 5 => -18380 | 6 => -18380 | 7 => -18380 | _ => 0
  | 2, j => match j with | 2 => 61525 | 3 => -13415 | 4 => -13415 | 5 => 14660 | 6 => -24674 | 7 => -24674 | _ => 0
  | 3, j => match j with | 3 => 59753 | 4 => -10522 | 5 => -10522 | 6 => -19352 | 7 => -19352 | _ => 0
  | 4, j => match j with | 4 => 58820 | 5 => -12571 | 6 => -23121 | 7 => -23121 | _ => 0
  | 5, j => match j with | 5 => 57461 | 6 => -28726 | 7 => -28726 | _ => 0
  | 6, j => match j with | 6 => 37978 | 7 => -37947 | _ => 0
  | 7, j => match j with | 7 => 1536 | _ => 0
  | _, _ => 0

def Del_RP_K0 : Nat → Nat → Int
  | 0, j => match j with | 0 => 253504 | 1 => -21352 | 2 => -21352 | 3 => -21352 | 4 => 3560 | 5 => -21352 | 6 => -21352 | 7 => -21352 | _ => 0
  | 1, j => match j with | 0 => -21352 | 1 => 311407 | 2 => -1089 | 3 => 41267 | 4 => -19639 | 5 => -1089 | 6 => -1089 | 7 => -1089 | _ => 0
  | 2, j => match j with | 0 => -21352 | 1 => -1089 | 2 => 342326 | 3 => 2886 | 4 => -3620 | 5 => 1451 | 6 => 25801 | 7 => 25801 | _ => 0
  | 3, j => match j with | 0 => -21352 | 1 => 41267 | 2 => 2886 | 3 => 348868 | 4 => 3537 | 5 => 29977 | 6 => -16643 | 7 => -16643 | _ => 0
  | 4, j => match j with | 0 => 3560 | 1 => -19639 | 2 => -3620 | 3 => 3537 | 4 => 245617 | 5 => 16141 | 6 => -7729 | 7 => -7729 | _ => 0
  | 5, j => match j with | 0 => -21352 | 1 => -1089 | 2 => 1451 | 3 => 29977 | 4 => 16141 | 5 => 243305 | 6 => 27642 | 7 => 27642 | _ => 0
  | 6, j => match j with | 0 => -21352 | 1 => -1089 | 2 => 25801 | 3 => -16643 | 4 => -7729 | 5 => 27642 | 6 => 269570 | 7 => 39220 | _ => 0
  | 7, j => match j with | 0 => -21352 | 1 => -1089 | 2 => 25801 | 3 => -16643 | 4 => -7729 | 5 => 27642 | 6 => 39220 | 7 => 263949 | _ => 0
  | _, _ => 0

theorem psd_RP_K0_chk : verifyCholeskyDD 8 1 100 (fun _ => 1) M_RP_K0 M_RP_K0 U_RP_K0 Del_RP_K0 = true := by decide
theorem psd_RP_K0 (v : Nat → Int) : 0 ≤ quadFn 8 M_RP_K0 v :=
  quadFn_nonneg_of_cholesky_dd psd_RP_K0_chk v

def M_RP_10 : Nat → Nat → Int
  | 0, j => match j with | 0 => 1111702 | 1 => -184318 | 2 => -184318 | 3 => -111928 | 4 => 21381 | 5 => -111928 | 6 => 288581 | 7 => -270883 | 11 => -56826 | 12 => 178395 | 13 => -56826 | 14 => -253185 | 15 => -306279 | _ => 0
  | 1, j => match j with | 0 => -184318 | 1 => 1111702 | 2 => -184318 | 3 => 21381 | 4 => -111928 | 5 => -111928 | 6 => -270883 | 7 => 288581 | 11 => 178395 | 12 => -56826 | 13 => -56826 | 14 => -306279 | 15 => -253185 | _ => 0
  | 2, j => match j with | 0 => -184318 | 1 => -184318 | 2 => 1111702 | 3 => -111928 | 4 => -111928 | 5 => 21381 | 6 => -17698 | 7 => -17698 | 11 => -56826 | 12 => -56826 | 13 => 178395 | 14 => 559464 | 15 => 559464 | _ => 0
  | 3, j => match j with | 0 => -111928 | 1 => 21381 | 2 => -111928 | 3 => 1111702 | 4 => -184318 | 5 => -184318 | 6 => -17698 | 7 => 288581 | 8 => 56826 | 9 => -178395 | 10 => 56826 | 14 => -559464 | 15 => 253185 | _ => 0
  | 4, j => match j with | 0 => 21381 | 1 => -111928 | 2 => -111928 | 3 => -184318 | 4 => 1111702 | 5 => -184318 | 6 => 288581 | 7 => -17698 | 8 => -178395 | 9 => 56826 | 10 => 56826 | 14 => 253185 | 15 => -559464 | _ => 0
  | 5, j => match j with | 0 => -111928 | 1 => -111928 | 2 => 21381 | 3 => -184318 | 4 => -184318 | 5 => 1111702 | 6 => -270883 | 7 => -270883 | 8 => 56826 | 9 => 56826 | 10 => -178395 | 14 => 306279 | 15 => 306279 | _ => 0
  | 6, j => match j with | 0 => 288581 | 1 => -270883 | 2 => -17698 | 3 => -17698 | 4 => 288581 | 5 => -270883 | 6 => 1331416 | 8 => 253185 | 9 => 306279 | 10 => -559464 | 11 => 559464 | 12 => -253185 | 13 => -306279 | _ => 0
  | 7, j => match j with | 0 => -270883 | 1 => 288581 | 2 => -17698 | 3 => 288581 | 4 => -17698 | 5 => -270883 | 7 => 1331416 | 8 => 306279 | 9 => 253185 | 10 => -559464 | 11 => -253185 | 12 => 559464 | 13 => -306279 | _ => 0
  | 8, j => match j with | 3 => 56826 | 4 => -178395 | 5 => 56826 | 6 => 253185 | 7 => 306279 | 8 => 3335106 | 9 => -552954 | 10 => -552954 | 11 => -335784 | 12 => 64143 | 13 => -335784 | 14 => 865743 | 15 => -812649 | _ => 0
  | 9, j => match j with | 3 => -178395 | 4 => 56826 | 5 => 56826 | 6 => 306279 | 7 => 253185 | 8 => -552954 | 9 => 3335106 | 10 => -552954 | 11 => 64143 | 12 => -335784 | 13 => -335784 | 14 => -812649 | 15 => 865743 | _ => 0
  | 10, j => match j with | 3 => 56826 | 4 => 56826 | 5 => -178395 | 6 => -559464 | 7 => -559464 | 8 => -552954 | 9 => -552954 | 10 => 3335106 | 11 => -335784 | 12 => -335784 | 13 => 64143 | 14 => -53094 | 15 => -53094 | _ => 0
  | 11, j => match j with | 0 => -56826 | 1 => 178395 | 2 => -56826 | 6 => 559464 | 7 => -253185 | 8 => -335784 | 9 => 64143 | 10 => -335784 | 11 => 3335106 | 12 => -552954 | 13 => -552954 | 14 => -53094 | 15 => 865743 | _ => 0
  | 12, j => match j with | 0 => 178395 | 1 => -56826 | 2 => -56826 | 6 => -253185 | 7 => 559464 | 8 => 64143 | 9 => -335784 | 10 => -335784 | 11 => -552954 | 12 => 3335106 | 13 => -552954 | 14 => 865743 | 15 => -53094 | _ => 0
  | 13, j => match j with | 0 => -56826 | 1 => -56826 | 2 => 178395 | 6 => -306279 | 7 => -306279 | 8 => -335784 | 9 => -335784 | 10 => 64143 | 11 => -552954 | 12 => -552954 | 13 => 3335106 | 14 => -812649 | 15 => -812649 | _ => 0
  | 14, j => match j with | 0 => -253185 | 1 => -306279 | 2 => 559464 | 3 => -559464 | 4 => 253185 | 5 => 306279 | 8 => 865743 | 9 => -812649 | 10 => -53094 | 11 => -53094 | 12 => 865743 | 13 => -812649 | 14 => 3994248 | _ => 0
  | 15, j => match j with | 0 => -306279 | 1 => -253185 | 2 => 559464 | 3 => 253185 | 4 => -559464 | 5 => 306279 | 8 => -812649 | 9 => 865743 | 10 => -53094 | 11 => 865743 | 12 => -53094 | 13 => -812649 | 15 => 3994248 | _ => 0
  | _, _ => 0

def U_RP_10 : Nat → Nat → Int
  | 0, j => match j with | 0 => 9178 | 1 => -2008 | 2 => -2008 | 3 => -1220 | 4 => 233 | 5 => -1220 | 6 => 3144 | 7 => -2952 | 11 => -619 | 12 => 1944 | 13 => -619 | 14 => -2759 | 15 => -3337 | _ => 0
  | 1, j => match j with | 1 => 8955 | 2 => -2509 | 3 => -35 | 4 => -1198 | 5 => -1523 | 6 => -2320 | 7 => 2561 | 11 => 1853 | 12 => -199 | 13 => -773 | 14 => -4039 | 15 => -3576 | _ => 0
  | 2, j => match j with | 2 => 8597 | 3 => -1597 | 4 => -1597 | 5 => -481 | 6 => -148 | 7 => -148 | 11 => -265 | 12 => -265 | 13 => 1705 | 14 => 4685 | 15 => 4685 | _ => 0
  | 3, j => match j with | 3 => 8955 | 4 => -2316 | 5 => -2316 | 6 => 195 | 7 => 2804 | 8 => 635 | 9 => -1992 | 10 => 635 | 11 => -124 | 12 => 217 | 13 => 217 | 14 => -5803 | 15 => 3194 | _ => 0
  | 4, j => match j with | 4 => 8650 | 5 => -3018 | 6 => 2955 | 7 => 953 | 8 => -1892 | 9 => 124 | 10 => 827 | 11 => 191 | 12 => -71 | 13 => 282 | 14 => 1753 | 15 => -5153 | _ => 0
  | 5, j => match j with | 5 => 8107 | 6 => -2157 | 7 => -2157 | 8 => 178 | 9 => 178 | 10 => -1711 | 11 => 275 | 12 => 275 | 13 => 30 | 14 => 1877 | 15 => 1877 | _ => 0
  | 6, j => match j with | 6 => 8803 | 7 => 816 | 8 => 3541 | 9 => 3526 | 10 => -7067 | 11 => 7067 | 12 => -3541 | 13 => -3526 | 15 => 2447 | _ => 0
  | 7, j => match j with | 7 => 8765 | 8 => 3211 | 9 => 3228 | 10 => -6439 | 11 => -4214 | 12 => 7427 | 13 => -3213 | 14 => 2458 | 15 => -228 | _ => 0
  | 8, j => match j with | 8 => 16724 | 9 => -4585 | 10 => -486 | 11 => -2671 | 12 => -312 | 13 => -621 | 14 => 5103 | 15 => -6058 | _ => 0
  | 9, j => match j with | 9 => 16084 | 10 => -644 | 11 => -1086 | 12 => -2867 | 13 => -823 | 14 => -4844 | 15 => 3580 | _ => 0
  | 10, j => match j with | 10 => 14509 | 11 => -854 | 12 => -854 | 13 => -2780 | 14 => 1056 | 15 => 1056 | _ => 0
  | 11, j => match j with | 11 => 15027 | 12 => -145 | 13 => -3153 | 14 => 1315 | 15 => 4232 | _ => 0
  | 12, j => match j with | 12 => 15027 | 13 => -3184 | 14 => 4245 | 15 => 1356 | _ => 0
  | 13, j => match j with | 13 => 15841 | 14 => -4147 | 15 => -4147 | _ => 0
  | 14, j => match j with | 14 => 13883 | 15 => -171 | _ => 0
  | 15, j => match j with | 15 => 13882 | _ => 0
  | _, _ => 0

def Del_RP_10 : Nat → Nat → Int
  | 0, j => match j with | 0 => 26934516 | 1 => -2376 | 2 => -2376 | 3 => 4360 | 4 => -374 | 5 => 4360 | 6 => 2468 | 7 => 5156 | 11 => -1418 | 12 => -2532 | 13 => -1418 | 14 => 3602 | 15 => -914 | _ => 0
  | 1, j => match j with | 0 => -2376 | 1 => 26946111 | 2 => 4231 | 3 => 1765 | 4 => 3154 | 5 => -4095 | 6 => 452 | 7 => -3271 | 11 => 2933 | 12 => 2997 | 13 => -3337 | 14 => 1273 | 15 => 3884 | _ => 0
  | 2, j => match j with | 0 => -2376 | 1 => 4231 | 2 => 26934646 | 3 => -966 | 4 => -1309 | 5 => 2290 | 6 => -5172 | 7 => 489 | 11 => 1830 | 12 => -134 | 13 => -794 | 14 => -4468 | 15 => -3425 | _ => 0
  | 3, j => match j with | 0 => 4360 | 1 => 1765 | 2 => -966 | 3 => 26938141 | 4 => -99 | 5 => -1882 | 6 => 2099 | 7 => 119 | 8 => -3825 | 9 => -1140 | 10 => -3825 | 11 => -3110 | 12 => -1725 | 13 => -2585 | 14 => -5935 | 15 => 1875 | _ => 0
  | 4, j => match j with | 0 => -374 | 1 => 3154 | 2 => -1309 | 3 => -99 | 4 => 26943942 | 5 => 1593 | 6 => 702 | 7 => 352 | 8 => -3040 | 9 => -3472 | 10 => -290 | 11 => 1582 | 12 => 2163 | 13 => 4330 | 14 => 1372 | 15 => -228 | _ => 0
  | 5, j => match j with | 0 => 4360 | 1 => -4095 | 2 => 2290 | 3 => -1882 | 4 => 1593 | 5 => 26935281 | 6 => -559 | 7 => -3508 | 8 => 158 | 9 => 314 | 10 => -1877 | 11 => -697 | 12 => 7 | 13 => -1916 | 14 => -2025 | 15 => -7292 | _ => 0
  | 6, j => match j with | 0 => 2468 | 1 => 452 | 2 => -5172 | 3 => 2099 | 4 => 702 | 5 => -559 | 6 => 26937052 | 7 => 1912 | 8 => -1942 | 9 => -5512 | 10 => 6164 | 11 => -5575 | 12 => 752 | 13 => 5679 | 14 => -2645 | 15 => 621 | _ => 0
  | 7, j => match j with | 0 => 5156 | 1 => -3271 | 2 => 489 | 3 => 119 | 4 => 352 | 5 => -3508 | 6 => 1912 | 7 => 26932316 | 8 => 511 | 9 => -794 | 10 => -1191 | 11 => -2655 | 12 => -322 | 13 => 3462 | 14 => -1987 | 15 => 5882 | _ => 0
  | 8, j => match j with | 3 => -3825 | 4 => -3040 | 5 => 158 | 6 => -1942 | 7 => 511 | 8 => 26954649 | 9 => 1310 | 10 => -1643 | 11 => -10527 | 12 => 1695 | 13 => 122 | 14 => 6565 | 15 => 4601 | _ => 0
  | 9, j => match j with | 3 => -1140 | 4 => -3472 | 5 => 314 | 6 => -5512 | 7 => -794 | 8 => 1310 | 9 => 26925535 | 10 => 4650 | 11 => -103 | 12 => 7236 | 13 => 7643 | 14 => -2227 | 15 => -7174 | _ => 0
  | 10, j => match j with | 3 => -3825 | 4 => -290 | 5 => -1877 | 6 => 6164 | 7 => -1191 | 8 => -1643 | 9 => 4650 | 10 => 26930702 | 11 => 14647 | 12 => 3959 | 13 => -8926 | 14 => 3401 | 15 => 173 | _ => 0
  | 11, j => match j with | 0 => -1418 | 1 => 2933 | 2 => 1830 | 3 => -3110 | 4 => 1582 | 5 => -697 | 6 => -5575 | 7 => -2655 | 8 => -10527 | 9 => -103 | 10 => 14647 | 11 => 26942156 | 12 => -4388 | 13 => 2631 | 14 => 6861 | 15 => 1435 | _ => 0
  | 12, j => match j with | 0 => -2532 | 1 => 2997 | 2 => -134 | 3 => -1725 | 4 => 2163 | 5 => 7 | 6 => 752 | 7 => -322 | 8 => 1695 | 9 => 7236 | 10 => 3959 | 11 => -4388 | 12 => 26916770 | 13 => 9372 | 14 => -5195 | 15 => 3292 | _ => 0
  | 13, j => match j with | 0 => -1418 | 1 => -3337 | 2 => -794 | 3 => -2585 | 4 => 4330 | 5 => -1916 | 6 => 5679 | 7 => 3462 | 8 => 122 | 9 => 7643 | 10 => -8926 | 11 => 2631 | 12 => 9372 | 13 => 26931411 | 14 => -3711 | 15 => -9751 | _ => 0
  | 14, j => match j with | 0 => 3602 | 1 => 1273 | 2 => -4468 | 3 => -5935 | 4 => 1372 | 5 => -2025 | 6 => -2645 | 7 => -1987 | 8 => 6565 | 9 => -2227 | 10 => 3401 | 11 => 6861 | 12 => -5195 | 13 => -3711 | 14 => 26932633 | 15 => 1256 | _ => 0
  | 15, j => match j with | 0 => -914 | 1 => 3884 | 2 => -3425 | 3 => 1875 | 4 => -228 | 5 => -7292 | 6 => 621 | 7 => 5882 | 8 => 4601 | 9 => -7174 | 10 => 173 | 11 => 1435 | 12 => 3292 | 13 => -9751 | 14 => 1256 | 15 => 26918029 | _ => 0
  | _, _ => 0

theorem psd_RP_10_chk : verifyCholeskyDD 16 1 10 (fun _ => 1) M_RP_10 M_RP_10 U_RP_10 Del_RP_10 = true := by decide
theorem psd_RP_10 (v : Nat → Int) : 0 ≤ quadFn 16 M_RP_10 v :=
  quadFn_nonneg_of_cholesky_dd psd_RP_10_chk v

def M_RP_01 : Nat → Nat → Int
  | 0, j => match j with | 0 => 1111702 | 1 => 27551 | 2 => 288581 | 3 => -184318 | 4 => 78507 | 5 => -270883 | 6 => -184318 | 7 => -111928 | 9 => 196305 | 10 => -253185 | 12 => -121269 | 13 => -306279 | 15 => -56826 | _ => 0
  | 1, j => match j with | 0 => 27551 | 1 => 1111702 | 2 => 288581 | 3 => 78507 | 4 => -184318 | 5 => -270883 | 6 => 27551 | 7 => 92159 | 8 => -196305 | 10 => 253185 | 11 => 121269 | 13 => 306279 | 14 => -196305 | 15 => -276477 | _ => 0
  | 2, j => match j with | 0 => 288581 | 1 => 288581 | 2 => 1331416 | 3 => -270883 | 4 => -270883 | 6 => -17698 | 7 => -270883 | 8 => 253185 | 9 => -253185 | 11 => 306279 | 12 => -306279 | 14 => -559464 | 15 => -306279 | _ => 0
  | 3, j => match j with | 0 => -184318 | 1 => 78507 | 2 => -270883 | 3 => 1111702 | 4 => 27551 | 5 => 288581 | 6 => -184318 | 7 => -111928 | 9 => -121269 | 10 => -306279 | 12 => 196305 | 13 => -253185 | 15 => -56826 | _ => 0
  | 4, j => match j with | 0 => 78507 | 1 => -184318 | 2 => -270883 | 3 => 27551 | 4 => 1111702 | 5 => 288581 | 6 => 27551 | 7 => 92159 | 8 => 121269 | 10 => 306279 | 11 => -196305 | 13 => 253185 | 14 => -196305 | 15 => -276477 | _ => 0
  | 5, j => match j with | 0 => -270883 | 1 => -270883 | 3 => 288581 | 4 => 288581 | 5 => 1331416 | 6 => -17698 | 7 => -270883 | 8 => 306279 | 9 => -306279 | 11 => 253185 | 12 => -253185 | 14 => -559464 | 15 => -306279 | _ => 0
  | 6, j => match j with | 0 => -184318 | 1 => 27551 | 2 => -17698 | 3 => -184318 | 4 => 27551 | 5 => -17698 | 6 => 1111702 | 7 => 21381 | 9 => 196305 | 10 => 559464 | 12 => 196305 | 13 => 559464 | 15 => 178395 | _ => 0
  | 7, j => match j with | 0 => -111928 | 1 => 92159 | 2 => -270883 | 3 => -111928 | 4 => 92159 | 5 => -270883 | 6 => 21381 | 7 => 1111702 | 8 => 56826 | 9 => 276477 | 10 => 306279 | 11 => 56826 | 12 => 276477 | 13 => 306279 | 14 => -178395 | _ => 0
  | 8, j => match j with | 1 => -196305 | 2 => 253185 | 4 => 121269 | 5 => 306279 | 7 => 56826 | 8 => 3335106 | 9 => 82653 | 10 => 865743 | 11 => -552954 | 12 => 235521 | 13 => -812649 | 14 => -552954 | 15 => -335784 | _ => 0
  | 9, j => match j with | 0 => 196305 | 2 => -253185 | 3 => -121269 | 5 => -306279 | 6 => 196305 | 7 => 276477 | 8 => 82653 | 9 => 3335106 | 10 => 865743 | 11 => 235521 | 12 => -552954 | 13 => -812649 | 14 => 82653 | 15 => 276477 | _ => 0
  | 10, j => match j with | 0 => -253185 | 1 => 253185 | 3 => -306279 | 4 => 306279 | 6 => 559464 | 7 => 306279 | 8 => 865743 | 9 => 865743 | 10 => 3994248 | 11 => -812649 | 12 => -812649 | 14 => -53094 | 15 => -812649 | _ => 0
  | 11, j => match j with | 1 => 121269 | 2 => 306279 | 4 => -196305 | 5 => 253185 | 7 => 56826 | 8 => -552954 | 9 => 235521 | 10 => -812649 | 11 => 3335106 | 12 => 82653 | 13 => 865743 | 14 => -552954 | 15 => -335784 | _ => 0
  | 12, j => match j with | 0 => -121269 | 2 => -306279 | 3 => 196305 | 5 => -253185 | 6 => 196305 | 7 => 276477 | 8 => 235521 | 9 => -552954 | 10 => -812649 | 11 => 82653 | 12 => 3335106 | 13 => 865743 | 14 => 82653 | 15 => 276477 | _ => 0
  | 13, j => match j with | 0 => -306279 | 1 => 306279 | 3 => -253185 | 4 => 253185 | 6 => 559464 | 7 => 306279 | 8 => -812649 | 9 => -812649 | 11 => 865743 | 12 => 865743 | 13 => 3994248 | 14 => -53094 | 15 => -812649 | _ => 0
  | 14, j => match j with | 1 => -196305 | 2 => -559464 | 4 => -196305 | 5 => -559464 | 7 => -178395 | 8 => -552954 | 9 => 82653 | 10 => -53094 | 11 => -552954 | 12 => 82653 | 13 => -53094 | 14 => 3335106 | 15 => 64143 | _ => 0
  | 15, j => match j with | 0 => -56826 | 1 => -276477 | 2 => -306279 | 3 => -56826 | 4 => -276477 | 5 => -306279 | 6 => 178395 | 8 => -335784 | 9 => 276477 | 10 => -812649 | 11 => -335784 | 12 => 276477 | 13 => -812649 | 14 => 64143 | 15 => 3335106 | _ => 0
  | _, _ => 0

def U_RP_01 : Nat → Nat → Int
  | 0, j => match j with | 0 => 9318 | 1 => 296 | 2 => 3097 | 3 => -1978 | 4 => 842 | 5 => -2907 | 6 => -1978 | 7 => -1201 | 9 => 2107 | 10 => -2717 | 12 => -1301 | 13 => -3287 | 15 => -610 | _ => 0
  | 1, j => match j with | 1 => 9314 | 2 => 3000 | 3 => 906 | 4 => -2006 | 5 => -2816 | 6 => 359 | 7 => 1028 | 8 => -2108 | 9 => -67 | 10 => 2805 | 11 => 1302 | 12 => 41 | 13 => 3393 | 14 => -2108 | 15 => -2949 | _ => 0
  | 2, j => match j with | 2 => 9498 | 3 => -2493 | 4 => -2493 | 5 => 1837 | 6 => 345 | 7 => -2785 | 8 => 3331 | 9 => -3331 | 11 => 2813 | 12 => -2813 | 14 => -5225 | 15 => -2094 | _ => 0
  | 3, j => match j with | 3 => 8711 | 4 => 3 | 5 => 3471 | 6 => -2503 | 7 => -2461 | 8 => 1173 | 9 => -1860 | 10 => -4424 | 11 => 670 | 12 => 1149 | 13 => -4005 | 14 => -1276 | 15 => -1084 | _ => 0
  | 4, j => match j with | 4 => 8711 | 5 => 3470 | 6 => 690 | 7 => 614 | 8 => 1860 | 9 => -1172 | 10 => 4426 | 11 => -1149 | 12 => -670 | 13 => 4007 | 14 => -4234 | 15 => -4393 | _ => 0
  | 5, j => match j with | 5 => 8059 | 6 => -105 | 7 => -2005 | 8 => 998 | 9 => -998 | 11 => 3161 | 12 => -3161 | 14 => -4115 | 15 => -2215 | _ => 0
  | 6, j => match j with | 6 => 8713 | 7 => -739 | 8 => 156 | 9 => 2412 | 10 => 4067 | 11 => 156 | 12 => 2412 | 13 => 4067 | 14 => 213 | 15 => 2123 | _ => 0
  | 7, j => match j with | 7 => 8098 | 8 => 2592 | 9 => 2086 | 10 => 1714 | 11 => 2592 | 12 => 2086 | 13 => 1714 | 14 => -4798 | 15 => -787 | _ => 0
  | 8, j => match j with | 8 => 16765 | 9 => 1121 | 10 => 5032 | 11 => -4203 | 12 => 1806 | 13 => -4888 | 14 => -981 | 15 => -1161 | _ => 0
  | 9, j => match j with | 9 => 16625 | 10 => 4236 | 11 => 2105 | 12 => -4567 | 13 => -5099 | 14 => -609 | 15 => 614 | _ => 0
  | 10, j => match j with | 10 => 16060 | 11 => -4341 | 12 => -4981 | 13 => -1693 | 14 => 1779 | 15 => -3988 | _ => 0
  | 11, j => match j with | 11 => 15496 | 12 => 928 | 13 => 4337 | 14 => -747 | 15 => -2771 | _ => 0
  | 12, j => match j with | 12 => 15094 | 13 => 3256 | 14 => -178 | 15 => -231 | _ => 0
  | 13, j => match j with | 13 => 14800 | 14 => 1350 | 15 => -4312 | _ => 0
  | 14, j => match j with | 14 => 14525 | 15 => -2343 | _ => 0
  | 15, j => match j with | 15 => 14689 | _ => 0
  | _, _ => 0

def Del_RP_01 : Nat → Nat → Int
  | 0, j => match j with | 0 => 24345076 | 1 => -3028 | 2 => 254 | 3 => -796 | 4 => 4944 | 5 => -874 | 6 => -796 | 7 => -1882 | 9 => -2526 | 10 => -1494 | 12 => -4182 | 13 => 366 | 15 => 1380 | _ => 0
  | 1, j => match j with | 0 => -3028 | 1 => 24331988 | 2 => -612 | 3 => -2296 | 4 => 2852 | 5 => 396 | 6 => -3138 | 7 => -3396 | 8 => 3412 | 9 => 366 | 10 => -3038 | 11 => 72 | 12 => 3222 | 13 => -1550 | 14 => 3412 | 15 => -154 | _ => 0
  | 2, j => match j with | 0 => 254 | 1 => -612 | 2 => 24338187 | 3 => -1920 | 4 => 540 | 5 => 3153 | 6 => 2256 | 7 => -873 | 8 => 4662 | 9 => -5041 | 10 => -451 | 11 => 4026 | 12 => -3829 | 13 => 839 | 14 => 4650 | 15 => -2918 | _ => 0
  | 3, j => match j with | 0 => -796 | 1 => -2296 | 2 => -1920 | 3 => 24340310 | 4 => -3170 | 5 => 3110 | 6 => -5820 | 7 => -4980 | 8 => -3972 | 9 => -275 | 10 => -5992 | 11 => -3173 | 12 => -1772 | 13 => -6689 | 14 => -841 | 15 => 4996 | _ => 0
  | 4, j => match j with | 0 => 4944 | 1 => 2852 | 2 => 540 | 3 => -3170 | 4 => 24340621 | 5 => -1044 | 6 => -2266 | 7 => 5134 | 8 => -3544 | 9 => 2193 | 10 => 830 | 11 => 1050 | 12 => -2198 | 13 => -450 | 14 => 1129 | 15 => 559 | _ => 0
  | 5, j => match j with | 0 => -874 | 1 => 396 | 2 => 3153 | 3 => 3110 | 4 => -1044 | 5 => 24350304 | 6 => -2859 | 7 => 1132 | 8 => 4160 | 9 => -6694 | 10 => -1955 | 11 => 4412 | 12 => -6350 | 13 => -3556 | 14 => -442 | 15 => -1917 | _ => 0
  | 6, j => match j with | 0 => -796 | 1 => -3138 | 2 => 2256 | 3 => -5820 | 4 => -2266 | 5 => -2859 | 6 => 24341307 | 7 => -866 | 8 => 5758 | 9 => 3948 | 10 => 2196 | 11 => 4594 | 12 => 3474 | 13 => 1511 | 14 => -915 | 15 => 1685 | _ => 0
  | 7, j => match j with | 0 => -1882 | 1 => -3396 | 2 => -873 | 3 => -4980 | 4 => 5134 | 5 => 1132 | 6 => -866 | 7 => 24337523 | 8 => -2570 | 9 => 1446 | 10 => 1756 | 11 => -4222 | 12 => 150 | 13 => 1147 | 14 => -3625 | 15 => -2302 | _ => 0
  | 8, j => match j with | 1 => 3412 | 2 => 4662 | 3 => -3972 | 4 => -3544 | 5 => 4160 | 6 => 5758 | 7 => -2570 | 8 => 24331817 | 9 => 580 | 10 => 5612 | 11 => -3840 | 12 => 958 | 13 => 2569 | 14 => -6178 | 15 => 6185 | _ => 0
  | 9, j => match j with | 0 => -2526 | 1 => 366 | 2 => -5041 | 3 => -275 | 4 => 2193 | 5 => -6694 | 6 => 3948 | 7 => 1446 | 8 => 580 | 9 => 24325507 | 10 => -3794 | 11 => -3559 | 12 => 8382 | 13 => 359 | 14 => -3591 | 15 => -396 | _ => 0
  | 10, j => match j with | 0 => -1494 | 1 => -3038 | 2 => -451 | 3 => -5992 | 4 => 830 | 5 => -1955 | 6 => 2196 | 7 => 1756 | 8 => 5612 | 9 => -3794 | 10 => 24346829 | 11 => 4580 | 12 => 1746 | 13 => 5829 | 14 => 1077 | 15 => 682 | _ => 0
  | 11, j => match j with | 1 => 72 | 2 => 4026 | 3 => -3173 | 4 => 1050 | 5 => 4412 | 6 => 4594 | 7 => -4222 | 8 => -3840 | 9 => -3559 | 10 => 4580 | 11 => 24332074 | 12 => -4692 | 13 => 533 | 14 => 4851 | 15 => -3971 | _ => 0
  | 12, j => match j with | 0 => -4182 | 1 => 3222 | 2 => -3829 | 3 => -1772 | 4 => -2198 | 5 => -6350 | 6 => 3474 | 7 => 150 | 8 => 958 | 9 => 8382 | 10 => 1746 | 11 => -4692 | 12 => 24353681 | 13 => -2811 | 14 => 2034 | 15 => 1052 | _ => 0
  | 13, j => match j with | 0 => 366 | 1 => -1550 | 2 => 839 | 3 => -6689 | 4 => -450 | 5 => -3556 | 6 => 1511 | 7 => 1147 | 8 => 2569 | 9 => 359 | 10 => 5829 | 11 => 533 | 12 => -2811 | 13 => 24323924 | 14 => 6538 | 15 => 3692 | _ => 0
  | 14, j => match j with | 1 => 3412 | 2 => 4650 | 3 => -841 | 4 => 1129 | 5 => -442 | 6 => -915 | 7 => -3625 | 8 => -6178 | 9 => -3591 | 10 => 1077 | 11 => 4851 | 12 => 2034 | 13 => 6538 | 14 => 24326080 | 15 => 2419 | _ => 0
  | 15, j => match j with | 0 => 1380 | 1 => -154 | 2 => -2918 | 3 => 4996 | 4 => 559 | 5 => -1917 | 6 => 1685 | 7 => -2302 | 8 => 6185 | 9 => -396 | 10 => 682 | 11 => -3971 | 12 => 1052 | 13 => 3692 | 14 => 2419 | 15 => 24340258 | _ => 0
  | _, _ => 0

theorem psd_RP_01_chk : verifyCholeskyDD 16 1 10 (fun _ => 1) M_RP_01 M_RP_01 U_RP_01 Del_RP_01 = true := by decide
theorem psd_RP_01 (v : Nat → Int) : 0 ≤ quadFn 16 M_RP_01 v :=
  quadFn_nonneg_of_cholesky_dd psd_RP_01_chk v

def M_RP_11 : Nat → Nat → Int
  | 0, j => match j with | 0 => 1111702 | 1 => 288581 | 2 => 27551 | 3 => -270883 | 4 => 78507 | 5 => -184318 | 6 => 27551 | 7 => -184318 | 9 => 253185 | 10 => -196305 | 11 => 306279 | 12 => 121269 | 14 => -196305 | _ => 0
  | 1, j => match j with | 0 => 288581 | 1 => 1331416 | 2 => 288581 | 4 => -270883 | 5 => -270883 | 6 => -17698 | 7 => -17698 | 8 => -253185 | 10 => 253185 | 12 => 306279 | 13 => -306279 | 14 => -559464 | 15 => 559464 | _ => 0
  | 2, j => match j with | 0 => 27551 | 1 => 288581 | 2 => 1111702 | 3 => -270883 | 4 => -184318 | 5 => 78507 | 6 => -184318 | 7 => 27551 | 8 => 196305 | 9 => -253185 | 11 => -306279 | 13 => -121269 | 15 => 196305 | _ => 0
  | 3, j => match j with | 0 => -270883 | 2 => -270883 | 3 => 1331416 | 4 => 288581 | 5 => 288581 | 6 => -17698 | 7 => -17698 | 8 => -306279 | 10 => 306279 | 12 => 253185 | 13 => -253185 | 14 => -559464 | 15 => 559464 | _ => 0
  | 4, j => match j with | 0 => 78507 | 1 => -270883 | 2 => -184318 | 3 => 288581 | 4 => 1111702 | 5 => 27551 | 6 => -184318 | 7 => 27551 | 8 => -121269 | 9 => -306279 | 11 => -253185 | 13 => 196305 | 15 => 196305 | _ => 0
  | 5, j => match j with | 0 => -184318 | 1 => -270883 | 2 => 78507 | 3 => 288581 | 4 => 27551 | 5 => 1111702 | 6 => 27551 | 7 => -184318 | 9 => 306279 | 10 => 121269 | 11 => 253185 | 12 => -196305 | 14 => -196305 | _ => 0
  | 6, j => match j with | 0 => 27551 | 1 => -17698 | 2 => -184318 | 3 => -17698 | 4 => -184318 | 5 => 27551 | 6 => 1111702 | 7 => 78507 | 8 => 196305 | 9 => 559464 | 11 => 559464 | 13 => 196305 | 15 => -121269 | _ => 0
  | 7, j => match j with | 0 => -184318 | 1 => -17698 | 2 => 27551 | 3 => -17698 | 4 => 27551 | 5 => -184318 | 6 => 78507 | 7 => 1111702 | 9 => -559464 | 10 => -196305 | 11 => -559464 | 12 => -196305 | 14 => 121269 | _ => 0
  | 8, j => match j with | 1 => -253185 | 2 => 196305 | 3 => -306279 | 4 => -121269 | 6 => 196305 | 8 => 3335106 | 9 => 865743 | 10 => 82653 | 11 => -812649 | 12 => 235521 | 13 => -552954 | 14 => 82653 | 15 => -552954 | _ => 0
  | 9, j => match j with | 0 => 253185 | 2 => -253185 | 4 => -306279 | 5 => 306279 | 6 => 559464 | 7 => -559464 | 8 => 865743 | 9 => 3994248 | 10 => 865743 | 12 => -812649 | 13 => -812649 | 14 => -53094 | 15 => -53094 | _ => 0
  | 10, j => match j with | 0 => -196305 | 1 => 253185 | 3 => 306279 | 5 => 121269 | 7 => -196305 | 8 => 82653 | 9 => 865743 | 10 => 3335106 | 11 => -812649 | 12 => -552954 | 13 => 235521 | 14 => -552954 | 15 => 82653 | _ => 0
  | 11, j => match j with | 0 => 306279 | 2 => -306279 | 4 => -253185 | 5 => 253185 | 6 => 559464 | 7 => -559464 | 8 => -812649 | 10 => -812649 | 11 => 3994248 | 12 => 865743 | 13 => 865743 | 14 => -53094 | 15 => -53094 | _ => 0
  | 12, j => match j with | 0 => 121269 | 1 => 306279 | 3 => 253185 | 5 => -196305 | 7 => -196305 | 8 => 235521 | 9 => -812649 | 10 => -552954 | 11 => 865743 | 12 => 3335106 | 13 => 82653 | 14 => -552954 | 15 => 82653 | _ => 0
  | 13, j => match j with | 1 => -306279 | 2 => -121269 | 3 => -253185 | 4 => 196305 | 6 => 196305 | 8 => -552954 | 9 => -812649 | 10 => 235521 | 11 => 865743 | 12 => 82653 | 13 => 3335106 | 14 => 82653 | 15 => -552954 | _ => 0
  | 14, j => match j with | 0 => -196305 | 1 => -559464 | 3 => -559464 | 5 => -196305 | 7 => 121269 | 8 => 82653 | 9 => -53094 | 10 => -552954 | 11 => -53094 | 12 => -552954 | 13 => 82653 | 14 => 3335106 | 15 => 235521 | _ => 0
  | 15, j => match j with | 1 => 559464 | 2 => 196305 | 3 => 559464 | 4 => 196305 | 6 => -121269 | 8 => -552954 | 9 => -53094 | 10 => 82653 | 11 => -53094 | 12 => 82653 | 13 => -552954 | 14 => 235521 | 15 => 3335106 | _ => 0
  | _, _ => 0

def U_RP_11 : Nat → Nat → Int
  | 0, j => match j with | 0 => 9318 | 1 => 3097 | 2 => 296 | 3 => -2907 | 4 => 842 | 5 => -1978 | 6 => 296 | 7 => -1978 | 9 => 2717 | 10 => -2107 | 11 => 3287 | 12 => 1301 | 14 => -2107 | _ => 0
  | 1, j => match j with | 1 => 9961 | 2 => 2805 | 3 => 904 | 4 => -2981 | 5 => -2105 | 6 => -270 | 7 => 437 | 8 => -2542 | 9 => -845 | 10 => 3197 | 11 => -1022 | 12 => 2670 | 13 => -3075 | 14 => -4962 | 15 => 5617 | _ => 0
  | 2, j => match j with | 2 => 8881 | 3 => -3239 | 4 => -1162 | 5 => 1615 | 6 => -2000 | 7 => 238 | 8 => 3013 | 9 => -2674 | 10 => -940 | 11 => -3235 | 12 => -887 | 13 => -394 | 14 => 1637 | 15 => 436 | _ => 0
  | 3, j => match j with | 3 => 9437 | 4 => 3205 | 5 => 3205 | 6 => -757 | 7 => -757 | 8 => -1968 | 10 => 1968 | 12 => 2524 | 13 => -2524 | 14 => -5540 | 15 => 5540 | _ => 0
  | 4, j => match j with | 4 => 8100 | 5 => -1265 | 6 => -2393 | 7 => 1040 | 8 => -1222 | 9 => -4758 | 10 => 482 | 11 => -4308 | 12 => -278 | 13 => 2234 | 14 => 819 | 15 => 2361 | _ => 0
  | 5, j => match j with | 5 => 8001 | 6 => 675 | 7 => -2258 | 8 => -682 | 9 => 4065 | 10 => 1313 | 11 => 3680 | 12 => -2305 | 13 => 635 | 14 => -2261 | 15 => -456 | _ => 0
  | 6, j => match j with | 6 => 8713 | 7 => 1431 | 8 => 2412 | 9 => 4067 | 10 => 156 | 11 => 4067 | 12 => 156 | 13 => 2412 | 14 => 213 | 15 => 47 | _ => 0
  | 7, j => match j with | 7 => 8595 | 8 => -560 | 9 => -4800 | 10 => -2471 | 11 => -4800 | 12 => -2471 | 13 => -560 | 14 => -83 | 15 => -223 | _ => 0
  | 8, j => match j with | 8 => 16783 | 9 => 4585 | 10 => 1360 | 11 => -5325 | 12 => 2044 | 13 => -4163 | 14 => -1268 | 15 => -1734 | _ => 0
  | 9, j => match j with | 9 => 16127 | 10 => 4385 | 11 => -4283 | 12 => -6123 | 13 => -4358 | 14 => 1131 | 15 => 1263 | _ => 0
  | 10, j => match j with | 10 => 16143 | 11 => -3924 | 12 => -2837 | 13 => 3659 | 14 => -2003 | 15 => -1516 | _ => 0
  | 11, j => match j with | 11 => 14798 | 12 => 3410 | 13 => 3410 | 14 => 180 | 15 => 180 | _ => 0
  | 12, j => match j with | 12 => 14843 | 13 => 229 | 14 => -1743 | 15 => -1005 | _ => 0
  | 13, j => match j with | 13 => 14842 | 14 => -978 | 15 => -1728 | _ => 0
  | 14, j => match j with | 14 => 15165 | 15 => 4502 | _ => 0
  | 15, j => match j with | 15 => 14481 | _ => 0
  | _, _ => 0

def Del_RP_11 : Nat → Nat → Int
  | 0, j => match j with | 0 => 24345076 | 1 => 254 | 2 => -3028 | 3 => -874 | 4 => 4944 | 5 => -796 | 6 => -3028 | 7 => -796 | 9 => 1494 | 10 => 2526 | 11 => -366 | 12 => 4182 | 14 => 2526 | _ => 0
  | 1, j => match j with | 0 => 254 | 1 => 24328670 | 2 => 783 | 3 => -1765 | 4 => -2233 | 5 => 5471 | 6 => 2958 | 7 => 3109 | 8 => 2362 | 9 => 2496 | 10 => -1438 | 11 => 303 | 12 => 2833 | 13 => 2175 | 14 => 5461 | 15 => -4537 | _ => 0
  | 2, j => match j with | 0 => -3028 | 1 => 783 | 2 => 24342398 | 3 => 2011 | 4 => 395 | 5 => -2102 | 6 => -66 | 7 => 1125 | 8 => 2357 | 9 => -4713 | 10 => 4227 | 11 => -4107 | 12 => 3001 | 13 => -2411 | 14 => 3885 | 15 => 2699 | _ => 0
  | 3, j => match j with | 0 => -874 | 1 => -1765 | 2 => 2011 | 3 => 24325645 | 4 => -8685 | 5 => -3626 | 6 => 561 | 7 => -203 | 8 => 1191 | 9 => 1113 | 10 => -3913 | 11 => 1032 | 12 => -5154 | 13 => 4122 | 14 => -2578 | 15 => -144 | _ => 0
  | 4, j => match j with | 0 => 4944 | 1 => -2233 | 2 => 395 | 3 => -8685 | 4 => 24342606 | 5 => -3324 | 6 => -417 | 7 => 2014 | 8 => 2144 | 9 => -1947 | 10 => 431 | 11 => 2994 | 12 => -4486 | 13 => 117 | 14 => 6366 | 15 => 1609 | _ => 0
  | 5, j => match j with | 0 => -796 | 1 => 5471 | 2 => -2102 | 3 => -3626 | 4 => -3324 | 5 => 24330215 | 6 => 603 | 7 => -726 | 8 => 1387 | 9 => -1024 | 10 => 4016 | 11 => 101 | 12 => -3052 | 13 => -1770 | 14 => -4915 | 15 => -934 | _ => 0
  | 6, j => match j with | 0 => -3028 | 1 => 2958 | 2 => -66 | 3 => 561 | 4 => -417 | 5 => 603 | 6 => 24338192 | 7 => 1696 | 8 => 732 | 9 => 478 | 10 => 4561 | 11 => -1307 | 12 => 3865 | 13 => 3163 | 14 => -5675 | 15 => 3632 | _ => 0
  | 7, j => match j with | 0 => -796 | 1 => 3109 | 2 => 1125 | 3 => -203 | 4 => 2014 | 5 => -726 | 6 => 1696 | 7 => 24335104 | 8 => -3464 | 9 => -3284 | 10 => -3256 | 11 => -2287 | 12 => -2699 | 13 => -1023 | 14 => -4254 | 15 => -277 | _ => 0
  | 8, j => match j with | 1 => 2362 | 2 => 2357 | 3 => 1191 | 4 => 2144 | 5 => 1387 | 6 => 732 | 7 => -3464 | 8 => 24338802 | 9 => -6533 | 10 => -3124 | 11 => 1486 | 12 => 2793 | 13 => 7143 | 14 => -3681 | 15 => 9694 | _ => 0
  | 9, j => match j with | 0 => 1494 | 1 => 2496 | 2 => -4713 | 3 => 1113 | 4 => -1947 | 5 => -1024 | 6 => 478 | 7 => -3284 | 8 => -6533 | 9 => 24332778 | 10 => -4812 | 11 => 5154 | 12 => 10325 | 13 => 2483 | 14 => -2994 | 15 => 10547 | _ => 0
  | 10, j => match j with | 0 => 2526 | 1 => -1438 | 2 => 4227 | 3 => -3913 | 4 => 431 | 5 => 4016 | 6 => 4561 | 7 => -3256 | 8 => -3124 | 9 => -4812 | 10 => 24332974 | 11 => 4694 | 12 => 6295 | 13 => 13445 | 14 => 5253 | 15 => 10005 | _ => 0
  | 11, j => match j with | 0 => -366 | 1 => 303 | 2 => -4107 | 3 => 1032 | 4 => 2994 | 5 => 101 | 6 => -1307 | 7 => -2287 | 8 => 1486 | 9 => 5154 | 10 => 4694 | 11 => 24350675 | 12 => 12655 | 13 => 10175 | 14 => -6538 | 15 => -7192 | _ => 0
  | 12, j => match j with | 0 => 4182 | 1 => 2833 | 2 => 3001 | 3 => -5154 | 4 => -4486 | 5 => -3052 | 6 => 3865 | 7 => -2699 | 8 => 2793 | 9 => 10325 | 10 => 6295 | 11 => 12655 | 12 => 24350885 | 13 => -83 | 14 => -975 | 15 => -1237 | _ => 0
  | 13, j => match j with | 1 => 2175 | 2 => -2411 | 3 => 4122 | 4 => 117 | 5 => -1770 | 6 => 3163 | 7 => -1023 | 8 => 7143 | 9 => 2483 | 10 => 13445 | 11 => 10175 | 12 => -83 | 13 => 24327319 | 14 => -4965 | 15 => 4338 | _ => 0
  | 14, j => match j with | 0 => 2526 | 1 => 5461 | 2 => 3885 | 3 => -2578 | 4 => 6366 | 5 => -4915 | 6 => -5675 | 7 => -4254 | 8 => -3681 | 9 => -2994 | 10 => 5253 | 11 => -6538 | 12 => -975 | 13 => -4965 | 14 => 24340046 | 15 => -2315 | _ => 0
  | 15, j => match j with | 1 => -4537 | 2 => 2699 | 3 => -144 | 4 => 1609 | 5 => -934 | 6 => 3632 | 7 => -277 | 8 => 9694 | 9 => 10547 | 10 => 10005 | 11 => -7192 | 12 => -1237 | 13 => 4338 | 14 => -2315 | 15 => 24348065 | _ => 0
  | _, _ => 0

theorem psd_RP_11_chk : verifyCholeskyDD 16 1 10 (fun _ => 1) M_RP_11 M_RP_11 U_RP_11 Del_RP_11 = true := by decide
theorem psd_RP_11 (v : Nat → Int) : 0 ≤ quadFn 16 M_RP_11 v :=
  quadFn_nonneg_of_cholesky_dd psd_RP_11_chk v

def M_RP_12 : Nat → Nat → Int
  | 0, j => match j with | 0 => 1331416 | 1 => 288581 | 2 => 288581 | 3 => -270883 | 5 => -270883 | 6 => 288581 | 7 => -270883 | 9 => -253185 | 10 => 253185 | 11 => 306279 | 13 => -306279 | 14 => -253185 | 15 => 306279 | _ => 0
  | 1, j => match j with | 0 => 288581 | 1 => 1111702 | 2 => 27551 | 3 => 78507 | 4 => -270883 | 5 => -184318 | 6 => 92159 | 7 => -111928 | 8 => 253185 | 10 => -196305 | 11 => 121269 | 12 => 306279 | 14 => 276477 | 15 => 56826 | _ => 0
  | 2, j => match j with | 0 => 288581 | 1 => 27551 | 2 => 1111702 | 3 => -184318 | 4 => -270883 | 5 => 78507 | 6 => 84377 | 7 => 92159 | 8 => -253185 | 9 => 196305 | 12 => -306279 | 13 => -121269 | 14 => -139479 | 15 => 276477 | _ => 0
  | 3, j => match j with | 0 => -270883 | 1 => 78507 | 2 => -184318 | 3 => 1111702 | 4 => 288581 | 5 => 27551 | 6 => 84377 | 7 => 92159 | 8 => -306279 | 9 => -121269 | 12 => -253185 | 13 => 196305 | 14 => -139479 | 15 => 276477 | _ => 0
  | 4, j => match j with | 1 => -270883 | 2 => -270883 | 3 => 288581 | 4 => 1331416 | 5 => 288581 | 6 => 288581 | 7 => -270883 | 9 => -306279 | 10 => 306279 | 11 => 253185 | 13 => -253185 | 14 => -253185 | 15 => 306279 | _ => 0
  | 5, j => match j with | 0 => -270883 | 1 => -184318 | 2 => 78507 | 3 => 27551 | 4 => 288581 | 5 => 1111702 | 6 => 92159 | 7 => -111928 | 8 => 306279 | 10 => 121269 | 11 => -196305 | 12 => 253185 | 14 => 276477 | 15 => 56826 | _ => 0
  | 6, j => match j with | 0 => 288581 | 1 => 92159 | 2 => 84377 | 3 => 84377 | 4 => 288581 | 5 => 92159 | 6 => 1111702 | 7 => 78507 | 8 => 253185 | 9 => -276477 | 10 => 139479 | 11 => 139479 | 12 => 253185 | 13 => -276477 | 15 => 121269 | _ => 0
  | 7, j => match j with | 0 => -270883 | 1 => -111928 | 2 => 92159 | 3 => 92159 | 4 => -270883 | 5 => -111928 | 6 => 78507 | 7 => 1111702 | 8 => -306279 | 9 => -56826 | 10 => -276477 | 11 => -276477 | 12 => -306279 | 13 => -56826 | 14 => -121269 | _ => 0
  | 8, j => match j with | 1 => 253185 | 2 => -253185 | 3 => -306279 | 5 => 306279 | 6 => 253185 | 7 => -306279 | 8 => 3994248 | 9 => 865743 | 10 => 865743 | 11 => -812649 | 13 => -812649 | 14 => 865743 | 15 => -812649 | _ => 0
  | 9, j => match j with | 0 => -253185 | 2 => 196305 | 3 => -121269 | 4 => -306279 | 6 => -276477 | 7 => -56826 | 8 => 865743 | 9 => 3335106 | 10 => 82653 | 11 => 235521 | 12 => -812649 | 13 => -552954 | 14 => 276477 | 15 => -335784 | _ => 0
  | 10, j => match j with | 0 => 253185 | 1 => -196305 | 4 => 306279 | 5 => 121269 | 6 => 139479 | 7 => -276477 | 8 => 865743 | 9 => 82653 | 10 => 3335106 | 11 => -552954 | 12 => -812649 | 13 => 235521 | 14 => 253131 | 15 => 276477 | _ => 0
  | 11, j => match j with | 0 => 306279 | 1 => 121269 | 4 => 253185 | 5 => -196305 | 6 => 139479 | 7 => -276477 | 8 => -812649 | 9 => 235521 | 10 => -552954 | 11 => 3335106 | 12 => 865743 | 13 => 82653 | 14 => 253131 | 15 => 276477 | _ => 0
  | 12, j => match j with | 1 => 306279 | 2 => -306279 | 3 => -253185 | 5 => 253185 | 6 => 253185 | 7 => -306279 | 9 => -812649 | 10 => -812649 | 11 => 865743 | 12 => 3994248 | 13 => 865743 | 14 => 865743 | 15 => -812649 | _ => 0
  | 13, j => match j with | 0 => -306279 | 2 => -121269 | 3 => 196305 | 4 => -253185 | 6 => -276477 | 7 => -56826 | 8 => -812649 | 9 => -552954 | 10 => 235521 | 11 => 82653 | 12 => 865743 | 13 => 3335106 | 14 => 276477 | 15 => -335784 | _ => 0
  | 14, j => match j with | 0 => -253185 | 1 => 276477 | 2 => -139479 | 3 => -139479 | 4 => -253185 | 5 => 276477 | 7 => -121269 | 8 => 865743 | 9 => 276477 | 10 => 253131 | 11 => 253131 | 12 => 865743 | 13 => 276477 | 14 => 3335106 | 15 => 235521 | _ => 0
  | 15, j => match j with | 0 => 306279 | 1 => 56826 | 2 => 276477 | 3 => 276477 | 4 => 306279 | 5 => 56826 | 6 => 121269 | 8 => -812649 | 9 => -335784 | 10 => 276477 | 11 => 276477 | 12 => -812649 | 13 => -335784 | 14 => 235521 | 15 => 3335106 | _ => 0
  | _, _ => 0

def U_RP_12 : Nat → Nat → Int
  | 0, j => match j with | 0 => 10431 | 1 => 2767 | 2 => 2767 | 3 => -2597 | 5 => -2597 | 6 => 2767 | 7 => -2597 | 9 => -2427 | 10 => 2427 | 11 => 2936 | 13 => -2936 | 14 => -2427 | 15 => 2936 | _ => 0
  | 1, j => match j with | 1 => 8898 | 2 => -551 | 3 => 1690 | 4 => -3044 | 5 => -1264 | 6 => 176 | 7 => -450 | 8 => 2845 | 9 => 755 | 10 => -2961 | 11 => 450 | 12 => 3442 | 13 => 913 | 14 => 3862 | 15 => -274 | _ => 0
  | 2, j => match j with | 2 => 8881 | 3 => -1162 | 4 => -3239 | 5 => 1615 | 6 => 99 | 7 => 1819 | 8 => -2674 | 9 => 3013 | 10 => -940 | 11 => -887 | 12 => -3235 | 13 => -394 | 14 => -575 | 15 => 2181 | _ => 0
  | 3, j => match j with | 3 => 8711 | 4 => 3471 | 5 => 3 | 6 => 1773 | 7 => 614 | 8 => -4424 | 9 => -1860 | 10 => 1173 | 11 => 670 | 12 => -4005 | 13 => 1149 | 14 => -3150 | 15 => 4393 | _ => 0
  | 4, j => match j with | 4 => 8775 | 5 => 3445 | 6 => 2685 | 7 => -2815 | 8 => 1750 | 9 => -1381 | 10 => 1653 | 11 => 2449 | 12 => 1585 | 13 => -3168 | 14 => -512 | 15 => 2462 | _ => 0
  | 5, j => match j with | 5 => 8001 | 6 => 901 | 7 => -1468 | 8 => 4065 | 9 => -682 | 10 => 1313 | 11 => -2305 | 12 => 3680 | 13 => 635 | 14 => 3615 | 15 => 118 | _ => 0
  | 6, j => match j with | 6 => 8245 | 7 => 2756 | 8 => 2979 | 9 => -1667 | 10 => 18 | 11 => 18 | 12 => 2979 | 13 => -1667 | 14 => 1188 | 15 => -1294 | _ => 0
  | 7, j => match j with | 7 => 7650 | 8 => -2495 | 9 => -2127 | 10 => -1981 | 11 => -1981 | 12 => -2495 | 13 => -2127 | 14 => -1715 | 15 => 1505 | _ => 0
  | 8, j => match j with | 8 => 17481 | 9 => 5097 | 10 => 4831 | 11 => -4683 | 12 => -3947 | 13 => -4417 | 14 => 2202 | 15 => -2997 | _ => 0
  | 9, j => match j with | 9 => 15954 | 10 => -265 | 11 => 3495 | 12 => -3578 | 13 => -3041 | 14 => 224 | 15 => -304 | _ => 0
  | 10, j => match j with | 10 => 16139 | 11 => -2733 | 12 => -3950 | 13 => 3248 | 14 => 1728 | 15 => 1846 | _ => 0
  | 11, j => match j with | 11 => 15565 | 12 => 4348 | 13 => 1234 | 14 => 3387 | 15 => 479 | _ => 0
  | 12, j => match j with | 12 => 15578 | 13 => 4381 | 14 => 2573 | 15 => -3858 | _ => 0
  | 13, j => match j with | 13 => 14848 | 14 => 279 | 15 => -1614 | _ => 0
  | 14, j => match j with | 14 => 15309 | 15 => 4182 | _ => 0
  | 15, j => match j with | 15 => 14789 | _ => 0
  | _, _ => 0

def Del_RP_12 : Nat → Nat → Int
  | 0, j => match j with | 0 => 24335839 | 1 => -4477 | 2 => -4477 | 3 => 1007 | 5 => 1007 | 6 => -4477 | 7 => 1007 | 9 => -2463 | 10 => 2463 | 11 => 2484 | 13 => -2484 | 14 => -2463 | 15 => 2484 | _ => 0
  | 1, j => match j with | 0 => -4477 | 1 => 24339507 | 2 => 1609 | 3 => -1021 | 4 => -2788 | 5 => 1171 | 6 => -6437 | 7 => -2801 | 8 => 3690 | 9 => -2481 | 10 => 969 | 11 => -1112 | 12 => 984 | 13 => 38 | 14 => -867 | 15 => -3260 | _ => 0
  | 2, j => match j with | 0 => -4477 | 1 => 1609 | 2 => 24338149 | 3 => 5011 | 4 => 15 | 5 => -2680 | 6 => -832 | 7 => -690 | 8 => -3111 | 9 => 3561 | 10 => 1120 | 11 => 1485 | 12 => -1323 | 13 => -811 | 14 => 2146 | 15 => 3353 | _ => 0
  | 3, j => match j with | 0 => 1007 | 1 => -1021 | 2 => 5011 | 3 => 24337926 | 4 => 2861 | 5 => -2652 | 6 => -3406 | 7 => -2885 | 8 => -5674 | 9 => -2203 | 10 => -3274 | 11 => -2772 | 12 => -6995 | 13 => -4029 | 14 => -6099 | 15 => 2451 | _ => 0
  | 4, j => match j with | 1 => -2788 | 2 => 15 | 3 => 2861 | 4 => 24336077 | 5 => 1181 | 6 => -453 | 7 => 4072 | 8 => -1452 | 9 => 3762 | 10 => -6602 | 11 => -238 | 12 => -7737 | 13 => -4473 | 14 => 1453 | 15 => 5950 | _ => 0
  | 5, j => match j with | 0 => 1007 | 1 => 1171 | 2 => -2680 | 3 => -2652 | 4 => 1181 | 5 => 24335835 | 6 => 333 | 7 => -2393 | 8 => 2947 | 9 => 5213 | 10 => 1798 | 11 => -913 | 12 => 1723 | 13 => -4772 | 14 => 4649 | 15 => -146 | _ => 0
  | 6, j => match j with | 0 => -4477 | 1 => -6437 | 2 => -832 | 3 => -3406 | 4 => -453 | 5 => 333 | 6 => 24328554 | 7 => 4819 | 8 => 3088 | 9 => 1304 | 10 => -2870 | 11 => -2479 | 12 => 578 | 13 => -4287 | 14 => 217 | 15 => -1254 | _ => 0
  | 7, j => match j with | 0 => 1007 | 1 => -2801 | 2 => -690 | 3 => -2885 | 4 => 4072 | 5 => -2393 | 6 => 4819 | 7 => 24340249 | 8 => 2988 | 9 => -7265 | 10 => -1872 | 11 => -3098 | 12 => 5176 | 13 => -5280 | 14 => -732 | 15 => -6281 | _ => 0
  | 8, j => match j with | 1 => 3690 | 2 => -3111 | 3 => -5674 | 4 => -1452 | 5 => 2947 | 6 => 3088 | 7 => 2988 | 8 => 24337171 | 9 => 1998 | 10 => -2886 | 11 => -1527 | 12 => 4091 | 13 => 2665 | 14 => 3646 | 15 => -6556 | _ => 0
  | 9, j => match j with | 0 => -2463 | 1 => -2481 | 2 => 3561 | 3 => -2203 | 4 => 3762 | 5 => 5213 | 6 => 1304 | 7 => -7265 | 8 => 1998 | 9 => 24327649 | 10 => 4065 | 11 => -6748 | 12 => -6811 | 13 => -1518 | 14 => 8695 | 15 => 4029 | _ => 0
  | 10, j => match j with | 0 => 2463 | 1 => 969 | 2 => 1120 | 3 => -3274 | 4 => -6602 | 5 => 1798 | 6 => -2870 | 7 => -1872 | 8 => -2886 | 9 => 4065 | 10 => 24336051 | 11 => 2906 | 12 => 4602 | 13 => -4414 | 14 => 7609 | 15 => -6705 | _ => 0
  | 11, j => match j with | 0 => 2484 | 1 => -1112 | 2 => 1485 | 3 => -2772 | 4 => -238 | 5 => -913 | 6 => -2479 | 7 => -3098 | 8 => -1527 | 9 => -6748 | 10 => 2906 | 11 => 24332996 | 12 => -6838 | 13 => 6822 | 14 => 2066 | 15 => 6402 | _ => 0
  | 12, j => match j with | 1 => 984 | 2 => -1323 | 3 => -6995 | 4 => -7737 | 5 => 1723 | 6 => 578 | 7 => 5176 | 8 => 4091 | 9 => -6811 | 10 => 4602 | 11 => -6838 | 12 => 24355514 | 13 => 4870 | 14 => 5260 | 15 => -6940 | _ => 0
  | 13, j => match j with | 0 => -2484 | 1 => 38 | 2 => -811 | 3 => -4029 | 4 => -4473 | 5 => -4772 | 6 => -4287 | 7 => -5280 | 8 => 2665 | 9 => -1518 | 10 => -4414 | 11 => 6822 | 12 => 4870 | 13 => 24352936 | 14 => 4283 | 15 => -10199 | _ => 0
  | 14, j => match j with | 0 => -2463 | 1 => -867 | 2 => 2146 | 3 => -6099 | 4 => 1453 | 5 => 4649 | 6 => 217 | 7 => -732 | 8 => 3646 | 9 => 8695 | 10 => 7609 | 11 => 2066 | 12 => 5260 | 13 => 4283 | 14 => 24348780 | 15 => -9763 | _ => 0
  | 15, j => match j with | 0 => 2484 | 1 => -3260 | 2 => 3353 | 3 => 2451 | 4 => 5950 | 5 => -146 | 6 => -1254 | 7 => -6281 | 8 => -6556 | 9 => 4029 | 10 => -6705 | 11 => 6402 | 12 => -6940 | 13 => -10199 | 14 => -9763 | 15 => 24341002 | _ => 0
  | _, _ => 0

theorem psd_RP_12_chk : verifyCholeskyDD 16 1 10 (fun _ => 1) M_RP_12 M_RP_12 U_RP_12 Del_RP_12 = true := by decide
theorem psd_RP_12 (v : Nat → Int) : 0 ≤ quadFn 16 M_RP_12 v :=
  quadFn_nonneg_of_cholesky_dd psd_RP_12_chk v


def cRe3 : Nat → Int
  | 0 => 2
  | _ => -1

def cIm3 : Nat → Int
  | 1 => 1
  | 2 => -1
  | _ => 0

def dotF32 (c0 c1 sh : Nat) : Nat := (c0 * (sh % 3) + c1 * (sh / 3)) % 3

def chiCoeff16 (M16 : Nat → Nat → Int) (c0 c1 ai aj si sj : Nat) : Int :=
  let pi := dotF32 c0 c1 si
  let pj := dotF32 c0 c1 sj
  let ri := cRe3 pi; let ii := cIm3 pi
  let rj := cRe3 pj; let ij := cIm3 pj
  ri * rj * M16 ai aj +
  ri * ij * M16 ai (aj + 8) +
  ii * rj * M16 (ai + 8) aj +
  ii * ij * M16 (ai + 8) (aj + 8)

def chiCoeff16_diff (M16 : Nat → Nat → Int) (c0 c1 ai aj d : Nat) : Int :=
  let pd := dotF32 c0 c1 d
  2 * cRe3 pd * M16 ai aj + 2 * cIm3 pd * M16 ai (aj + 8)

private theorem dotF32_sub_ok :
    checkAll2 3 (fun c0 c1 => checkAll2 9 (fun si sj =>
      decide (dotF32 c0 c1 (subF32 sj si) = (dotF32 c0 c1 sj + 3 - dotF32 c0 c1 si) % 3))) = true := by decide

private theorem m16_block_struct (M16 : Nat → Nat → Int)
    (h1 : checkAll2 8 (fun a b => decide (M16 (a + 8) (b + 8) = 3 * M16 a b)) = true)
    (h2 : checkAll2 8 (fun a b => decide (M16 (a + 8) b = -M16 a (b + 8))) = true)
    (c0 c1 ai aj si sj : Nat) (hc0 : c0 < 3) (hc1 : c1 < 3)
    (hai : ai < 8) (haj : aj < 8) (hsi : si < 9) (hsj : sj < 9) :
    chiCoeff16 M16 c0 c1 ai aj si sj = chiCoeff16_diff M16 c0 c1 ai aj (subF32 sj si) := by
  have hb1 : M16 (ai + 8) (aj + 8) = 3 * M16 ai aj := of_decide_eq_true (checkAll2_spec h1 ai aj hai haj)
  have hb2 : M16 (ai + 8) aj = -M16 ai (aj + 8) := of_decide_eq_true (checkAll2_spec h2 ai aj hai haj)
  unfold chiCoeff16 chiCoeff16_diff
  rw [hb1, hb2]
  have hdot : dotF32 c0 c1 (subF32 sj si) = (dotF32 c0 c1 sj + 3 - dotF32 c0 c1 si) % 3 :=
    of_decide_eq_true (checkAll2_spec (checkAll2_spec dotF32_sub_ok c0 c1 hc0 hc1) si sj hsi hsj)
  rw [hdot]
  have hpi : dotF32 c0 c1 si < 3 := Nat.mod_lt _ (by decide)
  have hpj : dotF32 c0 c1 sj < 3 := Nat.mod_lt _ (by decide)
  have htrig : ∀ a b : Nat, a < 3 → b < 3 →
      cRe3 a * cRe3 b + 3 * (cIm3 a * cIm3 b) = 2 * cRe3 ((b + 3 - a) % 3) ∧
      cRe3 a * cIm3 b - cIm3 a * cRe3 b = 2 * cIm3 ((b + 3 - a) % 3) := by
    intro a b ha hb
    match a, b with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => decide
  obtain ⟨ht1, ht2⟩ := htrig (dotF32 c0 c1 si) (dotF32 c0 c1 sj) hpi hpj
  let kr := M16 ai aj; let ki := M16 ai (aj + 8)
  let ri := cRe3 (dotF32 c0 c1 si); let ii := cIm3 (dotF32 c0 c1 si)
  let rj := cRe3 (dotF32 c0 c1 sj); let ij := cIm3 (dotF32 c0 c1 sj)
  show ri * rj * kr + ri * ij * ki + ii * rj * -ki + ii * ij * (3 * kr) =
       2 * cRe3 ((dotF32 c0 c1 sj + 3 - dotF32 c0 c1 si) % 3) * kr +
       2 * cIm3 ((dotF32 c0 c1 sj + 3 - dotF32 c0 c1 si) % 3) * ki
  rw [← ht1, ← ht2]
  have e1 : (ri * rj + 3 * (ii * ij)) * kr = ri * rj * kr + ii * ij * (3 * kr) := by
    rw [Int.add_mul, Int.mul_assoc 3, Int.mul_comm 3 (ii * ij * kr),
        Int.mul_assoc (ii * ij) kr 3, Int.mul_comm kr 3]
  have e2 : (ri * ij - ii * rj) * ki = ri * ij * ki + ii * rj * -ki := by
    rw [Int.sub_mul, Int.mul_neg]; omega
  have e3 : ri * rj * kr + ri * ij * ki + ii * rj * -ki + ii * ij * (3 * kr) =
      (ri * rj * kr + ii * ij * (3 * kr)) + (ri * ij * ki + ii * rj * -ki) := by omega
  rw [e3, ← e1, ← e2]

private theorem hstruct_10_1 : checkAll2 8 (fun a b => decide (M_RP_10 (a + 8) (b + 8) = 3 * M_RP_10 a b)) = true := by decide
private theorem hstruct_10_2 : checkAll2 8 (fun a b => decide (M_RP_10 (a + 8) b = -M_RP_10 a (b + 8))) = true := by decide
private theorem hstruct_01_1 : checkAll2 8 (fun a b => decide (M_RP_01 (a + 8) (b + 8) = 3 * M_RP_01 a b)) = true := by decide
private theorem hstruct_01_2 : checkAll2 8 (fun a b => decide (M_RP_01 (a + 8) b = -M_RP_01 a (b + 8))) = true := by decide
private theorem hstruct_11_1 : checkAll2 8 (fun a b => decide (M_RP_11 (a + 8) (b + 8) = 3 * M_RP_11 a b)) = true := by decide
private theorem hstruct_11_2 : checkAll2 8 (fun a b => decide (M_RP_11 (a + 8) b = -M_RP_11 a (b + 8))) = true := by decide
private theorem hstruct_12_1 : checkAll2 8 (fun a b => decide (M_RP_12 (a + 8) (b + 8) = 3 * M_RP_12 a b)) = true := by decide
private theorem hstruct_12_2 : checkAll2 8 (fun a b => decide (M_RP_12 (a + 8) b = -M_RP_12 a (b + 8))) = true := by decide

def parsevalRHS_diff (ai aj d : Nat) : Int :=
  8 * M_RP_K0 ai aj +
  2 * (chiCoeff16_diff M_RP_10 1 0 ai aj d +
       chiCoeff16_diff M_RP_01 0 1 ai aj d +
       chiCoeff16_diff M_RP_11 1 1 ai aj d +
       chiCoeff16_diff M_RP_12 1 2 ai aj d)

theorem rp_parseval_576_ok :
    checkAll2 8 (fun a b => checkAll1 9 (fun d =>
      decide (72 * K_tab_RP a b d = parsevalRHS_diff a b d))) = true := by decide

private theorem htriOrb_lt : ∀ i, i < 72 → triOrb i < 8 := by
  have h : checkAll1 72 (fun i => decide (triOrb i < 8)) = true := by decide
  exact fun i hi => of_decide_eq_true (checkAll1_spec h i hi)

private theorem htriShift_lt : ∀ i, i < 72 → triShift i < 9 := by
  have h : checkAll1 72 (fun i => decide (triShift i < 9)) = true := by decide
  exact fun i hi => of_decide_eq_true (checkAll1_spec h i hi)

private theorem quadFn_orb_expand (M : Nat → Nat → Int) (v : Nat → Int) :
    quadFn 8 M (fun a => sumRange 72 (fun i => if triOrb i = a then v i else 0)) =
    sumRange 72 (fun i => sumRange 72 (fun j => M (triOrb i) (triOrb j) * v i * v j)) := by
  unfold quadFn
  have h1 : sumRange 8 (fun a => sumRange 8 (fun b =>
      M a b * sumRange 72 (fun i => if triOrb i = a then v i else 0) *
              sumRange 72 (fun j => if triOrb j = b then v j else 0))) =
    sumRange 8 (fun a => sumRange 8 (fun b => sumRange 72 (fun i => sumRange 72 (fun j =>
      if triOrb i = a then (if triOrb j = b then M a b * v i * v j else 0) else 0)))) :=
    sumRange_congr (fun a _ => sumRange_congr (fun b _ => by
      rw [← sumRange_mul_left (M a b), ← sumRange_mul_right]
      exact sumRange_congr (fun i _ => by
        rw [← sumRange_mul_left]
        exact sumRange_congr (fun j _ => by
          by_cases hi : triOrb i = a <;> by_cases hj : triOrb j = b <;> simp [hi, hj, Int.mul_assoc]))))
  rw [h1]
  have hs1 : sumRange 8 (fun a => sumRange 8 (fun b => sumRange 72 (fun i => sumRange 72 (fun j =>
      if triOrb i = a then (if triOrb j = b then M a b * v i * v j else 0) else 0)))) =
    sumRange 72 (fun i => sumRange 72 (fun j => sumRange 8 (fun a => sumRange 8 (fun b =>
      if triOrb i = a then (if triOrb j = b then M a b * v i * v j else 0) else 0)))) := by
    have step1 := sumRange_congr (n := 8) (fun a _ => sumRange_swap 8 72 (fun b i => sumRange 72 (fun j =>
      if triOrb i = a then (if triOrb j = b then M a b * v i * v j else 0) else 0)))
    rw [step1, sumRange_swap 8 72]
    exact sumRange_congr (fun i _ => by
      have step2 := sumRange_congr (n := 8) (fun a _ => sumRange_swap 8 72 (fun b j =>
        if triOrb i = a then (if triOrb j = b then M a b * v i * v j else 0) else 0))
      rw [step2, sumRange_swap 8 72])
  rw [hs1]
  exact sumRange_congr (fun i hi => sumRange_congr (fun j hj => by
    have hinner : ∀ a, sumRange 8 (fun b =>
        if triOrb i = a then (if triOrb j = b then M a b * v i * v j else 0) else 0) =
      if a = triOrb i then M (triOrb i) (triOrb j) * v i * v j else 0 := by
      intro a
      by_cases ha : a = triOrb i
      · subst ha; rw [ite_eq_left rfl]
        have hcon : sumRange 8 (fun b => if triOrb i = triOrb i then (if triOrb j = b then M (triOrb i) b * v i * v j else 0) else 0) =
            sumRange 8 (fun b => if b = triOrb j then M (triOrb i) (triOrb j) * v i * v j else 0) :=
          sumRange_congr (fun b _ => by
            rw [ite_eq_left rfl]
            by_cases hb : b = triOrb j
            · subst hb; simp
            · rw [ite_eq_right (fun h => hb h.symm), ite_eq_right hb])
        rw [hcon, sumRange_single (htriOrb_lt j hj)]
      · rw [ite_eq_right ha]
        exact sumRange_eq_zero (fun b _ => ite_eq_right (fun h => ha h.symm))
    rw [sumRange_congr (fun a _ => hinner a), sumRange_single (htriOrb_lt i hi)]))

private theorem quadFn16_chi_expand (M16 : Nat → Nat → Int) (c0 c1 : Nat) (v : Nat → Int) :
    quadFn 16 M16 (fun k =>
      if k < 8 then sumRange 72 (fun i => if triOrb i = k then cRe3 (dotF32 c0 c1 (triShift i)) * v i else 0)
      else sumRange 72 (fun i => if triOrb i = k - 8 then cIm3 (dotF32 c0 c1 (triShift i)) * v i else 0)) =
    sumRange 72 (fun i => sumRange 72 (fun j => chiCoeff16 M16 c0 c1 (triOrb i) (triOrb j) (triShift i) (triShift j) * v i * v j)) := by
  let wt : Nat → Nat → Int := fun k i =>
    if k < 8 then (if triOrb i = k then cRe3 (dotF32 c0 c1 (triShift i)) else 0)
    else (if triOrb i = k - 8 then cIm3 (dotF32 c0 c1 (triShift i)) else 0)
  have harg : ∀ k, (if k < 8 then sumRange 72 (fun i => if triOrb i = k then cRe3 (dotF32 c0 c1 (triShift i)) * v i else 0)
      else sumRange 72 (fun i => if triOrb i = k - 8 then cIm3 (dotF32 c0 c1 (triShift i)) * v i else 0)) =
      sumRange 72 (fun i => wt k i * v i) := by
    intro k; simp only [wt]; split <;> exact sumRange_congr (fun i _ => by split <;> simp)
  unfold quadFn
  have hcongr0 : sumRange 16 (fun a => sumRange 16 (fun b =>
      M16 a b *
        (if a < 8 then sumRange 72 (fun i => if triOrb i = a then cRe3 (dotF32 c0 c1 (triShift i)) * v i else 0)
         else sumRange 72 (fun i => if triOrb i = a - 8 then cIm3 (dotF32 c0 c1 (triShift i)) * v i else 0)) *
        (if b < 8 then sumRange 72 (fun i => if triOrb i = b then cRe3 (dotF32 c0 c1 (triShift i)) * v i else 0)
         else sumRange 72 (fun i => if triOrb i = b - 8 then cIm3 (dotF32 c0 c1 (triShift i)) * v i else 0)))) =
    sumRange 16 (fun a => sumRange 16 (fun b =>
      M16 a b * sumRange 72 (fun i => wt a i * v i) * sumRange 72 (fun j => wt b j * v j))) :=
    sumRange_congr (fun a _ => sumRange_congr (fun b _ => by rw [harg a, harg b]))
  rw [hcongr0]
  have h1 : sumRange 16 (fun a => sumRange 16 (fun b =>
      M16 a b * sumRange 72 (fun i => wt a i * v i) * sumRange 72 (fun j => wt b j * v j))) =
    sumRange 72 (fun i => sumRange 72 (fun j =>
      sumRange 16 (fun a => sumRange 16 (fun b => M16 a b * wt a i * wt b j)) * v i * v j)) := by
    have hstep : sumRange 16 (fun a => sumRange 16 (fun b =>
        M16 a b * sumRange 72 (fun i => wt a i * v i) * sumRange 72 (fun j => wt b j * v j))) =
      sumRange 16 (fun a => sumRange 16 (fun b =>
        sumRange 72 (fun i => sumRange 72 (fun j => M16 a b * wt a i * wt b j * v i * v j)))) :=
      sumRange_congr (fun a _ => sumRange_congr (fun b _ => by
        rw [← sumRange_mul_left (M16 a b), ← sumRange_mul_right]
        exact sumRange_congr (fun i _ => by
          rw [← sumRange_mul_left]
          exact sumRange_congr (fun j _ => by
            let m := M16 a b; let wi := wt a i; let wj := wt b j
            show m * (wi * v i) * (wj * v j) = m * wi * wj * v i * v j
            calc m * (wi * v i) * (wj * v j)
                = (m * wi) * (v i * (wj * v j)) := by rw [← Int.mul_assoc m wi, Int.mul_assoc (m * wi)]
              _ = (m * wi) * (wj * (v i * v j)) := by rw [← Int.mul_assoc (v i) wj, Int.mul_comm (v i) wj, Int.mul_assoc wj]
              _ = m * wi * wj * v i * v j := by rw [← Int.mul_assoc, ← Int.mul_assoc]))))
    rw [hstep]
    have hsw : sumRange 16 (fun a => sumRange 16 (fun b => sumRange 72 (fun i => sumRange 72 (fun j =>
        M16 a b * wt a i * wt b j * v i * v j)))) =
      sumRange 72 (fun i => sumRange 72 (fun j => sumRange 16 (fun a => sumRange 16 (fun b =>
        M16 a b * wt a i * wt b j * v i * v j)))) := by
      have s1 := sumRange_congr (n := 16) (fun a _ => sumRange_swap 16 72 (fun b i => sumRange 72 (fun j =>
        M16 a b * wt a i * wt b j * v i * v j)))
      rw [s1, sumRange_swap 16 72]
      exact sumRange_congr (fun i _ => by
        have s2 := sumRange_congr (n := 16) (fun a _ => sumRange_swap 16 72 (fun b j =>
          M16 a b * wt a i * wt b j * v i * v j))
        rw [s2, sumRange_swap 16 72])
    rw [hsw]
    exact sumRange_congr (fun i _ => sumRange_congr (fun j _ => by
      rw [← sumRange_mul_right, ← sumRange_mul_right]
      exact sumRange_congr (fun a _ => by rw [← sumRange_mul_right, ← sumRange_mul_right])))
  rw [h1]
  exact sumRange_congr (fun i hi => sumRange_congr (fun j hj => by
    congr 2
    have split16 : ∀ f : Nat → Int, sumRange 16 f = sumRange 8 f + sumRange 8 (fun k => f (k + 8)) := by
      intro f
      have hsp : ∀ b, sumRange (8 + b) f = sumRange 8 f + sumRange b (fun k => f (k + 8)) := by
        intro b; induction b with
        | zero => simp [sumRange]
        | succ m ih =>
          change sumRange (8 + m + 1) f = sumRange 8 f + sumRange (m + 1) (fun k => f (k + 8))
          simp only [sumRange, ih]
          have : 8 + m = m + 8 := Nat.add_comm 8 m
          rw [this]; omega
      exact hsp 8
    rw [split16]
    have hlow : ∀ k, k < 8 →
        sumRange 16 (fun b => M16 k b * wt k i * wt b j) =
        if k = triOrb i then
          cRe3 (dotF32 c0 c1 (triShift i)) * cRe3 (dotF32 c0 c1 (triShift j)) * M16 (triOrb i) (triOrb j) +
          cRe3 (dotF32 c0 c1 (triShift i)) * cIm3 (dotF32 c0 c1 (triShift j)) * M16 (triOrb i) (triOrb j + 8)
        else 0 := by
      intro k hk; rw [split16]
      by_cases hki : k = triOrb i
      · rw [ite_eq_left hki]
        have hwtk : wt k i = cRe3 (dotF32 c0 c1 (triShift i)) := by simp [wt, hk, hki.symm]
        have sA : sumRange 8 (fun b => M16 k b * wt k i * wt b j) =
            cRe3 (dotF32 c0 c1 (triShift i)) * cRe3 (dotF32 c0 c1 (triShift j)) * M16 k (triOrb j) := by
          have hc : sumRange 8 (fun b => M16 k b * wt k i * wt b j) =
              sumRange 8 (fun b => if b = triOrb j then
                cRe3 (dotF32 c0 c1 (triShift i)) * cRe3 (dotF32 c0 c1 (triShift j)) * M16 k (triOrb j) else 0) :=
            sumRange_congr (fun b hb => by
              rw [hwtk]
              by_cases hbj : b = triOrb j
              · rw [ite_eq_left hbj]
                have hwtb : wt b j = cRe3 (dotF32 c0 c1 (triShift j)) := by simp [wt, hb, hbj.symm]
                rw [hwtb, hbj, Int.mul_comm (M16 k (triOrb j)), Int.mul_assoc, Int.mul_comm (M16 k (triOrb j)), ← Int.mul_assoc]
              · simp [wt, hb, show triOrb j ≠ b from fun h => hbj h.symm, hbj])
          rw [hc, sumRange_single (htriOrb_lt j hj)]
        have sB : sumRange 8 (fun b => M16 k (b + 8) * wt k i * wt (b + 8) j) =
            cRe3 (dotF32 c0 c1 (triShift i)) * cIm3 (dotF32 c0 c1 (triShift j)) * M16 k (triOrb j + 8) := by
          have hc : sumRange 8 (fun b => M16 k (b + 8) * wt k i * wt (b + 8) j) =
              sumRange 8 (fun b => if b = triOrb j then
                cRe3 (dotF32 c0 c1 (triShift i)) * cIm3 (dotF32 c0 c1 (triShift j)) * M16 k (triOrb j + 8) else 0) :=
            sumRange_congr (fun b hb => by
              rw [hwtk]
              have hnot : ¬ (b + 8 < 8) := by omega
              have hsub : b + 8 - 8 = b := by omega
              by_cases hbj : b = triOrb j
              · rw [ite_eq_left hbj]
                have hwtb : wt (b + 8) j = cIm3 (dotF32 c0 c1 (triShift j)) := by simp [wt, hnot, hsub, hbj.symm]
                rw [hwtb, hbj, Int.mul_comm (M16 k (triOrb j + 8)), Int.mul_assoc, Int.mul_comm (M16 k (triOrb j + 8)), ← Int.mul_assoc]
              · simp [wt, hnot, hsub, show triOrb j ≠ b from fun h => hbj h.symm, hbj])
          rw [hc, sumRange_single (htriOrb_lt j hj)]
        rw [sA, sB, hki]
      · rw [ite_eq_right hki]
        have hwtk : wt k i = 0 := by simp [wt, hk, show triOrb i ≠ k from fun h => hki h.symm]
        rw [sumRange_eq_zero (fun b _ => by simp [hwtk]), sumRange_eq_zero (fun b _ => by simp [hwtk])]; omega
    have hhi : ∀ k, k < 8 →
        sumRange 16 (fun b => M16 (k + 8) b * wt (k + 8) i * wt b j) =
        if k = triOrb i then
          cIm3 (dotF32 c0 c1 (triShift i)) * cRe3 (dotF32 c0 c1 (triShift j)) * M16 (triOrb i + 8) (triOrb j) +
          cIm3 (dotF32 c0 c1 (triShift i)) * cIm3 (dotF32 c0 c1 (triShift j)) * M16 (triOrb i + 8) (triOrb j + 8)
        else 0 := by
      intro k hk; rw [split16]
      have hnotk : ¬ (k + 8 < 8) := by omega
      have hsubk : k + 8 - 8 = k := by omega
      by_cases hki : k = triOrb i
      · rw [ite_eq_left hki]
        have hwtk : wt (k + 8) i = cIm3 (dotF32 c0 c1 (triShift i)) := by simp [wt, hnotk, hsubk, hki.symm]
        have sA : sumRange 8 (fun b => M16 (k + 8) b * wt (k + 8) i * wt b j) =
            cIm3 (dotF32 c0 c1 (triShift i)) * cRe3 (dotF32 c0 c1 (triShift j)) * M16 (k + 8) (triOrb j) := by
          have hc : sumRange 8 (fun b => M16 (k + 8) b * wt (k + 8) i * wt b j) =
              sumRange 8 (fun b => if b = triOrb j then
                cIm3 (dotF32 c0 c1 (triShift i)) * cRe3 (dotF32 c0 c1 (triShift j)) * M16 (k + 8) (triOrb j) else 0) :=
            sumRange_congr (fun b hb => by
              rw [hwtk]
              by_cases hbj : b = triOrb j
              · rw [ite_eq_left hbj]
                have hwtb : wt b j = cRe3 (dotF32 c0 c1 (triShift j)) := by simp [wt, hb, hbj.symm]
                rw [hwtb, hbj, Int.mul_comm (M16 (k + 8) (triOrb j)), Int.mul_assoc, Int.mul_comm (M16 (k + 8) (triOrb j)), ← Int.mul_assoc]
              · simp [wt, hb, show triOrb j ≠ b from fun h => hbj h.symm, hbj])
          rw [hc, sumRange_single (htriOrb_lt j hj)]
        have sB : sumRange 8 (fun b => M16 (k + 8) (b + 8) * wt (k + 8) i * wt (b + 8) j) =
            cIm3 (dotF32 c0 c1 (triShift i)) * cIm3 (dotF32 c0 c1 (triShift j)) * M16 (k + 8) (triOrb j + 8) := by
          have hc : sumRange 8 (fun b => M16 (k + 8) (b + 8) * wt (k + 8) i * wt (b + 8) j) =
              sumRange 8 (fun b => if b = triOrb j then
                cIm3 (dotF32 c0 c1 (triShift i)) * cIm3 (dotF32 c0 c1 (triShift j)) * M16 (k + 8) (triOrb j + 8) else 0) :=
            sumRange_congr (fun b hb => by
              rw [hwtk]
              have hnot : ¬ (b + 8 < 8) := by omega
              have hsub : b + 8 - 8 = b := by omega
              by_cases hbj : b = triOrb j
              · rw [ite_eq_left hbj]
                have hwtb : wt (b + 8) j = cIm3 (dotF32 c0 c1 (triShift j)) := by simp [wt, hnot, hsub, hbj.symm]
                rw [hwtb, hbj, Int.mul_comm (M16 (k + 8) (triOrb j + 8)), Int.mul_assoc, Int.mul_comm (M16 (k + 8) (triOrb j + 8)), ← Int.mul_assoc]
              · simp [wt, hnot, hsub, show triOrb j ≠ b from fun h => hbj h.symm, hbj])
          rw [hc, sumRange_single (htriOrb_lt j hj)]
        rw [sA, sB, hki]
      · rw [ite_eq_right hki]
        have hwtk : wt (k + 8) i = 0 := by simp [wt, hnotk, hsubk, show triOrb i ≠ k from fun h => hki h.symm]
        rw [sumRange_eq_zero (fun b _ => by simp [hwtk]), sumRange_eq_zero (fun b _ => by simp [hwtk])]; omega
    rw [sumRange_congr hlow, sumRange_single (htriOrb_lt i hi),
        sumRange_congr hhi, sumRange_single (htriOrb_lt i hi)]
    dsimp only [chiCoeff16]; omega))

private theorem lincomb5_sum (n : Nat) (f0 f1 f2 f3 f4 : Nat → Int) :
    8 * sumRange n f0 + 2 * (sumRange n f1 + sumRange n f2 + sumRange n f3 + sumRange n f4) =
    sumRange n (fun i => 8 * f0 i + 2 * (f1 i + f2 i + f3 i + f4 i)) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    rw [Int.mul_add 8, Int.mul_add 2, Int.mul_add 2, Int.mul_add 2, Int.mul_add 2]
    have h4 : 2 * (sumRange k f1 + f1 k + (sumRange k f2 + f2 k) + (sumRange k f3 + f3 k) + (sumRange k f4 + f4 k)) =
        2 * (sumRange k f1 + sumRange k f2 + sumRange k f3 + sumRange k f4) +
        2 * (f1 k + f2 k + f3 k + f4 k) := by omega
    omega

private theorem lincomb5_double_sum (n : Nat) (f0 f1 f2 f3 f4 : Nat → Nat → Int) :
    8 * sumRange n (fun i => sumRange n (fun j => f0 i j)) +
    2 * (sumRange n (fun i => sumRange n (fun j => f1 i j)) +
         sumRange n (fun i => sumRange n (fun j => f2 i j)) +
         sumRange n (fun i => sumRange n (fun j => f3 i j)) +
         sumRange n (fun i => sumRange n (fun j => f4 i j))) =
    sumRange n (fun i => sumRange n (fun j =>
      8 * f0 i j + 2 * (f1 i j + f2 i j + f3 i j + f4 i j))) := by
  rw [lincomb5_sum]
  exact sumRange_congr (fun i _ => lincomb5_sum n (f0 i) (f1 i) (f2 i) (f3 i) (f4 i))

/-- **EXACT `72×72` LOCAL 2-PLANE RESIDUAL PSD THEOREM**:
    Proved via 9-point `F_3^2` Fourier-Parseval block-diagonalization (`576`-entry check + 5 tiny Cholesky blocks)! -/
theorem psd_RP_div (v : Nat → Int) : 0 ≤ quadFn 72 M_RP_div v := by
  have h0 := psd_RP_K0 (fun a => sumRange 72 (fun i => if triOrb i = a then v i else 0))
  have h10 := psd_RP_10 (fun k =>
    if k < 8 then sumRange 72 (fun i => if triOrb i = k then cRe3 (dotF32 1 0 (triShift i)) * v i else 0)
    else sumRange 72 (fun i => if triOrb i = k - 8 then cIm3 (dotF32 1 0 (triShift i)) * v i else 0))
  have h01 := psd_RP_01 (fun k =>
    if k < 8 then sumRange 72 (fun i => if triOrb i = k then cRe3 (dotF32 0 1 (triShift i)) * v i else 0)
    else sumRange 72 (fun i => if triOrb i = k - 8 then cIm3 (dotF32 0 1 (triShift i)) * v i else 0))
  have h11 := psd_RP_11 (fun k =>
    if k < 8 then sumRange 72 (fun i => if triOrb i = k then cRe3 (dotF32 1 1 (triShift i)) * v i else 0)
    else sumRange 72 (fun i => if triOrb i = k - 8 then cIm3 (dotF32 1 1 (triShift i)) * v i else 0))
  have h12 := psd_RP_12 (fun k =>
    if k < 8 then sumRange 72 (fun i => if triOrb i = k then cRe3 (dotF32 1 2 (triShift i)) * v i else 0)
    else sumRange 72 (fun i => if triOrb i = k - 8 then cIm3 (dotF32 1 2 (triShift i)) * v i else 0))
  rw [quadFn_orb_expand] at h0
  rw [quadFn16_chi_expand] at h10 h01 h11 h12
  have htot : 0 ≤ 8 * sumRange 72 (fun i => sumRange 72 (fun j => M_RP_K0 (triOrb i) (triOrb j) * v i * v j)) +
      2 * (sumRange 72 (fun i => sumRange 72 (fun j => chiCoeff16 M_RP_10 1 0 (triOrb i) (triOrb j) (triShift i) (triShift j) * v i * v j)) +
           sumRange 72 (fun i => sumRange 72 (fun j => chiCoeff16 M_RP_01 0 1 (triOrb i) (triOrb j) (triShift i) (triShift j) * v i * v j)) +
           sumRange 72 (fun i => sumRange 72 (fun j => chiCoeff16 M_RP_11 1 1 (triOrb i) (triOrb j) (triShift i) (triShift j) * v i * v j)) +
           sumRange 72 (fun i => sumRange 72 (fun j => chiCoeff16 M_RP_12 1 2 (triOrb i) (triOrb j) (triShift i) (triShift j) * v i * v j))) := by
    have ha : 0 ≤ 8 * sumRange 72 (fun i => sumRange 72 (fun j => M_RP_K0 (triOrb i) (triOrb j) * v i * v j)) := Int.mul_nonneg (by decide) h0
    have hb : 0 ≤ sumRange 72 (fun i => sumRange 72 (fun j => chiCoeff16 M_RP_10 1 0 (triOrb i) (triOrb j) (triShift i) (triShift j) * v i * v j)) +
        sumRange 72 (fun i => sumRange 72 (fun j => chiCoeff16 M_RP_01 0 1 (triOrb i) (triOrb j) (triShift i) (triShift j) * v i * v j)) +
        sumRange 72 (fun i => sumRange 72 (fun j => chiCoeff16 M_RP_11 1 1 (triOrb i) (triOrb j) (triShift i) (triShift j) * v i * v j)) +
        sumRange 72 (fun i => sumRange 72 (fun j => chiCoeff16 M_RP_12 1 2 (triOrb i) (triOrb j) (triShift i) (triShift j) * v i * v j)) :=
      Int.add_nonneg (Int.add_nonneg (Int.add_nonneg h10 h01) h11) h12
    exact Int.add_nonneg ha (Int.mul_nonneg (by decide) hb)
  have hid : 72 * quadFn 72 M_RP_div v =
      8 * sumRange 72 (fun i => sumRange 72 (fun j => M_RP_K0 (triOrb i) (triOrb j) * v i * v j)) +
      2 * (sumRange 72 (fun i => sumRange 72 (fun j => chiCoeff16 M_RP_10 1 0 (triOrb i) (triOrb j) (triShift i) (triShift j) * v i * v j)) +
           sumRange 72 (fun i => sumRange 72 (fun j => chiCoeff16 M_RP_01 0 1 (triOrb i) (triOrb j) (triShift i) (triShift j) * v i * v j)) +
           sumRange 72 (fun i => sumRange 72 (fun j => chiCoeff16 M_RP_11 1 1 (triOrb i) (triOrb j) (triShift i) (triShift j) * v i * v j)) +
           sumRange 72 (fun i => sumRange 72 (fun j => chiCoeff16 M_RP_12 1 2 (triOrb i) (triOrb j) (triShift i) (triShift j) * v i * v j))) := by
    rw [lincomb5_double_sum]
    unfold quadFn M_RP_div
    rw [← sumRange_mul_left]
    exact sumRange_congr (fun i hi => by
      rw [← sumRange_mul_left]
      exact sumRange_congr (fun j hj => by
        have hai := htriOrb_lt i hi; have haj := htriOrb_lt j hj
        have hsi := htriShift_lt i hi; have hsj := htriShift_lt j hj
        have hdlt : subF32 (triShift j) (triShift i) < 9 := by unfold subF32; omega
        rw [m16_block_struct M_RP_10 hstruct_10_1 hstruct_10_2 1 0 _ _ _ _ (by decide) (by decide) hai haj hsi hsj,
            m16_block_struct M_RP_01 hstruct_01_1 hstruct_01_2 0 1 _ _ _ _ (by decide) (by decide) hai haj hsi hsj,
            m16_block_struct M_RP_11 hstruct_11_1 hstruct_11_2 1 1 _ _ _ _ (by decide) (by decide) hai haj hsi hsj,
            m16_block_struct M_RP_12 hstruct_12_1 hstruct_12_2 1 2 _ _ _ _ (by decide) (by decide) hai haj hsi hsj]
        have hent : 72 * K_tab_RP (triOrb i) (triOrb j) (subF32 (triShift j) (triShift i)) =
            parsevalRHS_diff (triOrb i) (triOrb j) (subF32 (triShift j) (triShift i)) :=
          of_decide_eq_true (checkAll1_spec (checkAll2_spec rp_parseval_576_ok _ _ hai haj) _ hdlt)
        unfold parsevalRHS_diff at hent
        have hmul : 72 * (K_tab_RP (triOrb i) (triOrb j) (subF32 (triShift j) (triShift i)) * v i * v j) =
            (72 * K_tab_RP (triOrb i) (triOrb j) (subF32 (triShift j) (triShift i))) * v i * v j := by
          rw [← Int.mul_assoc, ← Int.mul_assoc]
        rw [hmul, hent]
        have dist : ∀ a b c d e x y : Int,
            (8 * a + 2 * (b + c + d + e)) * x * y =
            8 * (a * x * y) + 2 * (b * x * y + c * x * y + d * x * y + e * x * y) := by
          intro a b c d e x y
          rw [Int.add_mul, Int.add_mul, Int.mul_assoc 8 a x, Int.mul_assoc 8 (a * x) y]
          congr 1
          rw [Int.mul_assoc 2, Int.mul_assoc 2,
              Int.add_mul, Int.add_mul, Int.add_mul,
              Int.add_mul, Int.add_mul, Int.add_mul]
        exact dist _ _ _ _ _ (v i) (v j)))
  rw [← hid] at htot
  exact mul_nonneg_cancel_left (by decide : (0 : Int) < 72) htot

def M_RP (i j : Nat) : Int := gP_cap3 * M_RP_div i j

theorem psd_RP (v : Nat → Int) : 0 ≤ quadFn 72 M_RP v := by
  have heq : quadFn 72 M_RP v = gP_cap3 * quadFn 72 M_RP_div v := by
    unfold quadFn M_RP
    rw [← sumRange_mul_left]
    exact sumRange_congr (fun i _ => by
      rw [← sumRange_mul_left]
      exact sumRange_congr (fun j _ => by rw [← Int.mul_assoc, ← Int.mul_assoc]))
  rw [heq]
  exact Int.mul_nonneg (by decide) (psd_RP_div v)


/-! ## Section 4. `F_3^2` Triangle & Ordered-Pair Orbit Tables -/

def opOrbit (i j : Nat) : Nat :=
  match i, j with
  | 0, j => match j with | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 3 | 6 => 1 | 7 => 3 | 8 => 4 | _ => 0
  | 1, j => match j with | 0 => 0 | 2 => 1 | 3 => 0 | 4 => 3 | 5 => 2 | 6 => 4 | 7 => 3 | 8 => 1 | _ => 0
  | 2, j => match j with | 0 => 5 | 1 => 5 | 3 => 6 | 4 => 7 | 5 => 7 | 6 => 8 | 7 => 9 | 8 => 8 | _ => 0
  | 3, j => match j with | 0 => 0 | 1 => 0 | 2 => 4 | 4 => 3 | 5 => 3 | 6 => 1 | 7 => 2 | 8 => 1 | _ => 0
  | 4, j => match j with | 0 => 10 | 1 => 11 | 2 => 12 | 3 => 11 | 5 => 13 | 6 => 12 | 7 => 13 | 8 => 14 | _ => 0
  | 5, j => match j with | 0 => 11 | 1 => 10 | 2 => 12 | 3 => 11 | 4 => 13 | 6 => 14 | 7 => 13 | 8 => 12 | _ => 0
  | 6, j => match j with | 0 => 5 | 1 => 6 | 2 => 8 | 3 => 5 | 4 => 7 | 5 => 9 | 7 => 7 | 8 => 8 | _ => 0
  | 7, j => match j with | 0 => 11 | 1 => 11 | 2 => 14 | 3 => 10 | 4 => 13 | 5 => 13 | 6 => 12 | 8 => 12 | _ => 0
  | 8, j => match j with | 0 => 6 | 1 => 5 | 2 => 8 | 3 => 5 | 4 => 9 | 5 => 7 | 6 => 8 | 7 => 7 | _ => 0
  | _, _ => 0

def triF32 : Nat → Nat × Nat × Nat
  | 0 => (0, 1, 3)
  | 1 => (0, 3, 4)
  | 2 => (0, 3, 7)
  | 3 => (0, 2, 3)
  | 4 => (0, 3, 5)
  | 5 => (0, 3, 8)
  | 6 => (0, 1, 6)
  | 7 => (0, 4, 6)
  | 8 => (0, 6, 7)
  | 9 => (0, 2, 6)
  | 10 => (0, 5, 6)
  | 11 => (0, 6, 8)
  | 12 => (0, 1, 4)
  | 13 => (0, 1, 7)
  | 14 => (0, 1, 5)
  | 15 => (0, 1, 8)
  | 16 => (0, 4, 7)
  | 17 => (0, 2, 4)
  | 18 => (0, 4, 5)
  | 19 => (0, 2, 7)
  | 20 => (0, 7, 8)
  | 21 => (0, 2, 5)
  | 22 => (0, 2, 8)
  | 23 => (0, 5, 8)
  | 24 => (1, 3, 6)
  | 25 => (3, 4, 6)
  | 26 => (3, 6, 7)
  | 27 => (2, 3, 6)
  | 28 => (3, 5, 6)
  | 29 => (3, 6, 8)
  | 30 => (1, 3, 4)
  | 31 => (1, 3, 7)
  | 32 => (1, 2, 3)
  | 33 => (1, 3, 5)
  | 34 => (3, 4, 7)
  | 35 => (2, 3, 4)
  | 36 => (3, 4, 8)
  | 37 => (3, 5, 7)
  | 38 => (3, 7, 8)
  | 39 => (2, 3, 5)
  | 40 => (2, 3, 8)
  | 41 => (3, 5, 8)
  | 42 => (1, 4, 6)
  | 43 => (1, 6, 7)
  | 44 => (1, 2, 6)
  | 45 => (1, 6, 8)
  | 46 => (4, 6, 7)
  | 47 => (4, 5, 6)
  | 48 => (4, 6, 8)
  | 49 => (2, 6, 7)
  | 50 => (5, 6, 7)
  | 51 => (2, 5, 6)
  | 52 => (2, 6, 8)
  | 53 => (5, 6, 8)
  | 54 => (1, 2, 4)
  | 55 => (1, 4, 5)
  | 56 => (1, 4, 8)
  | 57 => (1, 2, 7)
  | 58 => (1, 5, 7)
  | 59 => (1, 7, 8)
  | 60 => (1, 2, 5)
  | 61 => (1, 2, 8)
  | 62 => (1, 5, 8)
  | 63 => (2, 4, 7)
  | 64 => (4, 5, 7)
  | 65 => (4, 7, 8)
  | 66 => (2, 4, 5)
  | 67 => (2, 4, 8)
  | 68 => (4, 5, 8)
  | 69 => (2, 5, 7)
  | 70 => (2, 7, 8)
  | 71 => (5, 7, 8)
  | _ => (0, 0, 0)

def triF32Idx (a b c : Nat) : Nat :=
  if a < 9 ∧ b < 9 ∧ c < 9 then
    match a * 81 + b * 9 + c with
    | 12 => 0
    | 31 => 1
    | 34 => 2
    | 21 => 3
    | 32 => 4
    | 35 => 5
    | 15 => 6
    | 42 => 7
    | 61 => 8
    | 24 => 9
    | 51 => 10
    | 62 => 11
    | 13 => 12
    | 16 => 13
    | 14 => 14
    | 17 => 15
    | 43 => 16
    | 22 => 17
    | 41 => 18
    | 25 => 19
    | 71 => 20
    | 23 => 21
    | 26 => 22
    | 53 => 23
    | 114 => 24
    | 285 => 25
    | 304 => 26
    | 195 => 27
    | 294 => 28
    | 305 => 29
    | 112 => 30
    | 115 => 31
    | 102 => 32
    | 113 => 33
    | 286 => 34
    | 193 => 35
    | 287 => 36
    | 295 => 37
    | 314 => 38
    | 194 => 39
    | 197 => 40
    | 296 => 41
    | 123 => 42
    | 142 => 43
    | 105 => 44
    | 143 => 45
    | 385 => 46
    | 375 => 47
    | 386 => 48
    | 223 => 49
    | 466 => 50
    | 213 => 51
    | 224 => 52
    | 467 => 53
    | 103 => 54
    | 122 => 55
    | 125 => 56
    | 106 => 57
    | 133 => 58
    | 152 => 59
    | 104 => 60
    | 107 => 61
    | 134 => 62
    | 205 => 63
    | 376 => 64
    | 395 => 65
    | 203 => 66
    | 206 => 67
    | 377 => 68
    | 214 => 69
    | 233 => 70
    | 476 => 71
    | _ => 72
  else 72

def canonPairs549 : List (List Nat × List Nat) := [
  ([], []),
  ([], [0]),
  ([], [1]),
  ([], [0, 1]),
  ([], [1, 2]),
  ([], [3, 1]),
  ([], [0, 3, 1]),
  ([], [3, 1, 2]),
  ([], [3, 6, 1]),
  ([], [3, 1, 4]),
  ([], [3, 1, 7]),
  ([], [3, 1, 5]),
  ([], [9, 3, 1]),
  ([0], [0]),
  ([0], [1]),
  ([0], [0, 1]),
  ([0], [1, 2]),
  ([0], [3, 1]),
  ([0], [0, 3, 1]),
  ([0], [3, 1, 2]),
  ([0], [3, 6, 1]),
  ([0], [3, 1, 4]),
  ([0], [3, 1, 7]),
  ([0], [3, 1, 5]),
  ([0], [9, 3, 1]),
  ([0, 1], [0, 1]),
  ([0, 1], [0, 2]),
  ([0, 1], [0, 3]),
  ([0, 1], [1, 2]),
  ([0, 1], [3, 1]),
  ([0, 1], [3, 2]),
  ([0, 1], [3, 6]),
  ([0, 1], [3, 4]),
  ([0, 1], [3, 7]),
  ([0, 1], [3, 5]),
  ([0, 1], [3, 8]),
  ([0, 1], [9, 3]),
  ([0, 1], [0, 3, 1]),
  ([0, 1], [0, 3, 2]),
  ([0, 1], [0, 3, 4]),
  ([0, 1], [0, 3, 7]),
  ([0, 1], [0, 3, 5]),
  ([0, 1], [0, 3, 8]),
  ([0, 1], [0, 9, 3]),
  ([0, 1], [3, 1, 2]),
  ([0, 1], [3, 6, 1]),
  ([0, 1], [3, 1, 4]),
  ([0, 1], [3, 1, 7]),
  ([0, 1], [3, 1, 5]),
  ([0, 1], [9, 3, 1]),
  ([0, 1], [3, 6, 2]),
  ([0, 1], [3, 4, 2]),
  ([0, 1], [3, 2, 5]),
  ([0, 1], [3, 2, 8]),
  ([0, 1], [9, 3, 2]),
  ([0, 1], [3, 6, 4]),
  ([0, 1], [3, 6, 7]),
  ([0, 1], [3, 6, 5]),
  ([0, 1], [3, 6, 8]),
  ([0, 1], [9, 3, 6]),
  ([0, 1], [3, 4, 7]),
  ([0, 1], [3, 4, 8]),
  ([0, 1], [9, 3, 4]),
  ([0, 1], [3, 7, 5]),
  ([0, 1], [3, 7, 8]),
  ([0, 1], [9, 3, 7]),
  ([0, 1], [3, 5, 8]),
  ([0, 1], [9, 3, 5]),
  ([0, 1], [9, 3, 8]),
  ([0, 1], [9, 18, 3]),
  ([0, 1], [9, 3, 12]),
  ([0, 1], [9, 3, 21]),
  ([0, 1], [9, 3, 15]),
  ([0, 1], [9, 3, 10]),
  ([0, 1], [9, 3, 19]),
  ([0, 1], [9, 3, 13]),
  ([0, 1], [9, 3, 22]),
  ([0, 1], [9, 3, 16]),
  ([0, 1], [9, 3, 25]),
  ([0, 1], [9, 3, 11]),
  ([0, 1], [9, 3, 20]),
  ([0, 1], [9, 3, 14]),
  ([0, 1], [9, 3, 23]),
  ([0, 1], [9, 3, 17]),
  ([0, 1], [9, 3, 26]),
  ([0, 1], [27, 9, 3]),
  ([0, 1, 3], [0, 3, 1]),
  ([0, 1, 3], [0, 3, 4]),
  ([0, 1, 3], [0, 3, 7]),
  ([0, 1, 3], [0, 3, 2]),
  ([0, 1, 3], [0, 3, 5]),
  ([0, 1, 3], [0, 3, 8]),
  ([0, 1, 3], [0, 9, 3]),
  ([0, 1, 3], [0, 6, 1]),
  ([0, 1, 3], [0, 6, 4]),
  ([0, 1, 3], [0, 6, 7]),
  ([0, 1, 3], [0, 6, 2]),
  ([0, 1, 3], [0, 6, 5]),
  ([0, 1, 3], [0, 6, 8]),
  ([0, 1, 3], [0, 9, 6]),
  ([0, 1, 3], [0, 1, 4]),
  ([0, 1, 3], [0, 1, 7]),
  ([0, 1, 3], [0, 1, 5]),
  ([0, 1, 3], [0, 1, 8]),
  ([0, 1, 3], [0, 9, 1]),
  ([0, 1, 3], [0, 4, 7]),
  ([0, 1, 3], [0, 4, 2]),
  ([0, 1, 3], [0, 4, 5]),
  ([0, 1, 3], [0, 9, 4]),
  ([0, 1, 3], [0, 7, 2]),
  ([0, 1, 3], [0, 7, 8]),
  ([0, 1, 3], [0, 9, 7]),
  ([0, 1, 3], [0, 2, 5]),
  ([0, 1, 3], [0, 2, 8]),
  ([0, 1, 3], [0, 9, 2]),
  ([0, 1, 3], [0, 5, 8]),
  ([0, 1, 3], [0, 9, 5]),
  ([0, 1, 3], [0, 9, 8]),
  ([0, 1, 3], [0, 9, 12]),
  ([0, 1, 3], [0, 9, 21]),
  ([0, 1, 3], [0, 9, 15]),
  ([0, 1, 3], [0, 9, 24]),
  ([0, 1, 3], [0, 9, 10]),
  ([0, 1, 3], [0, 9, 19]),
  ([0, 1, 3], [0, 9, 13]),
  ([0, 1, 3], [0, 9, 22]),
  ([0, 1, 3], [0, 9, 16]),
  ([0, 1, 3], [0, 9, 25]),
  ([0, 1, 3], [0, 9, 11]),
  ([0, 1, 3], [0, 9, 20]),
  ([0, 1, 3], [0, 9, 14]),
  ([0, 1, 3], [0, 9, 23]),
  ([0, 1, 3], [0, 9, 17]),
  ([0, 1, 3], [0, 9, 26]),
  ([0, 1, 3], [0, 27, 9]),
  ([0, 1, 3], [3, 6, 1]),
  ([0, 1, 3], [3, 6, 4]),
  ([0, 1, 3], [3, 6, 7]),
  ([0, 1, 3], [3, 6, 2]),
  ([0, 1, 3], [3, 6, 5]),
  ([0, 1, 3], [3, 6, 8]),
  ([0, 1, 3], [9, 3, 6]),
  ([0, 1, 3], [3, 1, 4]),
  ([0, 1, 3], [3, 1, 7]),
  ([0, 1, 3], [3, 1, 2]),
  ([0, 1, 3], [3, 1, 5]),
  ([0, 1, 3], [9, 3, 1]),
  ([0, 1, 3], [3, 4, 7]),
  ([0, 1, 3], [3, 4, 2]),
  ([0, 1, 3], [3, 4, 8]),
  ([0, 1, 3], [9, 3, 4]),
  ([0, 1, 3], [3, 7, 5]),
  ([0, 1, 3], [3, 7, 8]),
  ([0, 1, 3], [9, 3, 7]),
  ([0, 1, 3], [3, 2, 5]),
  ([0, 1, 3], [3, 2, 8]),
  ([0, 1, 3], [9, 3, 2]),
  ([0, 1, 3], [3, 5, 8]),
  ([0, 1, 3], [9, 3, 5]),
  ([0, 1, 3], [9, 3, 8]),
  ([0, 1, 3], [9, 18, 3]),
  ([0, 1, 3], [9, 3, 12]),
  ([0, 1, 3], [9, 3, 21]),
  ([0, 1, 3], [9, 3, 15]),
  ([0, 1, 3], [9, 3, 10]),
  ([0, 1, 3], [9, 3, 19]),
  ([0, 1, 3], [9, 3, 13]),
  ([0, 1, 3], [9, 3, 22]),
  ([0, 1, 3], [9, 3, 16]),
  ([0, 1, 3], [9, 3, 25]),
  ([0, 1, 3], [9, 3, 11]),
  ([0, 1, 3], [9, 3, 20]),
  ([0, 1, 3], [9, 3, 14]),
  ([0, 1, 3], [9, 3, 23]),
  ([0, 1, 3], [9, 3, 17]),
  ([0, 1, 3], [9, 3, 26]),
  ([0, 1, 3], [27, 9, 3]),
  ([0, 1, 3], [6, 1, 4]),
  ([0, 1, 3], [6, 1, 7]),
  ([0, 1, 3], [6, 1, 2]),
  ([0, 1, 3], [6, 1, 8]),
  ([0, 1, 3], [9, 6, 1]),
  ([0, 1, 3], [6, 4, 7]),
  ([0, 1, 3], [6, 4, 5]),
  ([0, 1, 3], [6, 4, 8]),
  ([0, 1, 3], [9, 6, 4]),
  ([0, 1, 3], [6, 7, 2]),
  ([0, 1, 3], [6, 7, 5]),
  ([0, 1, 3], [9, 6, 7]),
  ([0, 1, 3], [6, 2, 5]),
  ([0, 1, 3], [6, 2, 8]),
  ([0, 1, 3], [9, 6, 2]),
  ([0, 1, 3], [6, 5, 8]),
  ([0, 1, 3], [9, 6, 5]),
  ([0, 1, 3], [9, 6, 8]),
  ([0, 1, 3], [9, 18, 6]),
  ([0, 1, 3], [9, 12, 6]),
  ([0, 1, 3], [9, 6, 15]),
  ([0, 1, 3], [9, 6, 24]),
  ([0, 1, 3], [9, 6, 10]),
  ([0, 1, 3], [9, 6, 19]),
  ([0, 1, 3], [9, 6, 13]),
  ([0, 1, 3], [9, 6, 22]),
  ([0, 1, 3], [9, 6, 16]),
  ([0, 1, 3], [9, 6, 25]),
  ([0, 1, 3], [9, 6, 11]),
  ([0, 1, 3], [9, 6, 20]),
  ([0, 1, 3], [9, 6, 14]),
  ([0, 1, 3], [9, 6, 23]),
  ([0, 1, 3], [9, 6, 17]),
  ([0, 1, 3], [9, 6, 26]),
  ([0, 1, 3], [27, 9, 6]),
  ([0, 1, 3], [1, 4, 2]),
  ([0, 1, 3], [1, 4, 5]),
  ([0, 1, 3], [1, 4, 8]),
  ([0, 1, 3], [9, 1, 4]),
  ([0, 1, 3], [1, 7, 2]),
  ([0, 1, 3], [1, 7, 5]),
  ([0, 1, 3], [1, 7, 8]),
  ([0, 1, 3], [9, 1, 7]),
  ([0, 1, 3], [1, 2, 5]),
  ([0, 1, 3], [1, 2, 8]),
  ([0, 1, 3], [9, 1, 2]),
  ([0, 1, 3], [1, 5, 8]),
  ([0, 1, 3], [9, 1, 5]),
  ([0, 1, 3], [9, 1, 8]),
  ([0, 1, 3], [9, 18, 1]),
  ([0, 1, 3], [9, 12, 1]),
  ([0, 1, 3], [9, 21, 1]),
  ([0, 1, 3], [9, 15, 1]),
  ([0, 1, 3], [9, 24, 1]),
  ([0, 1, 3], [9, 1, 10]),
  ([0, 1, 3], [9, 1, 19]),
  ([0, 1, 3], [9, 1, 13]),
  ([0, 1, 3], [9, 1, 22]),
  ([0, 1, 3], [9, 1, 16]),
  ([0, 1, 3], [9, 1, 25]),
  ([0, 1, 3], [9, 1, 11]),
  ([0, 1, 3], [9, 1, 14]),
  ([0, 1, 3], [9, 1, 23]),
  ([0, 1, 3], [9, 1, 17]),
  ([0, 1, 3], [9, 1, 26]),
  ([0, 1, 3], [27, 9, 1]),
  ([0, 1, 3], [4, 7, 2]),
  ([0, 1, 3], [4, 7, 5]),
  ([0, 1, 3], [4, 7, 8]),
  ([0, 1, 3], [9, 4, 7]),
  ([0, 1, 3], [4, 2, 5]),
  ([0, 1, 3], [4, 2, 8]),
  ([0, 1, 3], [9, 4, 2]),
  ([0, 1, 3], [4, 5, 8]),
  ([0, 1, 3], [9, 4, 5]),
  ([0, 1, 3], [9, 4, 8]),
  ([0, 1, 3], [9, 18, 4]),
  ([0, 1, 3], [9, 12, 4]),
  ([0, 1, 3], [9, 21, 4]),
  ([0, 1, 3], [9, 15, 4]),
  ([0, 1, 3], [9, 24, 4]),
  ([0, 1, 3], [9, 10, 4]),
  ([0, 1, 3], [9, 19, 4]),
  ([0, 1, 3], [9, 4, 13]),
  ([0, 1, 3], [9, 4, 22]),
  ([0, 1, 3], [9, 4, 16]),
  ([0, 1, 3], [9, 4, 25]),
  ([0, 1, 3], [9, 4, 11]),
  ([0, 1, 3], [9, 4, 20]),
  ([0, 1, 3], [9, 4, 14]),
  ([0, 1, 3], [9, 4, 23]),
  ([0, 1, 3], [9, 4, 17]),
  ([0, 1, 3], [27, 9, 4]),
  ([0, 1, 3], [7, 2, 5]),
  ([0, 1, 3], [7, 2, 8]),
  ([0, 1, 3], [9, 7, 2]),
  ([0, 1, 3], [7, 5, 8]),
  ([0, 1, 3], [9, 7, 5]),
  ([0, 1, 3], [9, 7, 8]),
  ([0, 1, 3], [9, 18, 7]),
  ([0, 1, 3], [9, 12, 7]),
  ([0, 1, 3], [9, 21, 7]),
  ([0, 1, 3], [9, 15, 7]),
  ([0, 1, 3], [9, 24, 7]),
  ([0, 1, 3], [9, 10, 7]),
  ([0, 1, 3], [9, 19, 7]),
  ([0, 1, 3], [9, 13, 7]),
  ([0, 1, 3], [9, 22, 7]),
  ([0, 1, 3], [9, 7, 16]),
  ([0, 1, 3], [9, 7, 25]),
  ([0, 1, 3], [9, 7, 11]),
  ([0, 1, 3], [9, 7, 20]),
  ([0, 1, 3], [9, 7, 14]),
  ([0, 1, 3], [9, 7, 17]),
  ([0, 1, 3], [9, 7, 26]),
  ([0, 1, 3], [27, 9, 7]),
  ([0, 1, 3], [9, 2, 5]),
  ([0, 1, 3], [9, 2, 8]),
  ([0, 1, 3], [9, 18, 2]),
  ([0, 1, 3], [9, 12, 2]),
  ([0, 1, 3], [9, 21, 2]),
  ([0, 1, 3], [9, 15, 2]),
  ([0, 1, 3], [9, 24, 2]),
  ([0, 1, 3], [9, 10, 2]),
  ([0, 1, 3], [9, 13, 2]),
  ([0, 1, 3], [9, 22, 2]),
  ([0, 1, 3], [9, 16, 2]),
  ([0, 1, 3], [9, 25, 2]),
  ([0, 1, 3], [9, 2, 11]),
  ([0, 1, 3], [9, 2, 20]),
  ([0, 1, 3], [9, 2, 14]),
  ([0, 1, 3], [9, 2, 23]),
  ([0, 1, 3], [9, 2, 17]),
  ([0, 1, 3], [9, 2, 26]),
  ([0, 1, 3], [27, 9, 2]),
  ([0, 1, 3], [9, 5, 8]),
  ([0, 1, 3], [9, 18, 5]),
  ([0, 1, 3], [9, 12, 5]),
  ([0, 1, 3], [9, 21, 5]),
  ([0, 1, 3], [9, 15, 5]),
  ([0, 1, 3], [9, 24, 5]),
  ([0, 1, 3], [9, 10, 5]),
  ([0, 1, 3], [9, 19, 5]),
  ([0, 1, 3], [9, 13, 5]),
  ([0, 1, 3], [9, 22, 5]),
  ([0, 1, 3], [9, 16, 5]),
  ([0, 1, 3], [9, 11, 5]),
  ([0, 1, 3], [9, 20, 5]),
  ([0, 1, 3], [9, 5, 14]),
  ([0, 1, 3], [9, 5, 23]),
  ([0, 1, 3], [9, 5, 17]),
  ([0, 1, 3], [9, 5, 26]),
  ([0, 1, 3], [27, 9, 5]),
  ([0, 1, 3], [9, 18, 8]),
  ([0, 1, 3], [9, 12, 8]),
  ([0, 1, 3], [9, 21, 8]),
  ([0, 1, 3], [9, 15, 8]),
  ([0, 1, 3], [9, 24, 8]),
  ([0, 1, 3], [9, 10, 8]),
  ([0, 1, 3], [9, 19, 8]),
  ([0, 1, 3], [9, 13, 8]),
  ([0, 1, 3], [9, 16, 8]),
  ([0, 1, 3], [9, 25, 8]),
  ([0, 1, 3], [9, 11, 8]),
  ([0, 1, 3], [9, 20, 8]),
  ([0, 1, 3], [9, 14, 8]),
  ([0, 1, 3], [9, 23, 8]),
  ([0, 1, 3], [9, 8, 17]),
  ([0, 1, 3], [9, 8, 26]),
  ([0, 1, 3], [27, 9, 8]),
  ([0, 1, 3], [9, 18, 12]),
  ([0, 1, 3], [9, 18, 21]),
  ([0, 1, 3], [9, 18, 15]),
  ([0, 1, 3], [9, 18, 24]),
  ([0, 1, 3], [9, 18, 10]),
  ([0, 1, 3], [9, 18, 19]),
  ([0, 1, 3], [9, 18, 13]),
  ([0, 1, 3], [9, 18, 22]),
  ([0, 1, 3], [9, 18, 16]),
  ([0, 1, 3], [9, 18, 25]),
  ([0, 1, 3], [9, 18, 11]),
  ([0, 1, 3], [9, 18, 20]),
  ([0, 1, 3], [9, 18, 14]),
  ([0, 1, 3], [9, 18, 23]),
  ([0, 1, 3], [9, 18, 17]),
  ([0, 1, 3], [9, 18, 26]),
  ([0, 1, 3], [27, 9, 18]),
  ([0, 1, 3], [9, 12, 21]),
  ([0, 1, 3], [9, 12, 24]),
  ([0, 1, 3], [9, 12, 10]),
  ([0, 1, 3], [9, 12, 19]),
  ([0, 1, 3], [9, 12, 13]),
  ([0, 1, 3], [9, 12, 22]),
  ([0, 1, 3], [9, 12, 16]),
  ([0, 1, 3], [9, 12, 25]),
  ([0, 1, 3], [9, 12, 11]),
  ([0, 1, 3], [9, 12, 20]),
  ([0, 1, 3], [9, 12, 14]),
  ([0, 1, 3], [9, 12, 23]),
  ([0, 1, 3], [9, 12, 17]),
  ([0, 1, 3], [9, 12, 26]),
  ([0, 1, 3], [27, 9, 12]),
  ([0, 1, 3], [9, 21, 15]),
  ([0, 1, 3], [9, 21, 24]),
  ([0, 1, 3], [9, 21, 10]),
  ([0, 1, 3], [9, 21, 19]),
  ([0, 1, 3], [9, 21, 13]),
  ([0, 1, 3], [9, 21, 22]),
  ([0, 1, 3], [9, 21, 16]),
  ([0, 1, 3], [9, 21, 25]),
  ([0, 1, 3], [9, 21, 11]),
  ([0, 1, 3], [9, 21, 20]),
  ([0, 1, 3], [9, 21, 14]),
  ([0, 1, 3], [9, 21, 23]),
  ([0, 1, 3], [9, 21, 17]),
  ([0, 1, 3], [9, 21, 26]),
  ([0, 1, 3], [27, 9, 21]),
  ([0, 1, 3], [9, 15, 24]),
  ([0, 1, 3], [9, 15, 10]),
  ([0, 1, 3], [9, 15, 19]),
  ([0, 1, 3], [9, 15, 13]),
  ([0, 1, 3], [9, 15, 22]),
  ([0, 1, 3], [9, 15, 16]),
  ([0, 1, 3], [9, 15, 25]),
  ([0, 1, 3], [9, 15, 11]),
  ([0, 1, 3], [9, 15, 20]),
  ([0, 1, 3], [9, 15, 14]),
  ([0, 1, 3], [9, 15, 23]),
  ([0, 1, 3], [9, 15, 17]),
  ([0, 1, 3], [9, 15, 26]),
  ([0, 1, 3], [27, 9, 15]),
  ([0, 1, 3], [9, 24, 10]),
  ([0, 1, 3], [9, 24, 19]),
  ([0, 1, 3], [9, 24, 13]),
  ([0, 1, 3], [9, 24, 22]),
  ([0, 1, 3], [9, 24, 16]),
  ([0, 1, 3], [9, 24, 25]),
  ([0, 1, 3], [9, 24, 11]),
  ([0, 1, 3], [9, 24, 20]),
  ([0, 1, 3], [9, 24, 14]),
  ([0, 1, 3], [9, 24, 23]),
  ([0, 1, 3], [9, 24, 17]),
  ([0, 1, 3], [9, 24, 26]),
  ([0, 1, 3], [27, 9, 24]),
  ([0, 1, 3], [9, 10, 19]),
  ([0, 1, 3], [9, 10, 13]),
  ([0, 1, 3], [9, 10, 22]),
  ([0, 1, 3], [9, 10, 16]),
  ([0, 1, 3], [9, 10, 25]),
  ([0, 1, 3], [9, 10, 20]),
  ([0, 1, 3], [9, 10, 14]),
  ([0, 1, 3], [9, 10, 23]),
  ([0, 1, 3], [9, 10, 17]),
  ([0, 1, 3], [9, 10, 26]),
  ([0, 1, 3], [27, 9, 10]),
  ([0, 1, 3], [9, 19, 13]),
  ([0, 1, 3], [9, 19, 22]),
  ([0, 1, 3], [9, 19, 16]),
  ([0, 1, 3], [9, 19, 25]),
  ([0, 1, 3], [9, 19, 11]),
  ([0, 1, 3], [9, 19, 20]),
  ([0, 1, 3], [9, 19, 14]),
  ([0, 1, 3], [9, 19, 23]),
  ([0, 1, 3], [9, 19, 17]),
  ([0, 1, 3], [9, 19, 26]),
  ([0, 1, 3], [27, 9, 19]),
  ([0, 1, 3], [9, 13, 22]),
  ([0, 1, 3], [9, 13, 16]),
  ([0, 1, 3], [9, 13, 25]),
  ([0, 1, 3], [9, 13, 11]),
  ([0, 1, 3], [9, 13, 20]),
  ([0, 1, 3], [9, 13, 14]),
  ([0, 1, 3], [9, 13, 23]),
  ([0, 1, 3], [9, 13, 26]),
  ([0, 1, 3], [27, 9, 13]),
  ([0, 1, 3], [9, 22, 16]),
  ([0, 1, 3], [9, 22, 25]),
  ([0, 1, 3], [9, 22, 11]),
  ([0, 1, 3], [9, 22, 20]),
  ([0, 1, 3], [9, 22, 14]),
  ([0, 1, 3], [9, 22, 23]),
  ([0, 1, 3], [9, 22, 17]),
  ([0, 1, 3], [9, 22, 26]),
  ([0, 1, 3], [27, 9, 22]),
  ([0, 1, 3], [9, 16, 25]),
  ([0, 1, 3], [9, 16, 11]),
  ([0, 1, 3], [9, 16, 20]),
  ([0, 1, 3], [9, 16, 23]),
  ([0, 1, 3], [9, 16, 17]),
  ([0, 1, 3], [9, 16, 26]),
  ([0, 1, 3], [27, 9, 16]),
  ([0, 1, 3], [9, 25, 11]),
  ([0, 1, 3], [9, 25, 20]),
  ([0, 1, 3], [9, 25, 14]),
  ([0, 1, 3], [9, 25, 23]),
  ([0, 1, 3], [9, 25, 17]),
  ([0, 1, 3], [9, 25, 26]),
  ([0, 1, 3], [27, 9, 25]),
  ([0, 1, 3], [9, 11, 20]),
  ([0, 1, 3], [9, 11, 14]),
  ([0, 1, 3], [9, 11, 23]),
  ([0, 1, 3], [9, 11, 17]),
  ([0, 1, 3], [9, 11, 26]),
  ([0, 1, 3], [27, 9, 11]),
  ([0, 1, 3], [9, 20, 14]),
  ([0, 1, 3], [9, 20, 23]),
  ([0, 1, 3], [9, 20, 17]),
  ([0, 1, 3], [9, 20, 26]),
  ([0, 1, 3], [27, 9, 20]),
  ([0, 1, 3], [9, 14, 23]),
  ([0, 1, 3], [9, 14, 17]),
  ([0, 1, 3], [9, 14, 26]),
  ([0, 1, 3], [27, 9, 14]),
  ([0, 1, 3], [9, 23, 17]),
  ([0, 1, 3], [9, 23, 26]),
  ([0, 1, 3], [27, 9, 23]),
  ([0, 1, 3], [9, 17, 26]),
  ([0, 1, 3], [27, 9, 17]),
  ([0, 1, 3], [27, 9, 26]),
  ([0, 1, 3], [27, 54, 9]),
  ([0, 1, 3], [27, 9, 36]),
  ([0, 1, 3], [27, 9, 63]),
  ([0, 1, 3], [27, 9, 45]),
  ([0, 1, 3], [27, 9, 30]),
  ([0, 1, 3], [27, 9, 57]),
  ([0, 1, 3], [27, 9, 39]),
  ([0, 1, 3], [27, 9, 66]),
  ([0, 1, 3], [27, 9, 48]),
  ([0, 1, 3], [27, 9, 75]),
  ([0, 1, 3], [27, 9, 33]),
  ([0, 1, 3], [27, 9, 60]),
  ([0, 1, 3], [27, 9, 42]),
  ([0, 1, 3], [27, 9, 69]),
  ([0, 1, 3], [27, 9, 51]),
  ([0, 1, 3], [27, 9, 78]),
  ([0, 1, 3], [27, 9, 28]),
  ([0, 1, 3], [27, 9, 55]),
  ([0, 1, 3], [27, 9, 37]),
  ([0, 1, 3], [27, 9, 64]),
  ([0, 1, 3], [27, 9, 46]),
  ([0, 1, 3], [27, 9, 73]),
  ([0, 1, 3], [27, 9, 31]),
  ([0, 1, 3], [27, 9, 58]),
  ([0, 1, 3], [27, 9, 40]),
  ([0, 1, 3], [27, 9, 67]),
  ([0, 1, 3], [27, 9, 49]),
  ([0, 1, 3], [27, 9, 76]),
  ([0, 1, 3], [27, 9, 34]),
  ([0, 1, 3], [27, 9, 61]),
  ([0, 1, 3], [27, 9, 43]),
  ([0, 1, 3], [27, 9, 70]),
  ([0, 1, 3], [27, 9, 52]),
  ([0, 1, 3], [27, 9, 79]),
  ([0, 1, 3], [27, 9, 29]),
  ([0, 1, 3], [27, 9, 56]),
  ([0, 1, 3], [27, 9, 38]),
  ([0, 1, 3], [27, 9, 65]),
  ([0, 1, 3], [27, 9, 47]),
  ([0, 1, 3], [27, 9, 74]),
  ([0, 1, 3], [27, 9, 32]),
  ([0, 1, 3], [27, 9, 59]),
  ([0, 1, 3], [27, 9, 41]),
  ([0, 1, 3], [27, 9, 68]),
  ([0, 1, 3], [27, 9, 50]),
  ([0, 1, 3], [27, 9, 77]),
  ([0, 1, 3], [27, 9, 35]),
  ([0, 1, 3], [27, 9, 62]),
  ([0, 1, 3], [27, 9, 44]),
  ([0, 1, 3], [27, 9, 71]),
  ([0, 1, 3], [27, 9, 53]),
  ([0, 1, 3], [27, 9, 80]),
  ([0, 1, 3], [81, 27, 9])
]


end Lasserre3CapSetCert
