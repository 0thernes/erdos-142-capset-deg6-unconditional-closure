-- SPDX-License-Identifier: Apache-2.0
import Lasserre3CapSetCert
import Lasserre3CapSetLinearBarrier

/-!
# All-`n` Degree-6 Cap-Set Shear-Fourier Upper Bound (`L_3^{SF}(H_3(F_3^n)) <= (47/200 + 99/(200*3^{n-2})) * 3^n`)
# and Direct Algebraic Cross-Link with the `3^n / 6` Lower Barrier (`Link 2`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

## Main Theorems
1. **`lasserre3_capset_upper_all_n_ge_4`:** For EVERY dimension `n >= 4`, every denominator `D > 0`,
   and every Shear-Fourier feasible Degree-6 moment orbit vector `y : Nat → Int` on `H_3(F_3^n)`:
   ```
     200 * (3 ^ (n - 2)) * y 1 <= (47 * (3 ^ (n - 2)) + 99) * D
   ```
   and hence uniformly for every `n >= 4`:
   ```
     100 * y 1 <= 29 * D       (i.e. L_3^{SF}(H_3(F_3^n)) <= 0.29 * 3^n, asymptotically <= 0.235 * 3^n).
   ```
   This cuts the `13/40 = 0.325` asymptotic ceiling by `-27.7%`.
   Degree-6 relaxation values: lower point `muCap3` (`>= 3^n / 6`) for `FeasibleL3PlusF3`;
   upper `47/200 + 99/(200 * 3^(n-2))` for `ShearFourierFeasible` (`L_3^{SF}`, `n >= 4`);
   the two predicates are linked only at `n = 4` (`link1_muCap3_shearFourier_feasible_n4`);
   nestedness for `n >= 5` is not formalized. (Degree-6 = Lasserre level 3.)
2. **`lasserre3_strict_separation_from_L2_all_n_ge_4`:** For EVERY `n >= 4`, the Shear-Fourier
   Degree-6 ceiling stays strictly below the Order-2 localizing Lasserre barrier `L_2^{loc+} >= 3^{n-1}`
   by an explicit linear margin `>= (13/300) * 3^n` (asymptotically `>= (59/600) * 3^n`).
3. **`link1_muCap3_shearFourier_feasible_n4`:** Direct non-vacuity and cross-link certification
   proving that Link 1's `p = 1/6` moment vector `muCap3` (`Lasserre3CapSetBarrier`) satisfies
   `ShearFourierFeasible 4 D_cap3` with strict interior Cholesky + diagonal-dominance margins.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace Lasserre3CapSetUpper

open Lasserre3CapSetCert (sumRange sumRange_zero sumRange_succ sumRange_congr sumRange_nonneg
  sumRange_add sumRange_sub sumRange_mul_left sumRange_mul_right sumRange_swap sumRange_eq_zero
  mul_nonneg_cancel_left quadFn verifyCholeskyDD quadFn_nonneg_of_cholesky_dd
  frob_nonneg_of_cholesky_dd checkAll1 checkAll1_spec checkAll2 checkAll2_spec
  D_cap3 muByOrbit muByOrbit_nonneg)
open Lasserre3CapSetBarrier (pow3 pow3_pos pow3_mono)

/-! ## Section 1. Exact Univariate Integer Polynomial Ring (`Poly5`: degree `<= 5`) -/

/-- Degree-`<= 5` univariate integer polynomial `(c0, c1, c2, c3, c4, c5)` evaluated at `x`. -/
structure Poly5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
deriving DecidableEq

def Poly5.eval (p : Poly5) (x : Int) : Int :=
  p.c0 + x * (p.c1 + x * (p.c2 + x * (p.c3 + x * (p.c4 + x * p.c5))))

def Poly5.zero : Poly5 := ⟨0, 0, 0, 0, 0, 0⟩
def Poly5.const (c : Int) : Poly5 := ⟨c, 0, 0, 0, 0, 0⟩
def Poly5.add (p q : Poly5) : Poly5 :=
  ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3, p.c4 + q.c4, p.c5 + q.c5⟩
def Poly5.scale (s : Int) (p : Poly5) : Poly5 :=
  ⟨s * p.c0, s * p.c1, s * p.c2, s * p.c3, s * p.c4, s * p.c5⟩
def Poly5.mulX (p : Poly5) : Poly5 :=
  ⟨0, p.c0, p.c1, p.c2, p.c3, p.c4⟩
def Poly5.mulLinear (a b : Int) (p : Poly5) : Poly5 :=
  Poly5.add (Poly5.scale a p) (Poly5.scale b (Poly5.mulX p))

theorem Poly5.eval_zero (x : Int) : Poly5.zero.eval x = 0 := by simp [Poly5.eval, Poly5.zero]
theorem Poly5.eval_const (c x : Int) : (Poly5.const c).eval x = c := by simp [Poly5.eval, Poly5.const]

theorem Poly5.eval_add (p q : Poly5) (x : Int) :
    (Poly5.add p q).eval x = p.eval x + q.eval x := by
  unfold Poly5.eval Poly5.add
  simp only [Int.mul_add]; omega

theorem Poly5.eval_scale (s : Int) (p : Poly5) (x : Int) :
    (Poly5.scale s p).eval x = s * p.eval x := by
  unfold Poly5.eval Poly5.scale
  have h : ∀ a b : Int, s * a + x * (s * b) = s * (a + x * b) := fun a b => by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm x s, Int.mul_assoc]
  rw [h p.c4 p.c5, h p.c3 _, h p.c2 _, h p.c1 _, h p.c0 _]

theorem Poly5.eval_mulX (p : Poly5) (hp : p.c5 = 0) (x : Int) :
    (Poly5.mulX p).eval x = x * p.eval x := by
  unfold Poly5.eval Poly5.mulX
  rw [hp]; simp

theorem Poly5.eval_mulLinear (a b : Int) (p : Poly5) (hp : p.c5 = 0) (x : Int) :
    (Poly5.mulLinear a b p).eval x = (a + b * x) * p.eval x := by
  unfold Poly5.mulLinear
  rw [Poly5.eval_add, Poly5.eval_scale, Poly5.eval_scale, Poly5.eval_mulX p hp,
      Int.add_mul, Int.mul_assoc]

/-- Shift `q * (d0 + d1*(q-9) + d2*(q-9)^2 + d3*(q-9)^3 + d4*(q-9)^4)` into standard `Poly5` in `q`. -/
def shiftedPoly (d0 d1 d2 d3 d4 : Int) : Poly5 :=
  let u4 := Poly5.const d4
  let u3 := Poly5.add (Poly5.const d3) (Poly5.mulLinear (-9) 1 u4)
  let u2 := Poly5.add (Poly5.const d2) (Poly5.mulLinear (-9) 1 u3)
  let u1 := Poly5.add (Poly5.const d1) (Poly5.mulLinear (-9) 1 u2)
  let u0 := Poly5.add (Poly5.const d0) (Poly5.mulLinear (-9) 1 u1)
  Poly5.mulX u0

theorem shiftedPoly_eval (d0 d1 d2 d3 d4 q : Int) :
    (shiftedPoly d0 d1 d2 d3 d4).eval q =
    q * (d0 + (q - 9) * (d1 + (q - 9) * (d2 + (q - 9) * (d3 + (q - 9) * d4)))) := by
  unfold shiftedPoly
  have hc5_4 : (Poly5.const d4).c5 = 0 := rfl
  have hc5_3 : (Poly5.add (Poly5.const d3) (Poly5.mulLinear (-9) 1 (Poly5.const d4))).c5 = 0 := by
    simp [Poly5.add, Poly5.const, Poly5.mulLinear, Poly5.scale, Poly5.mulX]
  have hc5_2 : (Poly5.add (Poly5.const d2) (Poly5.mulLinear (-9) 1
      (Poly5.add (Poly5.const d3) (Poly5.mulLinear (-9) 1 (Poly5.const d4))))).c5 = 0 := by
    simp [Poly5.add, Poly5.const, Poly5.mulLinear, Poly5.scale, Poly5.mulX]
  have hc5_1 : (Poly5.add (Poly5.const d1) (Poly5.mulLinear (-9) 1
      (Poly5.add (Poly5.const d2) (Poly5.mulLinear (-9) 1
      (Poly5.add (Poly5.const d3) (Poly5.mulLinear (-9) 1 (Poly5.const d4))))))).c5 = 0 := by
    simp [Poly5.add, Poly5.const, Poly5.mulLinear, Poly5.scale, Poly5.mulX]
  have hc5_0 : (Poly5.add (Poly5.const d0) (Poly5.mulLinear (-9) 1
      (Poly5.add (Poly5.const d1) (Poly5.mulLinear (-9) 1
      (Poly5.add (Poly5.const d2) (Poly5.mulLinear (-9) 1
      (Poly5.add (Poly5.const d3) (Poly5.mulLinear (-9) 1 (Poly5.const d4))))))))).c5 = 0 := by
    simp [Poly5.add, Poly5.const, Poly5.mulLinear, Poly5.scale, Poly5.mulX]
  have hlin : (-9 : Int) + 1 * q = q - 9 := by omega
  rw [Poly5.eval_mulX _ hc5_0,
      Poly5.eval_add, Poly5.eval_const, Poly5.eval_mulLinear _ _ _ hc5_1, hlin,
      Poly5.eval_add, Poly5.eval_const, Poly5.eval_mulLinear _ _ _ hc5_2, hlin,
      Poly5.eval_add, Poly5.eval_const, Poly5.eval_mulLinear _ _ _ hc5_3, hlin,
      Poly5.eval_add, Poly5.eval_const, Poly5.eval_mulLinear _ _ _ hc5_4, hlin,
      Poly5.eval_const]

theorem shiftedPoly_nonpos {d0 d1 d2 d3 d4 q : Int} (hq : 9 ≤ q)
    (h0 : d0 ≤ 0) (h1 : d1 ≤ 0) (h2 : d2 ≤ 0) (h3 : d3 ≤ 0) (h4 : d4 ≤ 0) :
    (shiftedPoly d0 d1 d2 d3 d4).eval q ≤ 0 := by
  rw [shiftedPoly_eval]
  have hu : 0 ≤ q - 9 := by omega
  have s4 : d3 + (q - 9) * d4 ≤ 0 := by
    have : (q - 9) * d4 ≤ 0 := by
      have := Int.mul_nonneg hu (by omega : 0 ≤ -d4); rw [Int.mul_neg] at this; omega
    omega
  have s3 : d2 + (q - 9) * (d3 + (q - 9) * d4) ≤ 0 := by
    have := Int.mul_nonneg hu (by omega : 0 ≤ -(d3 + (q - 9) * d4)); rw [Int.mul_neg] at this; omega
  have s2 : d1 + (q - 9) * (d2 + (q - 9) * (d3 + (q - 9) * d4)) ≤ 0 := by
    have := Int.mul_nonneg hu (by omega : 0 ≤ -(d2 + (q - 9) * (d3 + (q - 9) * d4))); rw [Int.mul_neg] at this; omega
  have s1 : d0 + (q - 9) * (d1 + (q - 9) * (d2 + (q - 9) * (d3 + (q - 9) * d4))) ≤ 0 := by
    have := Int.mul_nonneg hu (by omega : 0 ≤ -(d1 + (q - 9) * (d2 + (q - 9) * (d3 + (q - 9) * d4)))); rw [Int.mul_neg] at this; omega
  have := Int.mul_nonneg (by omega : 0 ≤ q) (by omega : 0 ≤ -(d0 + (q - 9) * (d1 + (q - 9) * (d2 + (q - 9) * (d3 + (q - 9) * d4)))))
  rw [Int.mul_neg] at this; omega

def sumRangePoly : Nat → (Nat → Poly5) → Poly5
  | 0, _ => Poly5.zero
  | n + 1, f => Poly5.add (sumRangePoly n f) (f n)

theorem sumRangePoly_eval (n : Nat) (f : Nat → Poly5) (x : Int) :
    (sumRangePoly n f).eval x = sumRange n (fun i => (f i).eval x) := by
  induction n with
  | zero => exact Poly5.eval_zero x
  | succ k ih => rw [sumRangePoly, Poly5.eval_add, ih, sumRange_succ]

/-! ## Section 2. Exact Integer Shear-Fourier Basis Tensors `(4 * A6, 4 * B6, 4 * Q2)` -/

def A6r4 (t i j : Nat) : Int :=
  match t with
  | 2 => match i with
    | 0 => match j with | 0 => 4 | _ => 0
    | _ => 0
  | 3 => match i with
    | 0 => match j with | 0 => -4 | 1 => -4 | 3 => 2 | _ => 0
    | 1 => match j with | 0 => 8 | 1 => 4 | _ => 0
    | 2 => match j with | 0 => 2 | 2 => 4 | _ => 0
    | 3 => match j with | 0 => -4 | 3 => 4 | _ => 0
    | 4 => match j with | 0 => -4 | 4 => 4 | _ => 0
    | 5 => match j with | 0 => -6 | 5 => 4 | _ => 0
    | _ => 0
  | 4 => match i with
    | 0 => match j with | 0 => -4 | 1 => -5 | 3 => 1 | _ => 0
    | 1 => match j with | 0 => 10 | 1 => 8 | 3 => -4 | _ => 0
    | 2 => match j with | 0 => 4 | 2 => -4 | 4 => -4 | 5 => -2 | _ => 0
    | 3 => match j with | 0 => -2 | 1 => -4 | 3 => 8 | _ => 0
    | 4 => match j with | 0 => 4 | 2 => -4 | 4 => -4 | 5 => -2 | _ => 0
    | 5 => match j with | 0 => 6 | 2 => -6 | 4 => -6 | _ => 0
    | _ => 0
  | 5 => match i with
    | 0 => match j with | 1 => 9 | _ => 0
    | 1 => match j with | 0 => -18 | 1 => -36 | _ => 0
    | 2 => match j with | 1 => -2 | 2 => -4 | 3 => 4 | 4 => 2 | 5 => -2 | _ => 0
    | 3 => match j with | 3 => -36 | _ => 0
    | 4 => match j with | 1 => 4 | 2 => 2 | 3 => -2 | 4 => -4 | 5 => -2 | _ => 0
    | 5 => match j with | 1 => 6 | 2 => -6 | 3 => 6 | 4 => -6 | 5 => -12 | _ => 0
    | _ => 0
  | 6 => match i with
    | 0 => match j with | 1 => 9 | 3 => -18 | _ => 0
    | 1 => match j with | 0 => -18 | 1 => -90 | 3 => 18 | _ => 0
    | 2 => match j with | 1 => -4 | 2 => -8 | 3 => -1 | 4 => 10 | 5 => 8 | _ => 0
    | 3 => match j with | 0 => 36 | 1 => 18 | 3 => -90 | _ => 0
    | 4 => match j with | 1 => -1 | 2 => 10 | 3 => -4 | 4 => -8 | 5 => 8 | _ => 0
    | 5 => match j with | 1 => -6 | 2 => 24 | 3 => -6 | 4 => 24 | 5 => 12 | _ => 0
    | _ => 0
  | 7 => match i with
    | 0 => match j with | 3 => 9 | _ => 0
    | 1 => match j with | 1 => -36 | 3 => -45 | _ => 0
    | 2 => match j with | 1 => -3 | 2 => 12 | 3 => -3 | _ => 0
    | 3 => match j with | 0 => -18 | 1 => -45 | 3 => -36 | _ => 0
    | 4 => match j with | 1 => -3 | 3 => -3 | 4 => 12 | _ => 0
    | 5 => match j with | 1 => -9 | 3 => -9 | _ => 0
    | _ => 0
  | 8 => match i with
    | 1 => match j with | 1 => 162 | 3 => 81 | _ => 0
    | 3 => match j with | 1 => 81 | 3 => 162 | _ => 0
    | _ => 0
  | 9 => match i with
    | 1 => match j with | 1 => 72 | 3 => 72 | _ => 0
    | 2 => match j with | 1 => 7 | 2 => -4 | 3 => 4 | 4 => 8 | 5 => -8 | _ => 0
    | 3 => match j with | 1 => 72 | 3 => 72 | _ => 0
    | 4 => match j with | 1 => 4 | 2 => 8 | 3 => 7 | 4 => -4 | 5 => -8 | _ => 0
    | 5 => match j with | 1 => -12 | 2 => -24 | 3 => -12 | 4 => -24 | 5 => -12 | _ => 0
    | _ => 0
  | 10 => match i with
    | 1 => match j with | 1 => -36 | 3 => 54 | _ => 0
    | 2 => match j with | 4 => -6 | 5 => 6 | _ => 0
    | 3 => match j with | 1 => 54 | 3 => -36 | _ => 0
    | 4 => match j with | 2 => -6 | 5 => 6 | _ => 0
    | 5 => match j with | 1 => 18 | 2 => 18 | 3 => 18 | 4 => 18 | _ => 0
    | _ => 0
  | 11 => match i with
    | 1 => match j with | 3 => 18 | _ => 0
    | 2 => match j with | 3 => -3 | 4 => -6 | _ => 0
    | 3 => match j with | 1 => 18 | _ => 0
    | 4 => match j with | 1 => -3 | 2 => -6 | _ => 0
    | _ => 0
  | 12 => match i with
    | 1 => match j with | 3 => -486 | _ => 0
    | 3 => match j with | 1 => -486 | _ => 0
    | _ => 0
  | 13 => match i with
    | 1 => match j with | 1 => -162 | 3 => 162 | _ => 0
    | 3 => match j with | 1 => 162 | 3 => -162 | _ => 0
    | _ => 0
  | 15 => match i with
    | 1 => match j with | 1 => 162 | 3 => 81 | _ => 0
    | 3 => match j with | 1 => 81 | 3 => 162 | _ => 0
    | _ => 0
  | _ => 0

def A6i4 (t i j : Nat) : Int :=
  match t with
  | 3 => match i with
    | 0 => match j with | 3 => -2 | _ => 0
    | 2 => match j with | 0 => 2 | _ => 0
    | 3 => match j with | 0 => -4 | _ => 0
    | 5 => match j with | 0 => 6 | _ => 0
    | _ => 0
  | 4 => match i with
    | 0 => match j with | 1 => -1 | 3 => -3 | _ => 0
    | 1 => match j with | 0 => -2 | 3 => 8 | _ => 0
    | 2 => match j with | 0 => -4 | 5 => -2 | _ => 0
    | 3 => match j with | 0 => -6 | 1 => -8 | _ => 0
    | 4 => match j with | 0 => -4 | 5 => 2 | _ => 0
    | 5 => match j with | 0 => -6 | 2 => 6 | 4 => -6 | _ => 0
    | _ => 0
  | 5 => match i with
    | 0 => match j with | 1 => 3 | 3 => 6 | _ => 0
    | 1 => match j with | 0 => 6 | 3 => -12 | _ => 0
    | 2 => match j with | 1 => -2 | 4 => 2 | 5 => 2 | _ => 0
    | 3 => match j with | 0 => 12 | 1 => 12 | _ => 0
    | 4 => match j with | 2 => -2 | 3 => 2 | 5 => -2 | _ => 0
    | 5 => match j with | 1 => -6 | 2 => -6 | 3 => 6 | 4 => 6 | _ => 0
    | _ => 0
  | 6 => match i with
    | 0 => match j with | 1 => -9 | _ => 0
    | 1 => match j with | 0 => -18 | 3 => -54 | _ => 0
    | 2 => match j with | 1 => 2 | 3 => -7 | 4 => -10 | 5 => -4 | _ => 0
    | 3 => match j with | 1 => 54 | _ => 0
    | 4 => match j with | 1 => 7 | 2 => 10 | 3 => -2 | 5 => 4 | _ => 0
    | 5 => match j with | 2 => 12 | 4 => -12 | _ => 0
    | _ => 0
  | 7 => match i with
    | 0 => match j with | 1 => 6 | 3 => 3 | _ => 0
    | 1 => match j with | 0 => 12 | 3 => -21 | _ => 0
    | 2 => match j with | 1 => 3 | 3 => 5 | 4 => 4 | 5 => 4 | _ => 0
    | 3 => match j with | 0 => 6 | 1 => 21 | _ => 0
    | 4 => match j with | 1 => -5 | 2 => -4 | 3 => -3 | 5 => -4 | _ => 0
    | 5 => match j with | 1 => 3 | 2 => -12 | 3 => -3 | 4 => 12 | _ => 0
    | _ => 0
  | 8 => match i with
    | 1 => match j with | 3 => 81 | _ => 0
    | 3 => match j with | 1 => -81 | _ => 0
    | _ => 0
  | 9 => match i with
    | 1 => match j with | 3 => -72 | _ => 0
    | 2 => match j with | 1 => 1 | 3 => -4 | 4 => -12 | _ => 0
    | 3 => match j with | 1 => 72 | _ => 0
    | 4 => match j with | 1 => 4 | 2 => 12 | 3 => -1 | _ => 0
    | 5 => match j with | 1 => 6 | 3 => -6 | _ => 0
    | _ => 0
  | 10 => match i with
    | 1 => match j with | 3 => 18 | _ => 0
    | 2 => match j with | 3 => 4 | 4 => 2 | 5 => 2 | _ => 0
    | 3 => match j with | 1 => -18 | _ => 0
    | 4 => match j with | 1 => -4 | 2 => -2 | 5 => -2 | _ => 0
    | 5 => match j with | 1 => 6 | 2 => -6 | 3 => -6 | 4 => 6 | _ => 0
    | _ => 0
  | 11 => match i with
    | 2 => match j with | 3 => -3 | 4 => 6 | _ => 0
    | 4 => match j with | 1 => 3 | 2 => -6 | _ => 0
    | _ => 0
  | 13 => match i with
    | 1 => match j with | 3 => 162 | _ => 0
    | 3 => match j with | 1 => -162 | _ => 0
    | _ => 0
  | 15 => match i with
    | 1 => match j with | 3 => -81 | _ => 0
    | 3 => match j with | 1 => 81 | _ => 0
    | _ => 0
  | _ => 0

def B6r4 (t i j : Nat) : Int :=
  match t with
  | 3 => match i with
    | 0 => match j with | 1 => 4 | 2 => 2 | 3 => -2 | 4 => -4 | 5 => -2 | _ => 0
    | _ => 0
  | 4 => match i with
    | 0 => match j with | 1 => 5 | 2 => 4 | 3 => -1 | 4 => 4 | 5 => 2 | _ => 0
    | _ => 0
  | 5 => match i with
    | 0 => match j with | 1 => -9 | _ => 0
    | 1 => match j with | 1 => 8 | 2 => 4 | 3 => -4 | 4 => -8 | 5 => -4 | _ => 0
    | 2 => match j with | 1 => 2 | 2 => 4 | 3 => -4 | 4 => -2 | 5 => 2 | _ => 0
    | 3 => match j with | 1 => -4 | 2 => -8 | 3 => 8 | 4 => 4 | 5 => -4 | _ => 0
    | 4 => match j with | 1 => -4 | 2 => -2 | 3 => 2 | 4 => 4 | 5 => 2 | _ => 0
    | 5 => match j with | 1 => -6 | 2 => 6 | 3 => -6 | 4 => 6 | 5 => 12 | _ => 0
    | _ => 0
  | 6 => match i with
    | 0 => match j with | 1 => -9 | 3 => 18 | _ => 0
    | 1 => match j with | 1 => 34 | 2 => 8 | 3 => 4 | 4 => 2 | 5 => 4 | _ => 0
    | 2 => match j with | 1 => 4 | 2 => 8 | 3 => 1 | 4 => -10 | 5 => -8 | _ => 0
    | 3 => match j with | 1 => 4 | 2 => 2 | 3 => 34 | 4 => 8 | 5 => 4 | _ => 0
    | 4 => match j with | 1 => 1 | 2 => -10 | 3 => 4 | 4 => 8 | 5 => -8 | _ => 0
    | 5 => match j with | 1 => 6 | 2 => -24 | 3 => 6 | 4 => -24 | 5 => -12 | _ => 0
    | _ => 0
  | 7 => match i with
    | 0 => match j with | 3 => -9 | _ => 0
    | 1 => match j with | 1 => 12 | 2 => 6 | 3 => 15 | 4 => 6 | 5 => 6 | _ => 0
    | 2 => match j with | 1 => 3 | 2 => -12 | 3 => 3 | _ => 0
    | 3 => match j with | 1 => 15 | 2 => 6 | 3 => 12 | 4 => 6 | 5 => 6 | _ => 0
    | 4 => match j with | 1 => 3 | 3 => 3 | 4 => -12 | _ => 0
    | 5 => match j with | 1 => 9 | 3 => 9 | _ => 0
    | _ => 0
  | 8 => match i with
    | 1 => match j with | 1 => -54 | 3 => -27 | _ => 0
    | 3 => match j with | 1 => -27 | 3 => -54 | _ => 0
    | _ => 0
  | 9 => match i with
    | 1 => match j with | 1 => -28 | 2 => -14 | 3 => -28 | 4 => -8 | 5 => 8 | _ => 0
    | 2 => match j with | 1 => -7 | 2 => 4 | 3 => -4 | 4 => -8 | 5 => 8 | _ => 0
    | 3 => match j with | 1 => -28 | 2 => -8 | 3 => -28 | 4 => -14 | 5 => 8 | _ => 0
    | 4 => match j with | 1 => -4 | 2 => -8 | 3 => -7 | 4 => 4 | 5 => 8 | _ => 0
    | 5 => match j with | 1 => 12 | 2 => 24 | 3 => 12 | 4 => 24 | 5 => 12 | _ => 0
    | _ => 0
  | 10 => match i with
    | 1 => match j with | 3 => -12 | 5 => -12 | _ => 0
    | 2 => match j with | 4 => 6 | 5 => -6 | _ => 0
    | 3 => match j with | 1 => -12 | 5 => -12 | _ => 0
    | 4 => match j with | 2 => 6 | 5 => -6 | _ => 0
    | 5 => match j with | 1 => -18 | 2 => -18 | 3 => -18 | 4 => -18 | _ => 0
    | _ => 0
  | 11 => match i with
    | 1 => match j with | 3 => -6 | 4 => 6 | _ => 0
    | 2 => match j with | 3 => 3 | 4 => 6 | _ => 0
    | 3 => match j with | 1 => -6 | 2 => 6 | _ => 0
    | 4 => match j with | 1 => 3 | 2 => 6 | _ => 0
    | _ => 0
  | 12 => match i with
    | 1 => match j with | 3 => 162 | _ => 0
    | 3 => match j with | 1 => 162 | _ => 0
    | _ => 0
  | 13 => match i with
    | 1 => match j with | 1 => 54 | 3 => -54 | _ => 0
    | 3 => match j with | 1 => -54 | 3 => 54 | _ => 0
    | _ => 0
  | 15 => match i with
    | 1 => match j with | 1 => -54 | 3 => -27 | _ => 0
    | 3 => match j with | 1 => -27 | 3 => -54 | _ => 0
    | _ => 0
  | _ => 0

def B6i4 (t i j : Nat) : Int :=
  match t with
  | 3 => match i with
    | 0 => match j with | 2 => -2 | 3 => 2 | 5 => -2 | _ => 0
    | _ => 0
  | 4 => match i with
    | 0 => match j with | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 4 | 5 => 2 | _ => 0
    | _ => 0
  | 5 => match i with
    | 0 => match j with | 1 => -3 | 3 => -6 | _ => 0
    | 1 => match j with | 2 => -4 | 3 => 4 | 5 => -4 | _ => 0
    | 2 => match j with | 1 => 2 | 4 => -2 | 5 => -2 | _ => 0
    | 3 => match j with | 1 => -4 | 4 => 4 | 5 => 4 | _ => 0
    | 4 => match j with | 2 => 2 | 3 => -2 | 5 => 2 | _ => 0
    | 5 => match j with | 1 => 6 | 2 => 6 | 3 => -6 | 4 => -6 | _ => 0
    | _ => 0
  | 6 => match i with
    | 0 => match j with | 1 => 9 | _ => 0
    | 1 => match j with | 2 => 4 | 3 => 12 | 4 => 14 | _ => 0
    | 2 => match j with | 1 => -2 | 3 => 7 | 4 => 10 | 5 => 4 | _ => 0
    | 3 => match j with | 1 => -12 | 2 => -14 | 4 => -4 | _ => 0
    | 4 => match j with | 1 => -7 | 2 => -10 | 3 => 2 | 5 => -4 | _ => 0
    | 5 => match j with | 2 => -12 | 4 => 12 | _ => 0
    | _ => 0
  | 7 => match i with
    | 0 => match j with | 1 => -6 | 3 => -3 | _ => 0
    | 1 => match j with | 2 => 6 | 3 => 7 | 4 => -10 | 5 => 2 | _ => 0
    | 2 => match j with | 1 => -3 | 3 => -5 | 4 => -4 | 5 => -4 | _ => 0
    | 3 => match j with | 1 => -7 | 2 => 10 | 4 => -6 | 5 => -2 | _ => 0
    | 4 => match j with | 1 => 5 | 2 => 4 | 3 => 3 | 5 => 4 | _ => 0
    | 5 => match j with | 1 => -3 | 2 => 12 | 3 => 3 | 4 => -12 | _ => 0
    | _ => 0
  | 8 => match i with
    | 1 => match j with | 3 => -27 | _ => 0
    | 3 => match j with | 1 => 27 | _ => 0
    | _ => 0
  | 9 => match i with
    | 1 => match j with | 2 => 2 | 3 => 20 | 4 => 8 | 5 => 4 | _ => 0
    | 2 => match j with | 1 => -1 | 3 => 4 | 4 => 12 | _ => 0
    | 3 => match j with | 1 => -20 | 2 => -8 | 4 => -2 | 5 => -4 | _ => 0
    | 4 => match j with | 1 => -4 | 2 => -12 | 3 => 1 | _ => 0
    | 5 => match j with | 1 => -6 | 3 => 6 | _ => 0
    | _ => 0
  | 10 => match i with
    | 1 => match j with | 3 => -4 | 4 => -8 | 5 => 4 | _ => 0
    | 2 => match j with | 3 => -4 | 4 => -2 | 5 => -2 | _ => 0
    | 3 => match j with | 1 => 4 | 2 => 8 | 5 => -4 | _ => 0
    | 4 => match j with | 1 => 4 | 2 => 2 | 5 => 2 | _ => 0
    | 5 => match j with | 1 => -6 | 2 => 6 | 3 => 6 | 4 => -6 | _ => 0
    | _ => 0
  | 11 => match i with
    | 1 => match j with | 4 => 6 | _ => 0
    | 2 => match j with | 3 => 3 | 4 => -6 | _ => 0
    | 3 => match j with | 2 => -6 | _ => 0
    | 4 => match j with | 1 => -3 | 2 => 6 | _ => 0
    | _ => 0
  | 13 => match i with
    | 1 => match j with | 3 => -54 | _ => 0
    | 3 => match j with | 1 => 54 | _ => 0
    | _ => 0
  | 15 => match i with
    | 1 => match j with | 3 => 27 | _ => 0
    | 3 => match j with | 1 => -27 | _ => 0
    | _ => 0
  | _ => 0

def Q2r4 (t i j : Nat) : Int :=
  match t with
  | 3 => match i with
    | 0 => match j with | 0 => 4 | _ => 0
    | 1 => match j with | 1 => 4 | _ => 0
    | _ => 0
  | 4 => match i with
    | 0 => match j with | 0 => 8 | 1 => -4 | _ => 0
    | 1 => match j with | 0 => -4 | 1 => 8 | _ => 0
    | _ => 0
  | 5 => match i with
    | 0 => match j with | 0 => -28 | 1 => -4 | _ => 0
    | 1 => match j with | 0 => -4 | 1 => -28 | _ => 0
    | _ => 0
  | 6 => match i with
    | 0 => match j with | 0 => -56 | 1 => 22 | _ => 0
    | 1 => match j with | 0 => 22 | 1 => -56 | _ => 0
    | _ => 0
  | 7 => match i with
    | 0 => match j with | 0 => -24 | 1 => -30 | _ => 0
    | 1 => match j with | 0 => -30 | 1 => -24 | _ => 0
    | _ => 0
  | 8 => match i with
    | 0 => match j with | 0 => 108 | 1 => 54 | _ => 0
    | 1 => match j with | 0 => 54 | 1 => 108 | _ => 0
    | _ => 0
  | 9 => match i with
    | 0 => match j with | 0 => 44 | 1 => 44 | _ => 0
    | 1 => match j with | 0 => 44 | 1 => 44 | _ => 0
    | _ => 0
  | 10 => match i with
    | 0 => match j with | 0 => -36 | 1 => 42 | _ => 0
    | 1 => match j with | 0 => 42 | 1 => -36 | _ => 0
    | _ => 0
  | 11 => match i with
    | 0 => match j with | 1 => 12 | _ => 0
    | 1 => match j with | 0 => 12 | _ => 0
    | _ => 0
  | 12 => match i with
    | 0 => match j with | 1 => -324 | _ => 0
    | 1 => match j with | 0 => -324 | _ => 0
    | _ => 0
  | 13 => match i with
    | 0 => match j with | 0 => -108 | 1 => 108 | _ => 0
    | 1 => match j with | 0 => 108 | 1 => -108 | _ => 0
    | _ => 0
  | 15 => match i with
    | 0 => match j with | 0 => 108 | 1 => 54 | _ => 0
    | 1 => match j with | 0 => 54 | 1 => 108 | _ => 0
    | _ => 0
  | _ => 0

def Q2i4 (t i j : Nat) : Int :=
  match t with
  | 4 => match i with
    | 0 => match j with | 1 => 8 | _ => 0
    | 1 => match j with | 0 => -8 | _ => 0
    | _ => 0
  | 5 => match i with
    | 0 => match j with | 1 => -8 | _ => 0
    | 1 => match j with | 0 => 8 | _ => 0
    | _ => 0
  | 6 => match i with
    | 0 => match j with | 1 => -42 | _ => 0
    | 1 => match j with | 0 => 42 | _ => 0
    | _ => 0
  | 7 => match i with
    | 0 => match j with | 1 => -14 | _ => 0
    | 1 => match j with | 0 => 14 | _ => 0
    | _ => 0
  | 8 => match i with
    | 0 => match j with | 1 => 54 | _ => 0
    | 1 => match j with | 0 => -54 | _ => 0
    | _ => 0
  | 9 => match i with
    | 0 => match j with | 1 => -52 | _ => 0
    | 1 => match j with | 0 => 52 | _ => 0
    | _ => 0
  | 10 => match i with
    | 0 => match j with | 1 => 14 | _ => 0
    | 1 => match j with | 0 => -14 | _ => 0
    | _ => 0
  | 13 => match i with
    | 0 => match j with | 1 => 108 | _ => 0
    | 1 => match j with | 0 => -108 | _ => 0
    | _ => 0
  | 15 => match i with
    | 0 => match j with | 1 => -54 | _ => 0
    | 1 => match j with | 0 => 54 | _ => 0
    | _ => 0
  | _ => 0

/-! ## Section 3. Exact Integer Polynomial Realified Moment Blocks `S3_int`, `M6_int`, `M2_int` -/

/-- Exact `Poly5` representation (degree `<= 3` in `q`) of `S3_basis q t i j`. -/
def S3_poly (t i j : Nat) : Poly5 :=
  match t with
  | 0 => if i = 0 ∧ j = 0 then ⟨0, 0, 0, 2916, 0, 0⟩ else Poly5.zero
  | 1 =>
    match i, j with
    | 0, 1 | 1, 0 => ⟨0, 0, 0, 2916, 0, 0⟩
    | 1, 1 => ⟨0, 0, 324, 0, 0, 0⟩
    | _, _ => Poly5.zero
  | 2 =>
    match i, j with
    | 0, 2 | 2, 0 => ⟨0, 0, -162, 1458, 0, 0⟩
    | 1, 1 => ⟨0, 0, -324, 2916, 0, 0⟩
    | 1, 2 | 2, 1 => ⟨0, -36, 324, 0, 0, 0⟩
    | 2, 2 => ⟨-2, 18, 0, 0, 0, 0⟩
    | _, _ => Poly5.zero
  | 3 =>
    match i, j with
    | 1, 2 | 2, 1 => ⟨0, 54, -648, 1458, 0, 0⟩
    | 2, 2 => ⟨12, -144, 324, 0, 0, 0⟩
    | _, _ => Poly5.zero
  | 4 => if i = 2 ∧ j = 2 then ⟨9, -108, 243, 0, 0, 0⟩ else Poly5.zero
  | 5 => if i = 2 ∧ j = 2 then ⟨-27, 351, -1053, 729, 0, 0⟩ else Poly5.zero
  | _ => Poly5.zero

def Q6r_poly (t i j : Nat) : Poly5 :=
  let c0 : Int := match i with | 1 | 3 => -3 | _ => 0
  let c1 : Int := match i with | 0 | 2 | 4 => 6 | 1 | 3 => 3 | 5 => 2 | _ => 0
  let a0 : Int := if j = 0 then 0 else A6r4 t i j
  let a1 : Int := if j = 0 then A6r4 t i j else B6r4 t i j
  ⟨c0 * a0, c0 * a1 + c1 * a0, c1 * a1, 0, 0, 0⟩

def Q6i_poly (t i j : Nat) : Poly5 :=
  let c0 : Int := match i with | 1 | 3 => -3 | _ => 0
  let c1 : Int := match i with | 0 | 2 | 4 => 6 | 1 | 3 => 3 | 5 => 2 | _ => 0
  let a0 : Int := if j = 0 then 0 else A6i4 t i j
  let a1 : Int := if j = 0 then A6i4 t i j else B6i4 t i j
  ⟨c0 * a0, c0 * a1 + c1 * a0, c1 * a1, 0, 0, 0⟩

def M6_poly (t i j : Nat) : Poly5 :=
  if i < 6 then
    if j < 6 then Poly5.scale 3 (Q6r_poly t i j)
    else Poly5.scale (-3) (Q6i_poly t i (j - 6))
  else
    if j < 6 then Poly5.scale 3 (Q6i_poly t (i - 6) j)
    else Q6r_poly t (i - 6) (j - 6)

def M2_basis (t i j : Nat) : Int :=
  if i < 2 then
    if j < 2 then 3 * Q2r4 t i j else -3 * Q2i4 t i (j - 2)
  else
    if j < 2 then 3 * Q2i4 t (i - 2) j else Q2r4 t (i - 2) (j - 2)

def S3_basis (q : Int) (t i j : Nat) : Int := (S3_poly t i j).eval q
def M6_basis (q : Int) (t i j : Nat) : Int := (M6_poly t i j).eval q

def S3_int (q : Int) (y : Nat → Int) (i j : Nat) : Int :=
  sumRange 17 (fun t => y t * S3_basis q t i j)

def M6_int (q : Int) (y : Nat → Int) (i j : Nat) : Int :=
  sumRange 17 (fun t => y t * M6_basis q t i j)

def M2_int (y : Nat → Int) (i j : Nat) : Int :=
  sumRange 17 (fun t => y t * M2_basis t i j)

/-- Exact formula check: `S3_basis q` matches the literal `N = 9*q` formulas for all `t < 6`. -/
theorem S3_basis_literal_check (q : Int) :
    let N : Int := 9 * q
    S3_basis q 0 0 0 = 4 * N * N * N ∧
    S3_basis q 1 0 1 = 4 * N * N * N ∧
    S3_basis q 1 1 1 = 4 * N * N ∧
    S3_basis q 2 0 2 = 2 * N * N * (N - 1) ∧
    S3_basis q 2 1 1 = 4 * N * N * (N - 1) ∧
    S3_basis q 2 1 2 = 4 * N * (N - 1) ∧
    S3_basis q 2 2 2 = 2 * (N - 1) ∧
    S3_basis q 3 1 2 = 2 * N * (N - 1) * (N - 3) ∧
    S3_basis q 3 2 2 = 4 * (N - 1) * (N - 3) ∧
    S3_basis q 4 2 2 = 3 * (N - 1) * (N - 3) ∧
    S3_basis q 5 2 2 = (N - 1) * (N - 3) * (N - 9) := by
  have hlin : ∀ (a b : Int) (p : Poly5), p.c5 = 0 → (a + b * q) * p.eval q = (Poly5.mulLinear a b p).eval q :=
    fun a b p hp => (Poly5.eval_mulLinear a b p hp q).symm
  have hN : (9 * q : Int) = (0 + 9 * q) := by omega
  have hN1 : (9 * q - 1 : Int) = (-1 + 9 * q) := by omega
  have hN3 : (9 * q - 3 : Int) = (-3 + 9 * q) := by omega
  have hN9 : (9 * q - 9 : Int) = (-9 + 9 * q) := by omega
  have hmul : ∀ (c : Int) (p : Poly5), c * p.eval q = (Poly5.scale c p).eval q :=
    fun c p => (Poly5.eval_scale c p q).symm
  dsimp only [S3_basis]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (S3_poly 0 0 0).eval q = (Poly5.mulLinear 0 9 (Poly5.mulLinear 0 9 (Poly5.mulLinear 0 9 (Poly5.const 4)))).eval q := rfl
      _ = 4 * (9 * q) * (9 * q) * (9 * q) := by
          rw [← hlin _ _ _ rfl, ← hlin _ _ _ rfl, ← hlin _ _ _ rfl, Poly5.eval_const, ← hN]
          rw [Int.mul_comm (9 * q) 4, Int.mul_comm (9 * q) (4 * (9 * q)),
              Int.mul_comm (9 * q) (4 * (9 * q) * (9 * q))]
  · calc (S3_poly 1 0 1).eval q = (Poly5.mulLinear 0 9 (Poly5.mulLinear 0 9 (Poly5.mulLinear 0 9 (Poly5.const 4)))).eval q := rfl
      _ = 4 * (9 * q) * (9 * q) * (9 * q) := by
          rw [← hlin _ _ _ rfl, ← hlin _ _ _ rfl, ← hlin _ _ _ rfl, Poly5.eval_const, ← hN]
          rw [Int.mul_comm (9 * q) 4, Int.mul_comm (9 * q) (4 * (9 * q)),
              Int.mul_comm (9 * q) (4 * (9 * q) * (9 * q))]
  · calc (S3_poly 1 1 1).eval q = (Poly5.mulLinear 0 9 (Poly5.mulLinear 0 9 (Poly5.const 4))).eval q := rfl
      _ = 4 * (9 * q) * (9 * q) := by
          rw [← hlin _ _ _ rfl, ← hlin _ _ _ rfl, Poly5.eval_const, ← hN]
          rw [Int.mul_comm (9 * q) 4, Int.mul_comm (9 * q) (4 * (9 * q))]
  · calc (S3_poly 2 0 2).eval q = (Poly5.mulLinear (-1) 9 (Poly5.mulLinear 0 9 (Poly5.mulLinear 0 9 (Poly5.const 2)))).eval q := rfl
      _ = 2 * (9 * q) * (9 * q) * (9 * q - 1) := by
          rw [← hlin _ _ _ rfl, ← hlin _ _ _ rfl, ← hlin _ _ _ rfl, Poly5.eval_const, ← hN, ← hN1]
          rw [Int.mul_comm (9 * q) 2, Int.mul_comm (9 * q) (2 * (9 * q)), Int.mul_comm (9 * q - 1)]
  · calc (S3_poly 2 1 1).eval q = (Poly5.mulLinear (-1) 9 (Poly5.mulLinear 0 9 (Poly5.mulLinear 0 9 (Poly5.const 4)))).eval q := rfl
      _ = 4 * (9 * q) * (9 * q) * (9 * q - 1) := by
          rw [← hlin _ _ _ rfl, ← hlin _ _ _ rfl, ← hlin _ _ _ rfl, Poly5.eval_const, ← hN, ← hN1]
          rw [Int.mul_comm (9 * q) 4, Int.mul_comm (9 * q) (4 * (9 * q)), Int.mul_comm (9 * q - 1)]
  · calc (S3_poly 2 1 2).eval q = (Poly5.mulLinear (-1) 9 (Poly5.mulLinear 0 9 (Poly5.const 4))).eval q := rfl
      _ = 4 * (9 * q) * (9 * q - 1) := by
          rw [← hlin _ _ _ rfl, ← hlin _ _ _ rfl, Poly5.eval_const, ← hN, ← hN1]
          rw [Int.mul_comm (9 * q) 4, Int.mul_comm (9 * q - 1)]
  · calc (S3_poly 2 2 2).eval q = (Poly5.scale 2 (Poly5.mulLinear (-1) 9 (Poly5.const 1))).eval q := rfl
      _ = 2 * (9 * q - 1) := by
          rw [← hmul, ← hlin _ _ _ rfl, Poly5.eval_const, ← hN1, Int.mul_one]
  · calc (S3_poly 3 1 2).eval q = (Poly5.mulLinear (-3) 9 (Poly5.mulLinear (-1) 9 (Poly5.mulLinear 0 9 (Poly5.const 2)))).eval q := rfl
      _ = 2 * (9 * q) * (9 * q - 1) * (9 * q - 3) := by
          rw [← hlin _ _ _ rfl, ← hlin _ _ _ rfl, ← hlin _ _ _ rfl, Poly5.eval_const, ← hN, ← hN1, ← hN3]
          rw [Int.mul_comm (9 * q) 2, Int.mul_comm (9 * q - 1), Int.mul_comm (9 * q - 3)]
  · calc (S3_poly 3 2 2).eval q = (Poly5.mulLinear (-3) 9 (Poly5.mulLinear (-1) 9 (Poly5.const 4))).eval q := rfl
      _ = 4 * (9 * q - 1) * (9 * q - 3) := by
          rw [← hlin _ _ _ rfl, ← hlin _ _ _ rfl, Poly5.eval_const, ← hN1, ← hN3]
          rw [Int.mul_comm (9 * q - 1) 4, Int.mul_comm (9 * q - 3)]
  · calc (S3_poly 4 2 2).eval q = (Poly5.mulLinear (-3) 9 (Poly5.mulLinear (-1) 9 (Poly5.const 3))).eval q := rfl
      _ = 3 * (9 * q - 1) * (9 * q - 3) := by
          rw [← hlin _ _ _ rfl, ← hlin _ _ _ rfl, Poly5.eval_const, ← hN1, ← hN3]
          rw [Int.mul_comm (9 * q - 1) 3, Int.mul_comm (9 * q - 3)]
  · calc (S3_poly 5 2 2).eval q = (Poly5.mulLinear (-9) 9 (Poly5.mulLinear (-3) 9 (Poly5.mulLinear (-1) 9 (Poly5.const 1)))).eval q := rfl
      _ = (9 * q - 1) * (9 * q - 3) * (9 * q - 9) := by
          rw [← hlin _ _ _ rfl, ← hlin _ _ _ rfl, ← hlin _ _ _ rfl, Poly5.eval_const, ← hN1, ← hN3, ← hN9]
          rw [Int.mul_one, Int.mul_comm (9 * q - 3), Int.mul_comm (9 * q - 9)]

private theorem S3_poly_sym_chk :
    checkAll1 17 (fun t => checkAll2 3 (fun i j => decide (S3_poly t i j = S3_poly t j i))) = true := by decide

private theorem M6_poly_sym_chk :
    checkAll1 17 (fun t => checkAll2 12 (fun i j => decide (M6_poly t i j = M6_poly t j i))) = true := by decide

private theorem M2_basis_sym_chk :
    checkAll1 17 (fun t => checkAll2 4 (fun i j => decide (M2_basis t i j = M2_basis t j i))) = true := by decide

theorem S3_int_sym (q : Int) (y : Nat → Int) (i j : Nat) (hi : i < 3) (hj : j < 3) :
    S3_int q y i j = S3_int q y j i :=
  sumRange_congr (fun t ht => by
    unfold S3_basis
    rw [of_decide_eq_true (checkAll2_spec (checkAll1_spec S3_poly_sym_chk t ht) i j hi hj)])

theorem M6_int_sym (q : Int) (y : Nat → Int) (i j : Nat) (hi : i < 12) (hj : j < 12) :
    M6_int q y i j = M6_int q y j i :=
  sumRange_congr (fun t ht => by
    unfold M6_basis
    rw [of_decide_eq_true (checkAll2_spec (checkAll1_spec M6_poly_sym_chk t ht) i j hi hj)])

theorem M2_int_sym (y : Nat → Int) (i j : Nat) (hi : i < 4) (hj : j < 4) :
    M2_int y i j = M2_int y j i :=
  sumRange_congr (fun t ht => by
    rw [of_decide_eq_true (checkAll2_spec (checkAll1_spec M2_basis_sym_chk t ht) i j hi hj)])

/-- Degree-6 Shear-Fourier nonnegative Lasserre (`L_3^{SF}`) feasibility on `H_3(F_3^n)` (`n >= 4`):
    exact `AGL(n, 3)` orbit moments `y : Fin 17 -> Int` with `y 0 = D`, `y t >= 0`, and
    the three exact realified moment blocks `S_3(q, y) >= 0`, `M_6(q, y) >= 0`, `M_2(y) >= 0`
    at `q = 3 ^ (n - 2)`. -/
structure ShearFourierFeasible (n D : Nat) (y : Nat → Int) : Prop where
  dim_ge_4 : 4 ≤ n
  pos_D : 0 < D
  norm_0 : y 0 = (D : Int)
  nonneg : ∀ t, t < 17 → 0 ≤ y t
  psd_S3 : ∀ v : Nat → Int, 0 ≤ quadFn 3 (S3_int (pow3 (n - 2) : Int) y) v
  psd_M6 : ∀ v : Nat → Int, 0 ≤ quadFn 12 (M6_int (pow3 (n - 2) : Int) y) v
  psd_M2 : ∀ v : Nat → Int, 0 ≤ quadFn 4 (M2_int y) v

/-! ## Section 4. Exact Integer Dual Matrices & Cholesky + Diagonal-Dominance PSD Certificates -/

def W0_inf (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 1175 | 1 => -2513 | 2 => -20740 | _ => 0
  | 1 => match j with | 0 => -2513 | 1 => 6329 | 2 => 38253 | _ => 0
  | 2 => match j with | 0 => -20740 | 1 => 38253 | 2 => 435433 | _ => 0
  | _ => 0
private def W0_inf_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 1175 | 1 => -2513 | 2 => -20740 | _ => 0
  | 1 => match j with | 0 => -2513 | 1 => 6329 | 2 => 38253 | _ => 0
  | 2 => match j with | 0 => -20740 | 1 => 38253 | 2 => 435433 | _ => 0
  | _ => 0
private def W0_inf_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 1705 | 1 => -3685 | 2 => -30414 | _ => 0
  | 1 => match j with | 1 => 1487 | 2 => -11062 | _ => 0
  | 2 => match j with | 2 => 6415 | _ => 0
  | _ => 0
private def W0_inf_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 30475 | 1 => 425 | 2 => 5870 | _ => 0
  | 1 => match j with | 0 => 425 | 1 => 32106 | 2 => 6104 | _ => 0
  | 2 => match j with | 0 => 5870 | 1 => 6104 | 2 => 51035 | _ => 0
  | _ => 0
private theorem chk_W0_inf : verifyCholeskyDD 3 1 50 (fun _ => 1) W0_inf W0_inf_Ms W0_inf_U W0_inf_Del = true := by decide

def M6_inf (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 14385 | 1 => -6061 | 2 => -33599 | 3 => -13272 | 4 => -3101 | 5 => 5640 | 7 => 10671 | 8 => 1119 | 9 => -8709 | 10 => 25659 | 11 => -29454 | _ => 0
  | 1 => match j with | 0 => -6061 | 1 => 66745 | 2 => 10235 | 3 => -1312 | 4 => 59651 | 5 => 8052 | 6 => -10671 | 8 => -6198 | 9 => -52575 | 10 => 29211 | 11 => 6729 | _ => 0
  | 2 => match j with | 0 => -33599 | 1 => 10235 | 2 => 112294 | 3 => 54046 | 4 => 15188 | 5 => -2273 | 6 => -1119 | 7 => 6198 | 9 => 33162 | 10 => -41079 | 11 => 74283 | _ => 0
  | 3 => match j with | 0 => -13272 | 1 => -1312 | 2 => 54046 | 3 => 45424 | 4 => -14420 | 5 => 4728 | 6 => 8709 | 7 => 52575 | 8 => -33162 | 10 => 20400 | 11 => 43362 | _ => 0
  | 4 => match j with | 0 => -3101 | 1 => 59651 | 2 => 15188 | 3 => -14420 | 4 => 79690 | 5 => 3750 | 6 => -25659 | 7 => -29211 | 8 => 41079 | 9 => -20400 | 11 => -14721 | _ => 0
  | 5 => match j with | 0 => 5640 | 1 => 8052 | 2 => -2273 | 3 => 4728 | 4 => 3750 | 5 => 33502 | 6 => 29454 | 7 => -6729 | 8 => -74283 | 9 => -43362 | 10 => 14721 | _ => 0
  | 6 => match j with | 1 => -10671 | 2 => -1119 | 3 => 8709 | 4 => -25659 | 5 => 29454 | 6 => 43155 | 7 => -18183 | 8 => -100797 | 9 => -39816 | 10 => -9303 | 11 => 16920 | _ => 0
  | 7 => match j with | 0 => 10671 | 2 => 6198 | 3 => 52575 | 4 => -29211 | 5 => -6729 | 6 => -18183 | 7 => 200235 | 8 => 30705 | 9 => -3936 | 10 => 178953 | 11 => 24156 | _ => 0
  | 8 => match j with | 0 => 1119 | 1 => -6198 | 3 => -33162 | 4 => 41079 | 5 => -74283 | 6 => -100797 | 7 => 30705 | 8 => 336882 | 9 => 162138 | 10 => 45564 | 11 => -6819 | _ => 0
  | 9 => match j with | 0 => -8709 | 1 => -52575 | 2 => 33162 | 4 => -20400 | 5 => -43362 | 6 => -39816 | 7 => -3936 | 8 => 162138 | 9 => 136272 | 10 => -43260 | 11 => 14184 | _ => 0
  | 10 => match j with | 0 => 25659 | 1 => 29211 | 2 => -41079 | 3 => 20400 | 5 => 14721 | 6 => -9303 | 7 => 178953 | 8 => 45564 | 9 => -43260 | 10 => 239070 | 11 => 11250 | _ => 0
  | 11 => match j with | 0 => -29454 | 1 => 6729 | 2 => 74283 | 3 => 43362 | 4 => -14721 | 6 => 16920 | 7 => 24156 | 8 => -6819 | 9 => 14184 | 10 => 11250 | 11 => 100506 | _ => 0
  | _ => 0
private def M6_inf_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 14385 | 1 => -6061 | 2 => -33599 | 3 => -13272 | 4 => -3101 | 5 => 5640 | 7 => 10671 | 8 => 1119 | 9 => -8709 | 10 => 25659 | 11 => -29454 | _ => 0
  | 1 => match j with | 0 => -6061 | 1 => 66745 | 2 => 10235 | 3 => -1312 | 4 => 59651 | 5 => 8052 | 6 => -10671 | 8 => -6198 | 9 => -52575 | 10 => 29211 | 11 => 6729 | _ => 0
  | 2 => match j with | 0 => -33599 | 1 => 10235 | 2 => 112294 | 3 => 54046 | 4 => 15188 | 5 => -2273 | 6 => -1119 | 7 => 6198 | 9 => 33162 | 10 => -41079 | 11 => 74283 | _ => 0
  | 3 => match j with | 0 => -13272 | 1 => -1312 | 2 => 54046 | 3 => 45424 | 4 => -14420 | 5 => 4728 | 6 => 8709 | 7 => 52575 | 8 => -33162 | 10 => 20400 | 11 => 43362 | _ => 0
  | 4 => match j with | 0 => -3101 | 1 => 59651 | 2 => 15188 | 3 => -14420 | 4 => 79690 | 5 => 3750 | 6 => -25659 | 7 => -29211 | 8 => 41079 | 9 => -20400 | 11 => -14721 | _ => 0
  | 5 => match j with | 0 => 5640 | 1 => 8052 | 2 => -2273 | 3 => 4728 | 4 => 3750 | 5 => 33502 | 6 => 29454 | 7 => -6729 | 8 => -74283 | 9 => -43362 | 10 => 14721 | _ => 0
  | 6 => match j with | 1 => -10671 | 2 => -1119 | 3 => 8709 | 4 => -25659 | 5 => 29454 | 6 => 43155 | 7 => -18183 | 8 => -100797 | 9 => -39816 | 10 => -9303 | 11 => 16920 | _ => 0
  | 7 => match j with | 0 => 10671 | 2 => 6198 | 3 => 52575 | 4 => -29211 | 5 => -6729 | 6 => -18183 | 7 => 200235 | 8 => 30705 | 9 => -3936 | 10 => 178953 | 11 => 24156 | _ => 0
  | 8 => match j with | 0 => 1119 | 1 => -6198 | 3 => -33162 | 4 => 41079 | 5 => -74283 | 6 => -100797 | 7 => 30705 | 8 => 336882 | 9 => 162138 | 10 => 45564 | 11 => -6819 | _ => 0
  | 9 => match j with | 0 => -8709 | 1 => -52575 | 2 => 33162 | 4 => -20400 | 5 => -43362 | 6 => -39816 | 7 => -3936 | 8 => 162138 | 9 => 136272 | 10 => -43260 | 11 => 14184 | _ => 0
  | 10 => match j with | 0 => 25659 | 1 => 29211 | 2 => -41079 | 3 => 20400 | 5 => 14721 | 6 => -9303 | 7 => 178953 | 8 => 45564 | 9 => -43260 | 10 => 239070 | 11 => 11250 | _ => 0
  | 11 => match j with | 0 => -29454 | 1 => 6729 | 2 => 74283 | 3 => 43362 | 4 => -14721 | 6 => 16920 | 7 => 24156 | 8 => -6819 | 9 => 14184 | 10 => 11250 | 11 => 100506 | _ => 0
  | _ => 0
private def M6_inf_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 23977 | 1 => -10111 | 2 => -56051 | 3 => -22141 | 4 => -5173 | 5 => 9409 | 7 => 17802 | 8 => 1867 | 9 => -14529 | 10 => 42806 | 11 => -49137 | _ => 0
  | 1 => match j with | 1 => 50666 | 2 => -3106 | 3 => -5454 | 4 => 46061 | 5 => 8235 | 6 => -8425 | 7 => 3553 | 8 => -4521 | 9 => -44406 | 10 => 31604 | 11 => -4494 | _ => 0
  | 2 => match j with | 2 => 36604 | 3 => 24693 | 4 => 12583 | 5 => 12622 | 6 => -1938 | 7 => 34334 | 8 => 2475 | 9 => 10223 | 10 => 23339 | 11 => 5551 | _ => 0
  | 3 => match j with | 3 => 26206 | 4 => -28651 | 5 => 4986 | 6 => 13365 | 7 => 63677 | 8 => -52313 | 9 => -31151 | 10 => 51890 | 11 => 18506 | _ => 0
  | 4 => match j with | 4 => 7715 | 5 => -25480 | 6 => -29940 | 7 => 19751 | 8 => 42910 | 9 => 17250 | 10 => -5345 | 11 => -22772 | _ => 0
  | 5 => match j with | 5 => 18704 | 6 => 23656 | 7 => -38149 | 8 => -87078 | 9 => -40970 | 10 => -40829 | 11 => -13005 | _ => 0
  | 6 => match j with | 6 => 4037 | 7 => 2943 | 8 => -5278 | 9 => -11129 | 10 => 12792 | 11 => 6985 | _ => 0
  | 7 => match j with | 7 => 24325 | 8 => 12469 | 9 => 848 | 10 => 28311 | 11 => 17309 | _ => 0
  | 8 => match j with | 8 => 33180 | 9 => 8437 | 10 => 28055 | 11 => 12621 | _ => 0
  | 9 => match j with | 9 => 4547 | 10 => -5753 | 11 => -2148 | _ => 0
  | 10 => match j with | 10 => 3610 | 11 => 1937 | _ => 0
  | 11 => match j with | 11 => 2855 | _ => 0
  | _ => 0
private def M6_inf_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 503471 | 1 => -8553 | 2 => -25173 | 3 => -5243 | 4 => -6979 | 5 => 407 | 7 => 1446 | 8 => -5059 | 9 => 1833 | 10 => 538 | 11 => -2151 | _ => 0
  | 1 => match j with | 0 => -8553 | 1 => 524123 | 2 => 36935 | 3 => -15287 | 4 => 9171 | 5 => -20111 | 6 => 21050 | 7 => -20276 | 8 => 18223 | 9 => -28323 | 10 => 3202 | 11 => 28797 | _ => 0
  | 2 => match j with | 0 => -25173 | 1 => 36935 | 2 => 545347 | 3 => 12113 | 4 => 45511 | 5 => 26081 | 6 => 10502 | 7 => 13784 | 8 => 10091 | 9 => -12707 | 10 => 20374 | 11 => -5155 | _ => 0
  | 3 => match j with | 0 => -5243 | 1 => -15287 | 2 => 12113 | 3 => 491318 | 4 => -2612 | 5 => 20197 | 6 => 21894 | 7 => 3220 | 8 => -984 | 9 => 29654 | 10 => -3405 | 11 => -11672 | _ => 0
  | 4 => match j with | 0 => -6979 | 1 => 9171 | 2 => 45511 | 3 => -2612 | 4 => 491435 | 5 => -30118 | 6 => -2506 | 7 => 1053 | 8 => 46434 | 9 => -811 | 10 => -13978 | 11 => 25586 | _ => 0
  | 5 => match j with | 0 => 407 | 1 => -20111 | 2 => 26081 | 3 => 20197 | 4 => -30118 | 5 => 490398 | 6 => 30397 | 7 => 19133 | 8 => -9288 | 9 => 23831 | 10 => -13976 | 11 => 17445 | _ => 0
  | 6 => match j with | 1 => 21050 | 2 => 10502 | 3 => 21894 | 4 => -2506 | 5 => 30397 | 6 => 533001 | 7 => 27005 | 8 => -59776 | 9 => -36168 | 10 => 45052 | 11 => 17353 | _ => 0
  | 7 => match j with | 0 => 1446 | 1 => -20276 | 2 => 13784 | 3 => 3220 | 4 => 1053 | 5 => 19133 | 6 => 27005 | 7 => 466026 | 8 => -44273 | 9 => 41288 | 10 => -50537 | 11 => -6793 | _ => 0
  | 8 => match j with | 0 => -5059 | 1 => 18223 | 2 => 10091 | 3 => -984 | 4 => 46434 | 5 => -9288 | 6 => -59776 | 7 => -44273 | 8 => 487447 | 9 => -53465 | 10 => -31868 | 11 => 317 | _ => 0
  | 9 => match j with | 0 => 1833 | 1 => -28323 | 2 => -12707 | 3 => 29654 | 4 => -811 | 5 => 23831 | 6 => -36168 | 7 => 41288 | 8 => -53465 | 9 => 465470 | 10 => 16807 | 11 => -35742 | _ => 0
  | 10 => match j with | 0 => 538 | 1 => 3202 | 2 => 20374 | 3 => -3405 | 4 => -13978 | 5 => -13976 | 6 => 45052 | 7 => -50537 | 8 => -31868 | 9 => 16807 | 10 => 416142 | 11 => 38796 | _ => 0
  | 11 => match j with | 0 => -2151 | 1 => 28797 | 2 => -5155 | 3 => -11672 | 4 => 25586 | 5 => 17445 | 6 => 17353 | 7 => -6793 | 8 => 317 | 9 => -35742 | 10 => 38796 | 11 => 421304 | _ => 0
  | _ => 0
private theorem chk_M6_inf : verifyCholeskyDD 12 1 200 (fun _ => 1) M6_inf M6_inf_Ms M6_inf_U M6_inf_Del = true := by decide

def M2_inf (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 13811 | 1 => -224 | 3 => -12828 | _ => 0
  | 1 => match j with | 0 => -224 | 1 => 13811 | 2 => 12828 | _ => 0
  | 2 => match j with | 1 => 12828 | 2 => 41433 | 3 => -672 | _ => 0
  | 3 => match j with | 0 => -12828 | 2 => -672 | 3 => 41433 | _ => 0
  | _ => 0
private def M2_inf_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 13811 | 1 => -224 | 3 => -12828 | _ => 0
  | 1 => match j with | 0 => -224 | 1 => 13811 | 2 => 12828 | _ => 0
  | 2 => match j with | 1 => 12828 | 2 => 41433 | 3 => -672 | _ => 0
  | 3 => match j with | 0 => -12828 | 2 => -672 | 3 => 41433 | _ => 0
  | _ => 0
private def M2_inf_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 1947 | 1 => -46 | 3 => -2635 | _ => 0
  | 1 => match j with | 1 => 1947 | 2 => 2636 | 3 => -62 | _ => 0
  | 2 => match j with | 2 => 2809 | 3 => -37 | _ => 0
  | 3 => match j with | 3 => 2809 | _ => 0
  | _ => 0
private def M2_inf_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 1733591 | 1 => -38 | 3 => -855 | _ => 0
  | 1 => match j with | 0 => -38 | 1 => 1731475 | 2 => -1092 | 3 => -496 | _ => 0
  | 2 => match j with | 1 => -1092 | 2 => 1734223 | 3 => -1435 | _ => 0
  | 3 => match j with | 0 => -855 | 1 => -496 | 2 => -1435 | 3 => 1734281 | _ => 0
  | _ => 0
private theorem chk_M2_inf : verifyCholeskyDD 4 1 20 (fun _ => 1) M2_inf M2_inf_Ms M2_inf_U M2_inf_Del = true := by decide

def W0_n4 (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 1450 | 1 => -2550 | 2 => -22956 | _ => 0
  | 1 => match j with | 0 => -2550 | 1 => 5083 | 2 => 37226 | _ => 0
  | 2 => match j with | 0 => -22956 | 1 => 37226 | 2 => 400076 | _ => 0
  | _ => 0
private def W0_n4_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 1450 | 1 => -2550 | 2 => -22956 | _ => 0
  | 1 => match j with | 0 => -2550 | 1 => 5083 | 2 => 37226 | _ => 0
  | 2 => match j with | 0 => -22956 | 1 => 37226 | 2 => 400076 | _ => 0
  | _ => 0
private def W0_n4_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 1896 | 1 => -3363 | 2 => -30275 | _ => 0
  | 1 => match j with | 1 => 1169 | 2 => -7485 | _ => 0
  | 2 => match j with | 2 => 5251 | _ => 0
  | _ => 0
private def W0_n4_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 30184 | 1 => 1248 | 2 => 11400 | _ => 0
  | 1 => match j with | 0 => 1248 | 1 => 31170 | 2 => 140 | _ => 0
  | 2 => match j with | 0 => 11400 | 1 => 140 | 2 => 16149 | _ => 0
  | _ => 0
private theorem chk_W0_n4 : verifyCholeskyDD 3 1 50 (fun _ => 1) W0_n4 W0_n4_Ms W0_n4_U W0_n4_Del = true := by decide

def M6_n4 (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 16690 | 1 => -5027 | 2 => -28152 | 3 => 820 | 4 => -3878 | 5 => 6617 | 7 => 27045 | 8 => -19641 | 9 => -16260 | 10 => 36792 | 11 => -28338 | _ => 0
  | 1 => match j with | 0 => -5027 | 1 => 81137 | 2 => -4106 | 3 => -1074 | 4 => 70340 | 5 => -5934 | 6 => -27045 | 8 => -16656 | 9 => -57717 | 10 => 11697 | 11 => -12057 | _ => 0
  | 2 => match j with | 0 => -28152 | 1 => -4106 | 2 => 110442 | 3 => 36068 | 4 => 4017 | 5 => 11343 | 6 => 19641 | 7 => 16656 | 9 => 66006 | 10 => -28845 | 11 => 66765 | _ => 0
  | 3 => match j with | 0 => 820 | 1 => -1074 | 2 => 36068 | 3 => 42150 | 4 => -10268 | 5 => 12009 | 6 => 16260 | 7 => 57717 | 8 => -66006 | 10 => 32865 | 11 => 14139 | _ => 0
  | 4 => match j with | 0 => -3878 | 1 => 70340 | 2 => 4017 | 3 => -10268 | 4 => 84098 | 5 => -5225 | 6 => -36792 | 7 => -11697 | 8 => 28845 | 9 => -32865 | 11 => -11079 | _ => 0
  | 5 => match j with | 0 => 6617 | 1 => -5934 | 2 => 11343 | 3 => 12009 | 4 => -5225 | 5 => 30051 | 6 => 28338 | 7 => 12057 | 8 => -66765 | 9 => -14139 | 10 => 11079 | _ => 0
  | 6 => match j with | 1 => -27045 | 2 => 19641 | 3 => 16260 | 4 => -36792 | 5 => 28338 | 6 => 50070 | 7 => -15081 | 8 => -84456 | 9 => 2460 | 10 => -11634 | 11 => 19851 | _ => 0
  | 7 => match j with | 0 => 27045 | 2 => 16656 | 3 => 57717 | 4 => -11697 | 5 => 12057 | 6 => -15081 | 7 => 243411 | 8 => -12318 | 9 => -3222 | 10 => 211020 | 11 => -17802 | _ => 0
  | 8 => match j with | 0 => -19641 | 1 => -16656 | 3 => -66006 | 4 => 28845 | 5 => -66765 | 6 => -84456 | 7 => -12318 | 8 => 331326 | 9 => 108204 | 10 => 12051 | 11 => 34029 | _ => 0
  | 9 => match j with | 0 => -16260 | 1 => -57717 | 2 => 66006 | 4 => -32865 | 5 => -14139 | 6 => 2460 | 7 => -3222 | 8 => 108204 | 9 => 126450 | 10 => -30804 | 11 => 36027 | _ => 0
  | 10 => match j with | 0 => 36792 | 1 => 11697 | 2 => -28845 | 3 => 32865 | 5 => 11079 | 6 => -11634 | 7 => 211020 | 8 => 12051 | 9 => -30804 | 10 => 252294 | 11 => -15675 | _ => 0
  | 11 => match j with | 0 => -28338 | 1 => -12057 | 2 => 66765 | 3 => 14139 | 4 => -11079 | 6 => 19851 | 7 => -17802 | 8 => 34029 | 9 => 36027 | 10 => -15675 | 11 => 90153 | _ => 0
  | _ => 0
private def M6_n4_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 16690 | 1 => -5027 | 2 => -28152 | 3 => 820 | 4 => -3878 | 5 => 6617 | 7 => 27045 | 8 => -19641 | 9 => -16260 | 10 => 36792 | 11 => -28338 | _ => 0
  | 1 => match j with | 0 => -5027 | 1 => 81137 | 2 => -4106 | 3 => -1074 | 4 => 70340 | 5 => -5934 | 6 => -27045 | 8 => -16656 | 9 => -57717 | 10 => 11697 | 11 => -12057 | _ => 0
  | 2 => match j with | 0 => -28152 | 1 => -4106 | 2 => 110442 | 3 => 36068 | 4 => 4017 | 5 => 11343 | 6 => 19641 | 7 => 16656 | 9 => 66006 | 10 => -28845 | 11 => 66765 | _ => 0
  | 3 => match j with | 0 => 820 | 1 => -1074 | 2 => 36068 | 3 => 42150 | 4 => -10268 | 5 => 12009 | 6 => 16260 | 7 => 57717 | 8 => -66006 | 10 => 32865 | 11 => 14139 | _ => 0
  | 4 => match j with | 0 => -3878 | 1 => 70340 | 2 => 4017 | 3 => -10268 | 4 => 84098 | 5 => -5225 | 6 => -36792 | 7 => -11697 | 8 => 28845 | 9 => -32865 | 11 => -11079 | _ => 0
  | 5 => match j with | 0 => 6617 | 1 => -5934 | 2 => 11343 | 3 => 12009 | 4 => -5225 | 5 => 30051 | 6 => 28338 | 7 => 12057 | 8 => -66765 | 9 => -14139 | 10 => 11079 | _ => 0
  | 6 => match j with | 1 => -27045 | 2 => 19641 | 3 => 16260 | 4 => -36792 | 5 => 28338 | 6 => 50070 | 7 => -15081 | 8 => -84456 | 9 => 2460 | 10 => -11634 | 11 => 19851 | _ => 0
  | 7 => match j with | 0 => 27045 | 2 => 16656 | 3 => 57717 | 4 => -11697 | 5 => 12057 | 6 => -15081 | 7 => 243411 | 8 => -12318 | 9 => -3222 | 10 => 211020 | 11 => -17802 | _ => 0
  | 8 => match j with | 0 => -19641 | 1 => -16656 | 3 => -66006 | 4 => 28845 | 5 => -66765 | 6 => -84456 | 7 => -12318 | 8 => 331326 | 9 => 108204 | 10 => 12051 | 11 => 34029 | _ => 0
  | 9 => match j with | 0 => -16260 | 1 => -57717 | 2 => 66006 | 4 => -32865 | 5 => -14139 | 6 => 2460 | 7 => -3222 | 8 => 108204 | 9 => 126450 | 10 => -30804 | 11 => 36027 | _ => 0
  | 10 => match j with | 0 => 36792 | 1 => 11697 | 2 => -28845 | 3 => 32865 | 5 => 11079 | 6 => -11634 | 7 => 211020 | 8 => 12051 | 9 => -30804 | 10 => 252294 | 11 => -15675 | _ => 0
  | 11 => match j with | 0 => -28338 | 1 => -12057 | 2 => 66765 | 3 => 14139 | 4 => -11079 | 6 => 19851 | 7 => -17802 | 8 => 34029 | 9 => 36027 | 10 => -15675 | 11 => 90153 | _ => 0
  | _ => 0
private def M6_n4_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 25828 | 1 => -7785 | 2 => -43599 | 3 => 1270 | 4 => -6006 | 5 => 10248 | 7 => 41884 | 8 => -30418 | 9 => -25182 | 10 => 56979 | 11 => -43887 | _ => 0
  | 1 => match j with | 1 => 56430 | 2 => -8925 | 3 => -586 | 4 => 49031 | 5 => -2792 | 6 => -19171 | 7 => 5778 | 8 => -16003 | 9 => -44386 | 10 => 16152 | 11 => -14601 | _ => 0
  | 2 => match j with | 2 => 49363 | 3 => 30243 | 4 => 6816 | 5 => 17738 | 6 => 12449 | 7 => 51535 | 8 => -29759 | 9 => 23220 | 10 => 29872 | 11 => 12699 | _ => 0
  | 3 => match j with | 3 => 27730 | 4 => -20934 | 5 => -2550 | 6 => 9472 | 7 => 25255 | 8 => -61703 | 9 => -25109 | 10 => 12560 | 11 => 8246 | _ => 0
  | 4 => match j with | 4 => 20943 | 5 => -8825 | 6 => -19973 | 7 => -15386 | 8 => 31845 | 9 => 1269 | 10 => -18643 | 11 => 4548 | _ => 0
  | 5 => match j with | 5 => 26262 | 6 => 26923 | 7 => -34890 | 8 => -66713 | 9 => -34123 | 10 => -28863 | 11 => 9324 | _ => 0
  | 6 => match j with | 6 => 16320 | 7 => -45420 | 8 => -18257 | 9 => 8597 | 10 => -14820 | 11 => 7213 | _ => 0
  | 7 => match j with | 7 => 33728 | 8 => 38511 | 9 => -4766 | 10 => 63367 | 11 => 31744 | _ => 0
  | 8 => match j with | 8 => 9862 | 9 => 1746 | 10 => 9627 | 11 => 6667 | _ => 0
  | 9 => match j with | 9 => 4239 | 10 => -1720 | 11 => -2343 | _ => 0
  | 10 => match j with | 10 => 4723 | 11 => 1619 | _ => 0
  | 11 => match j with | 11 => 4152 | _ => 0
  | _ => 0
private def M6_n4_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 514416 | 1 => -9020 | 2 => -5028 | 3 => -1560 | 4 => 2968 | 5 => -5344 | 7 => 20048 | 8 => -3896 | 9 => 696 | 10 => 26388 | 11 => -6564 | _ => 0
  | 1 => match j with | 0 => -9020 | 1 => 528875 | 2 => -20465 | 3 => -5070 | 4 => 23960 | 5 => -26760 | 6 => 19530 | 7 => 14400 | 8 => 5160 | 9 => -19890 | 10 => 4155 | 11 => -5865 | _ => 0
  | 2 => match j with | 0 => -5028 | 1 => -20465 | 2 => 445805 | 3 => -24529 | 4 => -32127 | 5 => 3058 | 6 => 18838 | 7 => -13039 | 8 => -27640 | 9 => -23928 | 10 => 12485 | 11 => -3975 | _ => 0
  | 3 => match j with | 0 => -1560 | 1 => -5070 | 2 => -24529 | 3 => 451755 | 4 => 3318 | 5 => -29906 | 6 => 12127 | 7 => -20927 | 8 => 38729 | 9 => 1054 | 10 => -5954 | 11 => 22867 | _ => 0
  | 4 => match j with | 0 => 2968 | 1 => 23960 | 2 => -32127 | 3 => 3318 | 4 => 509542 | 5 => -17893 | 6 => 22304 | 7 => 28794 | 8 => -30508 | 9 => -29119 | 10 => 30999 | 11 => -27075 | _ => 0
  | 5 => match j with | 0 => -5344 | 1 => -26760 | 2 => 3058 | 3 => -29906 | 4 => -17893 | 5 => 510819 | 6 => 14255 | 7 => -42906 | 8 => 14711 | 9 => 12265 | 10 => -30313 | 11 => 29634 | _ => 0
  | 6 => match j with | 1 => 19530 | 2 => 18838 | 3 => 12127 | 4 => 22304 | 5 => 14255 | 6 => 465316 | 7 => 48755 | 8 => -4382 | 9 => -21112 | 10 => 29454 | 11 => 19258 | _ => 0
  | 7 => match j with | 0 => 20048 | 1 => 14400 | 2 => -13039 | 3 => -20927 | 4 => 28794 | 5 => -42906 | 6 => 48755 | 7 => 518530 | 8 => -69172 | 9 => -12957 | 10 => 71144 | 11 => -5293 | _ => 0
  | 8 => match j with | 0 => -3896 | 1 => 5160 | 2 => -27640 | 3 => 38729 | 4 => -30508 | 5 => 14711 | 6 => -4382 | 7 => -69172 | 8 => 428369 | 9 => -11082 | 10 => -29529 | 11 => -96535 | _ => 0
  | 9 => match j with | 0 => 696 | 1 => -19890 | 2 => -23928 | 3 => 1054 | 4 => -29119 | 5 => 12265 | 6 => -21112 | 7 => -12957 | 8 => -11082 | 9 => 489307 | 10 => 11868 | 11 => -19808 | _ => 0
  | 10 => match j with | 0 => 26388 | 1 => 4155 | 2 => 12485 | 3 => -5954 | 4 => 30999 | 5 => -30313 | 6 => 29454 | 7 => 71144 | 8 => -29529 | 9 => 11868 | 10 => 588906 | 11 => -19681 | _ => 0
  | 11 => match j with | 0 => -6564 | 1 => -5865 | 2 => -3975 | 3 => 22867 | 4 => -27075 | 5 => 29634 | 6 => 19258 | 7 => -5293 | 8 => -96535 | 9 => -19808 | 10 => -19681 | 11 => 471925 | _ => 0
  | _ => 0
private theorem chk_M6_n4 : verifyCholeskyDD 12 1 200 (fun _ => 1) M6_n4 M6_n4_Ms M6_n4_U M6_n4_Del = true := by decide

def M2_n4 (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 8925 | 1 => -67 | 3 => -8235 | _ => 0
  | 1 => match j with | 0 => -67 | 1 => 8925 | 2 => 8235 | _ => 0
  | 2 => match j with | 1 => 8235 | 2 => 26775 | 3 => -201 | _ => 0
  | 3 => match j with | 0 => -8235 | 2 => -201 | 3 => 26775 | _ => 0
  | _ => 0
private def M2_n4_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 8925 | 1 => -67 | 3 => -8235 | _ => 0
  | 1 => match j with | 0 => -67 | 1 => 8925 | 2 => 8235 | _ => 0
  | 2 => match j with | 1 => 8235 | 2 => 26775 | 3 => -201 | _ => 0
  | 3 => match j with | 0 => -8235 | 2 => -201 | 3 => 26775 | _ => 0
  | _ => 0
private def M2_n4_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 1560 | 1 => -17 | 3 => -2111 | _ => 0
  | 1 => match j with | 1 => 1560 | 2 => 2111 | 3 => -23 | _ => 0
  | 2 => match j with | 2 => 2262 | 3 => -14 | _ => 0
  | 3 => match j with | 3 => 2262 | _ => 0
  | _ => 0
private def M2_n4_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 1136400 | 1 => -280 | 3 => -840 | _ => 0
  | 1 => match j with | 0 => -280 | 1 => 1136111 | 2 => 840 | 3 => -7 | _ => 0
  | 2 => match j with | 1 => 840 | 2 => 1137035 | 3 => -179 | _ => 0
  | 3 => match j with | 0 => -840 | 1 => -7 | 2 => -179 | 3 => 1136310 | _ => 0
  | _ => 0
private theorem chk_M2_n4 : verifyCholeskyDD 4 1 20 (fun _ => 1) M2_n4 M2_n4_Ms M2_n4_U M2_n4_Del = true := by decide

/-! ## Section 5. Exact Degree-5 Polynomial Dual Reduction & Master Upper-Bound Theorems -/

def frobInt (d : Nat) (W M : Nat → Nat → Int) : Int :=
  sumRange d (fun i => sumRange d (fun j => W i j * M i j))

def frobPoly (d : Nat) (W : Nat → Nat → Int) (M : Nat → Nat → Poly5) : Poly5 :=
  sumRangePoly d (fun i => sumRangePoly d (fun j => Poly5.scale (W i j) (M i j)))

theorem frobPoly_eval (d : Nat) (W : Nat → Nat → Int) (M : Nat → Nat → Poly5) (q : Int) :
    (frobPoly d W M).eval q = frobInt d W (fun i j => (M i j).eval q) := by
  unfold frobPoly frobInt
  rw [sumRangePoly_eval]
  exact sumRange_congr (fun i _ => by
    rw [sumRangePoly_eval]
    exact sumRange_congr (fun j _ => Poly5.eval_scale (W i j) (M i j) q))

def dualPolyHalf (W0 M6 W2 : Nat → Nat → Int) (t : Nat) : Poly5 :=
  let pS3 := Poly5.scale 12 (Poly5.mulX (frobPoly 3 W0 (S3_poly t)))
  let pM6 := Poly5.scale 243 (Poly5.mulX (Poly5.mulX (frobPoly 12 M6 (M6_poly t))))
  let c2  := 1458 * frobInt 4 W2 (M2_basis t)
  let pM2 : Poly5 := ⟨0, 0, 0, 0, c2, 0⟩
  Poly5.add (Poly5.add pS3 pM6) pM2

def dualPolyTotal (t : Nat) : Poly5 :=
  Poly5.add
    (Poly5.mulLinear (-9) 1 (dualPolyHalf W0_inf M6_inf M2_inf t))
    (Poly5.scale 9 (dualPolyHalf W0_n4 M6_n4 M2_n4 t))

private theorem S3_poly_deg3_chk :
    checkAll1 17 (fun t => checkAll2 3 (fun i j =>
      decide ((S3_poly t i j).c4 = 0 ∧ (S3_poly t i j).c5 = 0))) = true := by decide

private theorem sumRangePoly_c3_zero {d : Nat} {f : Nat → Poly5}
    (hf : ∀ i, i < d → (f i).c3 = 0) : (sumRangePoly d f).c3 = 0 := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangePoly, Poly5.add, ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf k (Nat.lt_succ_self k)]
    rfl

private theorem sumRangePoly_c4_zero {d : Nat} {f : Nat → Poly5}
    (hf : ∀ i, i < d → (f i).c4 = 0) : (sumRangePoly d f).c4 = 0 := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangePoly, Poly5.add, ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf k (Nat.lt_succ_self k)]
    rfl

private theorem sumRangePoly_c5_zero {d : Nat} {f : Nat → Poly5}
    (hf : ∀ i, i < d → (f i).c5 = 0) : (sumRangePoly d f).c5 = 0 := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [sumRangePoly, Poly5.add, ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf k (Nat.lt_succ_self k)]
    rfl

private theorem dualPolyHalf_c5_zero (W0 M6 W2 : Nat → Nat → Int) {t : Nat} (ht : t < 17) :
    (dualPolyHalf W0 M6 W2 t).c5 = 0 := by
  unfold dualPolyHalf
  simp only [Poly5.add, Poly5.scale, Poly5.mulX]
  have hS3 : (frobPoly 3 W0 (S3_poly t)).c4 = 0 :=
    sumRangePoly_c4_zero (fun i hi => sumRangePoly_c4_zero (fun j hj => by
      simp [Poly5.scale, (of_decide_eq_true (checkAll2_spec (checkAll1_spec S3_poly_deg3_chk t ht) i j hi hj)).1]))
  have hM6 : (frobPoly 12 M6 (M6_poly t)).c3 = 0 :=
    sumRangePoly_c3_zero (fun i _ => sumRangePoly_c3_zero (fun j _ => by
      unfold M6_poly Q6r_poly Q6i_poly; split <;> split <;> simp [Poly5.scale]))
  rw [hS3, hM6]; simp

private theorem frobPoly_S3_c5_zero (W0 : Nat → Nat → Int) {t : Nat} (ht : t < 17) :
    (frobPoly 3 W0 (S3_poly t)).c5 = 0 :=
  sumRangePoly_c5_zero (fun i hi => sumRangePoly_c5_zero (fun j hj => by
    simp [Poly5.scale, (of_decide_eq_true (checkAll2_spec (checkAll1_spec S3_poly_deg3_chk t ht) i j hi hj)).2]))

private theorem frobPoly_M6_c4_c5_zero (M6 : Nat → Nat → Int) (t : Nat) :
    (frobPoly 12 M6 (M6_poly t)).c4 = 0 ∧ (frobPoly 12 M6 (M6_poly t)).c5 = 0 :=
  ⟨sumRangePoly_c4_zero (fun i _ => sumRangePoly_c4_zero (fun j _ => by
     unfold M6_poly Q6r_poly Q6i_poly; split <;> split <;> simp [Poly5.scale])),
   sumRangePoly_c5_zero (fun i _ => sumRangePoly_c5_zero (fun j _ => by
     unfold M6_poly Q6r_poly Q6i_poly; split <;> split <;> simp [Poly5.scale]))⟩

private theorem dualPolyHalf_eval (W0 M6 W2 : Nat → Nat → Int) {t : Nat} (ht : t < 17) (q : Int) :
    (dualPolyHalf W0 M6 W2 t).eval q =
    12 * q * frobInt 3 W0 (S3_basis q t) +
    243 * (q * q) * frobInt 12 M6 (M6_basis q t) +
    1458 * (q * (q * (q * q))) * frobInt 4 W2 (M2_basis t) := by
  unfold dualPolyHalf
  have hc5_S3 := frobPoly_S3_c5_zero W0 ht
  have hc_M6 := frobPoly_M6_c4_c5_zero M6 t
  have hc5_M6x : (Poly5.mulX (frobPoly 12 M6 (M6_poly t))).c5 = 0 := hc_M6.1
  rw [Poly5.eval_add, Poly5.eval_add, Poly5.eval_scale, Poly5.eval_mulX _ hc5_S3, frobPoly_eval,
      Poly5.eval_scale, Poly5.eval_mulX _ hc5_M6x, Poly5.eval_mulX _ hc_M6.2, frobPoly_eval]
  have hm2 : (⟨0, 0, 0, 0, 1458 * frobInt 4 W2 (M2_basis t), 0⟩ : Poly5).eval q =
      1458 * (q * (q * (q * q))) * frobInt 4 W2 (M2_basis t) := by
    simp only [Poly5.eval, Int.mul_zero, Int.add_zero, Int.zero_add]
    have h : ∀ a b : Int, q * (q * (q * (q * (a * b)))) = a * (q * (q * (q * q))) * b := by
      intro a b
      rw [← Int.mul_assoc q q, ← Int.mul_assoc (q * q) q, ← Int.mul_assoc (q * q * q) q,
          ← Int.mul_assoc (q * q * q * q) a, Int.mul_comm (q * q * q * q) a]
      have hq : q * q * q * q = q * (q * (q * q)) := by rw [Int.mul_assoc, Int.mul_assoc]
      rw [hq]
    exact h 1458 (frobInt 4 W2 (M2_basis t))
  rw [hm2, ← Int.mul_assoc 12 q, ← Int.mul_assoc q q, ← Int.mul_assoc 243 (q * q)]
  rfl

private theorem dualPolyTotal_eval {t : Nat} (ht : t < 17) (q : Int) :
    (dualPolyTotal t).eval q =
    (q - 9) * (12 * q * frobInt 3 W0_inf (S3_basis q t) +
               243 * (q * q) * frobInt 12 M6_inf (M6_basis q t) +
               1458 * (q * (q * (q * q))) * frobInt 4 M2_inf (M2_basis t)) +
    9 * (12 * q * frobInt 3 W0_n4 (S3_basis q t) +
         243 * (q * q) * frobInt 12 M6_n4 (M6_basis q t) +
         1458 * (q * (q * (q * q))) * frobInt 4 M2_n4 (M2_basis t)) := by
  unfold dualPolyTotal
  rw [Poly5.eval_add, Poly5.eval_mulLinear _ _ _ (dualPolyHalf_c5_zero W0_inf M6_inf M2_inf ht),
      Poly5.eval_scale, dualPolyHalf_eval W0_inf M6_inf M2_inf ht, dualPolyHalf_eval W0_n4 M6_n4 M2_n4 ht]
  have hlin : (-9 : Int) + 1 * q = q - 9 := by omega
  rw [hlin]

private theorem frobInt_sumRange_right (d : Nat) (W : Nat → Nat → Int) (y : Nat → Int)
    (B : Nat → Nat → Nat → Int) :
    frobInt d W (fun i j => sumRange 17 (fun t => y t * B t i j)) =
    sumRange 17 (fun t => y t * frobInt d W (B t)) := by
  unfold frobInt
  have h1 : sumRange d (fun i => sumRange d (fun j => W i j * sumRange 17 (fun t => y t * B t i j))) =
      sumRange d (fun i => sumRange 17 (fun t => sumRange d (fun j => y t * (W i j * B t i j)))) :=
    sumRange_congr (fun i _ => by
      have ha : sumRange d (fun j => W i j * sumRange 17 (fun t => y t * B t i j)) =
          sumRange d (fun j => sumRange 17 (fun t => y t * (W i j * B t i j))) :=
        sumRange_congr (fun j _ => by
          rw [← sumRange_mul_left]
          exact sumRange_congr (fun t _ => by
            rw [← Int.mul_assoc, Int.mul_comm (W i j) (y t), Int.mul_assoc]))
      rw [ha, sumRange_swap])
  rw [h1, sumRange_swap]
  exact sumRange_congr (fun t _ => by
    rw [← sumRange_mul_left]
    exact sumRange_congr (fun i _ => by rw [← sumRange_mul_left]))

/-- Exact Taylor-at-`q = 9` polynomial witnesses for `t = 1` (excess over `-34992*5000*q^5`) and `t = 2..16`. -/
def dualShiftCoefs : Nat → Int × Int × Int × Int × Int

  | 1 => (-8551239984, -3121251408, -450591984, -31450032, -909792)
  | 2 => (-5606474400, -3384657024, -625820040, -43638912, -909792)
  | 3 => (-28786146768, -6455578248, -563094288, -29535192, -804816)
  | 4 => (-121815997200, -21729623328, -1097179344, -30615084, -1102248)
  | 5 => (-7443871488, -38586851928, -6282131904, -244504656, -1390932)
  | 6 => (-468042214464, -192659408496, -18896388588, -383827248, -2300724)
  | 7 => (-7244603712, -9585778464, -979662276, -212313960, -23540868)
  | 8 => (-3956625011808, -1764035494704, -305521887960, -22970061000, -597103488)
  | 9 => (-15560592480, -72587754720, -16054714512, -918819936, -1084752)
  | 10 => (-57446646336, -91878354432, -17597231856, -914865840, -1679616)
  | 11 => (-6286428343584, -2189441969208, -253928021040, -9827275752, -2204496)
  | 12 => (-3425830244064, -1430452104768, -237736942704, -18760575888, -589545216)
  | 13 => (-200655115488, -107788989384, -16516477692, -807317928, -3070548)
  | 14 => (0, 0, 0, 0, 0)
  | 15 => (-43161512256, -39335137056, -11583996624, -864949752, -472392)
  | 16 => (0, 0, 0, 0, 0)
  | _ => (0, 0, 0, 0, 0)

private theorem dualPoly0_exact :
    dualPolyTotal 0 = ⟨0, 0, 0, 0, 34992 * 25 * 99, 34992 * 25 * 47⟩ := by decide

private theorem dualPoly1_exact :
    Poly5.add (dualPolyTotal 1) ⟨0, 0, 0, 0, 0, 34992 * 5000⟩ =
    let (d0, d1, d2, d3, d4) := dualShiftCoefs 1
    shiftedPoly d0 d1 d2 d3 d4 := by decide

private theorem dualPoly_rest_exact :
    checkAll1 15 (fun k =>
      let t := k + 2
      let (d0, d1, d2, d3, d4) := dualShiftCoefs t
      decide (dualPolyTotal t = shiftedPoly d0 d1 d2 d3 d4 ∧
              d0 ≤ 0 ∧ d1 ≤ 0 ∧ d2 ≤ 0 ∧ d3 ≤ 0 ∧ d4 ≤ 0)) = true := by decide

private theorem dualShiftCoefs_1_nonpos :
    let (d0, d1, d2, d3, d4) := dualShiftCoefs 1
    d0 ≤ 0 ∧ d1 ≤ 0 ∧ d2 ≤ 0 ∧ d3 ≤ 0 ∧ d4 ≤ 0 := by decide

/-- **HEADLINE LINK 2A — ALL-`n >= 4` DEGREE-6 CAP-SET SHEAR-FOURIER UPPER BOUND:**
    For EVERY `n >= 4`, every denominator `D > 0`, and every Shear-Fourier feasible Degree-6
    moment vector `y` on `H_3(F_3^n)`:
      `200 * 3^(n-2) * y 1 <= (47 * 3^(n-2) + 99) * D`   and   `100 * y 1 <= 29 * D`. -/
theorem lasserre3_capset_upper_all_n_ge_4 {n D : Nat} {y : Nat → Int}
    (h : ShearFourierFeasible n D y) :
    200 * (pow3 (n - 2) : Int) * y 1 ≤ (47 * (pow3 (n - 2) : Int) + 99) * (D : Int) ∧
    100 * y 1 ≤ 29 * (D : Int) := by
  let q : Int := (pow3 (n - 2) : Int)
  have hq9 : 9 ≤ q := by
    have hge2 : 2 ≤ n - 2 := by have := h.dim_ge_4; omega
    have hp : 9 ≤ pow3 (n - 2) := pow3_mono hge2
    change (9 : Int) ≤ (pow3 (n - 2) : Int); omega
  have hq_pos : 0 < q := by omega
  have hqm9 : 0 ≤ q - 9 := by omega
  -- 1. Nonnegativity of all 6 Frobenius inner products via `frob_nonneg_of_cholesky_dd`!
  have hf_W0_inf : 0 ≤ frobInt 3 W0_inf (S3_int q y) :=
    frob_nonneg_of_cholesky_dd chk_W0_inf (S3_int_sym q y) h.psd_S3
  have hf_M6_inf : 0 ≤ frobInt 12 M6_inf (M6_int q y) :=
    frob_nonneg_of_cholesky_dd chk_M6_inf (M6_int_sym q y) h.psd_M6
  have hf_M2_inf : 0 ≤ frobInt 4 M2_inf (M2_int y) :=
    frob_nonneg_of_cholesky_dd chk_M2_inf (M2_int_sym y) h.psd_M2
  have hf_W0_n4 : 0 ≤ frobInt 3 W0_n4 (S3_int q y) :=
    frob_nonneg_of_cholesky_dd chk_W0_n4 (S3_int_sym q y) h.psd_S3
  have hf_M6_n4 : 0 ≤ frobInt 12 M6_n4 (M6_int q y) :=
    frob_nonneg_of_cholesky_dd chk_M6_n4 (M6_int_sym q y) h.psd_M6
  have hf_M2_n4 : 0 ≤ frobInt 4 M2_n4 (M2_int y) :=
    frob_nonneg_of_cholesky_dd chk_M2_n4 (M2_int_sym y) h.psd_M2
  have hq2_nn : 0 ≤ q * q := Int.mul_nonneg (by omega) (by omega)
  have hq4_nn : 0 ≤ q * (q * (q * q)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hq2_nn)
  have hT_nn : 0 ≤
      (q - 9) * (12 * q * frobInt 3 W0_inf (S3_int q y) +
                 243 * (q * q) * frobInt 12 M6_inf (M6_int q y) +
                 1458 * (q * (q * (q * q))) * frobInt 4 M2_inf (M2_int y)) +
      9 * (12 * q * frobInt 3 W0_n4 (S3_int q y) +
           243 * (q * q) * frobInt 12 M6_n4 (M6_int q y) +
           1458 * (q * (q * (q * q))) * frobInt 4 M2_n4 (M2_int y)) := by
    have a1 := Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 12) (by omega : 0 ≤ q)) hf_W0_inf
    have a2 := Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 243) hq2_nn) hf_M6_inf
    have a3 := Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 1458) hq4_nn) hf_M2_inf
    have b1 := Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 12) (by omega : 0 ≤ q)) hf_W0_n4
    have b2 := Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 243) hq2_nn) hf_M6_n4
    have b3 := Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 1458) hq4_nn) hf_M2_n4
    have c1 := Int.mul_nonneg hqm9 (by omega : 0 ≤ 12 * q * frobInt 3 W0_inf (S3_int q y) +
                 243 * (q * q) * frobInt 12 M6_inf (M6_int q y) +
                 1458 * (q * (q * (q * q))) * frobInt 4 M2_inf (M2_int y))
    have c2 := Int.mul_nonneg (by decide : (0 : Int) ≤ 9) (by omega : 0 ≤ 12 * q * frobInt 3 W0_n4 (S3_int q y) +
                 243 * (q * q) * frobInt 12 M6_n4 (M6_int q y) +
                 1458 * (q * (q * (q * q))) * frobInt 4 M2_n4 (M2_int y))
    omega
  -- 2. Rewrite total Frobenius trace as `∑_{t < 17} y t * (dualPolyTotal t).eval q`!
  have hT_eq :
      (q - 9) * (12 * q * frobInt 3 W0_inf (S3_int q y) +
                 243 * (q * q) * frobInt 12 M6_inf (M6_int q y) +
                 1458 * (q * (q * (q * q))) * frobInt 4 M2_inf (M2_int y)) +
      9 * (12 * q * frobInt 3 W0_n4 (S3_int q y) +
           243 * (q * q) * frobInt 12 M6_n4 (M6_int q y) +
           1458 * (q * (q * (q * q))) * frobInt 4 M2_n4 (M2_int y)) =
      sumRange 17 (fun t => y t * (dualPolyTotal t).eval q) := by
    unfold S3_int M6_int M2_int
    rw [frobInt_sumRange_right 3 W0_inf y (S3_basis q),
        frobInt_sumRange_right 12 M6_inf y (M6_basis q),
        frobInt_sumRange_right 4 M2_inf y M2_basis,
        frobInt_sumRange_right 3 W0_n4 y (S3_basis q),
        frobInt_sumRange_right 12 M6_n4 y (M6_basis q),
        frobInt_sumRange_right 4 M2_n4 y M2_basis]
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left,
        ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left,
        ← sumRange_add, ← sumRange_add, ← sumRange_mul_left,
        ← sumRange_add, ← sumRange_add, ← sumRange_mul_left, ← sumRange_add]
    exact sumRange_congr (fun t ht => by
      rw [dualPolyTotal_eval ht]
      have pull : ∀ (c a b : Int), c * (y t * a) = y t * (c * a) := fun c a _ => by
        rw [← Int.mul_assoc, Int.mul_comm c (y t), Int.mul_assoc]
      simp only [Int.mul_add]
      rw [pull (12 * q) _ 0, pull (12 * q) _ 0,
          pull (243 * (q * q)) _ 0, pull (243 * (q * q)) _ 0,
          pull (1458 * (q * (q * (q * q)))) _ 0, pull (1458 * (q * (q * (q * q)))) _ 0,
          pull (q - 9) _ 0, pull (q - 9) _ 0, pull (q - 9) _ 0,
          pull 9 _ 0, pull 9 _ 0, pull 9 _ 0,
          ← Int.mul_add (y t), ← Int.mul_add (y t), ← Int.mul_add (y t),
          ← Int.mul_add (y t), ← Int.mul_add (y t),
          ← Int.mul_add (q - 9), ← Int.mul_add (q - 9),
          ← Int.mul_add 9, ← Int.mul_add 9])
  rw [hT_eq] at hT_nn
  -- 3. Split `sumRange 17` into `t = 0`, `t = 1`, and `t = 2..16` (each `<= 0`!)
  have hsplit_aux : ∀ m (f : Nat → Int), sumRange (m + 2) f = f 0 + f 1 + sumRange m (fun k => f (k + 2)) := by
    intro m f
    induction m with
    | zero => simp [sumRange]
    | succ r ih => rw [sumRange_succ, ih, sumRange_succ]; omega
  have hsplit : sumRange 17 (fun t => y t * (dualPolyTotal t).eval q) =
      y 0 * (dualPolyTotal 0).eval q + y 1 * (dualPolyTotal 1).eval q +
      sumRange 15 (fun k => y (k + 2) * (dualPolyTotal (k + 2)).eval q) := hsplit_aux 15 _
  rw [hsplit] at hT_nn
  have hrest_le : sumRange 15 (fun k => y (k + 2) * (dualPolyTotal (k + 2)).eval q) ≤ 0 := by
    have hneg : 0 ≤ sumRange 15 (fun k => -(y (k + 2) * (dualPolyTotal (k + 2)).eval q)) :=
      sumRange_nonneg (fun k hk => by
        have hck := of_decide_eq_true (checkAll1_spec dualPoly_rest_exact k hk)
        rcases hck with ⟨heq, h0, h1, h2, h3, h4⟩
        have hle : (dualPolyTotal (k + 2)).eval q ≤ 0 := by
          rw [heq]; exact shiftedPoly_nonpos hq9 h0 h1 h2 h3 h4
        have hyt : 0 ≤ y (k + 2) := h.nonneg (k + 2) (by omega)
        have hm := Int.mul_nonneg hyt (by omega : 0 ≤ -((dualPolyTotal (k + 2)).eval q))
        rw [Int.mul_neg] at hm; exact hm)
    have hsum_neg : ∀ m (f : Nat → Int), sumRange m (fun k => -(f k)) = -(sumRange m f) := by
      intro m f; induction m with | zero => rfl | succ r ih => simp [sumRange, ih]; omega
    rw [hsum_neg] at hneg; omega
  -- 4. Evaluate `t = 0` and bound `t = 1`!
  let C : Int := 34992 * 25 * (q * (q * (q * q)))
  have hC_pos : 0 < C := Int.mul_pos (by decide) (Int.mul_pos hq_pos (Int.mul_pos hq_pos (Int.mul_pos hq_pos hq_pos)))
  have hp0 : (dualPolyTotal 0).eval q = C * (47 * q + 99) := by
    rw [dualPoly0_exact]
    simp only [Poly5.eval, Int.zero_add, C]
    have hq4 : ∀ a b : Int, q * (q * (q * (q * (a + q * b)))) = (q * (q * (q * q))) * (a + q * b) := fun a b => by
      rw [← Int.mul_assoc q, ← Int.mul_assoc, ← Int.mul_assoc]
      have h4 : q * q * q * q = q * (q * (q * q)) := by
        symm; rw [← Int.mul_assoc q q q, ← Int.mul_assoc q (q * q) q, ← Int.mul_assoc q q q]
      rw [h4]
    rw [hq4]
    have hfac : 34992 * 25 * 99 + q * (34992 * 25 * 47) = (34992 * 25) * (47 * q + 99) := by
      rw [Int.mul_add, Int.mul_comm q (34992 * 25 * 47), Int.mul_assoc (34992 * 25) 47 q, Int.mul_comm 47 q]; omega
    rw [hfac, ← Int.mul_assoc, Int.mul_comm (q * (q * (q * q))) (34992 * 25)]
  have hp1_le : (dualPolyTotal 1).eval q ≤ -(C * (200 * q)) := by
    have hadd := congrArg (fun p => p.eval q) dualPoly1_exact
    rw [Poly5.eval_add] at hadd
    have hle : (match dualShiftCoefs 1 with | (d0, d1, d2, d3, d4) => shiftedPoly d0 d1 d2 d3 d4).eval q ≤ 0 :=
      shiftedPoly_nonpos hq9 dualShiftCoefs_1_nonpos.1 dualShiftCoefs_1_nonpos.2.1
        dualShiftCoefs_1_nonpos.2.2.1 dualShiftCoefs_1_nonpos.2.2.2.1 dualShiftCoefs_1_nonpos.2.2.2.2
    rw [← hadd] at hle
    have hterm : (⟨0, 0, 0, 0, 0, 34992 * 5000⟩ : Poly5).eval q = C * (200 * q) := by
      simp only [Poly5.eval, Int.zero_add, C]
      have h1 : (34992 * 5000 : Int) = (34992 * 25) * 200 := by decide
      rw [h1, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_assoc (34992 * 25) (q * (q * (q * q))),
          Int.mul_comm (q * (q * (q * q))) (200 * q)]
      have h2 : q * q * q * q * q = (q * (q * (q * q))) * q := by
        symm; rw [← Int.mul_assoc q q q, ← Int.mul_assoc q (q * q) q, ← Int.mul_assoc q q q]
      rw [h2, ← Int.mul_assoc, Int.mul_comm (q * (q * (q * q)) * q) (34992 * 25),
          Int.mul_assoc (34992 * 25), Int.mul_comm (200 * q) (q * (q * (q * q))),
          Int.mul_assoc (q * (q * (q * q))) q 200, Int.mul_comm q 200]
    rw [hterm] at hle
    generalize (dualPolyTotal 1).eval q = v1 at hle ⊢
    omega
  have hy1_nn : 0 ≤ y 1 := h.nonneg 1 (by decide)
  generalize hv1 : (dualPolyTotal 1).eval q = v1 at hT_nn hp1_le
  generalize hvr : sumRange 15 (fun k => y (k + 2) * (dualPolyTotal (k + 2)).eval q) = vr at hT_nn hrest_le
  have hy1_bound : y 1 * v1 ≤ -(C * (200 * q * y 1)) := by
    have hm := Int.mul_nonneg hy1_nn (by omega : 0 ≤ -(C * (200 * q)) - v1)
    rw [Int.mul_sub, Int.mul_neg] at hm
    have heq : y 1 * (C * (200 * q)) = C * (200 * q * y 1) := by
      rw [Int.mul_comm (y 1) (C * (200 * q)), Int.mul_assoc C (200 * q) (y 1)]
    rw [heq] at hm; omega
  rw [hp0, h.norm_0] at hT_nn
  have hmain_C : 0 ≤ C * ((47 * q + 99) * (D : Int) - 200 * q * y 1) := by
    have heq : (D : Int) * (C * (47 * q + 99)) = C * ((47 * q + 99) * (D : Int)) := by
      rw [Int.mul_comm (D : Int) (C * (47 * q + 99)), Int.mul_assoc C (47 * q + 99) (D : Int)]
    rw [Int.mul_sub, ← heq]; omega
  have hmain : 200 * q * y 1 ≤ (47 * q + 99) * (D : Int) := by
    have := mul_nonneg_cancel_left hC_pos hmain_C; omega
  refine ⟨hmain, ?_⟩
  have h58 : 47 * q + 99 ≤ 58 * q := by omega
  have hD_nn : (0 : Int) ≤ (D : Int) := by omega
  have h58D : (47 * q + 99) * (D : Int) ≤ (58 * q) * (D : Int) := by
    have := Int.mul_nonneg (by omega : 0 ≤ 58 * q - (47 * q + 99)) hD_nn
    rw [Int.sub_mul] at this; omega
  have h2q : 0 ≤ (2 * q) * (29 * (D : Int) - 100 * y 1) := by
    rw [Int.mul_sub]
    have e1 : 2 * q * (29 * (D : Int)) = 58 * q * (D : Int) := by
      rw [← Int.mul_assoc, Int.mul_assoc 2 q 29, Int.mul_comm q 29, ← Int.mul_assoc]; rfl
    have e2 : 2 * q * (100 * y 1) = 200 * q * y 1 := by
      rw [← Int.mul_assoc, Int.mul_assoc 2 q 100, Int.mul_comm q 100, ← Int.mul_assoc]; rfl
    rw [e1, e2]; omega
  have := mul_nonneg_cancel_left (Int.mul_pos (by decide : (0 : Int) < 2) hq_pos) h2q
  omega

/-- **HEADLINE LINK 2B — UNCONDITIONAL ALL-`n >= 4` STRICT SEPARATION FROM ORDER-2 LOCALIZING LASSERRE:**
    Every Shear-Fourier Degree-6 feasible moment vector `y` on `H_3(F_3^n)` (`n >= 4`) satisfies
    `300 * y 1 + 13 * D <= 100 * D` (density `<= 29/100 < 1/3` with strict gap `>= 13/300`),
    strictly separating Degree-6 SoS below the Order-2 localizing barrier `L_2^{loc+}(H_3(F_3^n)) >= 3^{n-1}`. -/
theorem lasserre3_strict_separation_from_L2_all_n_ge_4 {n D : Nat} {y : Nat → Int}
    (h : ShearFourierFeasible n D y) :
    300 * y 1 + 13 * (D : Int) ≤ 100 * (D : Int) := by
  have h29 := (lasserre3_capset_upper_all_n_ge_4 h).2
  omega

/-! ## Section 6. Direct Link 1 x Link 2 Compatibility (`muCap3` is `ShearFourierFeasible` at `n = 4`) -/

/-- Exact orbit map from Link 1 (`Lasserre3CapSetCert.muByOrbit`) into Link 2's Shear-Fourier
    orbit indexing (`6 <-> 7` and `14 <-> 15` swap matching `rk3_1q`/`rk3_0q` and `w6_z0`/`w6_nz`). -/
def muCap3OrbitSF (t : Nat) : Int :=
  match t with
  | 6 => muByOrbit 7
  | 7 => muByOrbit 6
  | 14 => muByOrbit 15
  | 15 => muByOrbit 14
  | k => muByOrbit k

private def S3_n4_mu_sc : Nat → Int | 0 => 1 | 1 => 6 | 2 => 64 | _ => 1
private def S3_n4_mu_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 387420489000 | 1 => 387420489000 | 2 => 348128602056 | _ => 0
  | 1 => match j with | 0 => 387420489000 | 1 => 420342491313 | 2 => 396864023040 | _ => 0
  | 2 => match j with | 0 => 348128602056 | 1 => 396864023040 | 2 => 393217165312 | _ => 0
  | _ => 0
private def S3_n4_mu_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 621570 | 1 => 623293 | 2 => 560080 | _ => 0
  | 1 => match j with | 1 => 175432 | 2 => 272300 | _ => 0
  | 2 => match j with | 2 => 65649 | _ => 0
  | _ => 0
private def S3_n4_mu_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 1071224100 | 1 => 258990 | 2 => -323544 | _ => 0
  | 1 => match j with | 0 => 258990 | 1 => 1071940840 | 2 => -54000 | _ => 0
  | 2 => match j with | 0 => -323544 | 1 => -54000 | 2 => 1070477711 | _ => 0
  | _ => 0
private def M6_n4_mu_sc : Nat → Int | 0 => 1 | 1 => 6 | 2 => 4 | 3 => 6 | 4 => 4 | 5 => 5 | 6 => 2 | 7 => 10 | 8 => 7 | 9 => 10 | 10 => 7 | 11 => 9 | _ => 1
private def M6_n4_mu_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 2534589630 | 1 => 2430620784 | 2 => 1648596564 | 3 => -1271818584 | 4 => -1671493968 | 5 => -1044683730 | 7 => 62786880 | 8 => 988394967 | 9 => -1994123880 | 10 => -948324510 | 11 => 1880430714 | _ => 0
  | 1 => match j with | 0 => 2430620784 | 1 => 2750776416 | 2 => 1578310272 | 3 => -1334200464 | 4 => -1646280288 | 5 => -874041840 | 6 => -75344256 | 8 => 899407152 | 9 => -1908049680 | 10 => -935790408 | 11 => 1815688224 | _ => 0
  | 2 => match j with | 0 => 1648596564 | 1 => 1578310272 | 2 => 2206930752 | 3 => -1646280288 | 4 => -1530779040 | 5 => -184534740 | 6 => -1129594248 | 7 => -856578240 | 9 => -891228960 | 10 => 166023648 | 11 => 1644673572 | _ => 0
  | 3 => match j with | 0 => -1271818584 | 1 => -1334200464 | 2 => -1646280288 | 3 => 2750776416 | 4 => 1578310272 | 5 => -874041840 | 6 => 2392948656 | 7 => 1908049680 | 8 => 935790408 | 10 => -899407152 | 11 => -1815688224 | _ => 0
  | 4 => match j with | 0 => -1671493968 | 1 => -1646280288 | 2 => -1530779040 | 3 => 1578310272 | 4 => 2206930752 | 5 => -184534740 | 6 => 1083799440 | 7 => 891228960 | 8 => -166023648 | 9 => 856578240 | 11 => -1644673572 | _ => 0
  | 5 => match j with | 0 => -1044683730 | 1 => -874041840 | 2 => -184534740 | 3 => -874041840 | 4 => -184534740 | 5 => 2214688050 | 6 => -2089367460 | 7 => -1681192800 | 8 => -1598988195 | 9 => 1681192800 | 10 => 1598988195 | _ => 0
  | 6 => match j with | 1 => -75344256 | 2 => -1129594248 | 3 => 2392948656 | 4 => 1083799440 | 5 => -2089367460 | 6 => 3379452840 | 7 => 2700689760 | 8 => 1923362658 | 9 => -1413131760 | 10 => -1950076296 | 11 => -1253620476 | _ => 0
  | 7 => match j with | 0 => 62786880 | 2 => -856578240 | 3 => 1908049680 | 4 => 891228960 | 5 => -1681192800 | 6 => 2700689760 | 7 => 2547015200 | 8 => 1534468320 | 9 => -1235370800 | 10 => -1600550280 | 11 => -874041840 | _ => 0
  | 8 => match j with | 0 => 988394967 | 1 => 899407152 | 3 => 935790408 | 4 => -166023648 | 5 => -1598988195 | 6 => 1923362658 | 7 => 1534468320 | 8 => 2252908476 | 9 => -1600550280 | 10 => -1562670270 | 11 => -193761477 | _ => 0
  | 9 => match j with | 0 => -1994123880 | 1 => -1908049680 | 2 => -891228960 | 4 => 856578240 | 5 => 1681192800 | 6 => -1413131760 | 7 => -1235370800 | 8 => -1600550280 | 9 => 2547015200 | 10 => 1534468320 | 11 => -874041840 | _ => 0
  | 10 => match j with | 0 => -948324510 | 1 => -935790408 | 2 => 166023648 | 3 => -899407152 | 5 => 1598988195 | 6 => -1950076296 | 7 => -1600550280 | 8 => -1562670270 | 9 => 1534468320 | 10 => 2252908476 | 11 => -193761477 | _ => 0
  | 11 => match j with | 0 => 1880430714 | 1 => 1815688224 | 2 => 1644673572 | 3 => -1815688224 | 4 => -1644673572 | 6 => -1253620476 | 7 => -874041840 | 8 => -193761477 | 9 => -874041840 | 10 => -193761477 | 11 => 2391863094 | _ => 0
  | _ => 0
private def M6_n4_mu_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 49917 | 1 => 48693 | 2 => 33026 | 3 => -25478 | 4 => -33485 | 5 => -20928 | 7 => 1258 | 8 => 19801 | 9 => -39948 | 10 => -18998 | 11 => 37671 | _ => 0
  | 1 => match j with | 1 => 18356 | 2 => -1626 | 3 => -5098 | 4 => -860 | 5 => 7900 | 6 => -4105 | 7 => -3337 | 8 => -3527 | 9 => 2024 | 10 => -585 | 11 => -1014 | _ => 0
  | 2 => match j with | 2 => 32721 | 3 => -24849 | 4 => -13027 | 5 => 15876 | 6 => -34725 | 7 => -27613 | 8 => -20160 | 9 => 13185 | 10 => 24220 | 11 => 12190 | _ => 0
  | 3 => match j with | 3 => 37621 | 4 => 10554 | 5 => -25849 | 6 => 40114 | 7 => 32879 | 8 => 24490 | 9 => -18072 | 10 => -20855 | 11 => -14836 | _ => 0
  | 4 => match j with | 4 => 27586 | 5 => -14460 | 6 => 7414 | 7 => 8111 | 8 => -984 | 9 => -4236 | 10 => -3662 | 11 => -2492 | _ => 0
  | 5 => match j with | 5 => 23283 | 6 => -15526 | 7 => -9575 | 8 => -9356 | 9 => 3926 | 10 => 9855 | 11 => 7874 | _ => 0
  | 6 => match j with | 6 => 14447 | 7 => 13872 | 8 => 6122 | 9 => -8975 | 10 => -6554 | 11 => -6825 | _ => 0
  | 7 => match j with | 7 => 17264 | 8 => -1774 | 9 => -1370 | 10 => -530 | 11 => 5206 | _ => 0
  | 8 => match j with | 8 => 25889 | 9 => -345 | 10 => -2386 | 11 => -8186 | _ => 0
  | 9 => match j with | 9 => 16966 | 10 => -2009 | 11 => 6227 | _ => 0
  | 10 => match j with | 10 => 25764 | 11 => -8502 | _ => 0
  | 11 => match j with | 11 => 15499 | _ => 0
  | _ => 0
private def M6_n4_mu_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 42882741 | 1 => 12303 | 2 => 37722 | 3 => -33258 | 4 => -23223 | 5 => -20754 | 7 => -8706 | 8 => -11550 | 9 => -39564 | 10 => -1344 | 11 => 7407 | _ => 0
  | 1 => match j with | 0 => 12303 | 1 => 42825431 | 2 => 22110 | 3 => -21322 | 4 => -9023 | 5 => -7136 | 6 => 7124 | 7 => -1822 | 8 => -21329 | 9 => -14260 | 10 => 17466 | 11 => -12795 | _ => 0
  | 2 => match j with | 0 => 37722 | 1 => 22110 | 2 => 42906359 | 3 => -49079 | 4 => -45323 | 5 => 192 | 6 => -32253 | 7 => -25937 | 8 => -27368 | 9 => -41673 | 10 => -2234 | 11 => 33372 | _ => 0
  | 3 => match j with | 0 => -33258 | 1 => -21322 | 2 => -49079 | 3 => 42845886 | 4 => 35205 | 5 => -3271 | 6 => 11047 | 7 => -7318 | 8 => 5510 | 9 => 43985 | 10 => 8209 | 11 => -21392 | _ => 0
  | 4 => match j with | 0 => -23223 | 1 => -9023 | 2 => -45323 | 3 => 35205 | 4 => 42868886 | 5 => 5738 | 6 => 20805 | 7 => 13707 | 8 => 32461 | 9 => 7279 | 10 => -13588 | 11 => -9591 | _ => 0
  | 5 => match j with | 0 => -20754 | 1 => -7136 | 2 => 192 | 3 => -3271 | 4 => 5738 | 5 => 42889000 | 6 => -38776 | 7 => -10032 | 8 => -20289 | 9 => 41650 | 10 => 15451 | 11 => 422 | _ => 0
  | 6 => match j with | 1 => 7124 | 2 => -32253 | 3 => 11047 | 4 => 20805 | 5 => -38776 | 6 => 42903313 | 7 => 16556 | 8 => 26049 | 9 => -11302 | 10 => -16315 | 11 => -25705 | _ => 0
  | 7 => match j with | 0 => -8706 | 1 => -1822 | 2 => -25937 | 3 => -7318 | 4 => 13707 | 5 => -10032 | 6 => 16556 | 7 => 42843631 | 8 => 3749 | 9 => 7091 | 10 => 6579 | 11 => -14184 | _ => 0
  | 8 => match j with | 0 => -11550 | 1 => -21329 | 2 => -27368 | 3 => 5510 | 4 => 32461 | 5 => -20289 | 6 => 26049 | 7 => 3749 | 8 => 42834173 | 9 => 1303 | 10 => 14477 | 11 => -14822 | _ => 0
  | 9 => match j with | 0 => -39564 | 1 => -14260 | 2 => -41673 | 3 => 43985 | 4 => 7279 | 5 => 41650 | 6 => -11302 | 7 => 7091 | 8 => 1303 | 9 => 42885633 | 10 => -1692 | 11 => -12781 | _ => 0
  | 10 => match j with | 0 => -1344 | 1 => 17466 | 2 => -2234 | 3 => 8209 | 4 => -13588 | 5 => 15451 | 6 => -16315 | 7 => 6579 | 8 => 14477 | 9 => -1692 | 10 => 42822964 | 11 => 342 | _ => 0
  | 11 => match j with | 0 => 7407 | 1 => -12795 | 2 => 33372 | 3 => -21392 | 4 => -9591 | 5 => 422 | 6 => -25705 | 7 => -14184 | 8 => -14822 | 9 => -12781 | 10 => 342 | 11 => 42845530 | _ => 0
  | _ => 0
private def M2_mu_sc : Nat → Int | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | _ => 1
private def M2_mu_Ms (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 2229198 | 1 => -607425 | 3 => -129486 | _ => 0
  | 1 => match j with | 0 => -607425 | 1 => 2229198 | 2 => 129486 | _ => 0
  | 2 => match j with | 1 => 129486 | 2 => 2972264 | 3 => -809900 | _ => 0
  | 3 => match j with | 0 => -129486 | 2 => -809900 | 3 => 2972264 | _ => 0
  | _ => 0
private def M2_mu_U (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 1193 | 1 => -509 | 3 => -109 | _ => 0
  | 1 => match j with | 1 => 1078 | 2 => 120 | 3 => -51 | _ => 0
  | 2 => match j with | 2 => 1467 | 3 => -548 | _ => 0
  | 3 => match j with | 3 => 1360 | _ => 0
  | _ => 0
private def M2_mu_Del (i j : Nat) : Int :=
  match i with
  | 0 => match j with | 0 => 805949 | 1 => -188 | 3 => 551 | _ => 0
  | 1 => match j with | 0 => -188 | 1 => 808033 | 2 => 126 | 3 => -503 | _ => 0
  | 2 => match j with | 1 => 126 | 2 => 805775 | 3 => 136 | _ => 0
  | 3 => match j with | 0 => 551 | 1 => -503 | 2 => 136 | 3 => 807878 | _ => 0
  | _ => 0

private theorem chk_S3_n4_mu :
    verifyCholeskyDD 3 7680 1 S3_n4_mu_sc
      (S3_int 9 muCap3OrbitSF) S3_n4_mu_Ms S3_n4_mu_U S3_n4_mu_Del = true := by decide

private theorem chk_M6_n4_mu :
    verifyCholeskyDD 12 72 1 M6_n4_mu_sc
      (M6_int 9 muCap3OrbitSF) M6_n4_mu_Ms M6_n4_mu_U M6_n4_mu_Del = true := by decide

private theorem chk_M2_mu :
    verifyCholeskyDD 4 12 1 M2_mu_sc
      (M2_int muCap3OrbitSF) M2_mu_Ms M2_mu_U M2_mu_Del = true := by decide

/-- **HEADLINE LINK 2C — DIRECT NON-VACUITY & LINK 1 x LINK 2 COMPATIBILITY:**
    Link 1's `p = 1/6` moment vector `muCap3` (`D_cap3 = 1,399,680,000`) is strictly interior
    `ShearFourierFeasible 4 D_cap3`. This links the two predicates (`FeasibleL3PlusF3` and
    `ShearFourierFeasible`) only at `n = 4`; nestedness for `n >= 5` is not formalized,
    so the lower point `muCap3` (`>= 3^n / 6`, for `FeasibleL3PlusF3`) and the upper
    `47/200 + 99/(200 * 3^(n-2))` (for `ShearFourierFeasible`, `n >= 4`) are values of
    two different Degree-6 relaxations, not two sides of one sandwich. -/
theorem link1_muCap3_shearFourier_feasible_n4 :
    ShearFourierFeasible 4 D_cap3 muCap3OrbitSF ∧
    6 * muCap3OrbitSF 1 = (D_cap3 : Int) := by
  refine ⟨⟨by decide, by decide, rfl, fun t _ => ?_, ?_, ?_, ?_⟩, by decide⟩
  · unfold muCap3OrbitSF
    split <;> exact muByOrbit_nonneg _
  · intro v; exact quadFn_nonneg_of_cholesky_dd chk_S3_n4_mu v
  · intro v; exact quadFn_nonneg_of_cholesky_dd chk_M6_n4_mu v
  · intro v; exact quadFn_nonneg_of_cholesky_dd chk_M2_mu v

end Lasserre3CapSetUpper
