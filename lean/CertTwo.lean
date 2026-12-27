import Four

/-!
The score cone has four integer generators. This file verifies each
certificate identity on them using kernel reduction over integers.
No numerical optimization, real-number comparison oracle or native
decision procedure is used.
-/
namespace Emergence.TwoBit
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
open Finset

abbrev ZM := Q → Q → ℤ
abbrev ZK := Q → ZM

def A : Q → ℤ := ![4,4,8,2]
def B : Q → ℤ := ![2,0,4,1]
def C : Q → ℤ := ![2,2,0,0]
def D : Q → ℤ := ![0,0,2,0]
def E : Q → ℤ := ![0,0,0,2]
def excess : Q → ℤ := ![2,0,0,0]
def cost (r : Q) : ℤ := A r + excess r

def row (r : Q) : ZM :=
  let b := B r
  let x := C r + 2*D r + excess r
  let y := A r - 2*C r + excess r
  let z := A r/2 + 2*D r + excess r
  let v := cost r
  ![![v,b,b,x],![b,v,y,z],![b,y,v,z],![x,z,z,v]]

def wt : Q → ℕ := ![0,1,1,2]

def wtPair (r : Q) : ℕ → ℤ
  | 0 => A r
  | 1 => B r
  | 2 => C r
  | 3 => D r
  | _ => E r

def reward (r : Q) : ZK := fun k i j =>
  if add i j = k then wtPair r (wt i + wt j) else 0

def bonus1 (r : Q) : ZM :=
  let h := excess r/2
  let b := B r
  let c := A r/2-C r
  let d := D r
  ![![h,0,0,d+h],![0,2*b,c,b+d],![0,c,0,0],![d+h,b+d,0,2*d+h]]

def bonus3 (r : Q) : ZM :=
  let c := C r
  ![![0,0,0,0],![0,0,0,c],![0,0,0,c],![0,c,c,2*c]]

def rev : Q → Q := ![0,2,1,3]

def bonus (r : Q) : ZK := fun k i j =>
  if k = 0 then 0 else if k = 1 then bonus1 r i j else
    if k = 2 then bonus1 r (rev i) (rev j) else bonus3 r i j

def kernelZ (r : Q) : ZK := fun k i j => reward r k i j + bonus r k i j

def dotZ (k : ZK) (s : Q) : ZM := fun i j =>
  sz s 0 * k 0 i j + sz s 1 * k 1 i j + sz s 2 * k 2 i j + sz s 3 * k 3 i j

def kill (m : ZM) : ZM := fun i j => m i j - m i 0 - m 0 j + m 0 0

def plusZ (r s : Q) := kill (fun i j => row r i j + dotZ (kernelZ r) s i j)
def minusZ (r s : Q) :=
  let t : ZM := fun i j => row r i j - dotZ (kernelZ r) s i j
  if s = 0 then t else kill t

def one : Q → ℤ := ![0,1,1,1]
def both : Q → ℤ := ![0,1,1,0]
def diff : Q → ℤ := ![0,1,-1,0]
def last : Q → ℤ := ![0,0,0,1]

def coeffM (r : Q) : Q → ℤ := ![2*C r, C r, C r, 2*C r]
def coeffN (r : Q) : Q → ℤ := ![C r+excess r,2*C r,2*C r,C r-excess r]
def coeffR (r : Q) : Q → ℤ := ![C r-excess r,C r,C r,C r+excess r]
def direction (s : Q) := if s = 0 ∨ s = 3 then diff else both

theorem diag_z : ∀ r i, row r i i = cost r := by decide
theorem reward_le : ∀ r d i j, reward r d i j ≤ kernelZ r d i j := by decide
theorem symm_z : ∀ r d i j, kernelZ r d i j = kernelZ r d j i := by decide
theorem coefs_z : ∀ r s, 0 ≤ A r ∧ 0 ≤ E r ∧ 0 ≤ coeffM r s ∧
    0 ≤ coeffN r s ∧ 0 ≤ coeffR r s := by decide

theorem minus_z : ∀ r s i j, minusZ r s i j = coeffR r s * direction s i * direction s j := by
  decide

theorem plus_z : ∀ r s i j, plusZ r s i j =
    2*A r * one i * one j + coeffM r s * both i * both j +
    coeffN r s * diff i * diff j + 2*E r * last i * last j := by
  decide

end Emergence.TwoBit
