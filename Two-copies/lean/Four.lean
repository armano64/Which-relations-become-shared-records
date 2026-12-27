import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
A four-point Fourier argument for two simultaneous observers.
The hypotheses on vectors are precisely those used by the proof,
irrespective of the dimension of the underlying real Hilbert space.
-/
noncomputable section
namespace Emergence.TwoBit
open Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1500000
abbrev Q := Fin 4
abbrev M := Q → Q → ℝ
abbrev K := Q → M
abbrev V (H : Type) := Q → Q → H

def add : Q → Q → Q := ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]]

def sz : Q → Q → ℤ := ![![1,1,1,1],![1,-1,1,-1],![1,1,-1,-1],![1,-1,-1,1]]

def sign (a b : Q) : ℝ := sz a b

lemma pair_integer : ∀ a b d : Q,
    (sz 0 d * (sz 0 a * sz 0 b) + sz 1 d * (sz 1 a * sz 1 b) +
     sz 2 d * (sz 2 a * sz 2 b) + sz 3 d * (sz 3 a * sz 3 b)) =
    if d = add a b then 4 else 0 := by decide

lemma zero_integer : ∀ s : Q, s ≠ 0 →
    sz s 0 + sz s 1 + sz s 2 + sz s 3 = 0 := by decide

lemma pair (a b d : Q) :
    (∑ s, sign s d * (sign s a * sign s b)) =
    if d = add a b then 4 else 0 := by
  have hp := congrArg (fun z : ℤ => (z : ℝ)) (pair_integer a b d)
  simpa [Fin.sum_univ_four, sign, apply_ite] using hp

lemma add_comm' (a b : Q) : add a b = add b a := by
  fin_cases a <;> fin_cases b <;> rfl

lemma add_zero' (a b : Q) : add a b = 0 ↔ a = b := by
  revert a b
  decide

def spec (k : K) (s : Q) : M := fun i j => ∑ d, sign s d * k d i j

lemma invert (k : K) (i j a b : Q) :
    (∑ s, spec k s i j * (sign s a * sign s b)) = 4 * k (add a b) i j := by
  simp only [spec, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ d, (∑ s, sign s d * (sign s a * sign s b)) * k d i j := by
      simp only [sum_mul]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = _ := by simp [pair, ite_mul]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def qf (m : M) (x : Q → H) : ℝ := ∑ i, ∑ j, m i j * ⟪x i,x j⟫_ℝ
def bil (k : K) (a b : V H) : ℝ :=
  ∑ i, ∑ j, ∑ u, ∑ v, k (add u v) i j * ⟪a u i,b v j⟫_ℝ
def coeff (a : V H) (s i : Q) : H := ∑ u, sign s u • a u i

lemma qf_add (m n : M) (x : Q → H) :
    qf (fun i j => m i j + n i j) x = qf m x + qf n x := by
  simp only [qf, add_mul, sum_add_distrib]

lemma outer_nonneg (v : Q → ℝ) (w : ℝ) (x : Q → H) (hw : 0 ≤ w) :
    0 ≤ qf (fun i j => w * v i * v j) x := by
  have h : qf (fun i j => w * v i * v j) x = w * ‖∑ i, v i • x i‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner]
    simp only [qf, inner_sum, real_inner_smul_left, real_inner_smul_right,
      mul_sum, mul_assoc, mul_left_comm, mul_comm]
  rw [h]
  positivity

def reduced (m : M) : M := fun i j => m i j - m i 0 - m 0 j + m 0 0

lemma zero_sum (m : M) (x : Q → H) (hx : ∑ i, x i = 0) :
    qf (reduced m) x = qf m x := by
  have hleft (w : Q → ℝ) : (∑ i, ∑ j, w i * ⟪x i,x j⟫_ℝ) = 0 := by
    simp only [← mul_sum, ← inner_sum, hx, inner_zero_right, mul_zero, sum_const_zero]
  have hright (w : Q → ℝ) : (∑ i, ∑ j, w j * ⟪x i,x j⟫_ℝ) = 0 := by
    rw [sum_comm]
    simp only [← mul_sum, ← sum_inner, hx, inner_zero_left, mul_zero, sum_const_zero]
  simp only [qf, reduced, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  rw [hleft (fun i => m i 0), hright (fun j => m 0 j), hleft (fun _ => m 0 0)]
  ring

theorem parseval (k : K) (a : V H) :
    (∑ s, qf (spec k s) (coeff a s)) = 4 * bil k a a := by
  unfold qf bil
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [coeff, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
    mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [← mul_assoc, ← sum_mul]
  rw [show (∑ x, spec k x i j * sign x v * sign x u) = 4 * k (add v u) i j by
    simp only [mul_assoc]; exact invert k i j v u, add_comm' v u]

lemma coeff_sum (a : V H) (ψ : H) (ha : ∀ u, ∑ i, a u i = ψ) (s : Q) :
    (∑ i, coeff a s i) = (∑ u, sign s u) • ψ := by
  unfold coeff
  rw [sum_comm, sum_smul]
  simp only [← smul_sum,ha]

lemma coeff_nonzero (a : V H) (ψ : H) (ha : ∀ u, ∑ i, a u i = ψ)
    (s : Q) (hs : s ≠ 0) : (∑ i, coeff a s i) = 0 := by
  rw [coeff_sum a ψ ha]
  have hn : (∑ u, sign s u) = 0 := by
    simpa [sign, Fin.sum_univ_four] using congrArg (fun z : ℤ => (z : ℝ)) (zero_integer s hs)
  rw [hn, zero_smul]

lemma bil_symm (k : K) (hk : ∀ d i j, k d i j = k d j i) (a b : V H) :
    bil k a b = bil k b a := by
  unfold bil
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [add_comm' v u, hk _ j i, real_inner_comm]

def block (m : M) : K := fun d => if d = 0 then m else (fun _ _ => 0)

lemma block_sum (m : M) (a : V H) :
    bil (block m) a a = ∑ u, qf m (a u) := by
  unfold bil qf block
  simp only [add_zero', ite_apply, ite_mul, zero_mul, Fintype.sum_ite_eq]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

lemma row_sum (m : M) (v : ℝ) (hm : ∀ i, m i i = v)
    (ψ : H) (x : Q → H) (hx : ∑ i, x i = ψ) (hp : ⟪ψ,ψ⟫_ℝ = 1)
    (ho : ∀ i j, i ≠ j → ⟪x i,x j⟫_ℝ = 0) : qf m x = v := by
  rw [← mul_one v, ← hp, ← hx, sum_inner]
  simp only [qf, inner_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : i = j
  · simp [e,hm]
  · simp [ho i j e]


lemma expand_add (k : K) (a b : V H) :
    bil k (a+b) (a+b) =
      bil k a a + bil k b a + (bil k a b + bil k b b) := by
  simp only [bil, Pi.add_apply, inner_add_left, inner_add_right, mul_add,
    sum_add_distrib]

lemma expand_sub (k : K) (a b : V H) :
    bil k (a-b) (a-b) =
      bil k a a - bil k b a - (bil k a b - bil k b b) := by
  simp only [bil, Pi.sub_apply, inner_sub_left, inner_sub_right, mul_sub,
    sum_sub_distrib]

lemma expand_sum (k l : K) (a : V H) :
    bil (k+l) a a = bil k a a + bil l a a := by
  simp only [bil, Pi.add_apply, add_mul, sum_add_distrib]

lemma expand_diff (k l : K) (a : V H) :
    bil (k-l) a a = bil k a a - bil l a a := by
  simp only [bil, Pi.sub_apply, sub_mul, sum_sub_distrib]

/-- A normalized, orthogonal measurement array on each of four questions. -/
structure ArrayLaw (a : V H) (ψ : H) : Prop where
  unit : ⟪ψ,ψ⟫_ℝ = 1
  total : ∀ u, ∑ i, a u i = ψ
  orth : ∀ u i j, i ≠ j → ⟪a u i,a u j⟫_ℝ = 0

lemma total_cost (m : M) (d : ℝ) (h : ∀ i, m i i = d)
    (ψ : H) (a : V H) (ha : ArrayLaw a ψ) :
    bil (block m) a a = 4*d := by
  rw [block_sum]
  have hr (u : Q) := row_sum m d h ψ (a u) (ha.total u) ha.unit (ha.orth u)
  simp [hr, Q]

lemma transform_block (m : M) (s : Q) : spec (block m) s = m := by
  ext i j
  have hu : sign s 0 = 1 := by
    have hu : ∀ t : Q, sz t 0 = 1 := by decide
    simp [sign, hu]
  simp [spec, block, Fin.sum_univ_four, hu]

lemma spec_add (m : M) (k : K) (s : Q) :
    spec (block m + k) s = m + spec k s := by
  conv_rhs => lhs; rw [← transform_block m s]
  ext i j
  simp only [spec, Pi.add_apply, mul_add, sum_add_distrib]

lemma spec_sub (m : M) (k : K) (s : Q) :
    spec (block m - k) s = m - spec k s := by
  conv_rhs => lhs; rw [← transform_block m s]
  ext i j
  simp only [spec, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- The Fourier criterion for the upper bound requires one full block
and seven blocks on the zero-sum subspace. -/
theorem joint_upper (k : K) (m : M) (d : ℝ)
    (hm : ∀ i, m i i = d) (hk : ∀ v i j, k v i j = k v j i)
    (ψ : H) (a b : V H) (ha : ArrayLaw a ψ) (hb : ArrayLaw b ψ)
    (hneg : ∀ s, ∀ x : Q → H, (s ≠ 0 → ∑ i, x i = 0) → 0 ≤ qf (m - spec k s) x)
    (hpos : ∀ s, ∀ x : Q → H, (∑ i, x i = 0) → 0 ≤ qf (m + spec k s) x) :
    bil k a b ≤ 4*d := by
  have lhs : 0 ≤ 4 * bil (block m-k) (a+b) (a+b) := by
    rw [← parseval]
    apply sum_nonneg
    intro s _
    rw [spec_sub]
    apply hneg
    apply coeff_nonzero (a+b) (ψ+ψ)
    intro u
    simp only [Pi.add_apply, sum_add_distrib, ha.total, hb.total]
  have rhs : 0 ≤ 4 * bil (block m+k) (a-b) (a-b) := by
    rw [← parseval]
    apply sum_nonneg
    intro s _
    rw [spec_add]
    apply hpos
    rw [coeff_sum (a-b) (0:H), smul_zero]
    intro u
    simp only [Pi.sub_apply, sum_sub_distrib, ha.total, hb.total, sub_self]
  rw [expand_diff, expand_add, expand_add, bil_symm k hk b a,
      total_cost m d hm ψ a ha, total_cost m d hm ψ b hb] at lhs
  rw [expand_sum, expand_sub, expand_sub, bil_symm k hk b a,
      total_cost m d hm ψ a ha, total_cost m d hm ψ b hb] at rhs
  linarith

lemma monotone_score (k k' : K) (h : ∀ d i j, k d i j ≤ k' d i j) (a b : V H)
    (hc : ∀ u v i j, 0 ≤ ⟪a u i,b v j⟫_ℝ) : bil k a b ≤ bil k' a b := by
  unfold bil
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  exact mul_le_mul_of_nonneg_right (h _ _ _) (hc u v i j)


end Emergence.TwoBit
