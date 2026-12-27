import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A finite obstruction to a small memory
A moment matrix with n separated, positively weighted nodes cannot be
approximated arbitrarily closely by a matrix factored through k < n
states. The bound is independent of any additional nonnegative atoms.
The argument below uses the sum of absolute entries of an inverse
Vandermonde matrix so it does not need singular-value estimates.
-/
noncomputable section
namespace Emergence.Hankel

open Matrix Finset
variable {n k : ℕ} {ι : Type} [Fintype ι]

def moments (n : ℕ) (z w : ι → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ t, w t * z t ^ (i.val + j.val)

def size (v : Fin n → ℝ) : ℝ := ∑ i, |v i|

/-- A strictly positive bound on the norm of the inverse used below. -/
def budget (z : Fin n → ℝ) : ℝ :=
  1 + ∑ i, ∑ j, |(vandermonde z)⁻¹ i j|

lemma budget_pos (z : Fin n → ℝ) : 0 < budget z := by
  unfold budget
  positivity

lemma squared (z w : ι → ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (moments n z w *ᵥ v) =
      ∑ t, w t * (∑ i, z t ^ i.val * v i) ^ 2 := by
  simp only [moments, Matrix.mulVec, dotProduct, Matrix.of_apply,
    pow_add, Finset.sum_mul, Finset.mul_sum, pow_two]
  calc
    _ = ∑ i, ∑ t, ∑ j, v i * (w t * (z t ^ i.val * z t ^ j.val) * v j) := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

lemma restrict_nodes (z w : ι → ℝ) (hw : ∀ t, 0 ≤ w t)
    (a : Fin n → ι) (hinj : Function.Injective (z ∘ a))
    (b : ℝ) (hb : ∀ i, b ≤ w (a i)) (v : Fin n → ℝ) :
    b * (∑ i, (vandermonde (z ∘ a) *ᵥ v) i ^ 2) ≤
       v ⬝ᵥ (moments n z w *ᵥ v) := by
  classical
  let F : ι → ℝ := fun t => w t * (∑ i, z t ^ i.val * v i)^2
  have ha : Function.Injective a := fun _ _ h => hinj (congrArg z h)
  rw [squared, mul_sum]
  calc
    _ ≤ ∑ i, F (a i) := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)
    _ = ∑ t ∈ univ.image a, F t :=
      (sum_image (f := F) (fun _ _ _ _ h => ha h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ =>
      mul_nonneg (hw t) (sq_nonneg _)

lemma inverse_bound (z : Fin n → ℝ) (hinj : Function.Injective z)
    (v : Fin n → ℝ) :
    size v ^ 2 ≤ budget z ^ 2 * (∑ i, (vandermonde z *ᵥ v) i ^ 2) := by
  let V := vandermonde z
  let y := V *ᵥ v
  let q := ∑ i, y i ^ 2
  have hq : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
  have hv : IsUnit V.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
  have hinv : V⁻¹ *ᵥ y = v := by
    unfold y
    rw [mulVec_mulVec, nonsing_inv_mul V hv, Matrix.one_mulVec]
  have hy (j : Fin n) : |y j| ≤ Real.sqrt q := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  have hh : size v ≤ budget z * Real.sqrt q := by
    calc
      size v = ∑ i, |(V⁻¹ *ᵥ y) i| := by rw [hinv]; rfl
      _ ≤ ∑ i, ∑ j, |V⁻¹ i j| * Real.sqrt q := by
        apply sum_le_sum
        intro i _
        change |∑ j, V⁻¹ i j * y j| ≤ _
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
      _ ≤ _ := by
        unfold budget
        rw [add_mul, one_mul, sum_mul]
        simp only [sum_mul]
        exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  calc
    _ ≤ (budget z * Real.sqrt q) ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hh 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hq]

lemma entry_error (A B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (e : ℝ) (herr : ∀ i j, |A i j - B i j| ≤ e) (hv : B *ᵥ v = 0) :
    v ⬝ᵥ (A *ᵥ v) ≤ e * size v ^ 2 := by
  have ha : (A-B) *ᵥ v = A *ᵥ v := by rw [sub_mulVec, hv, sub_zero]
  rw [← ha]
  unfold size
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, pow_two,
    Finset.sum_mul, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul]
  calc
    _ ≤ |v i| * (e * |v j|) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (herr i j) (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by ring

/-- The two rectangular matrices can be past and future factors of any
joint law with k separating states. The factors need not be stochastic. -/
theorem separation (hkn : k < n) (z w : ι → ℝ) (hw : ∀ t, 0 ≤ w t)
    (a : Fin n → ι) (hinj : Function.Injective (z ∘ a))
    (b : ℝ) (hb : 0 < b) (hlow : ∀ i, b ≤ w (a i))
    (L : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin n) ℝ)
    (e : ℝ)
    (herr : ∀ i j, |moments n z w i j - (L*R) i j| ≤ e) :
    b / budget (z ∘ a) ^ 2 ≤ e := by
  have hdet : (L*R).det = 0 := by
    by_contra h
    have unit := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
    have bad := (rank_mul_le_left L R).trans L.rank_le_card_width
    rw [rank_of_isUnit _ unit, Fintype.card_fin, Fintype.card_fin] at bad
    exact (not_le.mpr hkn) bad
  obtain ⟨v, hnz, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hs : 0 < size v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hnz
    exact lt_of_lt_of_le (abs_pos.mpr hi) (single_le_sum
      (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (mem_univ i))
  have key := (restrict_nodes z w hw a hinj b hlow v).trans
    (entry_error _ _ v e herr hv)
  have h := inverse_bound (z ∘ a) hinj v
  have p := sq_pos_of_pos (budget_pos (z ∘ a))
  apply (div_le_iff₀ p).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
  calc
    _ ≤ b * (budget (z ∘ a) ^ 2 * ∑ i, (vandermonde (z ∘ a) *ᵥ v) i ^ 2) :=
      mul_le_mul_of_nonneg_left h hb.le
    _ ≤ _ := by
      have hx := mul_le_mul_of_nonneg_left key p.le
      linear_combination hx

/-- A bound uniform in the maximum degree m. The selected n degrees
lie below D, with spectral mass at least c at each. Thus the same
strictly positive tolerance works even as the system size grows. -/
theorem uniform_memory (hkn : k < n) (D : ℕ) (ω c : ℝ)
    (hω : 0 < ω) (h1 : ω < 1) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (m : ℕ) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) →
      ∀ (a : Fin n → Fin m), Function.Injective a →
        (∀ i, (a i).val < D) → (∀ i, c ≤ w (a i)) →
      ∀ (L : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin n) ℝ)
        (e : ℝ),
        (∀ i j, |(∑ t, w t * ω ^ (t.val * (i.val + j.val + 1))) -
          (L * R) i j| ≤ e) → δ ≤ e := by
  classical
  let f (a : Fin n → Fin D) := budget (fun i => ω ^ (a i).val) ^ 2
  obtain ⟨u, hu⟩ := (Set.finite_range f).bddAbove
  let M := max 1 u
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb : 0 < c * ω ^ D := mul_pos hc (pow_pos hω _)
  refine ⟨c * ω ^ D / M, div_pos hb hM, ?_⟩
  intro m w hw a ha hd hmass L R e herr
  let z : Fin m → ℝ := fun t => ω ^ t.val
  let w' : Fin m → ℝ := fun t => w t * z t
  have hpos (t : Fin m) : 0 ≤ w' t := mul_nonneg (hw t) (pow_pos hω _).le
  have hinj : Function.Injective (z ∘ a) := by
    intro i j h
    exact ha (Fin.ext ((pow_right_strictAnti₀ hω h1).injective h))
  have hn (i : Fin n) : c * ω ^ D ≤ w' (a i) :=
    mul_le_mul (hmass i) ((pow_right_strictAnti₀ hω h1) (hd i)).le
      (pow_pos hω _).le (hw _)
  let a' : Fin n → Fin D := fun i => ⟨(a i).val,hd i⟩
  have hbound : budget (z ∘ a) ^ 2 ≤ M :=
    le_trans (hu (Set.mem_range_self (f := f) a')) (le_max_right _ _)
  have he (i j : Fin n) : |moments n z w' i j - (L*R) i j| ≤ e := by
    have hm : moments n z w' i j =
        ∑ t, w t * ω ^ (t.val * (i.val + j.val + 1)) := by
      simp only [moments, Matrix.of_apply, w', z]
      apply sum_congr rfl
      intro t _
      rw [pow_mul, pow_succ', mul_assoc]
    rw [hm]
    exact herr i j
  exact (div_le_div_of_nonneg_left hb.le (sq_pos_of_pos (budget_pos _)) hbound).trans
    (separation hkn z w' hpos a hinj _ hb hn L R e he)

end Emergence.Hankel
