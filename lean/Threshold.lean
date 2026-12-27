import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
Binary local simultaneous state discrimination with classical questions.
The finite proof does not need a probability measure on the set of thresholds.
In fact a single deterministic threshold suffices. The only constraints
on the joint strategy are the upper bounds by each marginal probability.
-/
noncomputable section
namespace Emergence.Threshold
open Finset

variable {X I Y : Type}

/-- Finite signed layer-cake lemma. The coefficients w may have either sign. -/
lemma layer (p w : X → ℝ) (s : Finset X) (a : ℝ) (ha : a ≤ 1)
    (h : ∀ x ∈ s, a ≤ p x ∧ p x ≤ 1) :
    ∃ t : ℝ, a ≤ t ∧ t ≤ 1 ∧
      ∑ x ∈ s, w x * (p x - a) ≤ (1-a) * ∑ x ∈ s, if t < p x then w x else 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing a
  case _ s ih =>
    by_cases he : s.Nonempty
    · obtain ⟨x,hx,hxmin⟩ := s.exists_min_image p he
      have ax := (h x hx).1
      have xu := (h x hx).2
      obtain ⟨t,ht,hu,hb⟩ := ih (s.erase x) (erase_ssubset hx) (p x) xu
        (fun y hy => ⟨hxmin y (mem_of_mem_erase hy), (h y (mem_of_mem_erase hy)).2⟩)
      have hremove (f : X → ℝ) (hf : f x = 0) : ∑ y ∈ s.erase x, f y = ∑ y ∈ s, f y := by
        simpa only [hf, add_zero] using sum_erase_add s f hx
      rw [hremove (fun y => w y * (p y - p x)) (by simp),
          hremove (fun y => if t < p y then w y else 0) (by simp [not_lt.mpr ht])] at hb
      let S := ∑ y ∈ s, w y
      let R := ∑ y ∈ s, if t < p y then w y else 0
      have bd : ∑ y ∈ s, w y * (p y - a) ≤ (p x-a)*S + (1-p x)*R := by
        apply le_trans _ (add_le_add (le_refl ((p x-a)*S)) hb)
        dsimp [S]
        rw [mul_sum, ← sum_add_distrib]
        exact le_of_eq (sum_congr rfl (fun y _ => by ring))
      by_cases hm : a = p x
      · exact ⟨t,ax.trans ht,hu,by rw [hm]; exact hb⟩
      rcases le_total S R with hr|hr
      · refine ⟨t,ax.trans ht,hu,bd.trans ?_⟩
        change _ ≤ (1-a)*R
        nlinarith [mul_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr hr)]
      · refine ⟨a,le_rfl,ha,bd.trans ?_⟩
        have hd : (∑ y ∈ s, if a < p y then w y else 0) = S :=
          sum_congr rfl (fun y hy => if_pos ((ax.lt_of_ne hm).trans_le (hxmin _ hy)))
        rw [hd]
        nlinarith [mul_nonneg (sub_nonneg.mpr xu) (sub_nonneg.mpr hr)]
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact ⟨a,le_rfl,ha,by simp⟩

/-- Deterministic local output with a common threshold. -/
def guess (p : I → Y → ℝ) (t : ℝ) (i : I) (y : Y) : Bool := decide (t < p i y)

variable [Fintype X] [Fintype I] [Nonempty I]

/-- Pointwise bound for any number of readers, arbitrary finite question
alphabets, and an arbitrary distribution on question/secret tuples.
Question types can be padded or embedded into the disjoint union Y.
Each x can carry extra private data held by the referee. -/
theorem binary (mass : X → ℝ) (secret : X → Bool) (query : X → I → Y)
    (p : I → Y → ℝ) (win : X → ℝ)
    (hw : ∀ x, 0 ≤ mass x) (hp : ∀ i y, 0 ≤ p i y ∧ p i y ≤ 1)
    (hloc : ∀ x i, win x ≤ if secret x then p i (query x i) else 1 - p i (query x i)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
       ∑ x, mass x * win x ≤
         ∑ x, if ∀ i, guess p t i (query x i) = secret x then mass x else 0 := by
  classical
  let v (x : X) (i : I) := p i (query x i)
  have extremal (x : X) :
      ∃ z : ℝ, (0 ≤ z ∧ z ≤ 1) ∧ (win x ≤ if secret x then z else 1-z) ∧
        (∀ i, if secret x then z ≤ v x i else v x i ≤ z) := by
    cases he : secret x
    · obtain ⟨j,_,hj⟩ := univ.exists_max_image (v x) univ_nonempty
      exact ⟨v x j,hp _ _,by simpa [he,v] using hloc x j,fun i => hj i (mem_univ i)⟩
    · obtain ⟨j,_,hj⟩ := univ.exists_min_image (v x) univ_nonempty
      exact ⟨v x j,hp _ _,by simpa [he,v] using hloc x j,fun i => hj i (mem_univ i)⟩
  choose z hz using extremal
  let c (x : X) : ℝ := if secret x then 0 else mass x
  let w (x : X) : ℝ := if secret x then mass x else -mass x
  obtain ⟨t,ht,hu,hb⟩ := layer z w univ 0 zero_le_one (fun x _ => (hz x).1)
  simp only [sub_zero, one_mul] at hb
  refine ⟨t,ht,hu,?_⟩
  calc
    _ ≤ ∑ x, (c x + w x * z x) := by
      apply sum_le_sum
      intro x _
      have hm := mul_le_mul_of_nonneg_left (hz x).2.1 (hw x)
      cases h : secret x <;> simp [h,c,w] at hm ⊢ <;> linarith
    _ ≤ ∑ x, (c x + if t < z x then w x else 0) := by
      rw [sum_add_distrib, sum_add_distrib]
      exact add_le_add le_rfl hb
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      have hn : 0 ≤ if ∀ i, guess p t i (query x i) = secret x then mass x else 0 :=
        by split <;> simp [hw x]
      by_cases h : t < z x
      · rw [if_pos h]
        cases he : secret x
        · simpa [he, c, w] using hn
        · have ha : ∀ i, guess p t i (query x i) = true := by
            intro i
            have ht' := (hz x).2.2 i
            rw [he, if_pos rfl] at ht'
            exact decide_eq_true (h.trans_le ht')
          simp [he, c, w, ha]
      · rw [if_neg h]
        cases he : secret x
        · have ha : ∀ i, guess p t i (query x i) = false := by
            intro i
            have ht' := (hz x).2.2 i
            simp only [he, Bool.false_eq_true, ↓reduceIte] at ht'
            exact decide_eq_false (not_lt.mpr (ht'.trans (not_lt.mp h)))
          simp [he, c, ha]
        · simpa [he, c] using hn

end Emergence.Threshold
