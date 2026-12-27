import BSC
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
A direct reduction from commuting measurement operators. Work on the real
Hilbert space underlying the shared system. A measurement is specified by
self-adjoint square roots B of the effects, with sum of their squares I.
Every POVM admits this form. Two separate tensor factors give commuting
roots. The possible labels i for question u are indexed by the relative
guess i, so the actual guess is u XOR i.

We construct orthogonal rows by adding two disjoint blocks of four slack
coordinates. No projective-measurement axiom is imposed on the input.
-/

noncomputable section
namespace Emergence.TwoBit
open Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Measurement (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  root : Q → Q → H →ₗ[ℝ] H
  symm : ∀ u i x y, ⟪root u i x, y⟫_ℝ = ⟪x, root u i y⟫_ℝ
  complete : ∀ u x, (∑ i, root u i (root u i x)) = x

def effect (A : Measurement H) (u i : Q) (x : H) : H :=
  A.root u i (A.root u i x)

def LocalPair (A B : Measurement H) : Prop :=
  ∀ u v i j x, A.root u i (B.root v j x) = B.root v j (A.root u i x)

def born (A B : Measurement H) (ψ : H) (u v i j : Q) : ℝ :=
  ‖A.root u i (B.root v j ψ)‖ ^ 2

lemma born_inner (A B : Measurement H) (hab : LocalPair A B) (ψ : H) (u v i j : Q) :
    ⟪effect A u i ψ, effect B v j ψ⟫_ℝ = born A B ψ u v i j := by
  unfold effect born
  rw [A.symm, hab, ← B.symm, ← hab, real_inner_self_eq_norm_sq]

lemma whole (A : Measurement H) (u : Q) (x y : H) :
    (∑ k, ⟪A.root u k x, A.root u k y⟫_ℝ) = ⟪x, y⟫_ℝ := by
  simp_rw [A.symm]
  rw [← inner_sum, A.complete]

def slack (A : Measurement H) (ψ : H) (u i k : Q) : H :=
  (if i = k then A.root u k ψ else 0) - A.root u k (effect A u i ψ)

lemma slack_total (A : Measurement H) (ψ : H) (u k : Q) :
    (∑ i, slack A ψ u i k) = 0 := by
  simp only [slack, sum_sub_distrib, ← map_sum, effect, A.complete]
  simp

lemma slack_row (A : Measurement H) (ψ : H) (u i j : Q) (hne : i ≠ j) :
    ⟪effect A u i ψ, effect A u j ψ⟫_ℝ +
      (∑ k, ⟪slack A ψ u i k, slack A ψ u j k⟫_ℝ) = 0 := by
  have e (k : Q) : ⟪slack A ψ u i k, slack A ψ u j k⟫_ℝ =
      ⟪A.root u k (effect A u i ψ), A.root u k (effect A u j ψ)⟫_ℝ -
      (if i = k then ⟪effect A u i ψ, effect A u j ψ⟫_ℝ else 0) -
      (if j = k then ⟪effect A u i ψ, effect A u j ψ⟫_ℝ else 0) := by
    by_cases hi : i = k
    · subst k
      simp only [slack, ite_true, if_neg hne.symm, inner_sub_left, inner_sub_right,
        inner_zero_right, sub_zero]
      rw [← A.symm u i (A.root u i ψ) (effect A u j ψ)]
      unfold effect
      ring
    by_cases hj : j = k
    · subst k
      simp only [slack, if_neg hi, ite_true, inner_sub_left, inner_sub_right,
        inner_zero_left, sub_zero]
      rw [A.symm u j (effect A u i ψ) (A.root u j ψ)]
      unfold effect
      ring
    simp [slack, hi, hj]
  simp_rw [e]
  rw [sum_sub_distrib, sum_sub_distrib, whole]
  simp

abbrev Space (H : Type) [NormedAddCommGroup H] := PiLp 2 (fun _ : Option (Bool × Q) => H)

def base (ψ : H) : Space H := WithLp.toLp 2 fun
  | none => ψ
  | some _ => 0

def liftRow (side : Bool) (A : Measurement H) (ψ : H) : V (Space H) := fun u i =>
  WithLp.toLp 2 fun
    | none => effect A u i ψ
    | some (s, k) => if side = s then slack A ψ u i k else 0

omit [InnerProductSpace ℝ H] in
lemma four_apply (f : Q → Space H) (s : Option (Bool × Q)) :
    (∑ i, f i) s = ∑ i, f i s := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  rfl

lemma lifted_row (side : Bool) (A : Measurement H) (ψ : H) (hn : ⟪ψ, ψ⟫_ℝ = 1) :
    ArrayLaw (liftRow side A ψ) (base ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [PiLp.inner_apply, Fintype.sum_option, base, hn]
  · intro u
    apply PiLp.ext
    intro s
    rw [four_apply]
    rcases s with _ | ⟨s, k⟩
    · exact A.complete u ψ
    by_cases hs : side = s <;> simp [base, liftRow, hs, slack_total]
  · intro u i j h
    cases side <;>
      simpa [PiLp.inner_apply, Fintype.sum_option, Fintype.sum_prod_type,
        Fintype.sum_bool, liftRow] using slack_row A ψ u i j h

lemma lift_cross (A B : Measurement H) (hab : LocalPair A B) (ψ : H) (u v i j : Q) :
    ⟪liftRow true A ψ u i, liftRow false B ψ v j⟫_ℝ = born A B ψ u v i j := by
  simp [PiLp.inner_apply, Fintype.sum_option, Fintype.sum_prod_type,
    liftRow, born_inner A B hab]

theorem lift_strategy (A B : Measurement H) (hab : LocalPair A B) (ψ : H)
    (hn : ⟪ψ, ψ⟫_ℝ = 1) :
    Strategy (base ψ) (liftRow true A ψ) (liftRow false B ψ) := by
  refine ⟨lifted_row true A ψ hn, lifted_row false B ψ hn, ?_⟩
  intro u v i j
  rw [lift_cross A B hab]
  exact sq_nonneg _

/-- Weighted probability with a uniform hidden string x. For odds t each
reader sees u with probability t^(wt (u XOR x))/(1+t)^2. Given u,v the
readers return u XOR i and v XOR j with joint probability P u v i j. -/
def success (t : ℝ) (P : Q → Q → Q → Q → ℝ) : ℝ :=
  (∑ u, ∑ v, ∑ x, t^wt (add u x) * t^wt (add v x) *
    P u v (add u x) (add v x)) / (4*(1+t)^4)

def classical (f : Q → Q) (u v i j : Q) : ℝ :=
  if add u i = f u ∧ add v j = f v then 1 else 0

lemma pick : ∀ u v i j : Q, add i j = add u v ↔ j = add v (add u i) := by decide

lemma sum_two_switch (F : Q → Q → Q → Q → ℝ) :
    (∑ i, ∑ j, ∑ u, ∑ v, F i j u v) = ∑ u, ∑ v, ∑ i, ∑ j, F i j u v := by
  calc
    _ = ∑ i, ∑ u, ∑ j, ∑ v, F i j u v := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]

lemma success_eq (t : ℝ) (a b : V H) :
    success t (fun u v i j => ⟪a u i,b v j⟫_ℝ) =
      bil (scaled t) a b / (4*(1+t)^4) := by
  unfold success bil
  congr 1
  rw [sum_two_switch (fun i j u v => scaled t (add u v) i j * ⟪a u i,b v j⟫_ℝ)]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  symm
  apply Fintype.sum_equiv (flip u)
  intro i
  simp [scaled, pick, ite_mul, flip, invol, pow_add]

lemma classical_eq (f : Q → Q) :
    classical (fun u => add u (f u)) = fun u v i j => ⟪det f u i,det f v j⟫_ℝ := by
  funext u v i j
  have eq (a x y : Q) : add a x = add a y ↔ x = y := (flip a).injective.eq_iff
  simp only [classical, eq, det]
  split_ifs <;> simp_all

/-- An absolute classical answer map attains the exact optimal probability.
The inequality quantifies over all commuting square-root measurements on H. -/
theorem optimal_measurement (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ f : Q → Q, success t (classical f) =
        max 4 (max (1+(1+2*t)^2) ((1+t)^4)) / (4*(1+t)^4) ∧
       ∀ (A B : Measurement H), LocalPair A B → ∀ (ψ : H), ⟪ψ, ψ⟫_ℝ = 1 →
         success t (born A B ψ) ≤ success t (classical f) := by
  obtain ⟨f,_,hf,best⟩ := classical_attains (H := Space H) t ht ht'
  refine ⟨fun u => add u (f u), ?_, ?_⟩
  · rw [classical_eq, success_eq, hf]
  intro A B hab ψ hn
  have ce : born A B ψ =
      fun u v i j => ⟪liftRow true A ψ u i, liftRow false B ψ v j⟫_ℝ := by
    funext u v i j
    exact (lift_cross A B hab ψ u v i j).symm
  rw [ce, success_eq, classical_eq, success_eq]
  exact div_le_div_of_nonneg_right (best _ _ _ (lift_strategy A B hab ψ hn)) (by positivity)

end Emergence.TwoBit
