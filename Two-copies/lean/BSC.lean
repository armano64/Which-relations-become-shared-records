import TwoBit
import Mathlib.Topology.Order.IntermediateValue

/-! Completing the two-use binary symmetric channel bound by independent
extra local noise. The variables u and t are odds, not flip probabilities.
The unnormalized weight of a question at Hamming distance j is t^j.
-/
noncomputable section
namespace Emergence.TwoBit
open Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1400000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma invol : ∀ a u, add a (add a u) = u := by decide

def flip (r : Q) : Q ≃ Q where
  toFun := add r
  invFun := add r
  left_inv := invol r
  right_inv := invol r

def shift (r : Q) (a : V H) : V H := fun u i => a (add r u) (add r i)

lemma units (r : Q) (ψ : H) (a : V H) (ha : ArrayLaw a ψ) :
    ArrayLaw (shift r a) ψ := by
  refine ⟨ha.unit,?_,?_⟩
  · intro u
    exact (Fintype.sum_equiv (flip r) (shift r a u) (a (add r u)) (fun _ => rfl)).trans
      (ha.total _)
  intro u i j hij
  exact ha.orth (add r u) _ _ ((flip r).injective.ne hij)

lemma shifts (r s : Q) (ψ : H) (a b : V H) (hs : Strategy ψ a b) :
    Strategy ψ (shift r a) (shift s b) :=
  ⟨units r ψ a hs.left,units s ψ b hs.right,
    fun i j x y => hs.joint (add r i) (add s j) (add r x) (add s y)⟩

lemma check_shift : ∀ i j x y r s,
    add (add r i) (add s j) = add (add r x) (add s y) ↔ add i j = add x y := by
  decide

def shiftReward (u : ℝ) (r s : Q) : K := fun d i j =>
  if add i j = d then u^wt (add r i) * u^wt (add s j) else 0

lemma shift_value (u : ℝ) (r s : Q) (a b : V H) :
    bil (scaled u) (shift r a) (shift s b) = bil (shiftReward u r s) a b := by
  symm
  unfold bil
  apply Fintype.sum_equiv (flip r)
  intro i
  apply Fintype.sum_equiv (flip s)
  intro j
  apply Fintype.sum_equiv (flip r)
  intro x
  apply Fintype.sum_equiv (flip s)
  intro y
  simp only [shiftReward, scaled, flip, Equiv.coe_fn_mk, check_shift, shift, invol, pow_add]

lemma weight_sum (v : ℝ) : (∑ r, v^wt r) = (1+v)^2 := by
  norm_num [Fin.sum_univ_four, wt, v2, v3]
  ring

lemma shift_weight (u v t : ℝ) (he : (1+u*v)*t = u+v) (i : Q) :
    (∑ r, v^wt r * u^wt (add r i)) = (1+u*v)^2 * t^wt i := by
  fin_cases i
  · rw [Fin.sum_univ_four]
    change v^0*u^0 + v^1*u^1 + v^1*u^1 + v^2*u^2 = (1+u*v)^2 * t^0
    ring
  · rw [Fin.sum_univ_four]
    change v^0*u^1 + v^1*u^0 + v^1*u^2 + v^2*u^1 = (1+u*v)^2 * t^1
    rw [pow_one t, sq (1+u*v), mul_assoc (1+u*v), he]
    ring
  · rw [Fin.sum_univ_four]
    change v^0*u^1 + v^1*u^2 + v^1*u^0 + v^2*u^1 = (1+u*v)^2 * t^1
    rw [pow_one t, sq (1+u*v), mul_assoc (1+u*v), he]
    ring
  · rw [Fin.sum_univ_four]
    change v^0*u^2 + v^1*u^1 + v^1*u^1 + v^2*u^0 = (1+u*v)^2 * t^2
    rw [← mul_pow (1+u*v) t, he]
    ring

lemma mix_shift (u v t : ℝ) (he : (1+u*v)*t = u+v) (d i j : Q) :
    (∑ r, v^wt r * ∑ s, v^wt s * shiftReward u r s d i j) =
    (1+u*v)^4 * scaled t d i j := by
  by_cases e : add i j = d
  · simp only [shiftReward, scaled, if_pos e, pow_add]
    calc
      _ = (∑ r, v^wt r * u^wt (add r i)) * ∑ s, v^wt s * u^wt (add s j) := by
        rw [sum_mul]
        simp only [mul_sum]
        apply sum_congr rfl
        intro r _
        apply sum_congr rfl
        intro s _
        ring
      _ = _ := by rw [shift_weight u v t he, shift_weight u v t he]; ring
  · simp [shiftReward,scaled,e]


lemma bil_linear (k : Q → K) (a b : V H) (v : ℝ) :
    (∑ r, v^wt r * bil (k r) a b) =
      bil (fun d i j => ∑ r, v^wt r * k r d i j) a b := by
  simp only [bil, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp only [sum_mul, mul_assoc]

lemma degrade (u v t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : (1+u*v)*t = u+v) (ψ : H) (a b : V H) (hs : Strategy ψ a b)
    (h : ∀ x y : V H, Strategy ψ x y → bil (scaled u) x y ≤ (1+u)^4) :
    bil (scaled t) a b ≤ (1+t)^4 := by
  have hpos : 0 < (1+u*v)^4 := by positivity
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ∑ r, v^wt r * ∑ s, v^wt s * bil (scaled u) (shift r a) (shift s b) := by
      simp only [shift_value]
      simp_rw [bil_linear]
      simp only [bil]
      simp only [mix_shift u v t he]
      simp only [mul_sum, mul_assoc]
    _ ≤ ∑ r, v^wt r * ∑ s, v^wt s * (1+u)^4 := by
      apply sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (h _ _ (shifts r s ψ a b hs)) (by positivity)
    _ = _ := by
      have hc : (1+u*v)*(1+t) = (1+v)*(1+u) := by linarith
      rw [← sum_mul, ← sum_mul, weight_sum, ← mul_pow (1+u*v) (1+t), hc]
      ring

lemma crossing (t : ℝ) (ht : 0 ≤ t) (htop : 1 ≤ 2*t^2+4*t^3+t^4) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ t ∧ 2*u^2+4*u^3+u^4 = 1 := by
  let f (s : ℝ) := 2*s^2+4*s^3+s^4
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht hc.continuousOn
    (show (1:ℝ) ∈ Set.Icc (f 0) (f t) from ⟨by norm_num [f],htop⟩)
  exact ⟨u, hu.1, hu.2, he⟩

theorem third_piece (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (htop : 1 ≤ 2*t^2+4*t^3+t^4) (ψ : H) (a b : V H) (hs : Strategy ψ a b) :
    bil (scaled t) a b ≤ (1+t)^4 := by
  obtain ⟨u,hu,hut,he⟩ := crossing t ht htop
  have hu' : u < 1 := by nlinarith [pow_nonneg hu 3, pow_nonneg hu 4]
  have hc : 1/2 ≤ u + u^2 := by
    by_contra! hh
    have h : u ≤ 2/5 := by nlinarith
    linarith [pow_le_pow_left₀ hu h 2, pow_le_pow_left₀ hu h 3, pow_le_pow_left₀ hu h 4]
  have hden : 0 < 1-u*t := by nlinarith
  let v := (t-u)/(1-u*t)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hut) hden.le
  have he' : (1+u*v)*t = u+v := by unfold v; field_simp; ring
  apply degrade u v t hu hv he' ψ a b hs
  intro x y h
  linarith [second_piece u hu hc he.le ψ x y h]

/-- Upper envelope for the entire interval of odds, including crossings. -/
theorem bsc_two (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ψ : H) (a b : V H) (hs : Strategy ψ a b) :
    bil (scaled t) a b ≤ max 4 (max (1+(1+2*t)^2) ((1+t)^4)) := by
  rcases le_total (t+t^2) (1/2) with h | h
  · exact (first_piece t ht h ψ a b hs).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  rcases le_total (2*t^2+4*t^3+t^4) 1 with htop | htop
  · exact (second_piece t ht h htop ψ a b hs).trans (le_max_left _ _)
  · exact (third_piece t ht ht' htop ψ a b hs).trans (le_max_right _ _)


def det (f : Q → Q) : V ℝ := fun u i => if i = f u then 1 else 0

lemma det_strategy (f : Q → Q) : Strategy 1 (det f) (det f) := by
  have hm : ArrayLaw (det f) 1 := by
    refine ⟨by simp,?_,?_⟩
    · intro u
      simp [det]
    · intro u i j h
      by_cases hi : i = f u
      · have hj : j ≠ f u := fun e => h (hi.trans e.symm)
        simp [det, hj]
      · simp [det,hi]
  refine ⟨hm,hm,?_⟩
  intro u v i j
  unfold det
  split_ifs <;> norm_num

lemma det_value (f : Q → Q) (t : ℝ) :
    bil (scaled t) (det f) (det f) = ∑ u, ∑ v, scaled t (add u v) (f u) (f v) := by
  unfold bil
  have swap (F : Q → Q → Q → Q → ℝ) :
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
  rw [swap (fun i j u v => scaled t (add u v) i j * ⟪det f u i, det f v j⟫_ℝ)]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have he (i j : Q) : ⟪det f u i, det f v j⟫_ℝ =
      if i = f u then (if j = f v then (1:ℝ) else 0) else 0 := by
    unfold det
    split_ifs <;> simp
  simp only [he]
  simp [mul_ite]

lemma strategies (t : ℝ) :
    bil (scaled t) (det (fun _ => 0)) (det (fun _ => 0)) = 4 ∧
    bil (scaled t) (det ![0,1,2,0]) (det ![0,1,2,0]) = 1+(1+2*t)^2 ∧
    bil (scaled t) (det id) (det id) = (1+t)^4 := by
  simp only [det_value,Fin.sum_univ_four,scaled,id_eq]
  constructor
  · change (t^0 + 0 + 0 + 0) +
          (0 + t^0 + 0 + 0) +
          (0 + 0 + t^0 + 0) +
          (0 + 0 + 0 + t^0) = 4
    ring
  constructor
  · change (t^0 + t^1 + t^1 + 0) +
          (t^1 + t^2 + t^2 + 0) +
          (t^1 + t^2 + t^2 + 0) +
          (0 + 0 + 0 + t^0) = 1+(1+2*t)^2
    ring
  · change (t^0 + t^1 + t^1 + t^2) +
          (t^1 + t^2 + t^2 + t^3) +
          (t^1 + t^2 + t^2 + t^3) +
          (t^2 + t^3 + t^3 + t^4) = (1+t)^4
    ring

/-- One fixed deterministic classical pair is at least as good as
every quantum strategy, including strategies with unlimited dimension. -/
theorem classical_attains (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ f : Q → Q, Strategy 1 (det f) (det f) ∧
      bil (scaled t) (det f) (det f) =
        max 4 (max (1+(1+2*t)^2) ((1+t)^4)) ∧
      ∀ (ψ : H) (a b : V H), Strategy ψ a b →
        bil (scaled t) a b ≤ bil (scaled t) (det f) (det f) := by
  obtain ⟨h₀,h₁,h₂⟩ := strategies t
  have win : ∃ f : Q → Q, bil (scaled t) (det f) (det f) =
      max 4 (max (1+(1+2*t)^2) ((1+t)^4)) := by
    rcases le_total (max (1+(1+2*t)^2) ((1+t)^4)) 4 with e|e
    · exact ⟨fun _ => 0, h₀.trans (max_eq_left e).symm⟩
    rw [max_eq_right e]
    rcases le_total ((1+t)^4) (1+(1+2*t)^2) with s|s
    · exact ⟨![0,1,2,0], h₁.trans (max_eq_left s).symm⟩
    exact ⟨id, h₂.trans (max_eq_right s).symm⟩
  obtain ⟨f,h⟩ := win
  exact ⟨f, det_strategy f,h,fun ψ a b hs => (bsc_two t ht ht' ψ a b hs).trans_eq h.symm⟩

end Emergence.TwoBit
