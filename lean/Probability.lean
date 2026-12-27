import Measurements
import Mathlib.Tactic.FieldSimp

/-! A bridge from bit-flip probabilities and absolute guesses to the relative
indices and odds used by the four-point certificate. -/
noncomputable section
namespace Emergence.TwoBit
open Finset

/-- Probability of receiving u from x, at independent bit-error rate p. -/
def bsc (p : ℝ) (x u : Q) : ℝ :=
  p ^ wt (add u x) * (1-p) ^ (2 - wt (add u x))

/-- D u v x is the conditional probability of both answers being x
on questions u and v. The hidden word is uniform. -/
def win (p : ℝ) (D : Q → Q → Q → ℝ) : ℝ :=
  (∑ u, ∑ v, ∑ x, bsc p x u * bsc p x v * D u v x) / 4

def agreed (f g : Q → Q) (u v x : Q) : ℝ :=
  if f u = x ∧ g v = x then 1 else 0

def optimum (p : ℝ) : ℝ :=
  max ((1-p)^4) (max (((1-p^2)^2 + (1-p)^4)/4) (1/4))

lemma channel_odds (p : ℝ) (hp : p ≤ 1/2) (x u : Q) :
    bsc p x u = (p/(1-p))^wt (add u x) * (1-p)^2 := by
  have h : 1-p ≠ 0 := by linarith
  have hw : wt (add u x) ≤ 2 := by
    have q : ∀ k, wt k ≤ 2 := by decide
    exact q _
  unfold bsc
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ h), mul_assoc,
    ← pow_add, Nat.sub_add_cancel hw]

lemma one_odds (p : ℝ) (hp : p ≤ 1/2) :
    1 + p/(1-p) = (1-p)⁻¹ := by
  have h : 1-p ≠ 0 := by linarith
  field_simp
  ring

lemma prob_equiv (p : ℝ) (hp : p ≤ 1/2) (P : Q → Q → Q → Q → ℝ) :
    success (p/(1-p)) P = win p (fun u v x => P u v (add u x) (add v x)) := by
  unfold success win
  rw [one_odds p hp, mul_comm (4:ℝ), ← div_div, inv_pow, div_inv_eq_mul]
  simp only [sum_mul, channel_odds p hp]
  congr 1
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro x _
  ring

lemma classical_equiv (p : ℝ) (hp : p ≤ 1/2) (f : Q → Q) :
    success (p/(1-p)) (classical f) = win p (agreed f f) := by
  rw [prob_equiv p hp]
  congr 1
  funext u v x
  simp only [classical, agreed, invol, eq_comm]

lemma formula_equiv (p : ℝ) (hp : p ≤ 1/2) :
    let t := p/(1-p)
    max 4 (max (1+(1+2*t)^2) ((1+t)^4)) / (4*(1+t)^4) = optimum p := by
  have h : 1-p ≠ 0 := by linarith
  dsimp only
  rw [one_odds p hp, inv_pow, mul_comm (4:ℝ), ← div_div, div_inv_eq_mul,
    max_mul_of_nonneg _ _ (by positivity), max_mul_of_nonneg _ _ (by positivity),
    div_eq_mul_inv, max_mul_of_nonneg _ _ (by positivity),
    max_mul_of_nonneg _ _ (by positivity)]
  unfold optimum
  congr 1
  · ring
  · congr 1
    · field_simp
      ring
    · field_simp

end Emergence.TwoBit
