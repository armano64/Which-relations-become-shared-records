import Measurements
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
/-!
Reviewer's restatement of Conjecture 4.4 of arXiv:2211.06456, written from the definition of the game
and not from the project's encoding: complex Hilbert spaces of any dimension, arbitrary POVMs,
commuting (in particular tensor-product) strategies, noise p in [0,1/2], uniform secret pair of bits.
-/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Textbook

abbrev Bits := Bool × Bool

/-- Probability that the bit `x` is received as `a` through a binary symmetric channel. -/
def bsc (p : ℝ) (x a : Bool) : ℝ := if x = a then 1 - p else p

/-- Two independent rounds. The secret pair `x` is uniform; the players receive `a`, `b` through independent
channels. They win when both answer `x`. `P a b x y` is Pr(Alice answers x and Bob answers y | a, b). -/
def win (p : ℝ) (P : Bits → Bits → Bits → Bits → ℝ) : ℝ :=
  ∑ x : Bits, (1/4) * ∑ a : Bits, ∑ b : Bits,
    (bsc p x.1 a.1 * bsc p x.2 a.2) * (bsc p x.1 b.1 * bsc p x.2 b.2) * P a b x x

/-- A pair of deterministic classical answer maps. -/
def classicalLaw (f g : Bits → Bits) (a b x y : Bits) : ℝ := if f a = x ∧ g b = y then 1 else 0

/-- A family of POVMs, one for each question, on a complex Hilbert space. -/
structure POVM (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  eff : Bits → Bits → E →L[ℂ] E
  pos : ∀ a x, (eff a x).IsPositive
  sum : ∀ a, ∑ x, eff a x = 1

/-- The Born rule. -/
def quantumLaw {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : POVM E) (ψ : E) (a b x y : Bits) : ℝ := (⟪ψ, A.eff a x (B.eff b y ψ)⟫_ℂ).re

/-! ### Bridge to the project's encoding -/
open Emergence.TwoBit in
def dec : Q → Bits := ![(false,false),(false,true),(true,false),(true,true)]
def enc : Bits → Fin 4
  | (false,false) => 0 | (false,true) => 1 | (true,false) => 2 | (true,true) => 3
def code : Fin 4 ≃ Bits where
  toFun := dec
  invFun := enc
  left_inv := by decide
  right_inv := by decide

lemma bsc_weight (p : ℝ) (hp : p < 1) (x a : Fin 4) :
    bsc p (dec x).1 (dec a).1 * bsc p (dec x).2 (dec a).2 =
      (1-p)^2 * (p/(1-p))^(Emergence.TwoBit.wt (Emergence.TwoBit.add a x)) := by
  have h : (1-p) ≠ 0 := by linarith
  fin_cases x <;> fin_cases a <;>
    simp [dec, bsc, Emergence.TwoBit.wt, Emergence.TwoBit.add] <;> field_simp

lemma win_eq (p : ℝ) (hp : p < 1) (P : Bits → Bits → Bits → Bits → ℝ) :
    win p P = Emergence.TwoBit.success (p/(1-p)) (fun u v i j =>
      P (dec u) (dec v) (dec (Emergence.TwoBit.add u i)) (dec (Emergence.TwoBit.add v j))) := by
  have h : (1-p) ≠ 0 := by linarith
  have h1 : 1 + p/(1-p) = 1/(1-p) := by field_simp; ring
  unfold win Emergence.TwoBit.success
  simp only [Emergence.TwoBit.invol]
  rw [← Equiv.sum_comp code]
  simp_rw [← Equiv.sum_comp code (fun a => ∑ b : Bits, _), ← Equiv.sum_comp code (fun b : Bits => _ * P _ b _ _)]
  simp only [code, Equiv.coe_fn_mk, bsc_weight p hp]
  rw [← mul_sum, sum_comm, h1]
  rw [eq_div_iff (by positivity), mul_sum, sum_mul]
  apply sum_congr rfl
  intro u _
  rw [sum_comm, mul_sum, sum_mul]
  apply sum_congr rfl
  intro v _
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro x _
  field_simp

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev realStructure (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E
attribute [local instance] realStructure

lemma sqrt_symm (T : E →L[ℂ] E) (x y : E) : ⟪CFC.sqrt T x, y⟫_ℂ = ⟪x, CFC.sqrt T y⟫_ℂ :=
  (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)).isSymmetric x y

lemma sqrt_twice (T : E →L[ℂ] E) (hT : T.IsPositive) (x : E) : CFC.sqrt T (CFC.sqrt T x) = T x := by
  have h := CFC.sqrt_mul_sqrt_self T ((ContinuousLinearMap.nonneg_iff_isPositive T).2 hT)
  exact congrArg (fun S : E →L[ℂ] E => S x) h

lemma sqrt_comm {S T : E →L[ℂ] E} (h : Commute S T) : Commute (CFC.sqrt S) (CFC.sqrt T) := by
  have h1 : Commute (CFC.sqrt S) T := h.cfcₙ_nnreal _
  exact (h1.symm.cfcₙ_nnreal _).symm

def toM (A : POVM E) : Emergence.TwoBit.Measurement E where
  root u i := ((CFC.sqrt (A.eff (dec u) (dec (Emergence.TwoBit.add u i))) : E →L[ℂ] E) : E →ₗ[ℂ] E).restrictScalars ℝ
  symm u i x y := by
    change (⟪_, _⟫_ℂ).re = (⟪_, _⟫_ℂ).re
    exact congrArg Complex.re (sqrt_symm _ x y)
  complete u x := by
    change (∑ i, CFC.sqrt (A.eff (dec u) (dec (Emergence.TwoBit.add u i)))
      (CFC.sqrt (A.eff (dec u) (dec (Emergence.TwoBit.add u i))) x)) = x
    simp_rw [sqrt_twice _ (A.pos _ _)]
    have h1 : (∑ i, A.eff (dec u) (dec (Emergence.TwoBit.add u i)) x) = ∑ y : Bits, A.eff (dec u) y x :=
      Fintype.sum_equiv ((Emergence.TwoBit.flip u).trans code) _ _ (fun _ => rfl)
    rw [h1, ← ContinuousLinearMap.sum_apply, A.sum]
    rfl

lemma born_eq (A B : POVM E) (hc : ∀ a x b y, Commute (A.eff a x) (B.eff b y)) (ψ : E) :
    Emergence.TwoBit.born (toM A) (toM B) ψ = fun u v i j =>
      quantumLaw A B ψ (dec u) (dec v) (dec (Emergence.TwoBit.add u i)) (dec (Emergence.TwoBit.add v j)) := by
  funext u v i j
  set S := A.eff (dec u) (dec (Emergence.TwoBit.add u i)) with hS
  set T := B.eff (dec v) (dec (Emergence.TwoBit.add v j)) with hT
  change ‖CFC.sqrt S (CFC.sqrt T ψ)‖^2 = (⟪ψ, S (T ψ)⟫_ℂ).re
  have hcomm : ∀ x, CFC.sqrt S (CFC.sqrt T x) = CFC.sqrt T (CFC.sqrt S x) := fun x =>
    congrArg (fun R : E →L[ℂ] E => R x) (sqrt_comm (hc _ _ _ _)).eq
  have key : ⟪CFC.sqrt S (CFC.sqrt T ψ), CFC.sqrt S (CFC.sqrt T ψ)⟫_ℂ = ⟪ψ, S (T ψ)⟫_ℂ := by
    rw [sqrt_symm, sqrt_twice S (A.pos _ _), sqrt_symm]
    congr 1
    have h2 : Commute S (CFC.sqrt T) := ((hc _ _ _ _ : Commute S T).symm.cfcₙ_nnreal _).symm
    have h3 : CFC.sqrt T (S (CFC.sqrt T ψ)) = S (CFC.sqrt T (CFC.sqrt T ψ)) :=
      (congrArg (fun R : E →L[ℂ] E => R (CFC.sqrt T ψ)) h2.eq).symm
    rw [h3, sqrt_twice T (B.pos _ _)]
  rw [← key, inner_self_eq_norm_sq_to_K]
  norm_cast
end

lemma classical_law_eq (f : Fin 4 → Fin 4) :
    (fun u v i j => classicalLaw (fun a => dec (f (enc a))) (fun a => dec (f (enc a))) (dec u) (dec v)
        (dec (Emergence.TwoBit.add u i)) (dec (Emergence.TwoBit.add v j))) = Emergence.TwoBit.classical f := by
  funext u v i j
  have hd : ∀ x y : Fin 4, dec x = dec y ↔ x = y := fun x y => code.injective.eq_iff
  have he : ∀ x : Fin 4, enc (dec x) = x := code.left_inv
  simp only [classicalLaw, Emergence.TwoBit.classical, he, hd, eq_comm]

/-- **Conjecture 4.4 of arXiv:2211.06456**, in textbook form. For every noise level one fixed classical deterministic
strategy, used by both players, is at least as good as every quantum strategy on every complex Hilbert space. -/
theorem no_quantum_advantage (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    ∃ f : Bits → Bits, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (A B : POVM E), (∀ a x b y, Commute (A.eff a x) (B.eff b y)) → ∀ ψ : E, ‖ψ‖ = 1 →
        win p (quantumLaw A B ψ) ≤ win p (classicalLaw f f) := by
  have hp : p < 1 := by linarith
  have ht0 : 0 ≤ p/(1-p) := div_nonneg h0 (by linarith)
  have ht1 : p/(1-p) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  -- the classical optimiser does not depend on the Hilbert space: compare through the closed form
  obtain ⟨f, hf, -⟩ := Emergence.TwoBit.optimal_measurement (H := ℝ) _ ht0 ht1
  refine ⟨fun a => dec (f (enc a)), ?_⟩
  intro E _ _ _ A B hc ψ hψ
  letI := realStructure E
  obtain ⟨g, hg, best⟩ := Emergence.TwoBit.optimal_measurement (H := E) _ ht0 ht1
  have hu : ⟪ψ, ψ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hψ]; norm_num
  have hl : Emergence.TwoBit.LocalPair (toM A) (toM B) := fun u v i j x =>
    congrArg (fun R : E →L[ℂ] E => R x) (sqrt_comm (hc _ _ _ _)).eq
  have hb := best (toM A) (toM B) hl ψ hu
  rw [born_eq A B hc ψ] at hb
  rw [win_eq p hp, win_eq p hp, classical_law_eq, hf, ← hg]
  exact hb

#print axioms no_quantum_advantage
end Textbook
