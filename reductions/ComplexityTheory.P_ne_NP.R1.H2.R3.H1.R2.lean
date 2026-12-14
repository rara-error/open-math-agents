import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3
import Mathlib.Algebra.Order.BigOperators.Expect

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1
-- Credit: @rara-error

/-!
# From distinguishing to next-bit prediction bounds

Freeze the predictor's random tape as advice. Its length determines the cut,
so a single deterministic test handles all positions. Under uniform input,
flipping the bit at the cut preserves the guess and complements success.
Averaging over tapes and summing the resulting bounds costs a factor of n+1.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2
open ComplexityTheory Finset
open scoped BigOperators

/-- One-sided distinguishing bound for deterministic tests with linear advice.
Only one common length for all advice strings per test is needed. -/
def H1 : Prop :=
  ∃ G : List Bool → List Bool, IsPolyTime G ∧ (∀ s, (G s).length = s.length + 1) ∧
    ∀ D : List Bool × List Bool → Bool, IsPolyTime D → ∃ n : ℕ,
      ∀ r : List Bool, r.length ≤ n + 1 →
        (𝔼 s : Fin n → Bool, if D (G (List.ofFn s), r) then (1 : ℚ) else 0) -
        (𝔼 x : Fin (n+1) → Bool, if D (List.ofFn x, r) then (1 : ℚ) else 0) <
          1 / (2 * ((n : ℚ) + 1))

/-- Machine closure under selecting the cut by the advice length and checking a prediction. -/
def H2 : Prop :=
  ∀ A : List Bool × List Bool → Bool, IsPolyTime A →
    IsPolyTime (fun p : List Bool × List Bool =>
      let i := p.1.length - p.2.length
      A (p.1.take i, p.2) == p.1[i]?.getD false)

lemma fair (n i : ℕ) (hi : i < n) (B : List Bool → Bool) :
    (𝔼 x : Fin n → Bool, if (B ((List.ofFn x).take i) == (List.ofFn x)[i]?.getD false)
      then (1 : ℚ) else 0) = 1/2 := by
  let flip := fun (x : Fin n → Bool) (j : Fin n) => if j.val = i then !(x j) else x j
  have inv : Function.Involutive flip := by
    intro x
    funext j
    by_cases h : j.val = i <;> simp [flip, h]
  let f := fun x : Fin n → Bool =>
    if (B ((List.ofFn x).take i) == (List.ofFn x)[i]?.getD false) then (1 : ℚ) else 0
  have h (x : Fin n → Bool) : f (flip x) = 1 - f x := by
    have pre : (List.ofFn (flip x)).take i = (List.ofFn x).take i := by
      apply List.ext_getElem
      · simp
      intro j hj _
      have hji : j < i := by simp at hj; omega
      simp [List.getElem_take, flip, hji.ne]
    dsimp only [f]
    rw [pre]
    simp only [List.getElem?_ofFn, dif_pos hi, Option.getD_some]
    cases _hb : B ((List.ofFn x).take i) <;> cases hx : x ⟨i, hi⟩ <;> simp [flip, hx]
  have he : (𝔼 x, (1 - f x)) = 𝔼 x, f x :=
    Fintype.expect_equiv inv.toPerm _ _ (fun x => (h x).symm)
  rw [expect_sub_distrib, Fintype.expect_const] at he
  change (𝔼 x, f x) = 1/2
  linarith

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3.H1 := by
  rintro ⟨G, hG, hg, secure⟩ closure
  refine ⟨G, hG, hg, ?_⟩
  intro A hA
  obtain ⟨n, hn⟩ := secure _ (closure A hA)
  refine ⟨n, ?_⟩
  let e : ℚ := 1 / (2 * ((n : ℚ) + 1))
  have bound (i : ℕ) (hi : i < n+1) (r : Fin (n-i+1) → Bool) :
      (𝔼 s : Fin n → Bool, if A ((G (List.ofFn s)).take i, List.ofFn r) =
          (G (List.ofFn s))[i]?.getD false then (1 : ℚ) else 0) - 1/2 < e := by
    have ht := hn (List.ofFn r) (by simp)
    have cut : n + 1 - (n - i + 1) = i := by omega
    simp only [hg, List.length_ofFn, cut] at ht
    have hf := fair (n+1) i hi (fun p => A (p, List.ofFn r))
    simp only [beq_iff_eq] at hf ht
    rw [hf] at ht
    exact ht
  change (𝔼 s : Fin n → Bool, ∑ i ∈ range (n+1),
    ((𝔼 r : Fin (n-i+1) → Bool, if A ((G (List.ofFn s)).take i, List.ofFn r) =
      (G (List.ofFn s))[i]?.getD false then (1 : ℚ) else 0) - 1/2)) < 1/2
  rw [expect_sum_comm]
  have total : (∑ _i ∈ range (n+1), e) = 1/2 := by
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    dsimp [e]
    field_simp
  refine lt_of_lt_of_eq (sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) ?_) total
  intro i hi
  rw [expect_sub_distrib, Fintype.expect_const, expect_comm, ← Fintype.expect_const
    (ι := Fin (n-i+1) → Bool) (1/2 : ℚ), ← expect_sub_distrib]
  exact expect_lt (fun r _ => (bound i (mem_range.mp hi) r).le)
    ⟨fun _ => false, mem_univ _, bound i (mem_range.mp hi) _⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2
