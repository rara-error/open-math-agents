import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R3

/-! Amplify pseudorandom expansion by one bit into length doubling.
The two obligations are a one-bit engine and uniform polynomial-time stretch amplification.
The latter is independent of any security assumption. -/
namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3_H1_R1
open Turing
/-- Existence of a secure engine emitting one fresh bit alongside a same-length state. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let accept := fun (l c : ℕ) (F : List Bool → List Bool → Bool) =>
    ((Finset.univ.filter fun s : (Fin l → Bool) × (Fin c → Bool) =>
      F (List.ofFn s.1) (List.ofFn s.2) = true).card : ℚ) / 2^(l+c)
  let gap := fun (g : List Bool → List Bool) (D : ℕ × List Bool × List Bool → Bool) (n l c : ℕ) =>
    accept n c (fun x r => D (n,g x,r)) - accept l c (fun y r => D (n,y,r))
  let emit := fun (step : List Bool → List Bool × Bool) (x : List Bool) => (step x).2 :: (step x).1
  ∃ step : List Bool → List Bool × Bool,
    Nonempty (TM2ComputableInPolyTime id id (emit step)) ∧
    (∀ x, (step x).1.length = x.length) ∧
    ∀ (T : ℕ × List Bool × List Bool → Bool) (p : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) T) →
      ∀ k : ℕ, ∃ N, ∀ n ≥ N, gap (emit step) T n (n+1) (p.eval n) < 1/(2*(n:ℚ)^k)
/-- Uniform stretch amplification for any efficient one-bit engine, preserving the
signed advantage exactly after padding the hybrid selector to a power of two. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let accept := fun (l c : ℕ) (F : List Bool → List Bool → Bool) =>
    ((Finset.univ.filter fun s : (Fin l → Bool) × (Fin c → Bool) =>
      F (List.ofFn s.1) (List.ofFn s.2) = true).card : ℚ) / 2^(l+c)
  let gap := fun (g : List Bool → List Bool) (D : ℕ × List Bool × List Bool → Bool) (n l c : ℕ) =>
    accept n c (fun x r => D (n,g x,r)) - accept l c (fun y r => D (n,y,r))
  let emit := fun (step : List Bool → List Bool × Bool) (x : List Bool) => (step x).2 :: (step x).1
  ∀ step : List Bool → List Bool × Bool,
    Nonempty (TM2ComputableInPolyTime id id (emit step)) →
    (∀ x, (step x).1.length = x.length) →
    ∃ G : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id G) ∧
      (∀ x, (G x).length = 2*x.length) ∧
      ∀ (D : ℕ × List Bool × List Bool → Bool) (p : Polynomial ℕ),
        Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) D) →
        ∃ T : ℕ × List Bool × List Bool → Bool,
          Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) T) ∧
          ∀ n : ℕ, gap (emit step) T n (n+1) (n+(n+p.eval n)) =
            gap G D n (2*n) (p.eval n) / (2:ℚ)^(Nat.clog 2 n)

lemma padding_bound {n : ℕ} (hn : 2 ≤ n) : 2^(Nat.clog 2 n) ≤ n*n := by
  have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (x := n) (by omega)
  have pos := Nat.clog_pos (b := 2) (n := n) (by decide) (by omega)
  have succ : (Nat.clog 2 n).pred + 1 = Nat.clog 2 n := Nat.succ_pred_eq_of_pos pos
  calc 2^(Nat.clog 2 n) = 2^((Nat.clog 2 n).pred + 1) := by rw [succ]
       _ = 2^((Nat.clog 2 n).pred) * 2 := pow_succ ..
       _ ≤ n*n := Nat.mul_le_mul hp.le hn

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3.H1 := by
  rintro ⟨step, hstep, len, secure⟩ amp
  obtain ⟨G,hG,double,reduce⟩ := amp step hstep len
  refine ⟨G,hG,double,?_⟩
  intro D p hD k
  obtain ⟨T,hT,exactLoss⟩ := reduce D p hD
  let q := Polynomial.X + (Polynomial.X + p)
  obtain ⟨N,hN⟩ := secure T q hT (k+2)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right ..) hn
  have hnpos : (0:ℚ) < n := by exact_mod_cast (show 0<n by omega)
  have small := hN n (le_trans (le_max_left ..) hn)
  have coins : q.eval n = n + (n+p.eval n) := by simp [q]
  rw [coins,exactLoss n] at small
  have hpos : 0 < (2:ℚ)^(Nat.clog 2 n) := by positivity
  apply lt_of_lt_of_le ((div_lt_iff₀ hpos).mp small)
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
  have bound : (2:ℚ)^(Nat.clog 2 n) ≤ n*n := by exact_mod_cast padding_bound hn2
  nlinarith [mul_le_mul_of_nonneg_right bound (show 0 ≤ 2*(n:ℚ)^k by positivity)]

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3_H1_R1
