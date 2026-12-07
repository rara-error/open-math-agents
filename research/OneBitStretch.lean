import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R3_H1_R1

/-! Finite hybrid proof for fixed-state one-bit stretch, with a single randomized
distinguisher. The accumulator stores the emitted bits in reverse order. -/
namespace OneBitStretch
abbrev Word := List Bool
abbrev Step := Word → Word × Bool

def avg : ℕ → (Word → ℚ) → ℚ
  | 0, F => F []
  | k+1, F => (avg k (fun w => F (false::w)) + avg k (fun w => F (true::w))) / 2

lemma avg_const (k : ℕ) (a : ℚ) : avg k (fun _ => a) = a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [avg, ih]

lemma avg_congr (k : ℕ) {F G : Word → ℚ} (h : ∀ w, w.length = k → F w = G w) :
    avg k F = avg k G := by
  induction k generalizing F G with
  | zero => exact h [] rfl
  | succ k ih =>
    unfold avg
    rw [ih (F := fun w => F (false::w)) (G := fun w => G (false::w))
          (fun w hw => h _ (by simp [hw])),
        ih (F := fun w => F (true::w)) (G := fun w => G (true::w))
          (fun w hw => h _ (by simp [hw]))]

lemma avg_add (k : ℕ) (F G : Word → ℚ) :
    avg k (fun w => F w + G w) = avg k F + avg k G := by
  induction k generalizing F G with
  | zero => rfl
  | succ k ih => simp only [avg, ih]; ring

lemma avg_div (k : ℕ) (F : Word → ℚ) (c : ℚ) :
    avg k (fun w => F w / c) = avg k F / c := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => simp only [avg, ih]; ring

lemma avg_sum (k t : ℕ) (F : ℕ → Word → ℚ) :
    avg k (fun w => ∑ i ∈ Finset.range t, F i w) = ∑ i ∈ Finset.range t, avg k (F i) := by
  induction t with
  | zero => simp [avg_const]
  | succ t ih => simp only [Finset.sum_range_succ, avg_add, ih]

lemma avg_append (a b : ℕ) (F : Word → ℚ) :
    avg (a+b) F = avg a (fun x => avg b (fun y => F (x++y))) := by
  induction a generalizing F with
  | zero => simp [avg]
  | succ a ih => simp only [Nat.succ_add, avg, ih, List.cons_append]

lemma avg_take (n k : ℕ) (h : k ≤ n) (F : Word → ℚ) :
    avg n (fun w => F (w.take k)) = avg k F := by
  conv_lhs => rw [show n = k + (n-k) by omega, avg_append]
  apply avg_congr
  intro w hw
  simp [← hw, avg_const]

def run (step : Step) : ℕ → Word → Word → Word
  | 0, s, w => s ++ w
  | i+1, s, w => run step i (step s).1 ((step s).2::w)

def generator (step : Step) (s : Word) := run step s.length s []

lemma run_length {step : Step} (len : ∀ s, (step s).1.length = s.length)
    (i : ℕ) (s w : Word) : (run step i s w).length = s.length + i + w.length := by
  induction i generalizing s w with
  | zero => simp [run]
  | succ i ih => rw [run, ih, len, List.length_cons]; omega

theorem doubles {step : Step} (len : ∀ s, (step s).1.length = s.length) (s : Word) :
    (generator step s).length = 2*s.length := by simp [generator, run_length len]; omega

def hybrid (step : Step) (D : Word → ℚ) (n t i : ℕ) :=
  avg n (fun s => avg (t-i) (fun w => D (run step i s w)))

def pivot (step : Step) (D : Word → ℚ) (t i : ℕ) (z : Word × Bool) :=
  avg (t-(i+1)) (fun w => D (run step i z.1 (z.2::w)))

def real (step : Step) (n : ℕ) (T : Word × Bool → ℚ) := avg n (fun s => T (step s))
def ideal (n : ℕ) (T : Word × Bool → ℚ) :=
  avg n (fun s => (T (s,false) + T (s,true))/2)

lemma adjacent (step : Step) (D : Word → ℚ) (n t i : ℕ) (hi : i<t) :
    real step n (pivot step D t i) - ideal n (pivot step D t i) =
      hybrid step D n t (i+1) - hybrid step D n t i := by
  have shift : t-i = (t-(i+1))+1 := by omega
  unfold real ideal pivot hybrid
  rw [shift]
  rfl

def mixture (step : Step) (D : Word → ℚ) (t M : ℕ) (z : Word × Bool) :=
  (∑ i ∈ Finset.range t, pivot step D t i z) / M

lemma ideal_mixture (step : Step) (D : Word → ℚ) (n t M : ℕ) :
    ideal n (mixture step D t M) = (∑ i ∈ Finset.range t, ideal n (pivot step D t i)) / M := by
  unfold ideal mixture
  simp_rw [← add_div, ← Finset.sum_add_distrib]
  simp_rw [div_right_comm _ (M:ℚ) 2, Finset.sum_div, avg_div, avg_sum]
  simp_rw [avg_div]

theorem hybrid_identity (step : Step) (D : Word → ℚ) (n t M : ℕ) :
    real step n (mixture step D t M) - ideal n (mixture step D t M) =
    (avg n (fun s => D (run step t s [])) - avg (n+t) D) / M := by
  rw [ideal_mixture]
  unfold real mixture
  rw [avg_div, avg_sum, ← sub_div, ← Finset.sum_sub_distrib]
  have sumSteps (j : ℕ) (hj : j ≤ t) :
      (∑ i ∈ Finset.range j, (real step n (pivot step D t i) - ideal n (pivot step D t i))) =
      hybrid step D n t j - hybrid step D n t 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih (by omega), adjacent step D n t j (by omega)]
      ring
  change (∑ i ∈ Finset.range t, (real step n (pivot step D t i) - ideal n (pivot step D t i))) / M = _
  rw [sumSteps t le_rfl, avg_append]
  simp [hybrid, run, avg]

/-- A big-endian selector using exactly k bits on its sampled inputs. -/
def index : ℕ → Word → ℕ
  | k+1, b::bs => (if b then 2^k else 0) + index k bs
  | _, _ => 0

lemma index_sum (k a : ℕ) (F : ℕ → ℚ) :
    avg k (fun w => F (a+index k w)) =
      (∑ i ∈ Finset.range (2^k), F (a+i)) / 2^k := by
  induction k generalizing a with
  | zero => simp [avg,index]
  | succ k ih =>
    simp only [avg,index, Bool.false_eq_true, if_false, if_true, zero_add, ← Nat.add_assoc, ih]
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add, pow_succ]
    simp only [← Nat.add_assoc]
    ring

/-- Randomized test: choose one round, fill its preceding random bits, then
run the remaining genuine rounds. An index beyond the number of rounds rejects. -/
def test (step : Step) (D : Word → Word → Bool) (t k : ℕ) (z : Word × Bool)
    (selector pad coins : Word) : Bool :=
  let i := index k selector
  if i<t then D (run step i z.1 (z.2 :: pad.take (t-(i+1)))) coins else false

def score (D : Word → Word → Bool) (c : ℕ) (y : Word) :=
  avg c (fun r => if D y r then 1 else 0)

def testScore (step : Step) (D : Word → Word → Bool) (t k c : ℕ) (z : Word × Bool) :=
  avg k fun sel => avg t fun pad => avg c fun r => if test step D t k z sel pad r then 1 else 0

theorem test_score (step : Step) (D : Word → Word → Bool) (t k c : ℕ) (hk : t ≤ 2^k) (z : Word × Bool) :
    testScore step D t k c z = mixture step (score D c) t (2^k) z := by
  let F := fun i => if i<t then pivot step (score D c) t i z else 0
  have eval (sel : Word) : (avg t fun pad => avg c fun r => if test step D t k z sel pad r then 1 else 0) =
      F (index k sel) := by
    by_cases h : index k sel < t
    · simp only [test, h, if_true, F, pivot, score]
      exact avg_take t (t-(index k sel+1)) (Nat.sub_le ..)
        (fun w => score D c (run step (index k sel) z.1 (z.2::w)))
    · simp [test,h,F,avg_const]
  unfold testScore
  simp_rw [eval]
  have hi := index_sum k 0 F
  simp only [Nat.zero_add] at hi
  rw [hi]
  unfold mixture
  rw [Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  rw [show 2^k = t + (2^k-t) by omega, Finset.sum_range_add]
  have head : ∑ i ∈ Finset.range t, F i = ∑ i ∈ Finset.range t, pivot step (score D c) t i z := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [F,Finset.mem_range.mp hi]
  rw [head]
  simp [F]

theorem randomized_gap (step : Step) (D : Word → Word → Bool) (n t k c : ℕ) (hk : t ≤ 2^k) :
    real step n (testScore step D t k c) - ideal n (testScore step D t k c) =
    (avg n (fun s => score D c (run step t s [])) - avg (n+t) (score D c)) / 2^k := by
  have funEq : testScore step D t k c = mixture step (score D c) t (2^k) := funext (test_score step D t k c hk)
  rw [funEq]
  simpa using hybrid_identity step (score D c) n t (2^k)

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Arg := ℕ × Word × Word

def enc (p : Arg) :=
  List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some

def headTail (n : ℕ) : Bits (n+1) ≃ Bool × Bits n where
  toFun x := (x 0,fun i => x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by rcases p with ⟨b,x⟩; rfl

lemma avg_count (n : ℕ) (F : Word → ℚ) :
    avg n F = (∑ x : Bits n, F (List.ofFn x)) / 2^n := by
  induction n generalizing F with
  | zero => simp [avg, Bits]
  | succ n ih =>
    have split := (headTail n).symm.sum_comp (fun x => F (List.ofFn x))
    rw [← split, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [headTail, Equiv.coe_fn_symm_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    rw [avg, ih, ih, pow_succ]
    ring

def prob (n c : ℕ) (F : Word → Word → Bool) : ℚ :=
  ((Finset.univ.filter fun p : Bits n × Bits c => F (List.ofFn p.1) (List.ofFn p.2) = true).card : ℚ) /
    2^(n+c)

lemma prob_avg (n c : ℕ) (F : Word → Word → Bool) :
    prob n c F = avg n (score F c) := by
  classical
  unfold prob
  rw [show ((Finset.univ.filter fun p : Bits n × Bits c => F (List.ofFn p.1) (List.ofFn p.2) = true).card : ℚ) =
      ∑ p : Bits n × Bits c, if F (List.ofFn p.1) (List.ofFn p.2) then (1:ℚ) else 0 by simp,
    Fintype.sum_prod_type, avg_count]
  unfold score
  simp_rw [avg_count]
  rw [← Finset.sum_div, div_div, pow_add, mul_comm ((2:ℚ)^c)]

def gap (g : Word → Word) (D : Arg → Bool) (n out c : ℕ) : ℚ :=
  prob n c (fun x r => D (n,g x,r)) - prob out c (fun y r => D (n,y,r))

def emit (step : Step) (s : Word) := (step s).2 :: (step s).1

def flat (step : Step) (D : Arg → Bool) (p : Arg) : Bool :=
  let n := p.1
  let y := p.2.1
  let r := p.2.2
  test step (fun y r => D (n,y,r)) n (Nat.clog 2 n) (y.tail,y.headD false)
    ((r.take n).take (Nat.clog 2 n)) ((r.drop n).take n) (r.drop (n+n))

lemma clog_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (by simpa using (Nat.lt_two_pow_self (n := n)).le)

lemma flat_score (step : Step) (D : Arg → Bool) (n c : ℕ) (z : Word × Bool) :
    avg (n+(n+c)) (fun r => if flat step D (n,z.2::z.1,r) then 1 else 0) =
      testScore step (fun y r => D (n,y,r)) n (Nat.clog 2 n) c z := by
  rw [avg_append]
  unfold testScore
  rw [← avg_take n _ (clog_le n)]
  apply avg_congr
  intro sel hs
  rw [avg_append]
  apply avg_congr
  intro pad hp
  apply avg_congr
  intro r _
  have same : sel.length = pad.length := hs.trans hp.symm
  simp [flat, ← hs]
  simp [same]

def factor (n : ℕ) := 2^(Nat.clog 2 n)

theorem counted_gap (step : Step) (D : Arg → Bool) (n c : ℕ) :
    gap (emit step) (flat step D) n (n+1) (n+(n+c)) =
      gap (generator step) D n (2*n) c / factor n := by
  let T := fun y r => D (n,y,r)
  let B := testScore step T n (Nat.clog 2 n) c
  have a : prob n (n+(n+c)) (fun x r => flat step D (n,emit step x,r)) = real step n B := by
    rw [prob_avg]
    exact avg_congr _ (fun x _ => flat_score step D n c (step x))
  have b : prob (n+1) (n+(n+c)) (fun y r => flat step D (n,y,r)) = ideal n B := by
    rw [prob_avg, avg]
    unfold ideal
    rw [avg_div, avg_add]
    congr 1
    apply congrArg₂ (·+·) <;> apply avg_congr <;> intro s _
    · exact flat_score step D n c (s,false)
    · exact flat_score step D n c (s,true)
  have gen : prob n c (fun x r => D (n,generator step x,r)) =
      avg n (fun s => score T c (run step n s [])) := by
    rw [prob_avg]
    apply avg_congr
    intro s hs
    simp [generator,hs,score,T]
  unfold gap
  rw [a,b,gen,prob_avg,show 2*n=n+n by omega]
  simpa [factor,B,T] using randomized_gap step T n n (Nat.clog 2 n) c (Nat.le_pow_clog (by decide) n)

/-- The only machine-model obligations remaining for this explicit amplification:
uniformly iterate the one-bit engine and implement the displayed hybrid test. -/
def Machines : Prop :=
  ∀ step : Step, Nonempty (Turing.TM2ComputableInPolyTime id id (emit step)) →
    (∀ s, (step s).1.length = s.length) →
    Nonempty (Turing.TM2ComputableInPolyTime id id (generator step)) ∧
    ∀ D : Arg → Bool, Nonempty (Turing.TM2ComputableInPolyTime enc (fun b => [b]) D) →
      Nonempty (Turing.TM2ComputableInPolyTime enc (fun b => [b]) (flat step D))

theorem amplification_of_machines (h : Machines) :
    OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3_H1_R1.H2 := by
  intro step he len
  obtain ⟨hg,htest⟩ := h step he len
  refine ⟨generator step,hg,doubles len,?_⟩
  intro D p hp
  refine ⟨flat step D,htest D hp,fun n => ?_⟩
  change gap (emit step) (flat step D) n (n+1) (n+(n+p.eval n)) =
    gap (generator step) D n (2*n) (p.eval n) / (2:ℚ)^(Nat.clog 2 n)
  simpa only [factor, Nat.cast_pow, Nat.cast_ofNat] using counted_gap step D n (p.eval n)

theorem doubling_of_one_bit
    (oneBit : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3_H1_R1.H1) (machines : Machines) :
    OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3.H1 :=
  OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3_H1_R1.main oneBit (amplification_of_machines machines)

#print axioms counted_gap
#print axioms amplification_of_machines
#print axioms doubling_of_one_bit
end OneBitStretch
