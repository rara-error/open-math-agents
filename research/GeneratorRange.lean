import VerifiedR3H2

/-! The image of a secure length-doubling generator is an NP language outside BPP.
VerifiedR3H2 is the submitted R3.H2 file at commit 305dd3ba3e004be0f33c65d01bfcc40a78d79dd2.
It supplies the finite-alphabet scanner and the canonical polynomial-time combinators. -/
namespace GeneratorRange
open Turing ComplexityTheory BoundedWitnessReduction
open OneWaySeparation.Input (Arg inputCode)
open BoundedWitnessReduction.PrefixVerifier (singleBit fieldBit encode frame)
open scoped BigOperators

abbrev Word := List Bool
abbrev Bits (n : ℕ) := Fin n → Bool

noncomputable def language (g : Word → Word) (y : Word) : Bool := by
  classical
  exact decide (∃ x, g x = y)

lemma language_iff (g : Word → Word) (y : Word) :
    language g y = true ↔ ∃ x, g x = y := by classical simp [language]

lemma rangeNP {g : Word → Word} (hg : Nonempty (TM2ComputableInPolyTime id id g))
    (stretch : ∀ x, (g x).length = 2*x.length) : language g ∈ NP := by
  refine ⟨Polynomial.X, OneWaySeparation.verifies g,
    OneWaySeparation.verifies_poly (OneWaySeparation.canonical_of_raw hg), ?_⟩
  intro y
  rw [language_iff]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x, by simp [stretch]; omega, by simp [OneWaySeparation.verifies]⟩
  · rintro ⟨x,_,hx⟩
    exact ⟨x, (of_decide_eq_true hx).symm⟩

def project : R3Verifier.Scan.Trans (Option Bool) Bool R3Verifier.Field where
  start := .budget
  next
    | .budget, none => (.image,[])
    | .budget, some _ => (.budget,[])
    | .image, none => (.coins,[false])
    | .image, some b => (.image,fieldBit b)
    | .coins, some b => (.coins,singleBit b)
    | .coins, none => (.coins,[])
  bound := 6
  bounded q a := by cases q <;> rcases a with _ | (_ | _) <;> decide

private theorem coins (r : Word) : R3Verifier.Scan.scan project .coins (r.map some) = encode r := by
  induction r with
  | nil => rfl
  | cons b r ih => exact congrArg (singleBit b ++ ·) ih

private theorem image (w r : Word) :
    R3Verifier.Scan.scan project .image (w.map some ++ none :: r.map some) = frame w (encode r) := by
  induction w with
  | nil => exact congrArg (false :: ·) (coins r)
  | cons b w ih => exact congrArg (fieldBit b ++ ·) ih

private theorem budget (n : ℕ) (w r : Word) :
    R3Verifier.Scan.scan project .budget (List.replicate n (some true) ++ none :: (w.map some ++ none :: r.map some)) =
    frame w (encode r) := by
  induction n with
  | zero => exact image w r
  | succ n ih => simpa only [List.replicate_succ, List.cons_append, R3Verifier.Scan.scan, project, List.nil_append] using ih

theorem testPoly {R : Word × Word → Bool} (h : IsPolyTime R) :
    Nonempty (TM2ComputableInPolyTime inputCode (fun b : Bool => [b]) (fun p : Arg => R p.2)) := by
  have ok (p : Arg) : R3Verifier.Scan.scan project .budget (inputCode p) = BitstringEncoding.bitEncode p.2 := by
    rcases p with ⟨n,w,r⟩
    change _ = frame w (encode r)
    simpa only [inputCode, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using budget n w r
  obtain ⟨m⟩ := h
  exact ⟨TM2Composition.compComputable (R3Verifier.Scan.machine (f := fun p : Arg => p.2) project ok) m⟩

def rate {n : ℕ} (f : Bits n → Bool) : ℚ :=
  ((Finset.univ.filter fun x => f x = true).card : ℚ) / 2^n

def joint {n m : ℕ} (f : Bits n → Bits m → Bool) : ℚ :=
  ((Finset.univ.filter fun p : Bits n × Bits m => f p.1 p.2 = true).card : ℚ) / 2^(n+m)

lemma split_rate {n m : ℕ} (f : Bits n → Bits m → Bool) :
    joint f = (∑ x, rate (f x)) / 2^n := by
  classical
  have expand {α : Type} [Fintype α] (p : α → Bool) :
      ((Finset.univ.filter fun x => p x = true).card : ℚ) = ∑ x, if p x = true then (1:ℚ) else 0 := by simp
  unfold joint rate
  rw [expand, Fintype.sum_prod_type]
  simp_rw [← expand]
  rw [← Finset.sum_div, div_div, pow_add, mul_comm ((2:ℚ)^m)]

lemma rate_le_one {n : ℕ} (f : Bits n → Bool) : rate f ≤ 1 := by
  apply (div_le_one (by positivity)).2
  have h := Finset.card_filter_le (s := (Finset.univ : Finset (Bits n))) (fun x => f x = true)
  exact_mod_cast (by simpa [Bits] using h : (Finset.univ.filter fun x => f x = true).card ≤ 2^n)

lemma rate_compl {n : ℕ} (f : Bits n → Bool) : rate (fun x => !(f x)) + rate f = 1 := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Bits n))) (p := fun x => f x = true)
  have total : (Finset.univ.filter (fun x => (!f x) = true)).card +
      (Finset.univ.filter (fun x => f x = true)).card = 2^n := by
    simpa [Bits, Nat.add_comm, Bool.not_eq_true] using h
  unfold rate
  rw [← add_div, ← Nat.cast_add, total, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

lemma range_count (g : Word → Word) (stretch : ∀ x, (g x).length = 2*x.length) (n : ℕ) :
    (Finset.univ.filter fun y : Bits (2*n) => language g (List.ofFn y) = true).card ≤ 2^n := by
  classical
  let outputs := Finset.univ.image (fun x : Bits n => g (List.ofFn x))
  apply le_trans (b := outputs.card)
  · apply Finset.card_le_card_of_injOn List.ofFn
    · intro y hy
      obtain ⟨x,hx⟩ := (language_iff _ _).1 (Finset.mem_filter.mp hy).2
      have len := congrArg List.length hx
      rw [stretch, List.length_ofFn] at len
      obtain ⟨z,hz⟩ := OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3.fixed_length x n (by omega)
      exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz ▸ hx⟩
    · intro a _ b _ h; exact List.ofFn_injective h
  · simpa [outputs, Bits] using (Finset.card_image_le (s := Finset.univ) (f := fun x : Bits n => g (List.ofFn x)))

def correctRate (L : Word → Bool) (R : Word × Word → Bool) (m : ℕ) (y : Word) : ℚ :=
  rate (fun r : Bits m => decide (R (y, List.ofFn r) = L y))

def experiment (g : Word → Word) (R : Word × Word → Bool) (n m : ℕ) : ℚ :=
  joint (fun (x : Bits n) (r : Bits m) => R (g (List.ofFn x),List.ofFn r)) -
  joint (fun (x : Bits (2*n)) (r : Bits m) => R (List.ofFn x,List.ofFn r))

set_option maxHeartbeats 800000 in
theorem gap_of_accuracy {g : Word → Word} (stretch : ∀ x, (g x).length = 2*x.length)
    (R : Word × Word → Bool) (n m : ℕ)
    (good : ∀ y : Word, y.length = 2*n → (2:ℚ)/3 ≤ correctRate (language g) R m y) :
    1/3 - 1/(2:ℚ)^n ≤ experiment g R n m := by
  let acc := fun y : Word => rate (fun r : Bits m => R (y,List.ofFn r))
  have hit (x : Bits n) : (2:ℚ)/3 ≤ acc (g (List.ofFn x)) := by
    have mem : language g (g (List.ofFn x)) = true := (language_iff _ _).mpr ⟨_,rfl⟩
    simpa [correctRate, acc, mem] using good (g (List.ofFn x)) (by rw [stretch, List.length_ofFn])
  have bound (x : Bits (2*n)) : acc (List.ofFn x) ≤
      1/3 + (if language g (List.ofFn x) = true then 1 else 0) := by
    cases h : language g (List.ofFn x) with
    | true =>
      have := rate_le_one (fun r : Bits m => R (List.ofFn x,List.ofFn r))
      dsimp [acc]; norm_num; linarith
    | false =>
      have hcorrect := good (List.ofFn x) (by simp)
      have heq : correctRate (language g) R m (List.ofFn x) =
          rate (fun r : Bits m => !R (List.ofFn x, List.ofFn r)) := by
        unfold correctRate
        congr 1
        funext r
        rw [h]
        cases R (List.ofFn x, List.ofFn r) <;> rfl
      rw [heq] at hcorrect
      have hc := rate_compl (fun r : Bits m => R (List.ofFn x,List.ofFn r))
      dsimp [acc]; norm_num; linarith
  have hlo := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hit x)
  have hhi := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
  simp [Bits, Finset.sum_add_distrib] at hlo hhi
  have cnt : ((Finset.univ.filter fun y : Bits (2*n) => language g (List.ofFn y) = true).card : ℚ)
      ≤ 2^n := by exact_mod_cast range_count g stretch n
  have low : (2:ℚ)/3 ≤ (∑ x : Bits n, acc (g (List.ofFn x))) / 2^n := by
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have hi : (∑ x : Bits (2*n), acc (List.ofFn x)) / 2^(2*n) ≤ 1/3 + 1/(2:ℚ)^n := by
    apply (div_le_iff₀ (by positivity)).2
    have hpow : (2:ℚ)^(2*n) = 2^n * 2^n := by rw [two_mul, pow_add]
    have cancel : (1 / (2:ℚ)^n) * 2^(2*n) = 2^n := by rw [hpow]; field_simp
    rw [add_mul, cancel]
    linarith
  unfold experiment
  rw [split_rate, split_rate]
  change _ ≤ (∑ x : Bits n, acc (g (List.ofFn x))) / 2^n -
    (∑ x : Bits (2*n), acc (List.ofFn x)) / 2^(2*n)
  linarith

def HardLengths (L : Word → Bool) : Prop :=
  ∀ (R : Word × Word → Bool) (p : Polynomial ℕ), IsPolyTime R →
    ∃ N, ∀ n ≥ N, ∃ y : Word, y.length = 2*n ∧ correctRate L R (p.eval (2*n)) y < 2/3

/-- Security restricted to tests of the challenge and coins. Every R3.H1 witness fools these tests. -/
def Fools (g : Word → Word) : Prop :=
  ∀ (R : Word × Word → Bool) (p : Polynomial ℕ), IsPolyTime R →
    ∀ k : ℕ, ∃ N, ∀ n ≥ N, experiment g R n (p.eval n) < 1/(2*(n:ℚ)^k)

theorem hard_of_fools {g : Word → Word} (stretch : ∀ x, (g x).length = 2*x.length)
    (security : Fools g) : HardLengths (language g) := by
  intro R p hR
  let coins := p.comp (2*Polynomial.X)
  have coinLen (n : ℕ) : coins.eval n = p.eval (2*n) := by simp [coins, Polynomial.eval_comp]
  obtain ⟨N,secure⟩ := security R coins hR 1
  refine ⟨max N 4, fun n hn => ?_⟩
  by_contra! ok
  have lower := gap_of_accuracy stretch R n (p.eval (2*n)) ok
  have upper := secure n (le_trans (le_max_left ..) hn)
  change experiment g R n (coins.eval n) < 1/(2*(n:ℚ)^1) at upper
  rw [coinLen, pow_one] at upper
  have hn4 : 4 ≤ n := le_trans (le_max_right ..) hn
  have hnq : (4:ℚ) ≤ n := by exact_mod_cast hn4
  have power : (16:ℚ) ≤ 2^n := by
    calc (16:ℚ) = 2^(4:ℕ) := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn4
  have tiny := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<16) power
  have small := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<8)
    (show (8:ℚ) ≤ 2*n by linarith)
  linarith

theorem secure_range (h : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3.H1) :
    ∃ g : Word → Word, language g ∈ NP ∧ HardLengths (language g) := by
  obtain ⟨g,hg,stretch,secure⟩ := h
  refine ⟨g,rangeNP hg stretch,hard_of_fools stretch ?_⟩
  exact fun R p hR => secure (fun z : Arg => R z.2) p (testPoly hR)

theorem hard_outside_BPP {L : Word → Bool} (h : HardLengths L) : L ∉ BPP := by
  rintro ⟨p,R,hR,good⟩
  obtain ⟨N,hN⟩ := h R p hR
  obtain ⟨y,hy,fail⟩ := hN N le_rfl
  have ok := good y
  change (2:ℚ)/3 ≤ ((Finset.univ.filter fun r : Bits (p.eval y.length) =>
    R (y,List.ofFn r) = L y).card : ℚ) / 2^(p.eval y.length) at ok
  rw [hy] at ok
  have also : (2:ℚ)/3 ≤ correctRate L R (p.eval (2*N)) y := by
    simpa [correctRate, rate] using ok
  exact (not_lt_of_ge also) fail

theorem separation (h : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3.H1) :
    ∃ g : Word → Word, language g ∈ NP ∧ language g ∉ BPP := by
  obtain ⟨g,hnp,hard⟩ := secure_range h
  exact ⟨g,hnp,hard_outside_BPP hard⟩

#print axioms secure_range
#print axioms separation
namespace TwoBitMachine
variable {Q : Type} [Fintype Q] [DecidableEq Q]
abbrev Rule (Q : Type) := Q → Bool → Q × (Bool × Bool)
variable (step : Rule Q)

def generate (q : Q) : Word → Word
  | [] => []
  | bit :: rest =>
    let (next,a,b) := step q bit
    a :: b :: generate next rest

def advance (S : Finset Q) (a b : Bool) : Finset Q :=
  S.biUnion fun q => (Finset.univ.filter fun t : Bool => (step q t).2 = (a,b)).image
    (fun t => (step q t).1)

omit [Fintype Q] in
lemma advance_iff (S : Finset Q) (a b : Bool) (q' : Q) :
    q' ∈ advance step S a b ↔ ∃ q ∈ S, ∃ t, (step q t).2 = (a,b) ∧ (step q t).1 = q' := by
  simp [advance]

def parse (S : Finset Q) : Word → Bool
  | [] => decide S.Nonempty
  | [_] => false
  | a :: b :: tail => parse (advance step S a b) tail

theorem parse_spec (S : Finset Q) (y : Word) :
    parse step S y = true ↔ ∃ q ∈ S, ∃ x, generate step q x = y := by
  match y with
  | [] =>
    constructor
    · intro h
      obtain ⟨q,hq⟩ := of_decide_eq_true h
      exact ⟨q,hq,[],rfl⟩
    · rintro ⟨q,hq,_,_⟩
      exact decide_eq_true ⟨q,hq⟩
  | [a] =>
    constructor
    · intro h; contradiction
    · rintro ⟨q,_,(_|t),h⟩ <;> simp [generate] at h
  | a :: b :: tail =>
    change parse step (advance step S a b) tail = true ↔ _
    rw [parse_spec _ tail]
    constructor
    · rintro ⟨q',hq',x,hx⟩
      obtain ⟨q,hq,t,hab,hnext⟩ := (advance_iff step S a b q').mp hq'
      exact ⟨q,hq,t::x,by simp [generate, hab, hnext, hx]⟩
    · rintro ⟨q,hq,x,hx⟩
      cases x with
      | nil => contradiction
      | cons t x =>
        have eqs := List.cons.inj hx
        have rest := List.cons.inj eqs.2
        exact ⟨(step q t).1, (advance_iff step S a b _).mpr
          ⟨q,hq,t, Prod.ext eqs.1 rest.1,rfl⟩,x,rest.2⟩
termination_by y.length

open BoundedWitnessReduction.Local
def recognizer (initial : Q) : Scanner where
  Q := Finset Q × Option Bool
  initial := ({initial}, none)
  read s b := match s.2 with
    | none => ((s.1,some b),[])
    | some a => ((advance step s.1 a b,none),[])
  finish s := [decide (s.2 = none ∧ s.1.Nonempty)]

private lemma scan_parse (initial : Q) (S : Finset Q) (y : Word) :
    (recognizer step initial).scan (S,none) y = [parse step S y] := by
  match y with
  | [] => simp [Scanner.scan,recognizer,parse]
  | [a] => simp [Scanner.scan,recognizer,parse]
  | a :: b :: tail =>
    exact scan_parse initial (advance step S a b) tail
termination_by y.length

theorem rangeP (initial : Q) : language (generate step initial) ∈ P := by
  have raw : Poly id (fun b : Bool => [b]) (language (generate step initial)) := by
    apply (recognizer step initial).polynomial
    intro y
    change (recognizer step initial).scan ({initial},none) y = _
    rw [scan_parse]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [parse_spec, language_iff]
  exact compose OneWaySeparation.rawDecode raw

end TwoBitMachine

theorem poly_not_hard {L : Word → Bool} (h : L ∈ P) : ¬ HardLengths L := by
  intro hard
  apply hard_outside_BPP hard
  refine ⟨0, fun p : Word × Word => L p.1,
    PolyTimeSqrtH4Proof.isPolyTime_comp (f := Prod.fst) (g := L) PolyTimeSqrtH4Proof.isPolyTime_fst h,?_⟩
  intro y
  norm_num [Bits]

theorem excludes_two_bit_machine {Q : Type} [Fintype Q] [DecidableEq Q]
    (step : TwoBitMachine.Rule Q) (initial : Q) :
    ¬ HardLengths (language (TwoBitMachine.generate step initial)) :=
  poly_not_hard (TwoBitMachine.rangeP step initial)

#print axioms excludes_two_bit_machine
theorem generate_length {Q : Type} (step : TwoBitMachine.Rule Q) (q : Q) (x : Word) :
    (TwoBitMachine.generate step q x).length = 2*x.length := by
  induction x generalizing q with
  | nil => rfl
  | cons b xs ih =>
    change (TwoBitMachine.generate step (step q b).1 xs).length + 1 + 1 = 2*(xs.length+1)
    rw [ih]
    omega

theorem two_bit_machine_not_secure {Q : Type} [Fintype Q] [DecidableEq Q]
    (step : TwoBitMachine.Rule Q) (initial : Q) : ¬ Fools (TwoBitMachine.generate step initial) :=
  fun h => excludes_two_bit_machine step initial (hard_of_fools (generate_length step initial) h)

#print axioms TwoBitMachine.rangeP
#print axioms two_bit_machine_not_secure
end GeneratorRange
