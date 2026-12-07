import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R3
import AcceptedR4H2

/-! R3.H2 of PR 195609. The scanner proof adapts the finite-tape scanner of
sjortiz (accepted R4.H2, PR 156596) to different finite input/output alphabets. -/
namespace R3Verifier
open Turing BoundedWitnessReduction

namespace Scan
inductive Tape | input | rev | out deriving DecidableEq
instance : Fintype Tape := ⟨{.input,.rev,.out}, by rintro (_|_|_) <;> simp⟩
inductive Label (Q A : Type) | read (q : Q) | emit (q : Q) (a : A) | move
  deriving DecidableEq, Fintype

structure Trans (A B Q : Type) where
  start : Q
  next : Q → A → Q × List B
  bound : ℕ
  bounded : ∀ q a, (next q a).2.length ≤ bound

variable {A B Q : Type} [Fintype A] [Fintype B] [Fintype Q]
variable [DecidableEq A] [DecidableEq Q] [Inhabited B]
variable (T : Trans A B Q)

def scan (q : Q) : List A → List B
  | [] => []
  | a :: t => (T.next q a).2 ++ scan (T.next q a).1 t

abbrev alph (A B : Type) : Tape → Type | .input => A | .rev | .out => B
abbrev V (A B : Type) := Option A × Option B
abbrev Stmt := TM2.Stmt (alph A B) (Label Q A) (V A B)
def emit (w : List B) (k : Stmt (A := A) (B := B) (Q := Q)) : Stmt (A := A) (B := B) (Q := Q) :=
  w.foldr (fun b t => .push .rev (fun _ => b) t) k

def prog : Label Q A → Stmt (A := A) (B := B) (Q := Q)
  | .read q => .pop .input (fun _ o => (o,none)) (.goto fun v =>
      match v.1 with | some a => .emit q a | none => .move)
  | .emit q a => emit (T.next q a).2 (.goto fun _ => .read (T.next q a).1)
  | .move => .pop .rev (fun _ o => (none,o)) (.branch (fun v => v.2.isSome)
      (.push .out (fun v => v.2.getD default) (.goto fun _ => .move))
      (.load (fun _ => (none,none)) .halt))

def tm : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .out
  Γ := alph A B
  Λ := Label Q A
  main := .read T.start
  σ := V A B
  initialState := (none,none)
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := prog T

def mem (i : List A) (r o : List B) : (k : Tape) → List (alph A B k)
  | .input => i | .rev => r | .out => o
@[simp] private theorem put_i (i j : List A) (r o : List B) :
    Function.update (mem i r o) .input j = mem j r o := by funext k; cases k <;> rfl
@[simp] private theorem put_r (i : List A) (r o z : List B) :
    Function.update (mem i r o) .rev z = mem i z o := by funext k; cases k <;> rfl
@[simp] private theorem put_o (i : List A) (r o z : List B) :
    Function.update (mem i r o) .out z = mem i r z := by funext k; cases k <;> rfl
@[simp] private theorem get_i (i : List A) (r o : List B) : mem i r o .input = i := rfl
@[simp] private theorem get_r (i : List A) (r o : List B) : mem i r o .rev = r := rfl
@[simp] private theorem get_o (i : List A) (r o : List B) : mem i r o .out = o := rfl

def cfg (q : Option (Label Q A)) (v : V A B) (i : List A) (r o : List B) : (tm T).Cfg :=
  ⟨q,v,mem i r o⟩

private theorem emit_eval (w : List B) (k : Stmt (A := A) (B := B) (Q := Q)) (v : V A B)
    (i : List A) (r o : List B) :
    TM2.stepAux (emit w k) v (mem i r o) = TM2.stepAux k v (mem i (w.reverse ++ r) o) := by
  induction w generalizing r with
  | nil => rfl
  | cons b t ih =>
    change TM2.stepAux (.push .rev (fun _ => b) (emit t k)) _ _ = _
    simp [TM2.stepAux, ih, List.reverse_cons, List.append_assoc]

open BoundedWitnessReduction.PrefixVerifier.Machine (Run)

private theorem read_run (q : Q) (i : List A) (a : List B) (v : V A B) :
    Run (tm T).step (cfg T (some (.read q)) v i a [])
      (cfg T (some .move) (none,none) [] ((scan T q i).reverse ++ a) []) (2*i.length+1) := by
  induction i generalizing q a v with
  | nil =>
    apply Run.one
    change some (TM2.stepAux (prog T (.read q)) v (mem [] a [])) = _
    simp [prog, TM2.stepAux, scan, cfg] <;> rfl
  | cons b t ih =>
    let z := (T.next q b).2.reverse ++ a
    have first : Run (tm T).step (cfg T (some (.read q)) v (b::t) a [])
        (cfg T (some (.emit q b)) (some b,none) t a []) 1 := by
      apply Run.one
      change some (TM2.stepAux (prog T (.read q)) v (mem (b::t) a [])) = _
      simp [prog, TM2.stepAux, cfg] <;> rfl
    have second : Run (tm T).step (cfg T (some (.emit q b)) (some b,none) t a [])
        (cfg T (some (.read (T.next q b).1)) (some b,none) t z []) 1 := by
      apply Run.one
      change some (TM2.stepAux (prog T (.emit q b)) (some b,none) (mem t a [])) = _
      simp [prog, emit_eval, TM2.stepAux, cfg, z] <;> rfl
    convert (first.trans second).trans (ih (T.next q b).1 z (some b,none)) using 1 <;>
      simp [scan, z, List.reverse_append, List.append_assoc] <;> omega

private theorem move_run (a o : List B) (v : V A B) :
    Run (tm T).step (cfg T (some .move) v [] a o) (cfg T none (none,none) [] [] (a.reverse ++ o))
      (a.length+1) := by
  induction a generalizing o v with
  | nil =>
    apply Run.one
    change some (TM2.stepAux (prog T .move) v (mem [] [] o)) = _
    simp [prog, TM2.stepAux, cfg] <;> rfl
  | cons b t ih =>
    have one : Run (tm T).step (cfg T (some .move) v [] (b::t) o)
        (cfg T (some .move) (none,some b) [] t (b::o)) 1 := by
      apply Run.one
      change some (TM2.stepAux (prog T .move) v (mem [] (b::t) o)) = _
      simp [prog, TM2.stepAux, cfg] <;> rfl
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using one.trans (ih (b::o) (none,some b))

private theorem size_le (q : Q) (i : List A) : (scan T q i).length ≤ T.bound*i.length := by
  induction i generalizing q with
  | nil => simp [scan]
  | cons a t ih =>
    simp only [scan, List.length_append, List.length_cons, Nat.mul_succ]
    have := T.bounded q a
    have := ih (T.next q a).1
    omega

noncomputable def machine {X Y : Type} {ea : X → List A} {eb : Y → List B} {f : X → Y}
    (correct : ∀ x, scan T T.start (ea x) = eb (f x)) : TM2ComputableInPolyTime ea eb f where
  tm := tm T
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C (2+T.bound) * Polynomial.X + 2
  outputsFun x := by
    apply Classical.choice
    have init : initList (tm T) (ea x) = cfg T (some (.read T.start)) (none,none) (ea x) [] [] := by
      apply congrArg (TM2.Cfg.mk _ _)
      funext k; cases k <;> rfl
    have halt : haltList (tm T) (eb (f x)) = cfg T none (none,none) [] [] (eb (f x)) := by
      apply congrArg (TM2.Cfg.mk _ _)
      funext k; cases k <;> rfl
    have h := read_run T T.start (ea x) [] (none,none)
    have h' := move_run T (scan T T.start (ea x)).reverse [] (none,none)
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h h'
    obtain ⟨k,hk,he⟩ := h.trans h'
    refine ⟨⟨⟨k,?_⟩,?_⟩⟩
    · change (flip Bind.bind (tm T).step)^[k] (some (initList _ ((ea x).map id))) =
        some (haltList _ ((eb (f x)).map id))
      erw [List.map_id, List.map_id, init, halt, ← correct x]
      exact he
    · have := size_le T T.start (ea x)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_ofNat, Nat.add_mul]
      omega

end Scan


open OneWaySeparation.Input (Arg inputCode)
open BitstringEncoding (delimit undelimit)
abbrev Word := List Bool

def binary (p : Arg) : Word :=
  delimit (List.replicate p.1 true) ++ (delimit p.2.1 ++ p.2.2)

def encoding : BitstringEncoding Arg where
  encode := binary
  decode s := do
    let (n,t) ← undelimit s
    let (y,r) ← undelimit t
    return (n.length,y,r)
  decode_encode p := by simp [binary]

inductive Field | budget | image | coins deriving DecidableEq
instance : Fintype Field := ⟨{.budget,.image,.coins}, by rintro (_|_|_) <;> simp⟩
def forward : Scan.Trans (Option Bool) Bool Field where
  start := .budget
  next
    | .budget, none => (.image,[false])
    | .image, none => (.coins,[false])
    | .coins, some b => (.coins,[b])
    | q, some b => (q,[true,b])
    | .coins, none => (.coins,[])
  bound := 2
  bounded q a := by cases q <;> rcases a with _ | (_ | _) <;> decide

private theorem fcoins (r : Word) : Scan.scan forward .coins (r.map some) = r := by
  induction r with
  | nil => rfl
  | cons b r ih => exact congrArg (b :: ·) ih

private theorem fblock (q q' : Field)
    (sep : forward.next q none = (q',[false]))
    (bit : ∀ b, forward.next q (some b) = (q,[true,b])) (w : Word) (t : List (Option Bool)) :
    Scan.scan forward q (w.map some ++ none :: t) = delimit w ++ Scan.scan forward q' t := by
  induction w with
  | nil => simp [Scan.scan, sep, delimit]
  | cons b w ih => simpa [Scan.scan, bit, delimit] using congrArg (true :: b :: ·) ih

theorem forward_ok (p : Arg) : Scan.scan forward .budget (inputCode p) = binary p := by
  rcases p with ⟨n,w,r⟩
  have hb := fblock .budget .image rfl (fun _ => rfl) (List.replicate n true)
    (w.map some ++ none :: r.map some)
  have hi := fblock .image .coins rfl (fun _ => rfl) w (r.map some)
  simpa [inputCode, binary, List.append_assoc, hi, fcoins] using hb

inductive Read | budget | budgetBit | image | imageBit | coins deriving DecidableEq
instance : Fintype Read := ⟨{.budget,.budgetBit,.image,.imageBit,.coins}, by rintro (_|_|_|_|_) <;> simp⟩
def backward : Scan.Trans Bool (Option Bool) Read where
  start := .budget
  next
    | .budget, false => (.image,[none])
    | .budget, true => (.budgetBit,[])
    | .budgetBit,b => (.budget,[some b])
    | .image,false => (.coins,[none])
    | .image,true => (.imageBit,[])
    | .imageBit,b => (.image,[some b])
    | .coins,b => (.coins,[some b])
  bound := 1
  bounded q a := by cases q <;> cases a <;> decide

private theorem bcoins (r : Word) : Scan.scan backward .coins r = r.map some := by
  induction r with
  | nil => rfl
  | cons b r ih => exact congrArg (some b :: ·) ih

private theorem bblock (q val q' : Read) (sep : backward.next q false = (q',[none]))
    (tag : backward.next q true = (val,[]))
    (bit : ∀ b, backward.next val b = (q,[some b])) (w t : Word) :
    Scan.scan backward q (delimit w ++ t) = w.map some ++ none :: Scan.scan backward q' t := by
  induction w with
  | nil => simp [Scan.scan, delimit, sep]
  | cons b w ih => simpa [Scan.scan, delimit, tag, bit] using congrArg (some b :: ·) ih

theorem backward_ok (p : Arg) : Scan.scan backward .budget (binary p) = inputCode p := by
  rcases p with ⟨n,w,r⟩
  have hb := bblock .budget .budgetBit .image rfl rfl (fun _ => rfl) (List.replicate n true)
    (delimit w ++ r)
  have hi := bblock .image .imageBit .coins rfl rfl (fun _ => rfl) w r
  simpa [binary, inputCode, List.append_assoc, hi, bcoins] using hb

open ComplexityTheory PolyTimeSqrtH4Proof
theorem verifier : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3.H2 := by
  intro g guess hg hguess
  letI : BitstringEncoding Arg := encoding
  let toBinary := Scan.machine (f := (id : Arg → Arg)) forward forward_ok
  let fromBinary := Scan.machine (f := (id : Arg → Arg)) backward backward_ok
  obtain ⟨guessMachine⟩ := hguess
  obtain ⟨encodeWord⟩ := OneWaySeparation.rawEncode
  have guessPoly : IsPolyTime guess :=
    ⟨TM2Composition.compComputable (f := guess ∘ id) (g := id) (TM2Composition.compComputable fromBinary guessMachine) encodeWord⟩
  have fields : IsPolyTime OneWaySeparation.Input.args :=
    ⟨TM2Composition.compComputable fromBinary OneWaySeparation.Input.convert⟩
  have imagePoly : IsPolyTime (fun p : Arg => p.2.1) :=
    isPolyTime_comp (f := OneWaySeparation.Input.args) (g := Prod.snd) fields isPolyTime_snd
  obtain ⟨m⟩ := isPolyTime_comp (f := fun p : Arg => (p.2.1, guess p))
    (g := OneWaySeparation.verifies g) (isPolyTime_pair imagePoly guessPoly)
    (OneWaySeparation.verifies_poly (OneWaySeparation.canonical_of_raw hg))
  have h : Nonempty (TM2ComputableInPolyTime inputCode (fun b : Bool => [b])
      (fun p : Arg => decide (p.2.1 = g (guess p)))) := ⟨TM2Composition.compComputable toBinary m⟩
  have flipTest : (fun p : Arg => decide (p.2.1 = g (guess p))) =
      (fun p : Arg => decide (g (guess p) = p.2.1)) := by
    funext p
    by_cases he : p.2.1 = g (guess p)
    · simp [he]
    · simp [he, Ne.symm he]
  rw [flipTest] at h
  exact h

end R3Verifier
#print axioms R3Verifier.verifier
