import HybridPreprocessing

/-! Unary operations for the hybrid tester layout. -/
namespace HybridLayout
open Turing ComplexityTheory BoundedWitnessReduction BoundedWitnessReduction.Local
open PolyTimeSqrtH4Proof OneBitIteration HybridPreprocessing

private theorem chain {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
    (f : A → B) (g : B → C) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun a => g (f a)) := isPolyTime_comp hf hg

private lemma liftScanner (S : Scanner) : IsPolyTime S.output :=
  OneWaySeparation.canonical_of_raw (S.polynomial (fun _ => rfl))

private lemma var1 : IsPolyTime (fun v : Data => v.1) := isPolyTime_fst
private lemma var2 : IsPolyTime (fun v : Data => v.2.1) :=
  chain Prod.snd Prod.fst isPolyTime_snd isPolyTime_fst
private lemma var3 : IsPolyTime (fun v : Data => v.2.2) :=
  chain Prod.snd Prod.snd isPolyTime_snd isPolyTime_snd

private lemma pairMap {A : Type} [BitstringEncoding A] (f g : A → W) (op : W × W → W)
    (hf : IsPolyTime f) (hg : IsPolyTime g) (ho : IsPolyTime op) :
    IsPolyTime (fun x => op (f x,g x)) :=
  chain (fun x => (f x,g x)) op (isPolyTime_pair hf hg) ho

private def firstScanner : Scanner where
  Q := Bool
  initial := true
  read flag b := (false,if flag then [b] else [])
  finish _ := []

private lemma firstP : IsPolyTime (fun w : W => w.take 1) := by
  have no (w : W) : firstScanner.scan false w = [] := by
    induction w with
    | nil => rfl
    | cons b t ih => exact ih
  have eq : firstScanner.output = (fun w : W => w.take 1) := by
    funext w
    cases w with
    | nil => rfl
    | cons b t => exact congrArg (b :: ·) (no t)
  rw [← eq]; exact liftScanner _

private lemma loopP (op : Loop.Update) (hop : IsPolyTime op)
    (grow : ∀ x s f, (op (x,s,f)).length ≤ s.length+1) {A : Type} [BitstringEncoding A]
    (fixed start fuel : A → W) (hx : IsPolyTime fixed) (hs : IsPolyTime start) (hf : IsPolyTime fuel) :
    IsPolyTime (fun a => Loop.run op (fixed a) (fuel a) (start a)) :=
  chain (fun a => (start a,fixed a,fuel a))
    (fun z : Data => Loop.run op z.2.1 z.2.2 z.1)
    (isPolyTime_pair hs (isPolyTime_pair hx hf)) (Iteration.runPoly op hop grow)

/-- Take as many bits of the second word as there are symbols in the first. -/
def takeBy (v : W × W) := v.2.take v.1.length

lemma takePoly : IsPolyTime takeBy := by
  let op := fun v : Data => v.2.1 ++ (dropBy (v.2.1,v.1)).take 1
  have pop := pairMap (fun v : Data => v.2.1) Prod.fst dropBy var2 var1 dropPoly
  have hp : IsPolyTime op := pairMap _ _ _ var2 (chain _ _ pop firstP) joinPoly
  have grow (x s f : W) : (op (x,s,f)).length ≤ s.length+1 := by simp [op]
  have correct (w fuel : W) (j : ℕ) : Loop.run op w fuel (w.take j) = w.take (j+fuel.length) := by
    induction fuel generalizing j with
    | nil => simp [Loop.run]
    | cons b t ih =>
      by_cases hj : j ≤ w.length
      · have adv : op (w,w.take j,t) = w.take (j+1) := by
          simp only [op,dropBy,List.length_take,Nat.min_eq_left hj]
          have slice (x : W) (i : ℕ) : x.take i ++ (x.drop i).take 1 = x.take (i+1) := by
            induction x generalizing i with
            | nil => simp
            | cons q x ih =>
              cases i with
              | zero => rfl
              | succ i => exact congrArg (q :: ·) (ih i)
          exact slice w j
        change Loop.run op w t (op (w,w.take j,t)) = _
        rw [adv, ih]; congr 1; simp; omega
      · have full : w.length ≤ j := by omega
        have same : op (w,w.take j,t) = w.take j := by simp [op,dropBy,List.take_of_length_le full]
        change Loop.run op w t (op (w,w.take j,t)) = _
        rw [same,ih, List.take_of_length_le (by omega : w.length ≤ j+t.length),
          List.take_of_length_le (by simp; omega)]
  have h := loopP op hp grow Prod.snd (fun _ : W × W => ([] : W)) Prod.fst
    isPolyTime_snd (isPolyTime_const []) isPolyTime_fst
  have eq : (fun p : W × W => Loop.run op p.2 p.1 []) = takeBy := by
    funext p; simpa [takeBy] using correct p.2 p.1 0
  rwa [eq] at h

private def mapScanner (v : Bool) : Scanner where
  Q := Unit
  initial := ()
  read _ _ := ((),[v])
  finish _ := []

lemma fillP (v : Bool) : IsPolyTime (fun w : W => List.replicate w.length v) := by
  have eq : (mapScanner v).output = fun w : W => List.replicate w.length v := by
    funext w
    change (mapScanner v).scan () w = _
    induction w with
    | nil => rfl
    | cons a w ih =>
      change v :: (mapScanner v).scan () w = _
      simpa only [List.length_cons,List.replicate_succ] using congrArg (v :: ·) ih
  rw [← eq]; exact liftScanner _

private def nonemptyScanner : Scanner where
  Q := Bool
  initial := false
  read _ _ := (true,[])
  finish q := [q]

lemma nonemptyP : IsPolyTime (fun w : W => !w.isEmpty) := by
  have already (w : W) : nonemptyScanner.scan true w = [true] := by
    induction w with
    | nil => rfl
    | cons b t ih => exact ih
  have raw : Poly id (fun b : Bool => [b]) (fun w : W => !w.isEmpty) := by
    apply nonemptyScanner.polynomial
    intro w; cases w with
    | nil => rfl
    | cons b t => exact already t
  exact compose (f := id) (g := fun w : W => !w.isEmpty) OneWaySeparation.rawDecode raw

def selector (p : W × W) : W :=
  let k := Nat.clog 2 p.1.length
  List.replicate (OneBitStretch.index k ((p.2.take p.1.length).take k)) true

theorem layout_of_selector (hs : IsPolyTime selector) : IsPolyTime layout := by
  let rem := fun p : W × W => dropBy (selector p,p.1)
  have hrem : IsPolyTime rem := pairMap _ Prod.fst dropBy hs isPolyTime_fst dropPoly
  have flag := chain rem (fun w => !w.isEmpty) hrem nonemptyP
  have tailP : IsPolyTime (fun w : W => w.tail) :=
    compose (g := id) OneWaySeparation.untagRaw OneWaySeparation.rawEncode
  have after : IsPolyTime (fun p : W × W => dropBy (p.1,p.2)) := dropPoly
  have mid := pairMap Prod.fst _ takeBy (isPolyTime_fst (α := W) (β := W)) after takePoly
  have prefixP := pairMap (fun p => (rem p).tail) _ takeBy (chain rem List.tail hrem tailP) mid takePoly
  have h := isPolyTime_pair flag (isPolyTime_pair hs prefixP)
  have eq : (fun p : W × W => (!(rem p).isEmpty,selector p,takeBy ((rem p).tail,takeBy (p.1,dropBy p)))) = layout := by
    funext p
    dsimp only [layout, rem,dropBy,takeBy,selector]
    simp only [List.length_tail,List.length_drop,List.length_replicate]
    congr 1
    · apply Bool.eq_iff_iff.mpr
      simp
  rwa [eq] at h

/-- Keep positions 0,2,4,... as unary markers. -/
def halve : W → W
  | [] => []
  | [_] => [true]
  | _::_::t => true :: halve t

private def halfScanner : Scanner where
  Q := Bool
  initial := true
  read b _ := (!b,if b then [true] else [])
  finish _ := []

lemma halvePoly : IsPolyTime halve := by
  rw [← funext half_eq]
  exact liftScanner _
where
  half_eq : ∀ w : W, halfScanner.output w = halve w
    | [] => rfl
    | [_] => rfl
    | _::_::t => congrArg (true :: ·) (half_eq t)

lemma halve_length (s : W) : (halve s).length = (s.length+1)/2 := by
  match s with
  | [] => rfl
  | [b] => simp [halve]
  | _::_::t =>
    change (halve t).length+1 = (t.length+1+1+1)/2
    rw [halve_length t]; omega
termination_by s.length

private def logTick (z : W) : W :=
  let u := part true z
  if valid z && !u.tail.isEmpty then pack (halve u) (true :: part false z) else z

private lemma logTickPoly : IsPolyTime logTick := by
  have tailP : IsPolyTime (fun w : W => w.tail) :=
    compose (g := id) OneWaySeparation.untagRaw OneWaySeparation.rawEncode
  have more := chain (part true) (fun w : W => !w.tail.isEmpty) (partPoly true)
    (chain List.tail (fun w : W => !w.isEmpty) tailP nonemptyP)
  have add : IsPolyTime (fun z : W => true :: part false z) :=
    pairMap (fun _ => [true]) (part false) (fun p => p.1 ++ p.2) (isPolyTime_const [true]) (partPoly false) joinPoly
  have live := pairMap (fun z => halve (part true z)) (fun z => true :: part false z)
    (fun p => pack p.1 p.2) (chain (part true) halve (partPoly true) halvePoly) add packPoly
  have cond := isPolyTime_ite validPoly more (isPolyTime_const false)
  have check : (fun z => if valid z then !(part true z).tail.isEmpty else false) =
      (fun z => valid z && !(part true z).tail.isEmpty) := by funext z; cases valid z <;> rfl
  rw [check] at cond
  exact isPolyTime_ite cond live isPolyTime_id

private lemma log_growth (z : W) : (logTick z).length ≤ z.length+1 := by
  simp only [logTick]
  split
  · rename_i h
    have hv : valid z = true := (Bool.and_eq_true_iff.mp h).1
    have he : pack (part true z) (part false z) = z := of_decide_eq_true hv
    conv_rhs => rw [← he]
    simp [pack,halve_length]; omega
  · omega

private lemma log_on (u a : W) : logTick (pack u a) =
    if !u.tail.isEmpty then pack (halve u) (true::a) else pack u a := by
  simp [logTick,valid,part_pack]

def width (u : W) := List.replicate (Nat.clog 2 u.length) true

theorem widthPoly : IsPolyTime width := by
  let op := fun z : Data => logTick z.2.1
  have time := loopP op (chain (fun z : Data => z.2.1) logTick var2 logTickPoly)
    (fun _ s _ => log_growth s) (fun _ : W => ([] : W)) (fun u => pack u []) id
    (isPolyTime_const []) (pairMap id (fun _ => []) (fun p => pack p.1 p.2)
      isPolyTime_id (isPolyTime_const []) packPoly) isPolyTime_id
  have spec (f u a : W) (hf : Nat.clog 2 u.length ≤ f.length) :
      part false (Loop.run op [] f (pack u a)) = List.replicate (Nat.clog 2 u.length) true ++ a := by
    induction f generalizing u a with
    | nil =>
      have hz : Nat.clog 2 u.length = 0 := by simpa using hf
      simp [Loop.run,part_pack,hz]
    | cons b t ih =>
      change part false (Loop.run op [] t (logTick (pack u a))) = _
      rw [log_on]
      by_cases h : 1<u.length
      · have live : (!u.tail.isEmpty) = true := by cases u with
          | nil => simp_all
          | cons q u => cases u <;> simp_all
        simp only [live, if_true]
        have recu : Nat.clog 2 u.length = Nat.clog 2 (halve u).length + 1 := by
          rw [halve_length]
          simpa using (Nat.clog_of_two_le (b := 2) (n := u.length) (by decide) h)
        rw [recu] at hf ⊢
        rw [ih (halve u) (true::a) (by simpa using hf),List.replicate_succ']
        simp
      · have hz := Nat.clog_of_right_le_one (by omega : u.length ≤ 1) 2
        have dead : u.tail.isEmpty = true := by cases u with
          | nil => simp_all
          | cons q u => cases u <;> simp_all
        simp [dead,ih u a (by rw [hz]; omega)]
  have done := chain (fun u : W => Loop.run op [] u (pack u [])) (part false) time (partPoly false)
  have eq : (fun u : W => part false (Loop.run op [] u (pack u []))) = width := by
    funext u; simpa [width] using spec u u [] (OneBitStretch.clog_le u.length)
  rwa [eq] at done

end HybridLayout
#print axioms HybridLayout.widthPoly
#print axioms HybridLayout.takePoly
#print axioms HybridLayout.layout_of_selector
