import OneBitStretch
import AcceptedR4H2

/-! Compile the repeated one-bit engine from OneBitStretch into a polynomial-time TM2.
AcceptedR4H2 is the accepted R4.H2 proof at d09483c62e83500d0d8333a09a124c49a24512a4. -/
namespace OneBitIteration
open Turing ComplexityTheory BoundedWitnessReduction
open BoundedWitnessReduction.Local BoundedWitnessReduction.PrefixVerifier
open PolyTimeSqrtH4Proof
open BitstringEncoding (delimit)
abbrev W := List Bool

def pack (s w : W) := delimit s ++ w

private def packing : Rule := ⟨fun b => [true,b], fun b => [true,b], fun _ => [false]⟩
private def copying : Rule := ⟨fun b => [b], fun b => [b], fun _ => []⟩
private def firstOnly : Rule := ⟨fun b => [b], fun _ => [], fun _ => []⟩

private lemma packing_render (s : W) (seen : Bool) : packing.render seen s = delimit s := by
  induction s generalizing seen with
  | nil => rfl
  | cons b t ih => cases seen <;> exact congrArg (true :: b :: ·) (ih true)

private lemma copying_render (s : W) (seen : Bool) : copying.render seen s = s := by
  induction s generalizing seen with
  | nil => rfl
  | cons b t ih => cases seen <;> exact congrArg (b :: ·) (ih true)

private lemma first_render (s : W) : firstOnly.render true s = [] := by
  induction s with
  | nil => rfl
  | cons b t ih => exact ih

private lemma first_start (s : W) : firstOnly.render false s = s.take 1 := by
  cases s with
  | nil => rfl
  | cons b t => exact congrArg (b :: ·) (first_render t)

private lemma combinePoly (r : Rule) (f : W → W) (spec : ∀ w, r.render false w = f w) :
    IsPolyTime (fun p : W × W => f p.1 ++ p.2) := by
  have raw : Poly BitstringEncoding.bitEncode id (fun p : W × W => f p.1 ++ p.2) := by
    apply (field r (terminal copying)).polynomial
    intro p
    change (field r (terminal copying)).output (frame p.1 (encode p.2)) = _
    rw [field_output, terminal_output, copying_render, spec]
    rfl
  exact compose (g := id) raw OneWaySeparation.rawEncode

lemma packPoly : IsPolyTime (fun p : W × W => pack p.1 p.2) :=
  combinePoly packing delimit (fun w => packing_render w false)

lemma joinPoly : IsPolyTime (fun p : W × W => p.1 ++ p.2) :=
  combinePoly copying id (fun w => copying_render w false)

lemma prependPoly : IsPolyTime (fun p : W × W => p.1.take 1 ++ p.2) :=
  combinePoly firstOnly (fun w => w.take 1) first_start

inductive Phase | tag | bit | rest deriving DecidableEq
instance : Fintype Phase := ⟨{.tag,.bit,.rest}, by rintro (_|_|_) <;> simp⟩

/-- On a valid packed word, emit either its state or its history. -/
def reader (state : Bool) : Scanner where
  Q := Phase
  initial := .tag
  read q b := match q with
    | .tag => (if b then .bit else .rest, [])
    | .bit => (.tag, if state then [b] else [])
    | .rest => (.rest, if state then [] else [b])
  finish _ := []

def part (state : Bool) (z : W) := (reader state).output z

private lemma readRest (state : Bool) (w : W) :
    (reader state).scan .rest w = if state then [] else w := by
  induction w with
  | nil => cases state <;> rfl
  | cons b t ih => cases state <;> simp_all [Scanner.scan,reader]

lemma part_pack (state : Bool) (s w : W) : part state (pack s w) = if state then s else w := by
  induction s with
  | nil => exact readRest state w
  | cons b t ih =>
    change (if state then [b] else []) ++ part state (pack t w) = _
    rw [ih]; cases state <;> rfl

lemma partPoly (b : Bool) : IsPolyTime (part b) :=
  OneWaySeparation.canonical_of_raw ((reader b).polynomial (fun _ => rfl))

def valid (z : W) := decide (pack (part true z) (part false z) = z)

lemma validPoly : IsPolyTime valid := by
  have reencode : IsPolyTime (fun z => pack (part true z) (part false z)) :=
    isPolyTime_comp (f := fun z => (part true z,part false z)) (g := fun p => pack p.1 p.2)
      (isPolyTime_pair (partPoly true) (partPoly false)) packPoly
  exact isPolyTime_comp (f := fun z : W => (pack (part true z) (part false z),z))
    (g := OneWaySeparation.verifies id) (isPolyTime_pair reencode isPolyTime_id)
    (OneWaySeparation.verifies_poly isPolyTime_id)

def tick (step : OneBitStretch.Step) (z : W) : W :=
  if valid z then
    let e := OneBitStretch.emit step (part true z)
    pack e.tail (e.take 1 ++ part false z)
  else []

@[simp] lemma tick_pack (step : OneBitStretch.Step) (s w : W) :
    tick step (pack s w) = pack (step s).1 ((step s).2 :: w) := by
  simp [tick,valid,part_pack,OneBitStretch.emit]

lemma grows (step : OneBitStretch.Step) (len : ∀ s, (step s).1.length = s.length) (z : W) :
    (tick step z).length ≤ z.length+1 := by
  by_cases h : valid z
  · have eq : pack (part true z) (part false z) = z := of_decide_eq_true h
    conv_lhs => rw [← eq, tick_pack]
    conv_rhs => rw [← eq]
    simp [pack,len]; omega
  · simp [tick,h]

lemma tickPoly {step : OneBitStretch.Step}
    (he : Nonempty (TM2ComputableInPolyTime id id (OneBitStretch.emit step))) : IsPolyTime (tick step) := by
  let e := fun z => OneBitStretch.emit step (part true z)
  have ep : IsPolyTime e := isPolyTime_comp (partPoly true) (OneWaySeparation.canonical_of_raw he)
  have tailP : IsPolyTime (fun z => (e z).tail) := isPolyTime_comp (f := e) (g := List.tail) ep
    (compose (g := id) OneWaySeparation.untagRaw OneWaySeparation.rawEncode)
  have histP : IsPolyTime (fun z => (e z).take 1 ++ part false z) :=
    isPolyTime_comp (f := fun z => (e z,part false z)) (g := fun p => p.1.take 1 ++ p.2)
      (isPolyTime_pair ep (partPoly false)) prependPoly
  have packed := isPolyTime_comp
    (f := fun z => ((e z).tail,(e z).take 1 ++ part false z)) (g := fun p => pack p.1 p.2)
    (isPolyTime_pair tailP histP) packPoly
  exact isPolyTime_ite validPoly packed (isPolyTime_const ([] : W))

def update (step : OneBitStretch.Step) (z : W × W × W) := tick step z.2.1

def finish (z : W) := part true z ++ part false z

lemma finishPoly : IsPolyTime finish :=
  isPolyTime_comp (f := fun z => (part true z,part false z)) (g := fun p => p.1 ++ p.2)
    (isPolyTime_pair (partPoly true) (partPoly false)) joinPoly

lemma loop_correct (step : OneBitStretch.Step) (fuel s w : W) :
    finish (Loop.run (update step) [] fuel (pack s w)) = OneBitStretch.run step fuel.length s w := by
  induction fuel generalizing s w with
  | nil => simp [Loop.run,OneBitStretch.run,finish,part_pack]
  | cons b rest ih =>
    simpa only [Loop.run,update,tick_pack,List.length_cons,OneBitStretch.run] using
      (ih (step s).1 ((step s).2::w))

/-- Input fields are the initial seed, already produced history, and unary fuel.
Only the length of the fuel affects the output. -/
def evaluate (step : OneBitStretch.Step) (v : W × W × W) :=
  OneBitStretch.run step v.2.2.length v.1 v.2.1

theorem evaluatePoly {step : OneBitStretch.Step}
    (he : Nonempty (TM2ComputableInPolyTime id id (OneBitStretch.emit step)))
    (len : ∀ s, (step s).1.length = s.length) : IsPolyTime (evaluate step) := by
  have mid : IsPolyTime (fun z : W × W × W => z.2.1) :=
    isPolyTime_comp (f := Prod.snd) (g := Prod.fst) isPolyTime_snd isPolyTime_fst
  have up : IsPolyTime (update step) :=
    isPolyTime_comp (f := fun z : W × W × W => z.2.1) (g := tick step) mid (tickPoly he)
  have loop := Iteration.runPoly (update step) up (fun _ s _ => grows step len s)
  let start := fun v : W × W × W => (pack v.1 v.2.1, ([] : W), v.2.2)
  have fuel : IsPolyTime (fun v : W × W × W => v.2.2) :=
    isPolyTime_comp (f := Prod.snd) (g := Prod.snd) isPolyTime_snd isPolyTime_snd
  have init : IsPolyTime start := isPolyTime_pair
    (isPolyTime_comp (f := fun v : W × W × W => (v.1,v.2.1)) (g := fun p => pack p.1 p.2)
      (isPolyTime_pair isPolyTime_fst mid) packPoly)
    (isPolyTime_pair (isPolyTime_const ([] : W)) fuel)
  have loopP := isPolyTime_comp (f := start)
    (g := fun z : W × W × W => Loop.run (update step) z.2.1 z.2.2 z.1) init loop
  have done := isPolyTime_comp (f := fun v : W × W × W => Loop.run (update step) [] v.2.2 (pack v.1 v.2.1))
    (g := finish) loopP finishPoly
  change IsPolyTime (fun v : W × W × W => OneBitStretch.run step v.2.2.length v.1 v.2.1)
  simpa only [loop_correct] using done

theorem generatorPoly {step : OneBitStretch.Step}
    (he : Nonempty (TM2ComputableInPolyTime id id (OneBitStretch.emit step)))
    (len : ∀ s, (step s).1.length = s.length) :
    Nonempty (TM2ComputableInPolyTime id id (OneBitStretch.generator step)) := by
  have mk : IsPolyTime (fun x : W => (x, ([] : W), x)) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_pair (isPolyTime_const ([] : W)) isPolyTime_id)
  have canon : IsPolyTime (OneBitStretch.generator step) :=
    isPolyTime_comp (f := fun x : W => (x, ([] : W), x)) (g := evaluate step) mk (evaluatePoly he len)
  exact compose (f := id) (g := OneBitStretch.generator step)
    OneWaySeparation.rawEncode (compose (f := OneBitStretch.generator step) (g := id) canon OneWaySeparation.rawDecode)

theorem doubling_of_tester
    (oneBit : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3_H1_R1.H1)
    (tester : ∀ step : OneBitStretch.Step,
      Nonempty (TM2ComputableInPolyTime id id (OneBitStretch.emit step)) →
      (∀ s, (step s).1.length = s.length) →
      ∀ D : OneBitStretch.Arg → Bool,
        Nonempty (TM2ComputableInPolyTime OneBitStretch.enc (fun b => [b]) D) →
        Nonempty (TM2ComputableInPolyTime OneBitStretch.enc (fun b => [b]) (OneBitStretch.flat step D))) :
    OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R3.H1 :=
  OneBitStretch.doubling_of_one_bit oneBit
    (fun step he len => ⟨generatorPoly he len, tester step he len⟩)

end OneBitIteration
#print axioms OneBitIteration.evaluatePoly
#print axioms OneBitIteration.generatorPoly
#print axioms OneBitIteration.doubling_of_tester
