import OneBitIteration
import R3Verifier

/-! All generator- and distinguisher-dependent parts of the hybrid tester are
polynomial-time. The remaining layout calculation only reads the unary
security parameter and the tester's random tape. -/
namespace HybridPreprocessing
open Turing ComplexityTheory BoundedWitnessReduction
open BoundedWitnessReduction.Local BoundedWitnessReduction.PrefixVerifier
open PolyTimeSqrtH4Proof OneBitIteration
abbrev Data := W × W × W

private theorem mapP {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
    {f : A → B} {g : B → C} (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun a => g (f a)) :=
  isPolyTime_comp hf hg

private theorem leftP {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
    {f : A → B × C} (hf : IsPolyTime f) : IsPolyTime (fun a => (f a).1) :=
  mapP hf (isPolyTime_fst (α := B) (β := C))

private theorem rightP {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]
    {f : A → B × C} (hf : IsPolyTime f) : IsPolyTime (fun a => (f a).2) :=
  mapP hf (isPolyTime_snd (α := B) (β := C))

def normalized (p : OneBitStretch.Arg) : Data := (List.replicate p.1 true,p.2)
def denormalize (v : Data) : OneBitStretch.Arg := (v.1.length,v.2)

def unpack (z : W) : Data := (part true z,part true (part false z),part false (part false z))

lemma readInput : Nonempty (TM2ComputableInPolyTime OneBitStretch.enc BitstringEncoding.bitEncode normalized) := by
  let m := R3Verifier.Scan.machine (f := (id : OneBitStretch.Arg → OneBitStretch.Arg))
    R3Verifier.forward R3Verifier.forward_ok
  have hu : IsPolyTime unpack :=
    isPolyTime_pair (partPoly true) (isPolyTime_pair (mapP (partPoly false) (partPoly true))
      (mapP (partPoly false) (partPoly false)))
  obtain ⟨canon⟩ := OneWaySeparation.rawEncode
  obtain ⟨read⟩ := hu
  let bin : TM2ComputableInPolyTime OneBitStretch.enc id R3Verifier.binary :=
    { m with outputsFun := m.outputsFun }
  have h : Nonempty (TM2ComputableInPolyTime OneBitStretch.enc BitstringEncoding.bitEncode (unpack ∘ R3Verifier.binary)) :=
    ⟨TM2Composition.compComputable bin (TM2Composition.compComputable (f := id) (g := unpack) canon read)⟩
  have eq : unpack ∘ R3Verifier.binary = normalized := by
    funext p
    change unpack (pack (List.replicate p.1 true) (pack p.2.1 p.2.2)) = _
    simp [unpack, normalized,part_pack]
  rwa [eq] at h

private def onesScanner : Scanner where
  Q := Unit
  initial := ()
  read _ _ := ((),[true])
  finish _ := []

private lemma onesPoly : IsPolyTime (fun x : W => List.replicate x.length true) := by
  apply OneWaySeparation.canonical_of_raw
  apply onesScanner.polynomial
  intro x
  change onesScanner.scan () x = List.replicate x.length true
  induction x with
  | nil => rfl
  | cons b rest ih =>
    simpa [List.replicate_succ, Scanner.scan, onesScanner] using congrArg (true :: ·) ih

lemma callPoly {D : OneBitStretch.Arg → Bool}
    (hD : Nonempty (TM2ComputableInPolyTime OneBitStretch.enc (fun b => [b]) D)) :
    IsPolyTime (fun v : Data => D (denormalize v)) := by
  have encP : IsPolyTime (fun v : Data => R3Verifier.binary (denormalize v)) :=
    mapP (f := fun v : Data => (List.replicate v.1.length true, pack v.2.1 v.2.2))
      (g := fun p : W × W => pack p.1 p.2)
      (isPolyTime_pair (mapP (f := Prod.fst) (g := fun w : W => List.replicate w.length true) isPolyTime_fst onesPoly)
        (mapP (f := Prod.snd) (g := fun p : W × W => pack p.1 p.2) isPolyTime_snd packPoly)) packPoly
  obtain ⟨out⟩ := compose encP OneWaySeparation.rawDecode
  let toBin : TM2ComputableInPolyTime BitstringEncoding.bitEncode R3Verifier.binary denormalize :=
    { out with outputsFun := out.outputsFun }
  let back := R3Verifier.Scan.machine (f := (id : OneBitStretch.Arg → OneBitStretch.Arg))
    R3Verifier.backward R3Verifier.backward_ok
  obtain ⟨d⟩ := hD
  exact ⟨TM2Composition.compComputable (f := id ∘ denormalize) (g := D)
    (TM2Composition.compComputable toBin back) d⟩

private lemma tailP : IsPolyTime (fun w : W => w.tail) :=
  compose (g := id) OneWaySeparation.untagRaw OneWaySeparation.rawEncode

/-- Drop one input symbol per fuel bit, with arbitrary initial data. -/
def dropBy (p : W × W) := p.2.drop p.1.length

lemma dropPoly : IsPolyTime dropBy := by
  let pop := fun z : Data => z.2.1.tail
  have hp : IsPolyTime pop := mapP (leftP (isPolyTime_snd (α := W) (β := W × W))) tailP
  have loop := Iteration.runPoly pop hp (fun _ s _ => by simp [pop]; omega)
  let init := fun p : W × W => (p.2, ([] : W),p.1)
  have ready : IsPolyTime init := isPolyTime_pair isPolyTime_snd (isPolyTime_pair (isPolyTime_const ([] : W)) isPolyTime_fst)
  have ok (fuel x : W) : Loop.run pop [] fuel x = x.drop fuel.length := by
    induction fuel generalizing x with
    | nil => simp [Loop.run]
    | cons b t ih =>
      change Loop.run pop [] t x.tail = _
      rw [ih]
      cases x <;> simp
  have time := isPolyTime_comp (f := init)
    (g := fun z : Data => Loop.run pop z.2.1 z.2.2 z.1) ready loop
  change IsPolyTime (fun p : W × W => p.2.drop p.1.length)
  simpa only [init,ok] using time

abbrev Layout := Bool × W × W

/-- Compute the accept flag, unary iteration index, and random hybrid prefix. -/
def layout (v : W × W) : Layout :=
  let n := v.1.length
  let k := Nat.clog 2 n
  let i := OneBitStretch.index k ((v.2.take n).take k)
  (decide (i<n), List.replicate i true, ((v.2.drop n).take n).take (n-(i+1)))

private def headRule : Rule :=
  ⟨fun b => [b], fun _ => [], fun seen => if seen then [] else [false]⟩

private lemma seenHead (x : W) : headRule.render true x = [] := by
  induction x with
  | nil => rfl
  | cons b t ih => exact ih

private lemma headP : IsPolyTime (fun x : W => [x.headD false]) := by
  apply OneWaySeparation.canonical_of_raw
  apply compose (f := id) (g := fun w : W => [w.headD false]) OneWaySeparation.rawEncode
  apply (terminal headRule).polynomial
  intro w
  change (terminal headRule).output (encode w) = _
  rw [terminal_output]
  cases w with
  | nil => rfl
  | cons b t => exact congrArg (b :: ·) (seenHead t)

theorem flat_of_layout (hl : IsPolyTime layout) {step : OneBitStretch.Step}
    (he : Nonempty (TM2ComputableInPolyTime id id (OneBitStretch.emit step)))
    (len : ∀ s, (step s).1.length = s.length) {D : OneBitStretch.Arg → Bool}
    (hD : Nonempty (TM2ComputableInPolyTime OneBitStretch.enc (fun b => [b]) D)) :
    Nonempty (TM2ComputableInPolyTime OneBitStretch.enc (fun b => [b]) (OneBitStretch.flat step D)) := by
  let ctl := fun v : Data => layout (v.1,v.2.2)
  let history := fun v : Data => v.2.1.headD false :: (ctl v).2.2
  let query := fun v : Data => evaluate step (v.2.1.tail,history v,(ctl v).2.1)
  let coins := fun v : Data => dropBy (v.1,dropBy (v.1,v.2.2))
  have uni : IsPolyTime (fun v : Data => v.1) := isPolyTime_fst
  have y : IsPolyTime (fun v : Data => v.2.1) := leftP isPolyTime_snd
  have r : IsPolyTime (fun v : Data => v.2.2) := rightP isPolyTime_snd
  have hc : IsPolyTime ctl := mapP (isPolyTime_pair uni r) hl
  have hh : IsPolyTime history := mapP (isPolyTime_pair (mapP y headP) (rightP (rightP hc))) joinPoly
  have hq : IsPolyTime query := mapP (isPolyTime_pair (mapP y tailP)
    (isPolyTime_pair hh (leftP (rightP hc)))) (evaluatePoly he len)
  have hr : IsPolyTime coins := mapP (isPolyTime_pair uni (mapP (isPolyTime_pair uni r) dropPoly)) dropPoly
  let answer := fun v : Data => if (ctl v).1 then D (denormalize (v.1,query v,coins v)) else false
  have finalP : IsPolyTime answer := isPolyTime_ite (leftP hc)
    (mapP (f := fun v : Data => (v.1,query v,coins v)) (g := fun v : Data => D (denormalize v))
      (isPolyTime_pair uni (isPolyTime_pair hq hr)) (callPoly hD)) (isPolyTime_const false)
  obtain ⟨rd⟩ := readInput
  obtain ⟨m⟩ := finalP
  have eq : answer ∘ normalized = OneBitStretch.flat step D := by
    funext p
    simp [answer,ctl,query,coins,history,normalized,denormalize,layout,dropBy,evaluate,
      OneBitStretch.flat,OneBitStretch.test,List.drop_drop]
  rw [← eq]
  exact ⟨TM2Composition.compComputable rd m⟩

theorem machines_of_layout (hl : IsPolyTime layout) : OneBitStretch.Machines :=
  fun _ he len => ⟨generatorPoly he len,fun _ hD => flat_of_layout hl he len hD⟩

end HybridPreprocessing
#print axioms HybridPreprocessing.dropPoly
#print axioms HybridPreprocessing.machines_of_layout
