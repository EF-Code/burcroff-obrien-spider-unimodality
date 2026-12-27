import ShortSpider.NativeCore
import ShortSpider.LinearRecurrence

namespace ShortSpider.NativeCore

theorem get_eq (p : List Int) (k : Nat) : get p k=Exact.get p k := rfl
theorem pad_eq (p : List Int) (n : Nat) : pad p n=Exact.pad p n := rfl
theorem sh_eq (p : List Int) (n : Nat) : sh p n=Exact.sh p n := rfl
theorem zipPad_eq (f : Int→Int→Int) (p q : List Int) : zipPad f p q=Exact.zipPad f p q := rfl

theorem lcScan_eq (p : List Int) : lcScan p=Exact.lcScan p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      cases ys with
      | nil => rfl
      | cons z zs =>
        simp only [lcScan,Exact.lcScan,ih]

theorem lrScan_eq (p q : List Int) : lrScan p q=Exact.lrScan p q := by
  induction p generalizing q with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => cases q <;> rfl
    | cons x' xs' =>
      cases q with
      | nil => rfl
      | cons y ys =>
        cases ys with
        | nil => rfl
        | cons y' ys' =>
          simp only [lrScan,Exact.lrScan,ih]

theorem lrFast_eq (p q : List Int) : lrFast p q=Exact.lrFast p q := by
  unfold lrFast Exact.lrFast
  simp only [lrScan_eq,pad_eq]

theorem modeScan_eq (p : List Int) (m : Nat) : modeScan p m=Exact.modeScan p m := by
  induction p generalizing m with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [modeScan,Exact.modeScan,ih]

theorem candidateFast_eq (p : List Int) : candidateFast p=Exact.candidateFast p := rfl

theorem firstModeFast_eq (p : List Int) (m : Nat) : firstModeFast p m=Exact.firstModeFast p m := by
  unfold firstModeFast Exact.firstModeFast
  simp only [modeScan_eq,get_eq]

theorem correctedPairFast_eq (p q : List Int) : correctedPairFast p q=Exact.correctedPairFast p q := by
  unfold correctedPairFast Exact.correctedPairFast
  simp only [candidateFast_eq,firstModeFast_eq]

theorem lrPairFast_eq (p q : List Int) (e : Bool) : lrPairFast p q e=Exact.lrPairFast p q e := by
  unfold lrPairFast Exact.lrPairFast
  simp only [lrFast_eq,sh_eq]

theorem combineRelaxed_eq (r q : List Int) : combineRelaxed r q=Exact.combineRelaxed r q := rfl

theorem recCoeffs_eq (next : Nat→Int→Int→Int→Int) (n i : Nat) (x y z : Int) :
    recCoeffs next n i x y z=Exact.recCoeffs next n i x y z := by
  induction n generalizing i x y z with
  | zero => rfl
  | succ n ih => simp only [recCoeffs,Exact.recCoeffs,ih]

theorem nextRef_eq (q p : Nat) : nextRef q p=Exact.nextRef q p := rfl
theorem nextSwitch_eq (b c : Nat) : nextSwitch b c=Exact.nextSwitch b c := rfl

theorem weightedLinear_eq (q p : Nat) : weightedLinear q p=Exact.weightedLinear q p := by
  unfold weightedLinear Exact.weightedLinear
  rw [recCoeffs_eq,nextRef_eq]

theorem switchedLinear_eq (b c : Nat) : switchedLinear b c=Exact.switchedLinear b c := by
  unfold switchedLinear Exact.switchedLinear
  rw [recCoeffs_eq,nextSwitch_eq]

theorem uncorrectedLinear_eq (a b c : Nat) : uncorrectedLinear a b c=Exact.uncorrectedLinear a b c := by
  unfold uncorrectedLinear Exact.uncorrectedLinear
  rw [combineRelaxed_eq,weightedLinear_eq,switchedLinear_eq]

theorem spiderLinear_eq (a b c : Nat) : spiderLinear a b c=Exact.spiderLinear a b c := by
  unfold spiderLinear Exact.spiderLinear
  rw [uncorrectedLinear_eq,weightedLinear_eq,zipPad_eq,sh_eq,sh_eq]

theorem linearBaseCase_eq (a c : Nat) : linearBaseCase a c=Exact.linearBaseCase a c := by
  unfold linearBaseCase Exact.linearBaseCase
  simp only [uncorrectedLinear_eq,lcScan_eq,lrPairFast_eq]

theorem linearCorrectionCase_eq (b c : Nat) : linearCorrectionCase b c=Exact.linearCorrectionCase b c := by
  unfold linearCorrectionCase Exact.linearCorrectionCase
  simp only [spiderLinear_eq,correctedPairFast_eq]

theorem linearRow_eq (bound c : Nat) : linearRow bound c=Exact.linearRow bound c := by
  unfold linearRow Exact.linearRow
  simp only [linearBaseCase_eq,linearCorrectionCase_eq]

theorem linearBridge_eq (bound : Nat) : linearBridge bound=Exact.bridgeFast bound := by
  unfold linearBridge
  have h : linearRow bound=Exact.linearRow bound := funext (linearRow_eq bound)
  rw [h]
  exact Exact.linearBridge_eq bound

end ShortSpider.NativeCore
