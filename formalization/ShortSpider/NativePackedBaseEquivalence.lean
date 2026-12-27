import ShortSpider.NativePackedBase
import ShortSpider.NativeEquivalence
import ShortSpider.PackedBase

namespace ShortSpider.NativeCore

theorem decode_eq (w n x : Nat) : decode w n x=Packed.decode w n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [decode,Packed.decode,ih]

theorem packedUncorrected_eq (a b c B : Nat) :
    packedUncorrected a b c B=Packed.packedUncorrected a b c B := rfl

theorem uncLength_eq (a b c : Nat) : uncLength a b c=Packed.uncLength a b c := rfl

theorem decodedCoeffs_eq (a b c : Nat) : decodedCoeffs a b c=Packed.decodedCoeffs a b c := by
  simp only [decodedCoeffs,Packed.decodedCoeffs,decode_eq,packedUncorrected_eq,uncLength_eq]

theorem decodedBaseCase_eq (a c : Nat) : decodedBaseCase a c=Packed.decodedBaseCase a c := by
  simp only [decodedBaseCase,Packed.decodedBaseCase,decodedCoeffs_eq,lcScan_eq,lrPairFast_eq]

theorem decodedBaseChunk_eq (c start count : Nat) :
    decodedBaseChunk c start count=Packed.decodedBaseChunk c start count := by
  simp only [decodedBaseChunk,Packed.decodedBaseChunk,decodedBaseCase_eq]

theorem kernelBaseChunk_sound (c start count : Nat) (h : decodedBaseChunk c start count=true)
    (i : Nat) (hi : i < count) : Exact.linearBaseCase (start+i) c=true := by
  rw [decodedBaseChunk_eq] at h
  exact Packed.decodedBaseChunk_sound c start count h i hi

end ShortSpider.NativeCore
