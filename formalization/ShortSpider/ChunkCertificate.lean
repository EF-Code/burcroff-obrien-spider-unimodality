import ShortSpider.LinearRecurrence
import ShortSpider.FastPilot10

namespace ShortSpider.Exact

def chunkCount (n : ℕ) : ℕ := (n+4)/5

def chunkCheck (f : ℕ→Bool) (n block : ℕ) : Bool :=
  (List.range (min 5 (n-5*block))).all (fun j => f (5*block+j))

def chunkedAll (f : ℕ→Bool) (n : ℕ) : Bool :=
  (List.range (chunkCount n)).all (chunkCheck f n)

theorem chunkedAll_eq_true (f : ℕ→Bool) (n : ℕ) :
    chunkedAll f n=true ↔ (List.range n).all f=true := by
  unfold chunkedAll
  constructor
  · intro h
    apply List.all_eq_true.mpr
    intro i hi
    have hi' := List.mem_range.mp hi
    let block := i/5
    let j := i%5
    have hb : block < chunkCount n := by unfold chunkCount; dsimp [block]; omega
    have hj : j < min 5 (n-5*block) := by dsimp [block,j]; omega
    have hc := List.all_eq_true.mp h block (List.mem_range.mpr hb)
    unfold chunkCheck at hc
    have hh := List.all_eq_true.mp hc j (List.mem_range.mpr hj)
    simpa [block,j,show 5*(i/5)+i%5=i by omega] using hh
  · intro h
    apply List.all_eq_true.mpr
    intro block hblock
    unfold chunkCheck
    apply List.all_eq_true.mpr
    intro j hj
    have hj' := List.mem_range.mp hj
    exact List.all_eq_true.mp h (5*block+j) (List.mem_range.mpr (by omega))

def baseChunk (bound c block : ℕ) : Bool :=
  chunkCheck (fun a => linearBaseCase a c) (bound-c) block

def correctionChunk (c block : ℕ) : Bool :=
  chunkCheck (fun b => linearCorrectionCase b c) (c+5) block

theorem linearRow_of_chunks (bound c : ℕ)
    (hbase : ∀ block < chunkCount (bound-c), baseChunk bound c block=true)
    (hcorr : ∀ block < chunkCount (c+5), correctionChunk c block=true) :
    linearRow bound c=true := by
  unfold linearRow
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply (chunkedAll_eq_true _ _).mp
    apply List.all_eq_true.mpr
    intro block hb
    exact hbase block (List.mem_range.mp hb)
  · apply (chunkedAll_eq_true _ _).mp
    apply List.all_eq_true.mpr
    intro block hb
    exact hcorr block (List.mem_range.mp hb)

theorem bridgeFast_of_linear_rows (bound : ℕ)
    (h : ∀ c < bound, linearRow bound c=true) : bridgeFast bound=true := by
  rw [← linearBridge_eq]
  unfold linearBridge
  apply List.all_eq_true.mpr
  intro c hc
  exact h c (List.mem_range.mp hc)

theorem baseChunk_from_pilot (bound c block : ℕ)
    (h : 5*block+min 5 (bound-c-5*block)+c ≤ 10) :
    baseChunk bound c block=true := by
  unfold baseChunk chunkCheck
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  dsimp only
  rw [linearBaseCase_eq]
  exact (bridgeFast_sound bridgeFast10).1 _ _ (by omega)

theorem correctionChunk_from_pilot (c block : ℕ) (hc : c < 10) :
    correctionChunk c block=true := by
  unfold correctionChunk chunkCheck
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  dsimp only
  rw [linearCorrectionCase_eq]
  exact (bridgeFast_sound bridgeFast10).2 _ _ hc (by omega)

end ShortSpider.Exact
