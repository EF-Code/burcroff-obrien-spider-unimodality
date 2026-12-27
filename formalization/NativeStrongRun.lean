import ShortSpider.NativeStrong

open ShortSpider.NativeCore

def main (args : List String) : IO UInt32 := do
  let startRow := (args[0]?.getD "0").toNat!.min 540
  let endRow := (args[1]?.getD "540").toNat!.min 540
  let start ← IO.monoMsNow
  let mut baseRetained := 0
  let mut corrRetained := 0
  for c in [startRow:endRow] do
    if !(strongMaskedRow 540 c) then
      IO.eprintln s!"FAILED row {c}"
      return 1
    for a in [:540-c] do
      if !tightMask a c then
        baseRetained := baseRetained+1
    if !strongCorrectionMask c then
      corrRetained := corrRetained+c+5
    let t ← IO.monoMsNow
    IO.println s!"PASS row {c}; elapsed_ms={t-start}"
  IO.println s!"All strong-masked rows [{startRow},{endRow}) passed; base_retained={baseRetained} correction_retained={corrRetained}; diagnostic only, not a kernel certificate."
  return 0
