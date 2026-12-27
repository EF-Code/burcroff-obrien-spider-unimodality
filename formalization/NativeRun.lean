import ShortSpider.NativeCore

open ShortSpider.NativeCore

def main (args : List String) : IO UInt32 := do
  let startRow := (args[0]?.getD "0").toNat!.min 540
  let endRow := (args[1]?.getD "540").toNat!.min 540
  let start ← IO.monoMsNow
  for c in [startRow:endRow] do
    if !(linearRow 540 c) then
      IO.eprintln s!"FAILED row {c}"
      return 1
    let t ← IO.monoMsNow
    IO.println s!"PASS row {c}; elapsed_ms={t-start}"
  IO.println s!"All rows [{startRow},{endRow}) passed compiled native checker; diagnostic only, not a kernel certificate."
  return 0
