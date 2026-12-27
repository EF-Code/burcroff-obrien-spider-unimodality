#!/usr/bin/env python3
"""Exact base rows under both analytic masks, using kernel-verified packed decoding."""
import argparse
from generate_chunks import run, DIR, BOUND

def wide(a,c):
    return a+2*c>=181 and 1040*(44*(a+c+1)+20)*9**a*205**c<9*13**a*221**c
def low(a,c):
    return a+2*c>=61 and 448*(60*(a+c+1)+28)*3**a*19**c<3*4**a*20**c
def cutoff(c):
    return next((a for a in range(BOUND-c) if wide(a,c) or low(a,c)),BOUND-c)

def base_source(c,cut):
    name=f'PackedBaseRow_{c:03}'
    src='import ShortSpider.PackedBase\nnamespace ShortSpider.Packed\n'
    groups=[(i,min(i+5,cut)) for i in range(0,cut,5)]
    for a,b in groups:
        src+=f"""set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem base_chunk_{c:03}_{a:03} : decodedBaseChunk {c} {a} {b-a}=true := by decide +kernel
"""
    src+=f"""theorem {name} : (List.range {cut}).all (fun a=>Exact.linearBaseCase a {c})=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
"""
    for a,b in groups:
        src+=f"  by_cases h{a} : a < {b}\n  · have he : {a}+(a-{a})=a := by omega\n    rw [← he]\n    exact decodedBaseChunk_sound {c} {a} {b-a} base_chunk_{c:03}_{a:03} (a-{a}) (by omega)\n"
    src+='  omega\nend ShortSpider.Packed\n'
    return name,src

def row_source(c,cut):
    name=f'CombinedRow_{c:03}'
    src=f'''import ShortSpider.CombinedChunkCertificate
import ShortSpider.Certificate.PackedBaseRow_{c:03}
'''
    if c<181:src+=f'import ShortSpider.Certificate.PackedCorrectionRow_{c:03}\n'
    src+=f'''namespace ShortSpider.Exact
theorem {name} : maskedRow_combined {BOUND} {c}=true := by
  apply combinedRow_of_prefix {BOUND} {c} {cut}
'''
    src+=('  · left; rfl\n' if cut==BOUND-c else '  · right; decide +kernel\n')
    src+=f'  · exact Packed.PackedBaseRow_{c:03}\n'
    src+=('  · left; decide\n' if c>=181 else f'  · right; exact Packed.PackedCorrectionRow_{c:03}\n')
    src+='end ShortSpider.Exact\n'
    return name,src

def final_source():
    imports='\n'.join(f'import ShortSpider.Certificate.PackedBaseRow_{c:03}' for c in range(183))
    branches=[]
    for c in range(183):
        cut=cutoff(c)
        hmask='Or.inl rfl' if cut==BOUND-c else 'Or.inr (by decide +kernel)'
        hcorr='Or.inl (by decide)' if c>=181 else f'Or.inr (Packed.finiteCorrections_complete {c} (by decide))'
        branches.append(f'  · exact combinedRow_of_prefix {BOUND} {c} {cut} ({hmask}) Packed.PackedBaseRow_{c:03} ({hcorr})')
    branches='\n'.join(branches)
    return imports+f"""
import ShortSpider.Certificate.PackedAllCorrections
import ShortSpider.CombinedChunkCertificate
namespace ShortSpider.Exact
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem combinedBridge540 : maskedBridge_combined {BOUND}=true := by
  apply combinedBridge_of_low_rows
  intro c hc
  interval_cases c
{branches}
end ShortSpider.Exact
namespace ShortSpider
theorem conjecture37 :
    (∀ a b c : ℕ, ∃ m : ℕ, ShortSpider_hasMode (ShortSpider_coeff a b c) m) ∧
    (∀ a b c : ℕ,
      ShortSpider_modeStep (ShortSpider_coeff a b c) (ShortSpider_coeff (a+1) b c) ∧
      ShortSpider_modeStep (ShortSpider_coeff (a+1) b c) (ShortSpider_coeff a (b+1) c) ∧
      ShortSpider_modeStep (ShortSpider_coeff a (b+1) c) (ShortSpider_coeff a b (c+1))) := conjecture37_of_masked_combined Exact.combinedBridge540
theorem unimodal (a b c : ℕ) :
    ∃ m : ℕ, ShortSpider_hasMode (ShortSpider_coeff a b c) m :=
  conjecture37.1 a b c
theorem adjacentModes (a b c : ℕ) :
    ShortSpider_modeStep (ShortSpider_coeff a b c) (ShortSpider_coeff (a+1) b c) ∧
    ShortSpider_modeStep (ShortSpider_coeff (a+1) b c) (ShortSpider_coeff a (b+1) c) ∧
    ShortSpider_modeStep (ShortSpider_coeff a (b+1) c) (ShortSpider_coeff a b (c+1)) :=
  conjecture37.2 a b c
#print axioms ShortSpider.conjecture37
#print axioms ShortSpider.unimodal
#print axioms ShortSpider.adjacentModes
end ShortSpider
"""

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',default='lean')
    p.add_argument('--row-start',type=int,default=0)
    p.add_argument('--row-end',type=int,default=183)
    p.add_argument('--timeout',type=int,default=180)
    p.add_argument('--max-new',type=int,default=0)
    p.add_argument('--assemble',action='store_true')
    p.add_argument('--final',action='store_true')
    a=p.parse_args();new=0
    if a.final:
        missing=[c for c in range(183) if not (DIR/f'PackedBaseRow_{c:03}.olean').exists()]
        if missing: raise SystemExit(f'Missing {len(missing)} base rows')
        if not (DIR/'PackedAllCorrections.olean').exists(): raise SystemExit('Missing all-correction theorem')
        return 0 if run('CombinedAll',final_source(),a.lean,a.timeout)[0] else 1
    for c in range(a.row_start,a.row_end):
        cut=cutoff(c)
        name,src=row_source(c,cut) if a.assemble else base_source(c,cut)
        if a.assemble and (not (DIR/f'PackedBaseRow_{c:03}.olean').exists() or (c<181 and not (DIR/f'PackedCorrectionRow_{c:03}.olean').exists())):
            print(f'Missing row input {c}');return 1
        ok,did=run(name,src,a.lean,a.timeout);new+=did
        if not ok:return 1
        if a.max_new and new>=a.max_new:return 0
    return 0

if __name__=='__main__':raise SystemExit(main())
