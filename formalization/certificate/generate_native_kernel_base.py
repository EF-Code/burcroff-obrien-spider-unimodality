#!/usr/bin/env python3
"""Pure-kernel Init-only computation of the verified-equivalent packed base checker.

The NativeCore namespace is only a definitional, compiler-independent checker.
Certificates use decide +kernel, never native_decide.
"""
import argparse, concurrent.futures
from generate_chunks import run, DIR
from generate_combined_base import cutoff

def chunk_source(c,start,end):
    name=f'NativeKernelBase_{c:03}_{start:03}'
    src=f'''import ShortSpider.NativePackedBase
namespace ShortSpider.NativeCore
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem {name} : decodedBaseChunk {c} {start} {end-start}=true := by decide +kernel
end ShortSpider.NativeCore
'''
    return name,src

def row_source(c,groups):
    name=f'PackedBaseRow_{c:03}'
    src='import ShortSpider.NativePackedBaseEquivalence\n'
    src+='\n'.join('import ShortSpider.Certificate.'+chunk_source(c,a,b)[0] for a,b in groups)
    src+=f'''
namespace ShortSpider.Packed
theorem {name} : (List.range {cutoff(c)}).all (fun a=>Exact.linearBaseCase a {c})=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hi := List.mem_range.mp ha
'''
    for a,b in groups:
        src+=f'  by_cases h{a} : a < {b}\n  · have he : {a}+(a-{a})=a := by omega\n    rw [← he]\n    exact NativeCore.kernelBaseChunk_sound {c} {a} {b-a} NativeCore.NativeKernelBase_{c:03}_{a:03} (a-{a}) (by omega)\n'
    src+='  omega\nend ShortSpider.Packed\n'
    return name,src

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',default='lean')
    p.add_argument('--row-start',type=int,default=0)
    p.add_argument('--row-end',type=int,default=183)
    p.add_argument('--workers',type=int,default=6)
    p.add_argument('--timeout',type=int,default=180)
    p.add_argument('--group-size',type=int,default=5)
    a=p.parse_args()
    rows=[c for c in range(a.row_start,a.row_end) if not (DIR/f'PackedBaseRow_{c:03}.olean').exists()]
    groups={c:[(i,min(i+a.group_size,cutoff(c))) for i in range(0,cutoff(c),a.group_size)] for c in rows}
    def process(c):
        for x,y in groups[c]:
            name,src=chunk_source(c,x,y)
            if not run(name,src,a.lean,a.timeout)[0]:return False
        name,src=row_source(c,groups[c])
        return run(name,src,a.lean,a.timeout)[0]
    # Larger/high-degree rows first, so each worker's expensive tail is bounded.
    ordered=sorted(rows,key=lambda c:cutoff(c)*(1+c/50),reverse=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as ex:
        results=list(ex.map(process,ordered))
    return 0 if all(results) else 1
if __name__=='__main__':raise SystemExit(main())
