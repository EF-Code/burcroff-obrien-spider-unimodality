#!/usr/bin/env python3
"""Generate pure-kernel packed mode certificates. Python only proposes indices."""
import argparse, functools
from generate_chunks import run, ROOT, DIR

@functools.lru_cache(maxsize=4096)
def mode(a,b,c):
    m=a+b+2*c
    v=[1]; prev=0
    for i in range(m):
        nxt=((a+c+2*(b+c)-3*i)*v[-1]+(2*m-2*(i-1))*prev)//(i+1)
        prev=v[-1]; v.append(nxt)
    n=b+2*c
    u=[1]; y=z=0
    for i in range(n):
        nxt=((2*b+3*c-5*i)*u[-1]+(6*b+8*c-7*(i-1))*y+(2*b+4*c-2*(i-2))*z)//(i+1)
        z=y; y=u[-1]; u.append(nxt)
    v += [0]*(m+2-len(v))
    for i,x in enumerate(u):v[i+1]+=x
    if a==0:
        x=1
        for i in range(c+1):
            v[b+c+1+i]-=x
            if i<c:x=x*(c-i)//(i+1)
    return v.index(max(v))

def candidate(b,c):
    return mode(0,b,c),mode(1,b,c),mode(0,b+1,c),mode(0,b-1,c+1) if b else 0

def group_source(c,start,end):
    name=f'PackedCorrection_{c:03}_{start:03}_{end:03}'
    candidates=',\n  '.join('⟨'+','.join(map(str,candidate(b,c)))+'⟩' for b in range(start,end))
    src=f'''import ShortSpider.PackedCorrection
namespace ShortSpider.Packed
def witness_{c:03}_{start:03}_{end:03} : List Modes := [
  {candidates}]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert_{c:03}_{start:03}_{end:03} : correctionsCheck {c} {start} witness_{c:03}_{start:03}_{end:03}=true := by decide +kernel
theorem {name} (i : Nat) (hi : i < {end-start}) : Exact.linearCorrectionCase ({start}+i) {c}=true :=
  correctionsCheck_sound {c} {start} witness_{c:03}_{start:03}_{end:03} cert_{c:03}_{start:03}_{end:03} i (by rw [show witness_{c:03}_{start:03}_{end:03}.length={end-start} by decide]; exact hi)
end ShortSpider.Packed
'''
    return name,src

def row_source(c,groups):
    name=f'PackedCorrectionRow_{c:03}'
    src='\n'.join('import ShortSpider.Certificate.'+group_source(c,a,b)[0] for a,b in groups)
    src+=f'''\nnamespace ShortSpider.Packed
theorem {name} : (List.range ({c}+5)).all (fun b=>Exact.linearCorrectionCase b {c})=true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hi := List.mem_range.mp hb
'''
    for start,end in groups:
        src+=f'  by_cases h{start} : b < {end}\n  · have he : {start}+(b-{start})=b := by omega\n    rw [← he]\n    exact PackedCorrection_{c:03}_{start:03}_{end:03} (b-{start}) (by omega)\n'
    src+='  omega\nend ShortSpider.Packed\n'
    return name,src

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',default='lean')
    p.add_argument('--row-start',type=int,default=0)
    p.add_argument('--row-end',type=int,default=181)
    p.add_argument('--group-size',type=int,default=20)
    p.add_argument('--timeout',type=int,default=180)
    p.add_argument('--max-new',type=int,default=0)
    a=p.parse_args();new=0
    for c in range(a.row_start,a.row_end):
        groups=[(i,min(i+a.group_size,c+5)) for i in range(0,c+5,a.group_size)]
        for start,end in groups:
            name,src=group_source(c,start,end)
            ok,did=run(name,src,a.lean,a.timeout);new+=did
            if not ok:return 1
            if a.max_new and new>=a.max_new:return 0
        name,src=row_source(c,groups)
        ok,did=run(name,src,a.lean,a.timeout);new+=did
        if not ok:return 1
        if a.max_new and new>=a.max_new:return 0
    return 0
if __name__=='__main__':raise SystemExit(main())
