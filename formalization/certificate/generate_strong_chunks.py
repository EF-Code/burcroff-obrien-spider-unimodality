#!/usr/bin/env python3
"""Resumable pure-kernel campaign using proved rational mask/cutoffs.
Each group contains independent size-five proof declarations; the row
assembler additionally proves its exact cutoff and every retained
chunk. All skipped rows/suffixes are justified in Lean, not by Python.
"""
import argparse,pathlib
from generate_chunks import run, chunks, ROOT, DIR, BOUND

def mask(a,c):
    return a+2*c>=300 and 880*(38*(a+c+1)+17)*9**a*139**c<9*11**a*143**c

def cutoff(c):
    return next((a for a in range(BOUND-c) if mask(a,c)),BOUND-c)

def halfmask(a,c):
    return a+2*c>=300 and 1040*(38*(a+c+1)+17)*9**a*205**c<9*13**a*221**c

def row_plan(c,group):
    cut=cutoff(c)
    corr_skip=(mask(0,c) and mask(1,c)) or (halfmask(0,c) and halfmask(1,c))
    out=[]
    for kind,n in [('Base',cut),('Correction',0 if corr_skip else c+5)]:
        for start in range(0,chunks(n),group):
            blocks=list(range(start,min(start+group,chunks(n))))
            out.append((kind,blocks))
    return cut,corr_skip,out

def group_source(c,cut,kind,blocks):
    name=f'Masked{kind}_{c:03}_{blocks[0]:03}_{blocks[-1]:03}'
    src='import ShortSpider.MaskedChunkCertificate\nnamespace ShortSpider.Exact\n'
    for b in blocks:
        lemma=f'Masked{kind}_{c:03}_{b:03}'
        n=cut if kind=='Base' else c+5
        expr=f'baseChunk {c+cut} {c} {b}' if kind=='Base' else f'correctionChunk {c} {b}'
        count=min(5,n-5*b)
        if kind=='Base' and 5*b+count+c<=10:
            src+=f'theorem {lemma} : {expr}=true := baseChunk_from_pilot _ _ _ (by decide)\n'
        elif kind=='Correction' and c<10:
            src+=f'theorem {lemma} : {expr}=true := correctionChunk_from_pilot _ _ (by decide)\n'
        else:
            src+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\ntheorem {lemma} : {expr}=true := by decide +kernel\n'
    return name,src+'end ShortSpider.Exact\n'

def row_source(c,cut,corr_skip,groups):
    imports=['import ShortSpider.StrongMask']
    for kind,blocks in groups:
        imports.append('import ShortSpider.Certificate.'+group_source(c,cut,kind,blocks)[0])
    base=[f'MaskedBase_{c:03}_{b:03}' for b in range(chunks(cut))]
    corr=[f'MaskedCorrection_{c:03}_{b:03}' for b in range(0 if corr_skip else chunks(c+5))]
    def solve(names,indent='    '):
        if not names:return indent+'norm_num [chunkCount] at hb'
        if len(names)==1:return indent+'have he : block=0 := by norm_num [chunkCount] at hb; omega\n'+indent+'subst block\n'+indent+'exact '+names[0]
        return indent+'norm_num [chunkCount] at hb\n'+indent+'interval_cases block\n'+'\n'.join(indent+'· exact '+x for x in names)
    src='\n'.join(imports)+'\nnamespace ShortSpider.Exact\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n'
    src+=f'theorem StrongRow_{c:03} : strongMaskedRow {BOUND} {c}=true := by\n  apply strongMaskedRow_of_prefix {BOUND} {c} {cut}\n'
    src+=('  · left; rfl\n' if cut==BOUND-c else '  · right; decide +kernel\n')
    src+='  · intro block hb\n'+solve(base)+'\n'
    if corr_skip:
        src+='  · left; apply strongCorrectionMask_high; decide\n'
    else:
        src+='  · right\n    intro block hb\n'+solve(corr)+'\n'
    src+='end ShortSpider.Exact\n'
    return src

def final_source():
    imports='\n'.join(f'import ShortSpider.Certificate.StrongRow_{c:03}' for c in range(510))
    branches='\n'.join(f'  · exact StrongRow_{c:03}' for c in range(510))
    return imports+f'''
namespace ShortSpider.Exact
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem strongMaskedBridge540 : strongMaskedBridge {BOUND}=true := by
  apply strongMaskedBridge_of_low_rows
  intro c hc
  interval_cases c
{branches}
end ShortSpider.Exact

namespace ShortSpider
theorem conjecture37 : _ := conjecture37_of_strongMasked Exact.strongMaskedBridge540
#print axioms ShortSpider.conjecture37
end ShortSpider
'''

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',default='lean')
    p.add_argument('--row-start',type=int,default=0)
    p.add_argument('--row-end',type=int,default=510)
    p.add_argument('--group-size',type=int,default=5)
    p.add_argument('--max-new',type=int,default=0)
    p.add_argument('--timeout',type=int,default=180)
    p.add_argument('--final',action='store_true')
    a=p.parse_args()
    if a.final:
        missing=[c for c in range(510) if not (DIR/f'StrongRow_{c:03}.olean').exists()]
        if missing: raise SystemExit(f'Missing {len(missing)} certified rows; final proof not attempted')
        return 0 if run('StrongAll',final_source(),a.lean,a.timeout)[0] else 1
    new=0
    for c in range(a.row_start,a.row_end):
        cut,corr_skip,groups=row_plan(c,a.group_size)
        for kind,blocks in groups:
            name,src=group_source(c,cut,kind,blocks)
            ok,did=run(name,src,a.lean,a.timeout);new+=did
            if not ok:return 1
            if a.max_new and new>=a.max_new:return 0
        name=f'StrongRow_{c:03}'
        ok,did=run(name,row_source(c,cut,corr_skip,groups),a.lean,a.timeout);new+=did
        if not ok:return 1
        if a.max_new and new>=a.max_new:return 0
    return 0

if __name__=='__main__':raise SystemExit(main())
