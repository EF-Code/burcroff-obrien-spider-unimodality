#!/usr/bin/env python3
"""Generate and run independent pure-kernel bridge chunks.
Call from formalization with --lean pointed at a Mathlib-configured Lean
invocation environment. No native_decide, no custom axioms. An .olean is
accepted only when the actual compiler invocation succeeded.
"""
import argparse, hashlib, json, os, pathlib, subprocess, time
ROOT = pathlib.Path(__file__).resolve().parents[1]
DIR = ROOT / "ShortSpider" / "Certificate"
DIR.mkdir(parents=True, exist_ok=True)
LOG = ROOT / "certificate" / "run-log.jsonl"
BOUND=540

def chunks(n): return (n+4)//5

def names(c):
    for kind,n in [('Base',BOUND-c),('Correction',c+5)]:
        for block in range(chunks(n)):
            yield kind,block

def source(c,kind,block):
    name=f'{kind}_{c:03}_{block:03}'
    expr=f'baseChunk {BOUND} {c} {block}' if kind=='Base' else f'correctionChunk {c} {block}'
    count=min(5,(BOUND-c if kind=='Base' else c+5)-5*block)
    if kind=='Base' and 5*block+count+c<=10:
        proof='baseChunk_from_pilot _ _ _ (by decide)'
        body=f'theorem {name} : {expr}=true := {proof}'
    elif kind=='Correction' and c<10:
        body=f'theorem {name} : {expr}=true := correctionChunk_from_pilot _ _ (by decide)'
    else:
        body=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\ntheorem {name} : {expr}=true := by decide +kernel'
    return name, f'import ShortSpider.ChunkCertificate\nnamespace ShortSpider.Exact\n{body}\nend ShortSpider.Exact\n'

def row_source(c):
    base=[f'Base_{c:03}_{b:03}' for b in range(chunks(BOUND-c))]
    corr=[f'Correction_{c:03}_{b:03}' for b in range(chunks(c+5))]
    imports='\n'.join('import ShortSpider.Certificate.'+x for x in base+corr)
    def solve(names):
        return '    interval_cases block\n'+'\n'.join(f'    · exact {x}' for x in names)
    return f'{imports}\nnamespace ShortSpider.Exact\ntheorem Row_{c:03} : linearRow {BOUND} {c}=true := by\n  apply linearRow_of_chunks\n  · intro block hb\n{solve(base)}\n  · intro block hb\n{solve(corr)}\nend ShortSpider.Exact\n'

def run(name,src,lean,timeout):
    path=DIR/(name+'.lean'); out=DIR/(name+'.olean')
    if path.exists() and path.read_text() == src and out.exists(): return True,False
    path.write_text(src)
    tmp=out.with_suffix('.olean.tmp')
    # Lean requires output to end in .olean, so write to separate staging folder.
    stage=DIR/'staging'; stage.mkdir(exist_ok=True)
    tmp=stage/(name+'.olean')
    t=time.monotonic(); rc=1; detail=''
    try:
        cp=subprocess.run([lean,'--root='+str(ROOT),'-o',str(tmp),str(path)], env=os.environ,
                          capture_output=True,text=True,timeout=timeout)
        rc=cp.returncode; detail=(cp.stdout+cp.stderr)[-2000:]
    except subprocess.TimeoutExpired:
        rc=124; detail='timeout'
    if rc==0 and tmp.exists(): os.replace(tmp,out)
    elif tmp.exists(): tmp.unlink()
    rec={'name':name,'exit':rc,'seconds':round(time.monotonic()-t,3),
         'source_sha256':hashlib.sha256(src.encode()).hexdigest(),'detail':detail}
    if rc==0 and out.exists(): rec['olean_sha256']=hashlib.sha256(out.read_bytes()).hexdigest()
    with LOG.open('a') as f: f.write(json.dumps(rec)+'\n')
    print(json.dumps(rec),flush=True)
    return rc==0,True

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',default='lean')
    p.add_argument('--row-start',type=int,default=0)
    p.add_argument('--row-end',type=int,default=540)
    p.add_argument('--max-new',type=int,default=0)
    p.add_argument('--timeout',type=int,default=120)
    p.add_argument('--kind',choices=['Base','Correction','both'],default='both')
    a=p.parse_args()
    new=0
    for c in range(a.row_start,a.row_end):
        for kind,b in names(c):
            if a.kind!='both' and kind!=a.kind: continue
            nm,src=source(c,kind,b)
            ok,did=run(nm,src,a.lean,a.timeout)
            new+=did
            if not ok: return 1
            if a.max_new and new>=a.max_new: return 0
        if a.kind=='both':
            ok,did=run(f'Row_{c:03}',row_source(c),a.lean,a.timeout)
            new+=did
            if not ok: return 1
            if a.max_new and new>=a.max_new: return 0
    return 0
if __name__=='__main__': raise SystemExit(main())
