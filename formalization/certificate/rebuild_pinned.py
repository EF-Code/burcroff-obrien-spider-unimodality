#!/usr/bin/env python3
"""Rebuild the complete dependency closure in an empty formalization tree.

Execute from a pinned Lean 4.19.0 / Mathlib c44e0c8e environment.
LEAN_PATH must already contain the Mathlib build products. Only local
project modules are rebuilt; the pinned Mathlib cache is reused.
No native_decide is permitted in the proof source.
"""
import argparse, concurrent.futures, hashlib, json, os, pathlib, re, subprocess, time

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--root',type=pathlib.Path,required=True)
    p.add_argument('--module',default='ShortSpider.Certificate.CombinedAll')
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--lean',default='lean')
    p.add_argument('--receipt',type=pathlib.Path,required=True)
    a=p.parse_args();root=a.root.resolve()
    dependencies={}
    def visit(module):
        if module in dependencies:return
        path=root/(module.replace('.','/')+'.lean')
        src=path.read_text()
        deps=set(re.findall(r'^import (ShortSpider(?:\.[A-Za-z0-9_]+)*)$',src,re.M))
        dependencies[module]=deps
        for d in deps:visit(d)
    visit(a.module)
    existing=[m for m in dependencies if (root/(m.replace('.','/')+'.olean')).exists()]
    if existing:raise SystemExit(f'Not a clean project checkout: {len(existing)} .olean files already present')
    env=os.environ.copy()
    env['LEAN_PATH']=str(root)+os.pathsep+env.get('LEAN_PATH','')
    done=set();pending=set(dependencies);running={};receipts=[]
    started=time.monotonic()
    def build(m):
        path=root/(m.replace('.','/')+'.lean'); out=path.with_suffix('.olean')
        start=time.monotonic()
        r=subprocess.run([a.lean,'--root='+str(root),'-o',str(out),str(path)],env=env,text=True,capture_output=True)
        item={'module':m,'exit':r.returncode,'seconds':round(time.monotonic()-start,3),'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest()}
        if r.returncode==0:
            item['olean_sha256']=hashlib.sha256(out.read_bytes()).hexdigest()
        if r.stdout or r.stderr:item['output']=(r.stdout+r.stderr)[-1500:]
        return item
    a.receipt.parent.mkdir(parents=True,exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:
        while pending or running:
            available=sorted(m for m in pending if dependencies[m]<=done)
            while available and len(running)<a.workers:
                m=available.pop(0);pending.remove(m);running[pool.submit(build,m)]=m
            if not running:
                raise RuntimeError('Unsatisfied dependencies or cycle: '+str(pending))
            ready,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
            for task in ready:
                m=running.pop(task);r=task.result(); receipts.append(r)
                print(json.dumps(r),flush=True)
                if r['exit']!=0:
                    a.receipt.write_text(json.dumps({'status':'failed','modules':receipts},indent=2)+'\n')
                    raise SystemExit(1)
                done.add(m)
            a.receipt.write_text(json.dumps({'status':'running','completed':len(done),'total':len(dependencies),'modules':receipts},indent=2)+'\n')
    out={'status':'passed','module':a.module,'completed':len(done),'total':len(dependencies),'wall_seconds':time.monotonic()-started,'modules':receipts}
    a.receipt.write_text(json.dumps(out,indent=2)+'\n')
    print('COMPLETE',len(done),'modules; wall seconds',out['wall_seconds'],flush=True)
if __name__=='__main__':main()
