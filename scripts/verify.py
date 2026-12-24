#!/usr/bin/env python3
"""Verify the selective source manifest, then compile in dependency order (at most two jobs).
Default: rebuild all project modules into a separate output directory.
--cached: reuse available project oleans; always compile Certificate.lean afresh.
--stop-after-minutes M: stop launching modules after M minutes (or when all are compiled) and record the
  fresh modules in .lake/verification/partial.json, without the certificate; --resume continues that
  build and compiles the certificate (multi-job CI). --resume with --stop-after-minutes continues the build
  and records it again, for the middle jobs.
The certificate runs alone after all modules, with a memory limit of 12288 MB (-M12288); each
module is compiled with -M8192, and a module that stops at that limit is compiled once more, alone, with -M12288.
Each module has 1800 seconds.
After all modules, the focused certificates of the results run one at a time (RELEASE_AUDITS lists those added since
11 December 2026), then Certificate.lean.
Mathlib and its pinned dependencies must already be available: `lake exe cache get`.
"""
from pathlib import Path
import argparse,hashlib,json,os,re,shutil,subprocess,sys,time

ROOT=Path(__file__).resolve().parents[1]
CERT_MEMORY_MB=12288
MODULE_TIMEOUT=1800
RELEASE_AUDITS=[('LBMHigherDim.Check','results/liouville-brownian-motion/Check.lean','LIOUVILLE_BROWNIAN_MOTION_AUDIT'),
  ('GMCTilings.Check','results/gmc-sampled-tilings-quenched-convergence/Check.lean','GMC_SAMPLED_TILINGS_AUDIT'),
  ('OddDimQuantumCones.Check','results/odd-dimensional-fields-and-quantum-cones/Check.lean','ODD_DIM_QUANTUM_CONES_AUDIT'),
  ('ParameterizedWalk.Check','results/parameterized-walk/Check.lean','PARAMETERIZED_WALK_AUDIT'),
  ('ConformalDimension.Check','results/conformal-dimension-exponential-metrics/Check.lean','CONFORMAL_DIMENSION_AUDIT'),
  ('MinkowskiContent.Check','results/minkowski-content/Check.lean','MINKOWSKI_CONTENT_AUDIT'),
  ('PositiveQMetric.Check','results/positive-q-metric/Check.lean','POSITIVE_Q_METRIC_AUDIT'),
  ('SmallParameterAllDim.Check','results/small-parameter-every-dimension/Check.lean','SMALL_PARAMETER_ALL_DIM_AUDIT'),
  ('LocalMeasureNonexistence.Check','results/local-measure-nonexistence/Check.lean','LOCAL_MEASURE_NONEXISTENCE_AUDIT'),
  ('LFPPSmallDisorder.Check','results/lfpp-small-disorder/Check.lean','LFPP_SMALL_DISORDER_AUDIT'),
  ('NonposCharge.Check','results/nonpositive-charge-metric/Check.lean','NONPOSITIVE_CHARGE_METRIC_AUDIT'),
  ('AllChargeCovariance.Check','results/all-charge-conformal-covariance/Check.lean','ALL_CHARGE_CONFORMAL_COVARIANCE_AUDIT'),
  ('ChargeContinuity.Check','results/charge-parameter-continuity/Check.lean','CHARGE_PARAMETER_CONTINUITY_AUDIT'),
  ('SubcriticalLimit.Check','results/critical-metric-subcritical-limit/Check.lean','CRITICAL_METRIC_SUBCRITICAL_LIMIT_AUDIT'),
  ('AlmostSureLFPP.Check','results/almost-sure-lfpp/Check.lean','ALMOST_SURE_LFPP_AUDIT'),
  ('ThickPoints.Check','results/critical-thick-point-percolation/Check.lean','CRITICAL_THICK_POINT_PERCOLATION_AUDIT')]
NAMESPACES=['MeshOnly','BouRabeeGwynne','ReflectedWalk','ReflectedGMS','QuantumZipper','LQGDimension','LQGMetric','MeshRates','GaussianLQG','HigherDimLFPP','SmallGammaGeodesics','HigherDimLQGMetric','HigherDimLQGContinuity','SupercriticalLQGUniqueness','SLUSupport','SLUMetricAPI','SLUMetricAPI2','SLUFieldSupport','BR1Bridges','NV1Evidence','SupercriticalConformalCovariance','HigherDimLFPPAS','SupercriticalLFPPAS','MatedCRTHarmonic','InteractingSLE','MathFin','BrownianMotion','LBMHigherDim','GMCTilings','ParameterizedWalk','ParameterizedWalkGMC','ConformalDimension','MinkowskiContent','PositiveQMetric','SmallParameterAllDim','CriticalCase','LocalMeasureNonexistence','LFPPSmallDisorder','NonposCharge','AllChargeCovariance','StrongConfluence','ChargeContinuity','SubcriticalLimit','OddDimQuantumCones','AlmostSureLFPP','ThickPoints']
def stripped(s):
    res=[];i=0;depth=0;string=False
    while i<len(s):
        if depth:
            if s[i:i+2]=='/-':depth+=1;i+=2
            elif s[i:i+2]=='-/':depth-=1;i+=2
            else:res.append('\n' if s[i]=='\n' else ' ');i+=1
        elif not string and s[i:i+2]=='/-':depth=1;i+=2
        elif not string and s[i:i+2]=='--':
            end=s.find('\n',i);i=len(s) if end<0 else end
        elif s[i]=='"':string=not string;res.append(' ');i+=1
        elif string and s[i]=='\\':i+=2
        else:res.append(' ' if string else s[i]);i+=1
    return ''.join(res)
def imports(s):
    return [m for line in re.findall(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.*)',stripped(s),re.M) for m in line.split() if m!='all']
def scan(manifest):
    modules=manifest['modules']; names=set(modules)
    present={str(p.relative_to(ROOT)) for ns in NAMESPACES for p in [*(ROOT/ns).rglob('*'),ROOT/(ns+'.lean')] if p.is_file()}
    assert present=={r['path'] for r in modules.values()},'Unexpected or missing proof files'
    for mod,row in modules.items():
        assert row['path']==str(Path(*mod.split('.')).with_suffix('.lean')),f'Module path mismatch: {mod}'
        assert re.fullmatch(r'[0-9a-f]{40}',row.get('source_commit',manifest['source_commit'])),f'Invalid source provenance: {mod}'
        data=(ROOT/row['path']).read_bytes()
        assert len(data)==row['bytes'],f'Source size mismatch: {mod}'
        assert hashlib.sha256(data).hexdigest()==row['sha256'],f'Source hash mismatch: {mod}'
        text=data.decode();actual=imports(text)
        assert actual==row['imports'],f'Import mismatch: {mod}'
        assert [d for d in actual if d.split('.')[0] in NAMESPACES]==row['local_imports'],f'Local import classification mismatch: {mod}'
        bad=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|native_decide)\b|debug\.skipKernelTC|\bunsafe\s+(?:def|theorem)\b',stripped(text))
        assert not bad,f'Forbidden proof token in {mod}: {bad}'
        assert all(d in names for d in row['local_imports']),f'Missing local import: {mod}'
    closure=set();pending=list(manifest['roots'])
    while pending:
        m=pending.pop()
        if m not in closure:closure.add(m);pending.extend(modules[m]['local_imports'])
    assert closure==names,'Manifest contains modules outside the selected import closure'
    for p in ROOT.rglob('*'):
        rel=p.relative_to(ROOT)
        if rel.parts[0] in ['.git','.lake']:continue
        assert not p.is_symlink(),f'Unexpected public symlink: {rel}'
        assert rel.parts[0] not in ['work','work_orders','outputs','manuscripts','paper'],f'Private directory: {rel}'
    print(f'Source scan passed: {len(modules)} source-hashed modules, exact import closure.',flush=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--cached',action='store_true');ap.add_argument('--scan-only',action='store_true');ap.add_argument('--jobs',type=int,default=2,choices=[1,2]);ap.add_argument('--stop-after-minutes',type=float);ap.add_argument('--resume',action='store_true');args=ap.parse_args()
    assert not (args.cached and (args.resume or args.stop_after_minutes is not None)),'--resume and --stop-after-minutes are for the fresh build only'
    manifest=json.loads((ROOT/'source-manifest.json').read_text());scan(manifest)
    if args.scan_only:return
    lean=subprocess.check_output(['elan','which','lean'],cwd=ROOT,text=True).strip()
    out=ROOT/'.lake/verification';lib=out/'lib/lean';logs=out/'logs';lib.mkdir(parents=True,exist_ok=True);logs.mkdir(parents=True,exist_ok=True)
    packages=ROOT/'.lake/packages'
    assert packages.is_dir(),'Run lake exe cache get first'
    paths=[lib]
    cache=ROOT/'.lake/build/lib/lean'
    if args.cached:paths.append(cache)
    paths += sorted(p/'.lake/build/lib/lean' for p in packages.iterdir() if (p/'.lake/build/lib/lean').is_dir())
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))
    modules=dict(manifest['modules']);done=set();running={};fresh=[];reused=[];resumed=[];start=time.time()
    if args.cached:
        for m,row in modules.items():
            rel=Path(row['path']).with_suffix('.olean')
            if (cache/rel).exists():done.add(m);reused.append(m)
    if args.resume:
        assert (out/'partial.json').is_file(),'No partial build to resume'
        part=json.loads((out/'partial.json').read_text())
        assert part['status']=='partial','No partial build to resume'
        for m in part['done']:
            assert modules[m]['sha256']==part['sha256'][m],f'Resumed module changed: {m}'
            assert (lib/Path(modules[m]['path']).with_suffix('.olean')).is_file(),f'Missing resumed olean: {m}'
            done.add(m);resumed.append(m)
    print(f'Build: {len(modules)-len(done)} project modules pending, {len(reused)} cached, {len(resumed)} resumed; max {args.jobs} compilers.',flush=True)
    def launch(mod,path,mem=8192):
        dest=lib/Path(path).with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
        fh=(logs/(mod+'.log')).open('w')
        p=subprocess.Popen([lean,'-j1',f'-M{mem}',path,'-o',str(dest)],cwd=ROOT,env=env,stdout=fh,stderr=subprocess.STDOUT)
        return p,fh,time.time()
    def save_partial(why):
        (out/'partial.json').write_text(json.dumps({'status':'partial','done':sorted(done),'sha256':{m:modules[m]['sha256'] for m in sorted(done)},'seconds':round(time.time()-start,1)},indent=2)+'\n')
        print(f'{why}: {len(done)} of {len(modules)} modules compiled; continue with --resume.',flush=True)
    retry=[];retried=set();alone=None
    try:
        while len(done)<len(modules):
            for m,(p,fh,t) in list(running.items()):
                rc=p.poll()
                if rc is None:
                    if time.time()-t>MODULE_TIMEOUT:raise RuntimeError(f'Module timed out after {MODULE_TIMEOUT} seconds: {m}')
                    continue
                fh.close();del running[m]
                if m==alone:alone=None
                if rc:
                    log=(logs/(m+'.log')).read_text()
                    if m not in retried and 'excessive memory consumption' in log:
                        retry.append(m);print(f'{m}: memory limit reached at -M8192; compiling it again alone with -M{CERT_MEMORY_MB}',flush=True);continue
                    raise RuntimeError(f'Compile failed: {m}\n'+log[-12000:])
                done.add(m);fresh.append(m)
                print(f'[{len(done)}/{len(modules)}] {m} ({time.time()-t:.1f}s)',flush=True)
            stopping=args.stop_after_minutes is not None and time.time()-start>args.stop_after_minutes*60
            if stopping and not running and not retry:
                save_partial(f'Stopped after {args.stop_after_minutes:g} minutes');return
            if retry:
                if not running:
                    alone=retry.pop(0);retried.add(alone);running[alone]=launch(alone,modules[alone]['path'],mem=CERT_MEMORY_MB)
            elif alone is None:
                for m,row in modules.items():
                    if stopping or len(running)>=args.jobs:break
                    if m not in done and m not in running and all(d in done for d in row['local_imports']):running[m]=launch(m,row['path'])
            if not running and not retry and not stopping and len(done)<len(modules):raise RuntimeError('No ready module: invalid dependency graph')
            time.sleep(.25)
        if args.stop_after_minutes is not None:
            save_partial('All modules compiled before the time limit');return
        audit_path='results/harmonic-functions-mated-crt-maps/Check.lean'
        assert (ROOT/audit_path).is_file(),f'Missing focused audit: {audit_path}'
        p,fh,t=launch('MatedCRTHarmonic.Check',audit_path);rc=p.wait(timeout=900);fh.close()
        audit=(logs/'MatedCRTHarmonic.Check.log').read_text();print(audit,flush=True)
        if rc:raise RuntimeError('MatedCRTHarmonic focused audit failed')
        sle8_audit_path='results/elementary-sle8-continuity/Check.lean'
        assert (ROOT/sle8_audit_path).is_file(),f'Missing focused audit: {sle8_audit_path}'
        p,fh,t=launch('InteractingSLE.Check',sle8_audit_path);rc=p.wait(timeout=900);fh.close()
        sle8_audit=(logs/'InteractingSLE.Check.log').read_text();print(sle8_audit,flush=True)
        if rc:raise RuntimeError('Elementary SLE8 focused audit failed')
        assert 'ELEMENTARY_SLE8_AUDIT' in sle8_audit,'Elementary SLE8 whole-declaration audit did not finish'
        ig1_audit_path='results/imaginary-geometry-i/Check.lean'
        assert (ROOT/ig1_audit_path).is_file(),f'Missing focused audit: {ig1_audit_path}'
        p,fh,t=launch('InteractingSLE.IG1Check',ig1_audit_path,mem=CERT_MEMORY_MB);rc=p.wait(timeout=3600);fh.close()
        ig1_audit=(logs/'InteractingSLE.IG1Check.log').read_text();print(ig1_audit,flush=True)
        if rc:raise RuntimeError('Imaginary geometry I focused audit failed')
        assert 'IMAGINARY_GEOMETRY_I_AUDIT' in ig1_audit,'Imaginary geometry I whole-declaration audit did not finish'
        for name,path,marker in RELEASE_AUDITS:
            assert (ROOT/path).is_file(),f'Missing focused audit: {path}'
            p,fh,t=launch(name,path,mem=CERT_MEMORY_MB);rc=p.wait(timeout=3600);fh.close()
            log=(logs/(name+'.log')).read_text();print(log,flush=True)
            if rc:raise RuntimeError(f'Focused audit failed: {path}')
            assert marker is None or marker in log,f'Whole-declaration audit did not finish: {path}'
        p,fh,t=launch('Certificate','Certificate.lean',mem=CERT_MEMORY_MB);rc=p.wait(timeout=900);fh.close()
        certificate=(logs/'Certificate.log').read_text();print(certificate,flush=True)
        if rc:raise RuntimeError('Certificate failed')
        assert 'PUBLIC_RELEASE_AUDIT' in certificate,'Whole-declaration audit did not finish'
        source_commits=sorted({r.get('source_commit',manifest['source_commit']) for r in modules.values()})
        result={'status':'passed','mode':'cached dependencies with freshly compiled certificate' if args.cached else 'fresh project source rebuild in several parts and certificate' if resumed else 'fresh project source rebuild and certificate','source_commits':source_commits,'source_modules':len(modules),'fresh_modules':len(fresh)+len(resumed),'resumed_modules':len(resumed),'reused_modules':len(reused),'seconds':round(time.time()-start,1),'lean_version':subprocess.check_output([lean,'--version'],text=True).strip(),'axioms_allowed':['propext','Classical.choice','Quot.sound'],'focused_audit':audit_path,'focused_audits':[audit_path,sle8_audit_path,ig1_audit_path]+[path for _,path,_ in RELEASE_AUDITS]}
        (out/'result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
    finally:
        for p,fh,t in running.values():
            if p.poll() is None:p.terminate()
            fh.close()
if __name__=='__main__':main()
