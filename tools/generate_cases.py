"""Generate transparent, kernel-checked proof declarations from the Lean modulus list.
The generator chooses no test outcomes. Errors or missed entries fail compilation.
"""
from pathlib import Path
import re,sys
base=Path(__file__).resolve().parents[1]/'formal'/'Nine'
src=(base/'Data'/'Reduced.lean').read_text()
def jobs(k):
    return list(map(int,re.search(r'\| '+str(k)+r' => \[([^\]]+)\]',src).group(1).split(',')))
def cases(k):
    ps=jobs(k)
    proofs='\n'.join(f'theorem job_{k}_{p} : Search.job {k} {p} = true := by decide +kernel' for p in ps)
    refs=',\n    '.join(', '.join(f'job_{k}_{p}'for p in ps[i:i+6])for i in range(0,len(ps),6))
    return f'''import Nine.Compute.Program

/-! The {k}-speed computations, each checked by the Lean kernel. -/

namespace Nine

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

{proofs}

end Nine
''',f'''theorem done_{k} : RowDone {k} := by
  apply Search.batch_sound
  simp only [Search.batch, reduced, List.all_cons, List.all_nil,
    {refs}, Bool.and_self]
'''
if __name__=='__main__':
    reports=[]
    ks=[3,4,5,6]
    for k in ks:
        proof,report=cases(k)
        (base/'Certificates'/f'Row{k}.lean').write_text(proof)
        reports.append(report)
    imports='import Nine.Data.Reduced\n'+''.join(f'import Nine.Certificates.Row{k}\n' for k in ks)
    (base/'Certificates/Initial.lean').write_text(imports+'\nnamespace Nine\n\n'+'\n'.join(reports)+'\nend Nine\n')
