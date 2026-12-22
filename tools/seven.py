"""Write the compact seven-speed proofs, separating the kernel caches by ratio."""
from pathlib import Path
import re
base = Path(__file__).resolve().parents[1] / 'formal/Nine'
ps = list(map(int,re.search(r'\| 7 => \[([^\]]+)\]',(base/'Data/Compact.lean').read_text()).group(1).split(',')))
cert=base/'Certificates/Row7.lean'
with cert.open('w') as out:
 def line(s=''):print(s,file=out)
 line('''import Nine.Compute.Pieces

/-! Seven speeds. The ratio subcases are checked separately to limit memory. -/
namespace Nine.Seven
open Search
set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false
''')
 for p in ps:
  if p<=8:
   line(f'theorem job_{p} : JobOK 7 {p} := ⟨by decide +kernel⟩')
   continue
  line()
  for b in range(2,p//2+1):
   line(f'theorem r_{p}_{b} : PairOK 7 {p} {b} := ⟨by decide +kernel⟩')
  line(f'theorem job_{p} : JobOK 7 {p} := by')
  line('  apply Batch.done _ (by decide) (by decide +kernel)')
  line(f'  have h0 := Batch.zero 7 {p}')
  for b in range(2,p//2+1):
   line(f'  have h{b-1} := Batch.add h{b-2} r_{p}_{b}')
  line(f'  exact h{p//2-1}')
 line('\nend Nine.Seven')
with (base/'Proof/Seven.lean').open('w') as out:
 print('''import Nine.Proof.Small
import Nine.Data.Compact
import Nine.Search.Fast
import Nine.Certificates.Row7

namespace Nine
open Seven

theorem done_seven : CompactDone 7 := by
  intro p hp
  simp only [compact,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with '''+'|'.join('rfl' for p in ps),file=out)
 for p in ps:
  print(f'  · exact Search.fastJob_sound job_{p}.ok',file=out)
 print('''
theorem below_eight : Earlier 8 :=
  below_seven.next (compact_stage (by decide) (by decide) below_seven done_seven)

end Nine''',file=out)
