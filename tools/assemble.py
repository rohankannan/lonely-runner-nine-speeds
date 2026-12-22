"""Assemble the last two full rows from the exact modulus lists."""
from parts import moduli,base,namespace,module
for k in (8,9):
    ps=moduli(k)
    word='Eight' if k==8 else 'Nine'
    prev='Seven' if k==8 else 'Eight'
    s=f'import Nine.Proof.{prev}\nimport Nine.Search.Parts\n'
    if k==9:s+='import Nine.Search.NineLift\n'
    s+=''.join(f'import {module(k,p)}\n' for p in ps if p>10)
    s+='\nnamespace Nine\nopen Search\n\n'
    s+=f'theorem done_{word.lower()} : CompactDone {k} := by\n'
    s+='  intro p hp\n  simp only [compact,List.mem_cons,List.mem_nil_iff,or_false] at hp\n  rcases hp with '+'|'.join('rfl' for _ in ps)+'\n'
    for p in ps:
        if p<=10:
            s+='  · exact small_modulus (by decide) (by decide)\n'
        else:
            lift='fastLift_sound' if k==8 else 'nineLift_sound'
            s+=f'  · exact checked_sound (leaf:={namespace(k,p)}.leaf) (fun _ => {lift} (by decide)) {namespace(k,p)}.result\n'
    s+=f'\ntheorem stage_{word.lower()} : Stage {k} :=\n  compact_stage (by decide) (by decide) below_{word.lower()} done_{word.lower()}\n'
    if k==8:s+='\ntheorem below_nine : Earlier 9 := below_eight.next stage_eight\n'
    if k==9:s+='\ntheorem answer : Target := target_of_stage_nine stage_nine\n'
    s+='\nend Nine\n'
    path=base/f'Nine/Proof/{word}.lean'
    if not path.exists() or path.read_text()!=s:path.write_text(s)
