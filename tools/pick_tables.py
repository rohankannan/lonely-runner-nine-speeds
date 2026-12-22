"""Generate untrusted hints locating a set bit via its residue.
If a hint fails, the verified checker either fails or checks extra cases.
"""
from pathlib import Path
data=Path(__file__).resolve().parents[1]/'formal/Nine/Compute/Pick.lean'
head='''/-! Lookup hints for locating a set bit in a natural number.
The correctness theorems do not assume any property of the lookup tables.
The recipe is in tools/pick_tables.py. -/

namespace Nine.Search

def lowBit (r : Nat) := Nat.xor r (Nat.land r (Nat.sub r 1))
'''
def table(n,w,s,b,name):
 q=next(q for q in range(n,2000) if len({pow(2,w*j+s,q)for j in range(n)})==n)
 tab=sum(j<<(b*pow(2,w*j+s,q))for j in range(n))
 return f'''
def {name}Table : Nat := {hex(tab)}

def {name} (r : Nat) :=
  Nat.land (Nat.shiftRight {name}Table (Nat.mul {b} (Nat.mod (lowBit r) {q}))) {2**b-1}
'''
data.write_text(head+table(256,1,0,8,'pick')+table(512,129,128,9,'pickField')+'\nend Nine.Search\n')
