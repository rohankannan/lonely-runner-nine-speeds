import Nine.Helpers.Endpoints

namespace NineExample

def speeds (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 5
  | 1 => 9
  | 2 => 10
  | 3 => 20
  | 4 => 24
  | 5 => 26
  | 6 => 27
  | 7 => 38
  | _ => 41

theorem admissible : Nine.Admissible speeds := by
  unfold Nine.Admissible Function.Injective
  decide +kernel

theorem clearance : Nine.Good speeds ((5 : ℝ) / 171) := by
  have h : Nine.Grid speeds 5 171 := by
    unfold Nine.Grid
    decide +kernel
  simpa only [Nat.cast_ofNat, Nat.cast_one] using (Nine.good_div_iff (by decide : 0 < 171)).mpr h

#print axioms NineExample.admissible
#print axioms NineExample.clearance

end NineExample
