import Nine.Compute.NineLift
import Nine.Search.FirstRow
import Nine.Search.NineStep

namespace Nine.Search

theorem nineLift_sound {p : ℕ} {r : List ℕ} (hp : 0 < p)
    (h : nineLift p r = true) : Safe 9 p p r := by
  have htop : 2^15 * (2*p) = top p := by unfold top; ring
  have hd : 2*p ∣ top p := htop ▸ dvd_mul_left _ _
  apply coreScan_sound (fixed:=false) hp hd (by simp) _ h
  intro row hrow
  apply firstRow_sound (by omega) (dvd_mul_right _ _) hd _ hrow
  intro w hw
  exact nineStep_sound (by omega) (dvd_mul_right _ _) (dvd_mul_right _ _) (dvd_of_eq htop) hw

end Nine.Search
