import Nine.Proof.Eight
import Nine.Search.Parts
import Nine.Search.NineLift
import Nine.Certificates.Ninth.P031
import Nine.Certificates.Ninth.P043
import Nine.Certificates.Ninth.P047
import Nine.Certificates.Ninth.P053
import Nine.Certificates.Ninth.P059
import Nine.Certificates.Ninth.P061
import Nine.Certificates.Ninth.P067
import Nine.Certificates.Ninth.P071
import Nine.Certificates.Ninth.P079
import Nine.Certificates.Ninth.P083
import Nine.Certificates.Ninth.P089
import Nine.Certificates.Ninth.P097
import Nine.Certificates.Ninth.P101
import Nine.Certificates.Ninth.P103
import Nine.Certificates.Ninth.P107
import Nine.Certificates.Ninth.P109
import Nine.Certificates.Ninth.P113
import Nine.Certificates.Ninth.P127
import Nine.Certificates.Ninth.P131
import Nine.Certificates.Ninth.P137
import Nine.Certificates.Ninth.P139
import Nine.Certificates.Ninth.P149
import Nine.Certificates.Ninth.P151
import Nine.Certificates.Ninth.P157
import Nine.Certificates.Ninth.P163
import Nine.Certificates.Ninth.P167
import Nine.Certificates.Ninth.P173
import Nine.Certificates.Ninth.P179
import Nine.Certificates.Ninth.P181
import Nine.Certificates.Ninth.P191
import Nine.Certificates.Ninth.P193
import Nine.Certificates.Ninth.P197

namespace Nine
open Search

theorem done_nine : CompactDone 9 := by
  intro p hp
  simp only [compact,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact small_modulus (by decide) (by decide)
  · exact small_modulus (by decide) (by decide)
  · exact small_modulus (by decide) (by decide)
  · exact small_modulus (by decide) (by decide)
  · exact checked_sound (leaf:=Ninth.P031.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P031.result
  · exact checked_sound (leaf:=Ninth.P043.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P043.result
  · exact checked_sound (leaf:=Ninth.P047.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P047.result
  · exact checked_sound (leaf:=Ninth.P053.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P053.result
  · exact checked_sound (leaf:=Ninth.P059.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P059.result
  · exact checked_sound (leaf:=Ninth.P061.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P061.result
  · exact checked_sound (leaf:=Ninth.P067.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P067.result
  · exact checked_sound (leaf:=Ninth.P071.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P071.result
  · exact checked_sound (leaf:=Ninth.P079.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P079.result
  · exact checked_sound (leaf:=Ninth.P083.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P083.result
  · exact checked_sound (leaf:=Ninth.P089.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P089.result
  · exact checked_sound (leaf:=Ninth.P097.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P097.result
  · exact checked_sound (leaf:=Ninth.P101.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P101.result
  · exact checked_sound (leaf:=Ninth.P103.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P103.result
  · exact checked_sound (leaf:=Ninth.P107.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P107.result
  · exact checked_sound (leaf:=Ninth.P109.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P109.result
  · exact checked_sound (leaf:=Ninth.P113.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P113.result
  · exact checked_sound (leaf:=Ninth.P127.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P127.result
  · exact checked_sound (leaf:=Ninth.P131.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P131.result
  · exact checked_sound (leaf:=Ninth.P137.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P137.result
  · exact checked_sound (leaf:=Ninth.P139.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P139.result
  · exact checked_sound (leaf:=Ninth.P149.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P149.result
  · exact checked_sound (leaf:=Ninth.P151.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P151.result
  · exact checked_sound (leaf:=Ninth.P157.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P157.result
  · exact checked_sound (leaf:=Ninth.P163.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P163.result
  · exact checked_sound (leaf:=Ninth.P167.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P167.result
  · exact checked_sound (leaf:=Ninth.P173.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P173.result
  · exact checked_sound (leaf:=Ninth.P179.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P179.result
  · exact checked_sound (leaf:=Ninth.P181.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P181.result
  · exact checked_sound (leaf:=Ninth.P191.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P191.result
  · exact checked_sound (leaf:=Ninth.P193.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P193.result
  · exact checked_sound (leaf:=Ninth.P197.leaf) (fun _ => nineLift_sound (by decide)) Ninth.P197.result

theorem stage_nine : Stage 9 :=
  compact_stage (by decide) (by decide) below_nine done_nine

theorem answer : Target := target_of_stage_nine stage_nine

end Nine
