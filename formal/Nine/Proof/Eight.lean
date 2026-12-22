import Nine.Proof.Seven
import Nine.Search.Parts
import Nine.Certificates.Eight.P017
import Nine.Certificates.Eight.P023
import Nine.Certificates.Eight.P031
import Nine.Certificates.Eight.P041
import Nine.Certificates.Eight.P047
import Nine.Certificates.Eight.P059
import Nine.Certificates.Eight.P067
import Nine.Certificates.Eight.P071
import Nine.Certificates.Eight.P073
import Nine.Certificates.Eight.P079
import Nine.Certificates.Eight.P083
import Nine.Certificates.Eight.P089
import Nine.Certificates.Eight.P097
import Nine.Certificates.Eight.P101
import Nine.Certificates.Eight.P103
import Nine.Certificates.Eight.P107
import Nine.Certificates.Eight.P109
import Nine.Certificates.Eight.P113
import Nine.Certificates.Eight.P127
import Nine.Certificates.Eight.P131
import Nine.Certificates.Eight.P137
import Nine.Certificates.Eight.P139
import Nine.Certificates.Eight.P149
import Nine.Certificates.Eight.P151

namespace Nine
open Search

theorem done_eight : CompactDone 8 := by
  intro p hp
  simp only [compact,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact small_modulus (by decide) (by decide)
  · exact small_modulus (by decide) (by decide)
  · exact small_modulus (by decide) (by decide)
  · exact small_modulus (by decide) (by decide)
  · exact checked_sound (leaf:=Eight.P017.leaf) (fun _ => fastLift_sound (by decide)) Eight.P017.result
  · exact checked_sound (leaf:=Eight.P023.leaf) (fun _ => fastLift_sound (by decide)) Eight.P023.result
  · exact checked_sound (leaf:=Eight.P031.leaf) (fun _ => fastLift_sound (by decide)) Eight.P031.result
  · exact checked_sound (leaf:=Eight.P041.leaf) (fun _ => fastLift_sound (by decide)) Eight.P041.result
  · exact checked_sound (leaf:=Eight.P047.leaf) (fun _ => fastLift_sound (by decide)) Eight.P047.result
  · exact checked_sound (leaf:=Eight.P059.leaf) (fun _ => fastLift_sound (by decide)) Eight.P059.result
  · exact checked_sound (leaf:=Eight.P067.leaf) (fun _ => fastLift_sound (by decide)) Eight.P067.result
  · exact checked_sound (leaf:=Eight.P071.leaf) (fun _ => fastLift_sound (by decide)) Eight.P071.result
  · exact checked_sound (leaf:=Eight.P073.leaf) (fun _ => fastLift_sound (by decide)) Eight.P073.result
  · exact checked_sound (leaf:=Eight.P079.leaf) (fun _ => fastLift_sound (by decide)) Eight.P079.result
  · exact checked_sound (leaf:=Eight.P083.leaf) (fun _ => fastLift_sound (by decide)) Eight.P083.result
  · exact checked_sound (leaf:=Eight.P089.leaf) (fun _ => fastLift_sound (by decide)) Eight.P089.result
  · exact checked_sound (leaf:=Eight.P097.leaf) (fun _ => fastLift_sound (by decide)) Eight.P097.result
  · exact checked_sound (leaf:=Eight.P101.leaf) (fun _ => fastLift_sound (by decide)) Eight.P101.result
  · exact checked_sound (leaf:=Eight.P103.leaf) (fun _ => fastLift_sound (by decide)) Eight.P103.result
  · exact checked_sound (leaf:=Eight.P107.leaf) (fun _ => fastLift_sound (by decide)) Eight.P107.result
  · exact checked_sound (leaf:=Eight.P109.leaf) (fun _ => fastLift_sound (by decide)) Eight.P109.result
  · exact checked_sound (leaf:=Eight.P113.leaf) (fun _ => fastLift_sound (by decide)) Eight.P113.result
  · exact checked_sound (leaf:=Eight.P127.leaf) (fun _ => fastLift_sound (by decide)) Eight.P127.result
  · exact checked_sound (leaf:=Eight.P131.leaf) (fun _ => fastLift_sound (by decide)) Eight.P131.result
  · exact checked_sound (leaf:=Eight.P137.leaf) (fun _ => fastLift_sound (by decide)) Eight.P137.result
  · exact checked_sound (leaf:=Eight.P139.leaf) (fun _ => fastLift_sound (by decide)) Eight.P139.result
  · exact checked_sound (leaf:=Eight.P149.leaf) (fun _ => fastLift_sound (by decide)) Eight.P149.result
  · exact checked_sound (leaf:=Eight.P151.leaf) (fun _ => fastLift_sound (by decide)) Eight.P151.result

theorem stage_eight : Stage 8 :=
  compact_stage (by decide) (by decide) below_eight done_eight

theorem below_nine : Earlier 9 := below_eight.next stage_eight

end Nine
