import Nine.Proof.Small
import Nine.Data.Compact
import Nine.Search.Fast
import Nine.Certificates.Row7

namespace Nine
open Seven

theorem done_seven : CompactDone 7 := by
  intro p hp
  simp only [compact,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Search.fastJob_sound job_3.ok
  · exact Search.fastJob_sound job_5.ok
  · exact Search.fastJob_sound job_7.ok
  · exact Search.fastJob_sound job_8.ok
  · exact Search.fastJob_sound job_23.ok
  · exact Search.fastJob_sound job_31.ok
  · exact Search.fastJob_sound job_43.ok
  · exact Search.fastJob_sound job_47.ok
  · exact Search.fastJob_sound job_53.ok
  · exact Search.fastJob_sound job_59.ok
  · exact Search.fastJob_sound job_61.ok
  · exact Search.fastJob_sound job_67.ok
  · exact Search.fastJob_sound job_71.ok
  · exact Search.fastJob_sound job_79.ok
  · exact Search.fastJob_sound job_83.ok
  · exact Search.fastJob_sound job_97.ok
  · exact Search.fastJob_sound job_101.ok
  · exact Search.fastJob_sound job_103.ok
  · exact Search.fastJob_sound job_107.ok
  · exact Search.fastJob_sound job_109.ok

theorem below_eight : Earlier 8 :=
  below_seven.next (compact_stage (by decide) (by decide) below_seven done_seven)

end Nine
