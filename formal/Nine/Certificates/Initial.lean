import Nine.Data.Reduced
import Nine.Certificates.Row3
import Nine.Certificates.Row4
import Nine.Certificates.Row5
import Nine.Certificates.Row6

namespace Nine

theorem done_3 : RowDone 3 := by
  apply Search.batch_sound
  simp only [Search.batch, reduced, List.all_cons, List.all_nil,
    job_3_3, job_3_4, job_3_11, job_3_13, job_3_19, Bool.and_self]

theorem done_4 : RowDone 4 := by
  apply Search.batch_sound
  simp only [Search.batch, reduced, List.all_cons, List.all_nil,
    job_4_3, job_4_4, job_4_5, job_4_13, job_4_17, job_4_19,
    job_4_23, job_4_29, job_4_37, job_4_41, Bool.and_self]

theorem done_5 : RowDone 5 := by
  apply Search.batch_sound
  simp only [Search.batch, reduced, List.all_cons, List.all_nil,
    job_5_3, job_5_4, job_5_5, job_5_11, job_5_17, job_5_23,
    job_5_29, job_5_31, job_5_37, job_5_41, job_5_43, job_5_47,
    job_5_53, job_5_59, job_5_61, job_5_67, job_5_71, Bool.and_self]

theorem done_6 : RowDone 6 := by
  apply Search.batch_sound
  simp only [Search.batch, reduced, List.all_cons, List.all_nil,
    job_6_3, job_6_4, job_6_5, job_6_7, job_6_13, job_6_19,
    job_6_23, job_6_31, job_6_37, job_6_41, job_6_43, job_6_47,
    job_6_53, job_6_59, job_6_61, job_6_67, job_6_71, job_6_73,
    job_6_79, job_6_83, job_6_89, job_6_97, job_6_101, job_6_103,
    job_6_107, Bool.and_self]

end Nine
