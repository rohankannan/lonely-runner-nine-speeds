import Nine.Compute.Program

/-! The 6-speed computations, each checked by the Lean kernel. -/

namespace Nine

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

theorem job_6_3 : Search.job 6 3 = true := by decide +kernel
theorem job_6_4 : Search.job 6 4 = true := by decide +kernel
theorem job_6_5 : Search.job 6 5 = true := by decide +kernel
theorem job_6_7 : Search.job 6 7 = true := by decide +kernel
theorem job_6_13 : Search.job 6 13 = true := by decide +kernel
theorem job_6_19 : Search.job 6 19 = true := by decide +kernel
theorem job_6_23 : Search.job 6 23 = true := by decide +kernel
theorem job_6_31 : Search.job 6 31 = true := by decide +kernel
theorem job_6_37 : Search.job 6 37 = true := by decide +kernel
theorem job_6_41 : Search.job 6 41 = true := by decide +kernel
theorem job_6_43 : Search.job 6 43 = true := by decide +kernel
theorem job_6_47 : Search.job 6 47 = true := by decide +kernel
theorem job_6_53 : Search.job 6 53 = true := by decide +kernel
theorem job_6_59 : Search.job 6 59 = true := by decide +kernel
theorem job_6_61 : Search.job 6 61 = true := by decide +kernel
theorem job_6_67 : Search.job 6 67 = true := by decide +kernel
theorem job_6_71 : Search.job 6 71 = true := by decide +kernel
theorem job_6_73 : Search.job 6 73 = true := by decide +kernel
theorem job_6_79 : Search.job 6 79 = true := by decide +kernel
theorem job_6_83 : Search.job 6 83 = true := by decide +kernel
theorem job_6_89 : Search.job 6 89 = true := by decide +kernel
theorem job_6_97 : Search.job 6 97 = true := by decide +kernel
theorem job_6_101 : Search.job 6 101 = true := by decide +kernel
theorem job_6_103 : Search.job 6 103 = true := by decide +kernel
theorem job_6_107 : Search.job 6 107 = true := by decide +kernel

end Nine
