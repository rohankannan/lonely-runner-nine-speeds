import Nine.Compute.Program

/-! The 5-speed computations, each checked by the Lean kernel. -/

namespace Nine

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

theorem job_5_3 : Search.job 5 3 = true := by decide +kernel
theorem job_5_4 : Search.job 5 4 = true := by decide +kernel
theorem job_5_5 : Search.job 5 5 = true := by decide +kernel
theorem job_5_11 : Search.job 5 11 = true := by decide +kernel
theorem job_5_17 : Search.job 5 17 = true := by decide +kernel
theorem job_5_23 : Search.job 5 23 = true := by decide +kernel
theorem job_5_29 : Search.job 5 29 = true := by decide +kernel
theorem job_5_31 : Search.job 5 31 = true := by decide +kernel
theorem job_5_37 : Search.job 5 37 = true := by decide +kernel
theorem job_5_41 : Search.job 5 41 = true := by decide +kernel
theorem job_5_43 : Search.job 5 43 = true := by decide +kernel
theorem job_5_47 : Search.job 5 47 = true := by decide +kernel
theorem job_5_53 : Search.job 5 53 = true := by decide +kernel
theorem job_5_59 : Search.job 5 59 = true := by decide +kernel
theorem job_5_61 : Search.job 5 61 = true := by decide +kernel
theorem job_5_67 : Search.job 5 67 = true := by decide +kernel
theorem job_5_71 : Search.job 5 71 = true := by decide +kernel

end Nine
