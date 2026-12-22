import Nine.Compute.Program

/-! The 4-speed computations, each checked by the Lean kernel. -/

namespace Nine

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

theorem job_4_3 : Search.job 4 3 = true := by decide +kernel
theorem job_4_4 : Search.job 4 4 = true := by decide +kernel
theorem job_4_5 : Search.job 4 5 = true := by decide +kernel
theorem job_4_13 : Search.job 4 13 = true := by decide +kernel
theorem job_4_17 : Search.job 4 17 = true := by decide +kernel
theorem job_4_19 : Search.job 4 19 = true := by decide +kernel
theorem job_4_23 : Search.job 4 23 = true := by decide +kernel
theorem job_4_29 : Search.job 4 29 = true := by decide +kernel
theorem job_4_37 : Search.job 4 37 = true := by decide +kernel
theorem job_4_41 : Search.job 4 41 = true := by decide +kernel

end Nine
