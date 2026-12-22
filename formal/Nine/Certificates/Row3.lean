import Nine.Compute.Program

/-! The 3-speed computations, each checked by the Lean kernel. -/

namespace Nine

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

theorem job_3_3 : Search.job 3 3 = true := by decide +kernel
theorem job_3_4 : Search.job 3 4 = true := by decide +kernel
theorem job_3_11 : Search.job 3 11 = true := by decide +kernel
theorem job_3_13 : Search.job 3 13 = true := by decide +kernel
theorem job_3_19 : Search.job 3 19 = true := by decide +kernel

end Nine
