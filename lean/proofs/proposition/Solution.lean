import Target
import Buckets

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨C,pos,bound⟩ := Profiles.profile_bound
  exact ⟨C,1,pos,bound⟩
