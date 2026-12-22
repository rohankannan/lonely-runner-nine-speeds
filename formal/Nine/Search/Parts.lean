import Nine.Compute.Parts
import Nine.Search.Tables
import Nine.Search.Fast

namespace Nine.Search

theorem checked_sound {k p : ℕ} {leaf : Leaf}
    (hok : ∀ r, leaf r = true → Safe k p p r)
    (h : Checked k p leaf) : Exhausted k p := by
  have hi0 := h.initial
  have hc := h.all.ok
  simp only [fastInitial, Bool.and_eq_true, Nat.blt_eq] at hi0
  obtain ⟨⟨⟨hk,hp⟩,hu⟩,hg⟩ := hi0
  rw [List.all_eq_true] at hc
  intro v hb hn ho
  have hi : Input p v := ⟨hb,hn,ho⟩
  by_contra hf
  obtain ⟨b,r,hb₁,hb₂,hr,hcomp,hmin⟩ := position_best hp hk hu hg hi hf
  unfold width at hb₂
  have ht := hc (b-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega : 2 ≤ b), ratio,
    ite_eq_left (hcomp b (by simp) 1 (by simp))] at ht
  dsimp only [TaskData.search,TaskData.g,TaskData.adj,work] at ht
  rw [gridData_eq,neighborData_eq] at ht
  obtain ⟨ha,hadj⟩ := start_spec hp hi hr (clique_of_compatible hp hi hr hcomp)
  have hlen : r.length = k-2 := by
    have hl := hr.length
    simp only [List.length_cons] at hl
    omega
  have hw : ∀ i ∈ r, i < width p := fun i h => (hr.range hp hi i (by simp [h])).2
  obtain ⟨l,hl,hcheck⟩ :=
    fastCover_sound (grid_symmetric k p) hlen hw (grid_hits hp hf hr) ha hadj ht
  have hperm : (b::1::r).Perm l := List.perm_append_comm.trans hl
  rw [hmin l hperm, Bool.false_or] at hcheck
  exact hf (hok l hcheck v hi (hr.perm hperm))

end Nine.Search
