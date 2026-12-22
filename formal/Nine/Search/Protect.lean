import Nine.Compute.Protect
import Nine.Search.Branch
import Nine.Helpers.GapShift

/-! The eight protected coordinates need not be consecutive. A single
unprotected coordinate and the explicit numerical budget suffice. -/
namespace Nine.Search

variable {m s k y : ℕ} {x : Fin k → ℕ} {r : List ℕ}

private theorem one_large (h : (List.ofFn x).filter (Nat.blt 8) = [y]) :
    ∃ i : Fin k, x i = y ∧ ∀ j, j ≠ i → x j ≤ 8 := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    rw [List.ofFn_succ,List.filter_cons] at h
    split at h
    · rw [List.cons.injEq] at h
      refine ⟨0,h.1,?_⟩
      intro j hj
      cases j using Fin.cases with
      | zero => exact (hj rfl).elim
      | succ j =>
        have hh := List.filter_eq_nil_iff.mp h.2 _
          (List.mem_ofFn.mpr ⟨j,rfl⟩)
        simp only [Nat.blt_eq,not_lt] at hh
        exact hh
    · next he =>
      obtain ⟨i,hi,hr⟩ := ih h
      refine ⟨i.succ,hi,?_⟩
      intro j hj
      cases j using Fin.cases with
      | zero =>
        simp only [Nat.blt_eq,not_lt] at he
        exact he
      | succ j => exact hr j fun e => hj (congrArg Fin.succ e)

theorem protectSmall_sound {v : Fin 9 → ℕ} (hm : 0 < m)
    (hp : r.Perm (List.ofFn (foldedRow v m s))) (h : protectSmall m r = true) :
    GapShift v m := by
  unfold protectSmall at h
  split at h
  · next y he =>
    have hr := (hp.filter (Nat.blt 8)).symm
    rw [he] at hr
    obtain ⟨i,hi,hsmall⟩ := one_large (List.perm_singleton.mp hr)
    have heq : foldedRow v m (s%m) = foldedRow v m s := by
      funext j
      simp only [foldedRow,folded,Nat.mul_mod_mod]
    apply GapShift.of_bound (i:=i) (b:=8) (Nat.mod_lt s hm)
    · rw [heq,hi]
      exact Nat.ble_eq.mp h
    · rw [heq]
      exact hsmall
  · contradiction

theorem protect_sound (hm : 0 < m) (h : protect m r = true) : Rejects 9 m r := by
  intro v hv
  refine ⟨m,dvd_refl _,hm,Or.inr (Or.inr (Or.inr ⟨rfl,?_⟩))⟩
  obtain ⟨u,_,hp⟩ := hv
  rw [protect,Bool.and_eq_true,Bool.or_eq_true] at h
  rcases h.2 with hc|hc
  · exact protectSmall_sound hm hp hc
  obtain ⟨y,_,hy⟩ := List.any_eq_true.mp hc
  let z := inverse m y
  apply protectSmall_sound (s:=u*z) hm _ hy
  have hh := hp.map fun a => folded m (a*z)
  rw [List.map_ofFn] at hh
  simp only [Function.comp_def,foldedRow,folded_mul _ _ _ hm,mul_assoc] at hh
  exact hh

end Nine.Search
