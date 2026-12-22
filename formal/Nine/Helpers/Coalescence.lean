import Nine.Helpers.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases

namespace Nine

variable {k : ℕ} {v z : Fin k → ℤ}

/-- Choose two neighboring ratios zᵢ/vᵢ. Their strictly intermediate mediant
is none of the ratios, and equalizes two absolute coordinates. -/
theorem exists_merge (hv : ∀ i, 0 < v i) (hi : Independent v z) :
    ∃ a b : ℤ, Merge (fun i => a * v i + b * z i) := by
  classical
  let f (i : Fin k) : ℚ := z i / (v i : ℚ)
  have hpos (i : Fin k) : (0:ℚ) < v i := by exact_mod_cast hv i
  have hlt : ∃ i j, f i < f j := by
    obtain ⟨i,j,h⟩ := hi
    have hne : f i ≠ f j := by
      intro he
      have e := (div_eq_div_iff (hpos i).ne' (hpos j).ne').mp he
      apply h
      rw [mul_comm, mul_comm (v j)]
      exact_mod_cast e.symm
    rcases lt_or_gt_of_ne hne with hl|hr
    · exact ⟨i,j,hl⟩
    · exact ⟨j,i,hr⟩
  obtain ⟨i,j₀,h₀⟩ := hlt
  let S := Finset.univ.filter (fun j => f i < f j)
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image f ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₀⟩⟩
  have h : f i < f j := (Finset.mem_filter.mp hj).2
  let r : ℚ := ((z i : ℚ) + z j) / (v i + (v j : ℚ))
  have hc := (div_lt_div_iff₀ (hpos i) (hpos j)).mp h
  have hsum := add_pos (hpos i) (hpos j)
  have hir : f i < r := (div_lt_div_iff₀ (hpos i) hsum).mpr (by linarith only [hc])
  have hrj : r < f j := (div_lt_div_iff₀ hsum (hpos j)).mpr (by linarith only [hc])
  refine ⟨-(z i + z j), v i + v j, ?_, ?_⟩
  · intro l he
    have hl : f l = r := by
      apply (div_eq_div_iff (hpos l).ne' hsum.ne').mpr
      have h' : z l * (v i + v j) = (z i + z j) * v l := by linarith only [he]
      exact_mod_cast h'
    have il : f i < f l := hl ▸ hir
    have := hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,il⟩)
    exact (not_le.mpr hrj) (hl ▸ this)
  · intro inj
    have h1 : -(z i + z j) * v i + (v i + v j) * z i =
        - (-(z i + z j) * v j + (v i + v j) * z j) := by ring
    have he : i = j := inj ((congrArg abs h1).trans (abs_neg _))
    exact h.ne (congrArg f he)

theorem plane_of_merge {a b : ℤ} {δ : ℝ}
    (h : Wins (fun i => a * v i + b * z i) δ) :
    ∃ x y : ℝ, ∀ i, δ ≤ ‖(((v i : ℝ) * x + (z i : ℝ) * y) : UnitAddCircle)‖ := by
  obtain ⟨t,ht⟩ := h
  refine ⟨a*t,b*t,fun i => ?_⟩
  have he : (v i : ℝ) * (a * t) + z i * (b * t) = ((a * v i + b * z i : ℤ) : ℝ) * t := by
    push_cast
    ring
  rw [he]
  exact ht i

/-- Convert a smaller set of positive speeds into the index type of its induction row. -/
theorem earlier_set {S : Finset ℤ} (he : Earlier k)
    (hs : S.Nonempty) (hlt : S.card < k) (hk : k ≤ 9) (hp : ∀ x ∈ S, 0 < x)
    (h8 : S.card = 8 → ¬ Consecutive (fun i : S => i.val)) :
    ∃ t : ℝ, ∀ x ∈ S, goal S.card ≤ ‖(((x : ℝ) * t) : UnitAddCircle)‖ := by
  let e := S.equivFin.symm
  let w (i : Fin S.card) := (e i).val
  have hw : Eligible w := by
    refine ⟨fun i => hp _ (e i).property, fun i j h => e.injective (Subtype.ext h), ?_, by omega⟩
    intro hcard hh
    apply h8 hcard
    obtain ⟨d,hd,ha,hb⟩ := hh
    refine ⟨d,hd,?_,?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact ha j
    · intro a h₁ h₂
      obtain ⟨i,hi⟩ := hb a h₁ h₂
      exact ⟨e i,hi⟩
  obtain ⟨t,ht⟩ := he _ (Finset.card_pos.mpr hs) hlt w hw
  refine ⟨t, fun x hx => ?_⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨x,hx⟩
  simpa only [w, hj] using ht j

theorem plane_threshold {j : ℕ} (hj : 0 < j) (hlt : j < k)
    (h₁ : 3 ≤ k) (h₂ : k ≤ 9) : planeGoal k ≤ goal j := by
  interval_cases k <;> interval_cases j <;> norm_num [planeGoal, scale, goal, numer, denom]

theorem previous_threshold {j : ℕ} (hj : 0 < j) (hlt : j < k)
    (h₁ : 3 ≤ k) (h₂ : k ≤ 9) : goal (k-1) ≤ goal j := by
  interval_cases k <;> interval_cases j <;> norm_num [goal, numer, denom]

theorem earlier_merge (h₁ : 3 ≤ k) (h₂ : k ≤ 9) (he : Earlier k)
    (hm : Merge v) (h8 : k = 9 → ¬ Consecutive v) : Wins v (goal (k-1)) := by
  classical
  let S := Finset.univ.image (fun i => |v i|)
  have mem (i) : |v i| ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hs : S.Nonempty := ⟨_,mem ⟨0,by omega⟩⟩
  have hlt : S.card < k := by
    have hh : S.card ≤ k := (Finset.card_image_le).trans (by simp)
    by_contra! h
    have eq : S.card = (Finset.univ : Finset (Fin k)).card := by simp [le_antisymm hh h]
    have hi := Finset.card_image_iff.mp eq
    exact hm.2 fun i j heq => hi (Finset.mem_univ i) (Finset.mem_univ j) heq
  have hp : ∀ x ∈ S, 0 < x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact abs_pos.mpr (hm.1 i)
  have hnot : S.card = 8 → ¬ Consecutive (fun i : S => i.val) := by
    rintro hcard ⟨d, hd, ha, hb⟩
    apply h8 (by omega)
    refine ⟨d,hd,?_,?_⟩
    · intro i
      simpa only [abs_abs] using ha ⟨_,mem i⟩
    · intro a h₃ h₄
      obtain ⟨⟨x,hx⟩, heq⟩ := hb a h₃ h₄
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i,by simpa only [abs_abs] using heq⟩
  obtain ⟨t,ht⟩ := earlier_set he hs hlt h₂ hp hnot
  refine ⟨t,fun i => ?_⟩
  rw [← norm_abs_speed]
  exact (previous_threshold (Finset.card_pos.mpr hs) hlt h₁ h₂).trans (ht _ (mem i))

theorem exact_plane_from_earlier (hm9 : MergeNine) (h₁ : 3 ≤ k) (h₂ : k ≤ 9)
    (he : Earlier k) (hv : Eligible v) : PlaneBound v (goal (k-1)) := by
  intro z hi
  by_cases hk : k = 9
  · subst k
    obtain ⟨a,b,hm,hn⟩ := hm9 v z hv.sep (hv.nine rfl) hi
    exact plane_of_merge (earlier_merge h₁ h₂ he hm (fun _ => hn))
  · obtain ⟨a,b,hm⟩ := exists_merge hv.pos hi
    exact plane_of_merge (earlier_merge h₁ h₂ he hm (fun h => (hk h).elim))

theorem plane_from_earlier (hm9 : MergeNine) (h₁ : 3 ≤ k) (h₂ : k ≤ 9)
    (he : Earlier k) (hv : Eligible v) : PlaneBound v (planeGoal k) := by
  intro z hi
  obtain ⟨a,b,h⟩ := exact_plane_from_earlier hm9 h₁ h₂ he hv z hi
  exact ⟨a,b,fun i => (plane_threshold (j:=k-1) (by omega) (by omega) h₁ h₂).trans (h i)⟩

end Nine
