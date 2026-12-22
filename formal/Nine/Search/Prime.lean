import Nine.Search.Orbit
import Nine.Search.Cover

/-! Prime-level coverage and the complete arithmetic checker. -/

namespace Nine.Search

variable {k p b i j : ℕ} {x : Fin k → ℕ} {r : List ℕ}

theorem matrix_at {w : ℕ} {f : ℕ → ℕ → Bool} :
    (matrix w f i).testBit j = true ↔ i < w ∧ j < w ∧ f i j = true := by
  change (((pack w f w) >>> (i*w)) &&& ((1 <<< w) - 1)).testBit j = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  by_cases hj : j < w
  · rw [pack_spec hj]
    simp [hj]
  · simp [hj]

theorem grid_symmetric (k p : ℕ) : Symmetric (grid k p) := by
  intro i j
  apply Bool.eq_iff_iff.mpr
  rw [grid, matrix_at, matrix_at, pass, pass]
  change i < width p ∧ j < width p ∧
    Nat.ble _ (Nat.mul (folded p (j*i)) _) = true ↔
    j < width p ∧ i < width p ∧ Nat.ble _ (Nat.mul (folded p (i*j)) _) = true
  rw [mul_comm j]
  tauto

theorem grid_hits (hp : 0 < p) (hf : ¬ Killed x (top p))
    (hr : Represents x p (b::1::r)) :
    MustHit (grid k p) r (Nat.land (grid k p b) (grid k p 1)) := by
  intro t ht
  change (grid k p b &&& grid k p 1).testBit t = true at ht
  rw [Nat.testBit_and, Bool.and_eq_true, grid, matrix_at, matrix_at] at ht
  by_contra! hnone
  apply hf
  apply Killed.mono _ (dvd_mul_right p (2^16))
  apply grid_reject (s:=t) hp _ x hr
  intro z hz
  have ht' : pass (numer k * p) (denom k) p z t = true := by
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ht.1.2.2
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ht.2.2.2
    have hz' : (grid k p z).testBit t = true := by
      rw [grid_symmetric k p z t]
      simpa using hnone z hz
    exact (matrix_at.mp hz').2.2
  rw [pass,Nat.ble_eq] at ht'
  rw [Nat.mul_comm z t]
  exact ht'

theorem clique_of_compatible (hp : 0 < p) (hi : Input p x) (hr : Represents x p r)
    (hc : Compatible p b r) : Clique (neighbors p b) r := by
  intro y hy z hz
  exact matrix_at.mpr ⟨(hr.range hp hi y hy).2,(hr.range hp hi z hz).2,hc y hy z hz⟩

theorem start_spec {adj : Matrix} (hp : 0 < p) (hi : Input p x)
    (hr : Represents x p (b::1::r)) (hc : Clique adj (b::1::r)) :
    InMask r (start p b adj) ∧ Clique adj r := by
  have sub (z) (hz : z ∈ r) : z ∈ b::1::r := by simp [hz]
  refine ⟨?_, fun y hy z hz => hc y (sub y hy) z (sub z hz)⟩
  intro z hz
  have hpos := hr.range hp hi z (sub z hz)
  have hh : (2^width p - 2 : ℕ).testBit z = true := by
    have hz' : z = (z-1).succ := by omega
    rw [hz', Nat.testBit_succ, show (2^width p-2)/2 = 2^(p/2)-1 by
      unfold width; rw [pow_succ]; omega, Nat.testBit_two_pow_sub_one]
    rw [decide_eq_true_eq]
    unfold width at hpos
    omega
  change ((adj b &&& adj 1) &&& ((1 <<< width p)-2)).testBit z = true
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true,
    Nat.shiftLeft_eq, one_mul]
  exact ⟨⟨hc b (by simp) z (sub z hz),hc 1 (by simp) z (sub z hz)⟩,hh⟩

theorem primeCheckWith_sound {check : List ℕ → Bool}
    (hok : ∀ r, check r = true → Safe k p p r)
    (h : primeCheckWith k p check = true) : Exhausted k p := by
  simp only [primeCheckWith, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hk,hp⟩,hu⟩,hg⟩,hc⟩ := h
  intro v hb hn ho
  have hi : Input p v := ⟨hb,hn,ho⟩
  by_contra hf
  obtain ⟨b,r,hb₁,hb₂,hr,hcomp⟩ := position_min hp hk hu hg hi hf
  unfold width at hb₂
  have ht := hc (b-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega : 2 ≤ b), pairCheck,
    ite_eq_left (hcomp b (by simp) 1 (by simp))] at ht
  obtain ⟨ha,hadj⟩ := start_spec hp hi hr (clique_of_compatible hp hi hr hcomp)
  have hlen : r.length = k-2 := by
    have hl := hr.length
    simp only [List.length_cons] at hl
    omega
  obtain ⟨l,hl,hcheck⟩ :=
    cover_sound (grid_symmetric k p) hlen (grid_hits hp hf hr) ha hadj ht
  apply hf
  exact hok l hcheck v hi (hr.perm (List.perm_append_comm.trans hl))

theorem primeCheck_sound (hp : 0 < p) (h : primeCheck k p = true) : Exhausted k p :=
  primeCheckWith_sound (fun _ => liftCheck_sound hp) h

end Nine.Search
