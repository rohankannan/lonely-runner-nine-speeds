import Nine.Mathlib.KZRounding
import Nine.Helpers.Prefix
import Nine.Proof.Plane

/-! A simultaneous clearance on a larger rational space forces a lower
bound for the total squared lengths of the transverse basis vectors. -/
namespace Nine
open Finset

variable {d k r : ℕ} {v : Fin (d+1) → ℤ} {w : Fin d → Fin (d+1) → ℤ}
variable {u : Fin d → Fin (d+1) → ℚ} {l : Fin d → ℚ}

theorem KZ.Spec.error_cost {γ δ : ℝ} (hs : KZ.Spec v w u l)
    (hr : r ≤ d) (hf : ¬ Wins v δ) (hle : δ ≤ γ) {x : Fin (d+1) → ℝ}
    (hx : KZ.Span v u r x) (hgood : ∀ i, γ ≤ ‖((x i : ℝ) : UnitAddCircle)‖) :
    4 * (γ - δ)^2 ≤ ∑ j : Fin r, (l (Fin.castLE hr j) : ℝ) := by
  obtain ⟨t,z,e,he,_,herr⟩ := hs.approx hr x hx
  have hbad : ¬ ∀ i, δ ≤ ‖(((v i : ℝ)*t) : UnitAddCircle)‖ := fun h => hf ⟨t,h⟩
  push Not at hbad
  obtain ⟨i,hi⟩ := hbad
  have hb : ‖((x i : ℝ) : UnitAddCircle) - (((v i : ℝ)*t) : UnitAddCircle)‖ ≤ |e i| := by
    rw [← AddCircle.coe_sub,UnitAddCircle.norm_eq]
    apply (round_le _ (z i)).trans
    rw [he]
    exact le_of_eq (congrArg abs (by ring))
  have hgap : γ-δ ≤ |e i| := by
    linarith only [hb, hi, hgood i, norm_sub_norm_le ((x i : ℝ) : UnitAddCircle)
      (((v i : ℝ)*t) : UnitAddCircle)]
  have hsq : (γ-δ)^2 ≤ (e i)^2 := sq_le_sq.mpr (by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hgap)
  have hsum := Finset.single_le_sum (f:=fun j => (e j)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  rw [KZ.sum_below hr] at herr
  exact (mul_le_mul_of_nonneg_left (hsq.trans hsum) (by norm_num)).trans herr

theorem ExtendedIndependent.direction (hv : Eligible v) (hw : ExtendedIndependent v w)
    (j : Fin d) : Independent v (w j) := by
  by_contra hh
  have cross (i) : v 0 * w j i = v i * w j 0 :=
    by_contra fun h => hh ⟨0,i,h⟩
  let b (q : Fin d) : ℚ := if q = j then v 0 else 0
  have h := hw (-(w j 0 : ℚ)) b fun i => by
    simp only [b, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    have : (v 0 : ℚ)*w j i = (v i : ℚ)*w j 0 := by exact_mod_cast cross i
    linarith only [this]
  have hn : (v 0 : ℚ) ≠ 0 := by exact_mod_cast (hv.pos 0).ne'
  exact hn (by simpa [b] using h.2 j)

theorem goal_antitone {j : ℕ} (hj : 0 < j) (hle : j ≤ k) (hk : k ≤ 9) : goal k ≤ goal j := by
  have : 0 < k := hj.trans_le hle
  interval_cases k <;> interval_cases j <;> norm_num [goal,numer,denom]

theorem energy_lower (h₁ : 3 ≤ d+1) (h₂ : d+1 ≤ 9) (he : Earlier (d+1))
    (hv : Eligible v) (hf : ¬ Wins v (goal (d+1))) (hs : KZ.Spec v w u l) (hr : r ≤ d) :
    4 * (goal (d+1-r) - goal (d+1))^2 ≤ ∑ j : Fin r, (l (Fin.castLE hr j) : ℝ) := by
  have hi : ExtendedIndependent v w := hs.indep
  have hle := goal_antitone (by omega : 0 < d+1-r) (by omega : d+1-r ≤ d+1) h₂
  rcases r with _|_|r
  · simp
  · let j : Fin d := ⟨0,hr⟩
    obtain ⟨a,b,h⟩ := exact_plane_from_earlier merge_nine h₁ h₂ he hv (w j) (hi.direction hv j)
    exact hs.error_cost hr hf hle ((KZ.Span.line v u 1 a).plus ((hs.row j (by show 0 < 1; decide)).times b)) h
  obtain ⟨a,b,h⟩ := family_bound (w := fun j => w (Fin.castLE hr j))
    h₁ h₂ (by omega) (by omega) he hv (hi.prefix hr)
  exact hs.error_cost hr hf hle (hs.family hr a b) h

end Nine
