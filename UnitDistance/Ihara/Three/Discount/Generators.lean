module

public import UnitDistance.Ihara.Three.Flags

@[expose] public section

/-!
# Generators of a delayed coefficient ideal

The recursion for `family` can be tested in any graded left ideal by
checking just the plain product and the shorter products with a cube
at the left. The outer letter of the recursion is on the right.
-/

namespace UnitDistance.Ihara.Three
noncomputable section
set_option autoImplicit false

variable {k B : Type} [Field k] [Ring B] [Algebra k B] {F U V : Flag k B}

namespace Discount

/-- Pull back along right multiplication, shifting the layer. This may
contain more than the current filtration step, so we keep only the lower
inclusion from `Valid` during the induction. -/
def pull (U : Flag k B) (d : ℕ) (x : B) : Flag k B :=
  fun n => (U (n+d)).comap (LinearMap.mulRight k x)

theorem right_iff {d : ℕ} {x : B} (hu : ∀ n, F (n+1) ≤ U n) :
    right F V d x ≤ U ↔ V ≤ pull U d x := by
  constructor
  · intro h n
    rw [pull]
    apply Submodule.map_le_iff_le_comap.mp
    have hs := h (n+d)
    rw [right,if_pos (by omega : d ≤ n+d),Nat.add_sub_cancel] at hs
    exact le_trans le_sup_right hs
  intro h n
  rw [right]
  refine sup_le (hu n) ?_
  split
  · rename_i hd
    have hs := h (n-d)
    rw [pull,Nat.sub_add_cancel hd] at hs
    exact Submodule.map_le_iff_le_comap.mpr hs
  exact bot_le

theorem pull_deep (hf : Ranks.Filtered F) (hu : ∀ n, F (n+1) ≤ U n)
    {x : B} (hx : x ∈ F 1) (n : ℕ) : F (n+1) ≤ pull U 1 x n := by
  intro y hy
  exact hu (n+1) (hf.mul hy hx)

theorem pull_left (hl : Left F U) (x : B) : Left F (pull U 1 x) := by
  intro i j y v hy hv
  change v*x ∈ U (j+1) at hv
  change y*v*x ∈ U (i+j+1)
  rw [mul_assoc,add_assoc]
  exact hl hy hv

theorem ideal_iff (hf : Ranks.Filtered F) (hu : ∀ n, F (n+1) ≤ U n)
    (hl : Left F U) {x : B} {d : ℕ} : ideal F d x ≤ U ↔ x ∈ U d := by
  rw [ideal,right_iff hu]
  constructor
  · intro h
    have h1 := h 0 (show (1:B) ∈ F 0 by rw [hf.whole]; trivial)
    change 1*x ∈ U (0+d) at h1
    simpa using h1
  intro hx n y hy
  exact hl hy hx

theorem plain_tail (z : ℕ → B) (n : ℕ) :
    initialP (tail z) n * z 0 = initialP z (n+1) := by
  induction n with
  | zero => simp [initialP]
  | succ n ih =>
    calc
      _ = z (n+1) * (initialP (tail z) n * z 0) := mul_assoc _ _ _
      _ = _ := congrArg (fun y => z (n+1) * y) ih

theorem cube_tail (z : ℕ → B) {r : ℕ} (hr : 1 ≤ r) :
    initialQ (tail z) r * z 0 = initialQ z (r+1) := by
  cases r with
  | zero => omega
  | succ r =>
    calc
      _ = z (r+1) ^ 3 * (initialP (tail z) r * z 0) := mul_assoc _ _ _
      _ = _ := congrArg (fun y => z (r+1) ^ 3 * y) (plain_tail z r)

theorem generators (hf : Ranks.Filtered F) (n : ℕ) (U : Flag k B)
    (hu : ∀ j, F (j+1) ≤ U j) (hl : Left F U)
    (z : ℕ → B) (hz : ∀ j, z j ∈ F 1) :
    family F z (n+1) ≤ U ↔
      initialP z (n+1) ∈ U (n+1) ∧
      ∀ r, 1 ≤ r → r < n+1 → initialQ z r ∈ U (r+2) := by
  induction n generalizing U z with
  | zero =>
    rw [family,ideal_iff hf hu hl]
    rw [show initialP z 1 = z 0 by simp [initialP]]
    exact ⟨fun h => ⟨h,fun _ _ _ => False.elim (by omega)⟩,And.left⟩
  | succ n ih =>
    let V := pull U 1 (z 0)
    have hv : ∀ j, F (j+1) ≤ V j := pull_deep hf hu (hz 0)
    have hvl : Left F V := pull_left hl _
    have hp : initialP (tail z) (n+1) ∈ V (n+1) ↔ initialP z (n+2) ∈ U (n+2) := by
      change initialP (tail z) (n+1)*z 0 ∈ U (n+2) ↔ _
      rw [plain_tail]
    have hx : z 0 ^ 2 ∈ V 2 ↔ initialQ z 1 ∈ U 3 := by
      change z 0 ^ 2 * z 0 ∈ U 3 ↔ _
      simp [initialQ,initialP,pow_succ]
    have hc (r : ℕ) (hr : 1 ≤ r) :
        initialQ (tail z) r ∈ V (r+2) ↔ initialQ z (r+1) ∈ U (r+1+2) := by
      change initialQ (tail z) r * z 0 ∈ U (r+1+2) ↔ _
      rw [cube_tail z hr]
    rw [family,right_iff hu,sup_le_iff,ih V hv hvl (tail z) (fun j => hz (j+1)),
      ideal_iff hf hv hvl,hp,hx]
    constructor
    · rintro ⟨⟨hP,hQ⟩,h1⟩
      refine ⟨hP,fun r hr hq => ?_⟩
      by_cases he : r = 1
      · subst r
        exact h1
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      exact (hc j (by omega)).mp (hQ j (by omega) (by omega))
    rintro ⟨hP,hQ⟩
    exact ⟨⟨hP,fun r hr hq => (hc r hr).mpr (hQ (r+1) (by omega) (by omega))⟩,
      hQ 1 le_rfl (by omega)⟩

end Discount

/-- The given products generate the entire recursive family in the
associated graded algebra. No independence or nonvanishing is required. -/
theorem family_le_iff (hf : Ranks.Filtered F) (hu : Valid F U) (hl : Left F U)
    (z : ℕ → B) (hz : ∀ n, z n ∈ F 1) {q : ℕ} (hq : 1 ≤ q) :
    family F z q ≤ U ↔
      initialP z q ∈ U q ∧ ∀ r, 1 ≤ r → r < q → initialQ z r ∈ U (r+2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  exact Discount.generators hf n U (fun j => (hu j).1) hl z hz

theorem discount_of_left (hf : Ranks.Filtered F) (hu : Valid F U) (hl : Left F U)
    (z : ℕ → B) (hz : ∀ n, z n ∈ F 1) {q : ℕ} (hq : 1 ≤ q)
    (hp : initialP z q ∈ U q) (hc : ∀ r, 1 ≤ r → r < q → initialQ z r ∈ U (r+2)) :
    family F z q ≤ U :=
  (family_le_iff hf hu hl z hz hq).mpr ⟨hp,hc⟩

end
end UnitDistance.Ihara.Three
