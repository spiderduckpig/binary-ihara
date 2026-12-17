module

public import Ihara.Orbit
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The filtered space of normalized functions on a product

Normalize the first argument at the identity. The diagonal action is right
translation on both factors, followed by renormalization in the first.
-/

namespace Ihara

open Module Finset
noncomputable section
set_option autoImplicit false

variable {k P G : Type*} [Field k] [Group P] [Group G]

def pureRow (a : P → k) (b : G → k) : P → G → k := fun x y => a x * b y

def mixed (k P G : Type*) [Field k] [Group P] [Group G] (n : ℕ) :
    Submodule k (P → G → k) :=
  Submodule.span k {w | ∃ (r s : ℕ) (a : P → k) (b : G → k),
    r+s ≤ n ∧ a ∈ low k P (r+1) ∧ a 1 = 0 ∧ b ∈ low k G (s+1) ∧ w = pureRow a b}

theorem plain_mem {n r s : ℕ} {a : P → k} {b : G → k} (hrs : r+s ≤ n)
    (ha : a ∈ low k P (r+1)) (hz : a 1 = 0) (hb : b ∈ low k G (s+1)) :
    pureRow a b ∈ mixed k P G n :=
  Submodule.subset_span ⟨r,s,a,b,hrs,ha,hz,hb,rfl⟩

theorem normalized_constant {a : P → k} (ha : a ∈ low k P 1) (hz : a 1 = 0) : a = 0 :=
  funext fun x => ((mem_low_one k P a).mp ha x).trans hz

theorem mixed_rows {n : ℕ} {v : P → G → k} (hv : v ∈ mixed k P G n) (x : P) :
    v x ∈ low k G n := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨r,s,a,b,hrs,ha,hz,hb,rfl⟩ := h
    cases r with
    | zero =>
      rw [normalized_constant ha hz, show pureRow 0 b x = 0 by funext y; simp [pureRow]]
      exact Submodule.zero_mem _
    | succ r =>
      exact (low k G n).smul_mem (a x) (level_mono (shift k G) (show s+1 ≤ n by omega) hb)
  | zero => exact (low k G n).zero_mem
  | add a b _ _ ha hb => exact (low k G n).add_mem ha hb
  | smul c a _ h => exact (low k G n).smul_mem c h

theorem mixed_zero : mixed k P G 0 = ⊥ := by
  apply bot_unique
  intro v hv
  apply (Submodule.mem_bot k).mpr
  funext x
  have h := mixed_rows hv x
  simpa only [low, level_zero, Submodule.mem_bot, Pi.zero_apply] using h

def twist (k : Type*) [Field k] (f : P →* G) (g : P) :
    (P → G → k) →ₗ[k] (P → G → k) where
  toFun v x y := v (x*g) (y*f g) - v g (y*f g) + v 1 y
  map_add' a b := by
    funext x y
    simp only [Pi.add_apply]
    ring
  map_smul' c a := by
    funext x y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, smul_add]

theorem twist_apply (f : P →* G) (g : P) (v : P → G → k) (x : P) (y : G) :
    twist k f g v x y = v (x*g) (y*f g) - v g (y*f g) + v 1 y := rfl

theorem twist_mul (f : P →* G) (g h : P) (v : P → G → k) :
    twist k f (g*h) v = twist k f g (twist k f h v) := by
  funext x y
  simp only [twist_apply, mul_assoc, map_mul, one_mul]
  ring

/-- The normalization makes the constant summand vanish in the mixed space. -/
theorem mixed_normalized {n : ℕ} {v : P → G → k} (hv : v ∈ mixed k P G n) :
    v 1 = 0 := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨r,s,a,b,_,_,hz,_,rfl⟩ := h
    funext y
    simp [pureRow,hz]
  | zero => rfl
  | add a b _ _ ha hb => simp [ha,hb]
  | smul c a _ h => simp [h]

theorem twist_identity (f : P →* G) (v : P → G → k) :
    twist k f 1 v = v := by
  funext x y
  simp [twist_apply]

def reduced (a : P → k) (g : P) : P → k :=
  fun x => a (x*g) - a g - a x

theorem reduced_low (a : P → k) (g : P) {r : ℕ} (hr : 1 ≤ r)
    (ha : a ∈ low k P (r+1)) : reduced a g ∈ low k P r := by
  have he : reduced a g = diff (shift k P) g a - (fun _ => a g) := by
    funext x
    simp only [reduced, Pi.sub_apply, diff_apply, shift_apply]
    ring
  rw [he]
  exact (low k P r).sub_mem ((mem_step _ _ a).mp ha g) (const_low k P _ hr)

theorem shift_low (b : G → k) (y : G) {s : ℕ} (hb : b ∈ low k G (s+1)) :
    shift k G y b ∈ low k G (s+1) := by
  have h := level_mono (shift k G) (Nat.le_succ s) ((mem_step _ _ b).mp hb y)
  simpa only [diff_apply, sub_add_cancel] using (low k G (s+1)).add_mem h hb

theorem twist_drop (f : P →* G) (n : ℕ) (g : P) (v : P → G → k)
    (hv : v ∈ mixed k P G (n+1)) : diff (twist k f) g v ∈ mixed k P G n := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨r,s,a,b,hrs,ha,hz,hb,rfl⟩ := h
    have he : diff (twist k f) g (pureRow a b) =
        pureRow (reduced a g) (shift k G (f g) b) +
        pureRow a (diff (shift k G) (f g) b) := by
      funext x y
      simp only [diff_apply, Pi.sub_apply, Pi.add_apply, twist_apply, pureRow, reduced, shift_apply, hz]
      ring
    rw [he]
    apply Submodule.add_mem
    · cases r with
      | zero =>
        rw [normalized_constant ha hz]
        have h0 : pureRow (reduced (0 : P → k) g) (shift k G (f g) b) = 0 := by
          funext x y
          simp [pureRow,reduced]
        rw [h0]
        exact Submodule.zero_mem _
      | succ r =>
        apply plain_mem (r := r) (s := s) (by omega) (reduced_low a g (by omega) ha)
        · simp [reduced,hz]
        · exact shift_low _ _ hb
    · cases s with
      | zero =>
        have hd := (mem_one (shift k G) b).mp hb (f g)
        have h0 : pureRow a (diff (shift k G) (f g) b) = 0 := by
          rw [diff_apply, hd, sub_self]
          funext x y
          simp [pureRow]
        rw [h0]
        exact Submodule.zero_mem _
      | succ s =>
        exact plain_mem (r := r) (s := s) (by omega) ha hz ((mem_step _ _ b).mp hb (f g))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

end
end Ihara
