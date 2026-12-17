module

public import Ihara.Difference

@[expose] public section

/-!
# A dimension estimate for a filtered action

Select one family of difference words in each scalar layer. The corresponding
vector-valued differences detect the same layer of every representation, and
on its top nonzero degree they take values in the invariant subspace.
-/

namespace Ihara

open Module Finset
noncomputable section
set_option autoImplicit false

variable {k P V : Type*} [Field k] [Group P] [AddCommGroup V] [Module k V]
    (T : P → V →ₗ[k] V)

theorem on_orbit (hT : ∀ g h v, T (g*h) v = T g (T h v))
    (φ : V →ₗ[k] k) (w : List P) (v : V) (g : P) :
    derivative (shift k P) w (fun x => φ (T x v)) g = φ (T g (derivative T w v)) := by
  induction w generalizing v with
  | nil => rfl
  | cons h w ih =>
    have e : diff (shift k P) h (fun x => φ (T x v)) =
        fun x => φ (T x (diff T h v)) := by
      funext x
      simp only [diff_apply, Pi.sub_apply, shift_apply, hT, map_sub]
    rw [derivative_cons, e, ih, derivative_cons]

theorem detect (h1 : ∀ v, T 1 v = v) (hT : ∀ g h v, T (g*h) v = T g (T h v))
    {i : ℕ} {ι : Type*} (a : ι → List P)
    (ht : ∀ f ∈ low k P (i+1), (∀ j, probe k P (a j) f = 0) → f ∈ low k P i)
    {v : V} (hv : v ∈ level T (i+1))
    (hz : ∀ j, derivative T (a j) v = 0) : v ∈ level T i := by
  intro w hw
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro φ
  let f : P → k := fun x => φ (T x v)
  have hf : f ∈ low k P (i+1) := by
    intro u hu
    funext x
    rw [show f = _ from (rfl : f = fun y => φ (T y v)), on_orbit T hT, hv u hu,
      map_zero, map_zero]
    rfl
  have hm : f ∈ low k P i := by
    apply ht f hf
    intro j
    change derivative (shift k P) (a j) (fun x => φ (T x v)) 1 = 0
    rw [on_orbit T hT, hz j, map_zero, map_zero]
  have h := congrFun (hm w hw) 1
  change derivative (shift k P) w (fun x => φ (T x v)) 1 = 0 at h
  rwa [on_orbit T hT, h1] at h

variable (W : ℕ → Submodule k V)
    (h0 : W 0 = ⊥)
    (hd : ∀ n g v, v ∈ W (n+1) → diff T g v ∈ W n)

include h0 hd in
theorem lower_by_word (w : List P) (n : ℕ) {v : V} (hv : v ∈ W n) :
    derivative T w v ∈ W (n - w.length) := by
  induction w generalizing n v with
  | nil => simpa using hv
  | cons g w ih =>
    cases n with
    | zero =>
      rw [h0, Submodule.mem_bot] at hv
      rw [hv, map_zero]
      exact Submodule.zero_mem _
    | succ n =>
      rw [derivative_cons, List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact ih n (hd n g _ hv)

include h0 hd in
theorem degree_bound (n : ℕ) : W n ≤ level T n := by
  intro v hv w hw
  have h := lower_by_word T W h0 hd w n hv
  rwa [hw, Nat.sub_self, h0, Submodule.mem_bot] at h

variable [Fintype P] [FiniteDimensional k V]
    (h1 : ∀ v, T 1 v = v) (hT : ∀ g h v, T (g*h) v = T g (T h v))

include h0 hd h1 hT in
theorem orbit_layer (n i : ℕ) :
    finrank k ↥(W n ⊓ level T (i+1)) ≤
      jump k P i * finrank k ↥(W (n-i) ⊓ level T 1) +
      finrank k ↥(W n ⊓ level T i) := by
  obtain ⟨a, ha, hb, _⟩ := probe_family k P i
  let F : V →ₗ[k] (Fin (jump k P i) → V) := LinearMap.pi fun j => derivative T (a j)
  let U := W n ⊓ level T (i+1)
  have hr : U.map F ≤ copies (jump k P i) (W (n-i) ⊓ level T 1) := by
    rintro _ ⟨v,hv,rfl⟩
    apply mem_copies.mpr
    intro j
    change derivative T (a j) v ∈ W (n-i) ⊓ level T 1
    constructor
    · have hx := lower_by_word T W h0 hd (a j) n hv.1
      rw [ha j] at hx
      exact hx
    · exact derivative_level T (a j) (n := 1) (by rw [ha]; exact hv.2)
  have hk : U ⊓ F.ker ≤ W n ⊓ level T i := by
    intro v hv
    exact ⟨hv.1.1, detect T h1 hT a hb hv.1.2 fun j =>
      congrFun (LinearMap.mem_ker.mp hv.2) j⟩
  have he := Nat.add_le_add (Submodule.finrank_mono hr) (Submodule.finrank_mono hk)
  rwa [rank_restrict U F, rank_copies] at he

include h0 hd h1 hT in
theorem orbit_bound (n m : ℕ) (hm : n ≤ m) :
    finrank k (W n) ≤
      ∑ i ∈ range m, jump k P i * finrank k ↥(W (n-i) ⊓ level T 1) := by
  suffices h : ∀ r : ℕ, finrank k ↥(W n ⊓ level T r) ≤
      ∑ i ∈ range r, jump k P i * finrank k ↥(W (n-i) ⊓ level T 1) by
    have e := (degree_bound T W h0 hd n).trans (level_mono T hm)
    have he : W n ⊓ level T m = W n := inf_eq_left.mpr e
    have hm' := h m
    rw [he] at hm'
    exact hm'
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, add_comm (∑ i ∈ range r, _)]
    exact (orbit_layer T W h0 hd h1 hT n r).trans (Nat.add_le_add_left ih _)

end
end Ihara
