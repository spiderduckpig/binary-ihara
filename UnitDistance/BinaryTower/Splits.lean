module

public import UnitDistance.BinaryTower.Raw

@[expose] public section

/-!
# Exact coverage of binary coefficient products

At word length n the possible summands are precisely the splits with
total binary digit sum at most n. The cut algorithm lists each once.
-/

namespace UnitDistance.BinaryTower.Trace.Raw
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem push_inj (i j : ℕ) : Function.Injective (push i j) := by
  rintro ⟨x,d,e⟩ ⟨y,p,q⟩ h
  simp only [push, Prod.mk.injEq] at h ⊢
  omega

theorem push_diff (j k : ℕ) (x y : Split) : push 0 j x ≠ push 1 k y := by
  intro h
  have := congrArg Prod.fst h
  simp only [push] at this
  omega

theorem nodup_cuts (t b n : ℕ) : (cuts t b n).Nodup := by
  induction t generalizing b n with
  | zero => unfold cuts; split <;> simp
  | succ t ih =>
    rw [cuts]
    split
    · simp
    split
    · simp
    split
    · apply List.nodup_flatMap.mpr
      constructor
      · intro p _
        simp [push_diff]
      · apply (ih (b/2) (n-1)).imp
        intro x y h
        change List.Disjoint [push 0 1 x, push 1 0 x] [push 0 1 y, push 1 0 y]
        rw [List.disjoint_iff_ne]
        simp [push_diff,(push_inj 0 1).eq_iff,(push_inj 1 0).eq_iff,h,
          Ne.symm (push_diff 1 0 y x)]
    · split
      · rw [List.append_nil]
        exact (ih _ _).map (push_inj _ _)
      · apply ((ih _ _).map (push_inj _ _)).append ((ih _ _).map (push_inj _ _))
        rw [List.disjoint_iff_ne]
        intro x hx y hy
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp hy
        exact push_diff _ _ _ _

theorem bits_zero {x : ℕ} (hx : ones x = 0) : x = 0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_contra h
    rw [ones_step] at hx
    have := ih (x/2) (by omega) (by omega)
    omega

theorem lift_bit (z i : ℕ) (hi : i < 2) : ones (2*z+i) = ones z+i := by
  rw [ones_step, show (2*z+i)%2 = i by omega,show (2*z+i)/2 = z by omega, add_comm]

def valid (b n : ℕ) (p : Split) : Prop :=
  p.1 ≤ b ∧ p.2.1 = ones p.1 ∧ p.2.2 = ones (b-p.1) ∧ p.2.1 + p.2.2 ≤ n

theorem forward {b n i j : ℕ} {p : Split} (hi : i < 2) (hj : j < 2)
    (h : valid b n p) : valid (2*b+i+j) (n+i+j) (push i j p) := by
  rcases p with ⟨x,d,e⟩
  simp only [valid, push] at h ⊢
  have he : 2*b+i+j-(2*x+i) = 2*(b-x)+j := by omega
  rw [he,lift_bit _ _ hi,lift_bit _ _ hj]
  omega

theorem backward {b n i j : ℕ} {p : Split} (hi : i < 2) (hj : j < 2)
    (h : valid (2*b+i+j) n p) (hp : p.1%2 = i) :
    i+j ≤ n ∧ ∃ q, valid b (n-(i+j)) q ∧ push i j q = p := by
  rcases p with ⟨x,d,e⟩
  simp only [valid] at h hp
  have hx : 2*(x/2)+i = x := by omega
  have hy : 2*b+i+j-x = 2*(b-x/2)+j := by omega
  have hd := lift_bit (x/2) i hi
  rw [hx] at hd
  rw [hy, lift_bit _ _ hj] at h
  refine ⟨by omega, (x/2,d-i,e-j), ?_⟩
  simp only [valid, push, Prod.mk.injEq]
  omega

theorem zero_iff (p : Split) (n : ℕ) : p ∈ [(0,0,0)] ↔ valid 0 n p := by
  rcases p with ⟨x,y,z⟩
  by_cases h : x = 0
  · subst x
    simp [valid,ones]
    omega
  · simp [valid,h]

theorem cuts_iff (t b n : ℕ) (p : Split) (hb : b < 2^t) :
    p ∈ cuts t b n ↔ valid b n p := by
  induction t generalizing b n p with
  | zero =>
    have : b = 0 := by simp at hb; omega
    subst b
    rw [cuts, ite_eq_left rfl]
    exact zero_iff _ _
  | succ t ih =>
    rw [pow_succ] at hb
    rw [cuts]
    split
    next hz => subst b; exact zero_iff _ _
    next hz =>
      split
      next hn =>
        subst n
        simp only [List.not_mem_nil, false_iff]
        intro h
        unfold valid at h
        have := bits_zero (x := p.1) (by omega)
        have := bits_zero (x := b-p.1) (by omega)
        omega
      next hn =>
        have hl : b/2 < 2^t := by omega
        split
        next ho =>
          have h1 : 2*(b/2)+0+1 = b := by omega
          have h2 : 2*(b/2)+1+0 = b := by omega
          simp only [List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,ih _ _ _ hl]
          constructor
          · rintro ⟨q,hq,hp|hp⟩
            · subst p
              simpa only [h1,show n-1+0+1 = n by omega] using
                forward (i:=0) (j:=1) (by decide) (by decide) hq
            · subst p
              simpa only [Nat.add_zero, h1, show n-1+1 = n by omega] using
                forward (i:=1) (j:=0) (by decide) (by decide) hq
          · intro h
            rcases (show p.1%2 = 0 ∨ p.1%2 = 1 by omega) with hp|hp
            · obtain ⟨q,hq,he⟩ := (backward (b:=b/2) (i:=0) (j:=1)
                (by decide) (by decide) (h1.symm ▸ h) hp).2
              exact ⟨q,hq,.inl he.symm⟩
            · obtain ⟨q,hq,he⟩ := (backward (b:=b/2) (i:=1) (j:=0)
                (by decide) (by decide) (h2.symm ▸ h) hp).2
              exact ⟨q,hq,.inr he.symm⟩
        next he =>
          have h1 : 2*(b/2)+0+0 = b := by omega
          have h2 : 2*(b/2-1)+1+1 = b := by omega
          have hl' : b/2-1 < 2^t := by omega
          rw [List.mem_append]
          constructor
          · rintro (h | h)
            · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
              simpa only [h1,Nat.add_zero] using forward (i:=0) (j:=0)
                (by decide) (by decide) ((ih _ _ _ hl).mp hq)
            · split at h
              next => contradiction
              next hge =>
                obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
                simpa only [h2,show n-2+1+1 = n by omega] using forward (i:=1) (j:=1)
                  (by decide) (by decide) ((ih _ _ _ hl').mp hq)
          · intro h
            rcases (show p.1%2 = 0 ∨ p.1%2 = 1 by omega) with hp|hp
            · obtain ⟨q,hq,hp⟩ := (backward (b:=b/2) (i:=0) (j:=0)
                (by decide) (by decide) (h1.symm ▸ h) hp).2
              exact .inl (List.mem_map.mpr ⟨q,(ih _ _ _ hl).mpr hq,hp⟩)
            · obtain ⟨hge,q,hq,hp⟩ := backward (b:=b/2-1) (i:=1) (j:=1)
                (by decide) (by decide) (h2.symm ▸ h) hp
              rw [ite_eq_right (by omega : ¬n < 2)]
              exact .inr (List.mem_map.mpr ⟨q,(ih _ _ _ hl').mpr hq,hp⟩)

theorem splits_spec (b n : ℕ) :
    (splits b n).Nodup ∧ ∀ p, p ∈ splits b n ↔ valid b n p :=
  ⟨nodup_cuts _ _ _,fun p => cuts_iff _ _ _ p Nat.lt_log2_self⟩

end UnitDistance.BinaryTower.Trace.Raw
