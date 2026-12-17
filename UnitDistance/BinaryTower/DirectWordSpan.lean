module

public import UnitDistance.BinaryTower.DirectLinear
public import UnitDistance.BinaryTower.DirectPrice

@[expose] public section

/-! Generation of a filtered group algebra by letters whose first
weights span the tangent quotient. The induction takes place in the
actual augmentation powers, before collecting products. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Bill Bill.PBW GroupAugmentation
noncomputable section
namespace BasisChange

variable {K G : Type} [Field K] [Group G] {S : Finset ℕ}
    {w : ℕ → ℕ} {y : ℕ → A K G} {m n : ℕ}

def words (y : ℕ → A K G) (w : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) :=
  Submodule.span K (mon y '' {l | allowed S l ∧ n ≤ wt w l})

def singletons (y : ℕ → A K G) (w : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) :=
  Submodule.span K (y '' {i | i ∈ S ∧ w i=n})

theorem singleton_words (y : ℕ → A K G) (w : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) :
    singletons y w S n ≤ words y w S n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,⟨hi,rfl⟩,rfl⟩
  exact Submodule.subset_span ⟨[i],⟨by simpa [allowed] using hi,by simp [wt]⟩,by simp [mon]⟩

theorem times {a b : A K G} (ha : a ∈ words y w S n) (hb : b ∈ words y w S m) :
    a*b ∈ words y w S (n+m) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,⟨hl,hn⟩,rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨u,⟨hu,hm⟩,rfl⟩ := hb
      apply Submodule.subset_span
      refine ⟨l++u,⟨?_,?_⟩,by simp [mon]⟩
      · exact fun i hi => (List.mem_append.mp hi).elim (hl i) (hu i)
      rw [show wt w (l++u)=wt w l+wt w u by simp [wt]]
      exact Nat.add_le_add hn hm
    | zero => simp
    | add _ _ _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | zero => simp
  | add _ _ _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem leading (ht : power K G 1 ≤ singletons y w S 1 ⊔ power K G 2) (n : ℕ) :
    power K G n ≤ words y w S n ⊔ power K G (n+1) := by
  induction n with
  | zero =>
    intro z _
    have h1 : (1:A K G) ∈ words y w S 0 :=
      Submodule.subset_span ⟨[],⟨by simp [allowed],le_rfl⟩,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_, (words y w S 0).smul_mem (augmentation K G z) h1,
      z-augmentation K G z • 1,?_,by abel⟩
    rw [power_one]
    change augmentation K G _ = 0
    simp
  | succ n ih =>
    rw [power]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    have hb' : b ∈ power K G 1 := by rw [power_one]; exact hb
    obtain ⟨a₀,h₀,a₁,h₁,he⟩ := Submodule.mem_sup.mp (ih ha)
    obtain ⟨b₀,k₀,b₁,k₁,ke⟩ := Submodule.mem_sup.mp (ht hb')
    have kb : b₀ ∈ power K G 1 := by
      rw [← ke] at hb'
      exact (power K G 1).add_mem_iff_left (power_succ_le K G 1 k₁) |>.mp hb'
    refine Submodule.mem_sup.mpr ⟨_,times h₀ (singleton_words _ _ _ _ k₀),_,
      (power K G (n+2)).add_mem (mul_mem_add K G (m:=n+1) (n:=1) h₁ kb) (mul_mem_add K G ha k₁),?_⟩
    rw [← add_assoc,← add_mul,he,← mul_add,ke]

theorem generates (ht : power K G 1 ≤ singletons y w S 1 ⊔ power K G 2)
    {N : ℕ} (hN : power K G N = ⊥) (n : ℕ) : power K G n ≤ words y w S n := by
  generalize hd : N-n = d
  induction d generalizing n with
  | zero =>
    have hh := power_antitone K G (by omega : N ≤ n)
    rw [hN] at hh
    exact hh.trans bot_le
  | succ d ih =>
    apply (leading ht n).trans
    refine sup_le le_rfl ((ih (n+1) (by omega)).trans (Submodule.span_mono ?_))
    exact Set.image_mono (fun l hl => ⟨hl.1, Nat.le_of_succ_le hl.2⟩)

end BasisChange
end

end UnitDistance.BinaryTower.DirectGrowth
