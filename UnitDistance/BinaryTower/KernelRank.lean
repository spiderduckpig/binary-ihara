module

public import UnitDistance.BinaryTower.LeadingKernel

@[expose] public section

/-! Each additional independent entry in a row multiplies the
Hilbert bound for the leading annihilator by t/(1+t). -/
namespace UnitDistance.BinaryTower.SixGrowth
open Module GroupAugmentation LinearMap Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

variable (P : Plan)

variable {G : Type} [Group G] [Fintype G]

theorem quotient_compare {Y : Type} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    {U U' : Submodule k (A k G)} {V V' : Submodule k Y} (f : A k G →ₗ[k] Y)
    (h : ∀ x ∈ U, f x ∈ V) (hi : ∀ x ∈ U, f x ∈ V' → x ∈ U') (hv : V' ≤ V) :
    finrank k U + finrank k V' ≤ finrank k V + finrank k U' := by
  let p := V'.mkQ
  have him : U.map (p.comp f) ≤ V.map p := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨f x,h x hx,rfl⟩
  have hk : U ⊓ LinearMap.ker (p.comp f) ≤ U' := fun x hx =>
    hi x hx.1 ((Submodule.Quotient.mk_eq_zero V').mp hx.2)
  have he := rank_map U (p.comp f)
  have he' := rank_map V p
  have hp : LinearMap.ker p = V' := Submodule.ker_mkQ V'
  rw [hp,inf_eq_right.mpr hv] at he'
  have hl := Submodule.finrank_mono him
  have hl' := Submodule.finrank_mono hk
  omega

def b (a : ℕ → A k G) (j n : ℕ) :=
  (finrank k (ann a j n) : ℝ) - finrank k (power k G (n+1))

def kernel_mass (a : ℕ → A k G) (j M : ℕ) :=
  ∑ n ∈ range M, b a j n * (P.t:ℝ)^n

variable {a : ℕ → A k G} {r j : ℕ}

theorem b_pair (h : Independent a r) (hj : j < r) (n : ℕ) :
    b a (j+1) n + b a (j+1) (n+1) ≤ b a j n := by
  obtain ⟨χ,h₁,h₂⟩ := injection h hj n
  have hu : (finrank k (ann a (j+1) (n+1)) : ℝ) + finrank k (ann a (j+1) n) ≤
      finrank k (ann a j n) + finrank k (power k G (n+2)) := by
    exact_mod_cast quotient_compare χ.D h₁ h₂ (nest a j n)
  unfold b
  linarith only [hu]

theorem b_nonneg (h : Independent a r) (hj : j ≤ r) (n : ℕ) : 0 ≤ b a j n :=
  sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono (inside h hj n)))

theorem b_zero (h : Independent a r) (hj : j < r) : b a (j+1) 0 = 0 := by
  obtain ⟨χ,hχ,_⟩ := h.dual j hj
  have hu : ann a (j+1) 0 ≤ power k G 1 := by
    intro x hx
    have he := χ.lowers 1 (hx.2 j (by omega))
    rw [χ.leibniz,power_one] at he
    change augmentation k G _ = 0 at he
    rw [map_add,map_mul,map_mul,hχ,h.positive j hj,mul_zero,mul_one,zero_add] at he
    rw [power_one]
    exact he
  unfold b
  rw [le_antisymm hu (inside h hj 0),sub_self]

theorem b_start (a : ℕ → A k G) (n : ℕ) : b a 0 n = layer G n := by
  have he : ann a 0 n = power k G n := le_antisymm (fun _ hx => hx.1)
    (fun x hx => ⟨hx,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩)
  rw [b,he,rank_delta]

end
end UnitDistance.BinaryTower.SixGrowth
