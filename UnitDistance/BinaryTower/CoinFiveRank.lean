module

public import UnitDistance.BinaryTower.CoinFiveProject

@[expose] public section

/-! A quotient retaining at most five first-layer directions needs only
eight diagonal directions in the original nine-letter presentation. -/
namespace UnitDistance.BinaryTower.CoinFive
open GroupAugmentation Module
open TenGrowth (k layer Coeff letter evaluate)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

variable {G Q : Type} [Group G] [Group Q] {m d : ℕ}

/-- Only this part of the quadratic row calculation is needed. -/
structure Rows (v : Fin m → G) (r : ℕ) where
  span : Subgroup.closure (Set.range v) = ⊤
  space : Submodule k (Coeff m)
  symmetric : ∀ a ∈ space, Symmetric a
  vanish : ∀ a ∈ space, evaluate v a ∈ power k G 3
  rank : r ≤ finrank k (space.map (diagonal m))

def Rows.project {v : Fin m → G} {r : ℕ} (h : Rows v r)
    (f : G →* Q) (hf : Function.Surjective f) : Rows (f ∘ v) r where
  span := by
    rw [Set.range_comp,← MonoidHom.map_closure,h.span,Subgroup.map_top_of_surjective f hf]
  space := h.space
  symmetric := h.symmetric
  rank := h.rank
  vanish a ha := by
    have hm := induced_mem_power k G f 3 _ (h.vanish a ha)
    simpa only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,map_mul,
      letter,map_sub,map_one,induced_delta,Function.comp_apply] using hm

theorem count [Fintype Q] (b : Fin d → Ambient Q)
    (hb : power k Q 2 ≤ LinearMap.range (mult b) ⊔ power k Q 3)
    (U : Submodule k (Coeff d)) (hu : ∀ a ∈ U, mult b a ∈ power k Q 3) :
    layer Q 2 + finrank k U ≤ d*d := by
  obtain ⟨C,hC⟩ := Submodule.exists_isCompl U
  have hd := Submodule.finrank_add_eq_of_isCompl hC
  have hw : finrank k (Coeff d) = d*d := by
    rw [finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin]
  have hh : power k Q 2 ≤ C.map (mult b) ⊔ power k Q 3 := by
    intro x hx
    obtain ⟨_,⟨y,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp (hb hx)
    have hy : y ∈ U ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add,add_comm (mult b a),add_assoc]
    exact Submodule.mem_sup.mpr ⟨_,⟨_,hc,rfl⟩,_,(power k Q 3).add_mem (hu _ ha) hz,rfl⟩
  have hf := Submodule.finrank_sup_add_finrank_inf_eq (C.map (mult b)) (power k Q 3)
  have hm := Submodule.finrank_mono hh
  have hr := Submodule.finrank_map_le (mult b) C
  change finrank k (power k Q 2) - finrank k (power k Q 3) + finrank k U ≤ d*d
  have aux {w x y z a b c g : ℕ}
      (hd : w+x=y) (hw : y=d*d) (hf : z+a=b+c)
      (hm : g≤z) (hr : b≤x) : g-c+w≤d*d := by omega
  exact aux hd hw hf hm hr

variable [Fintype Q]

theorem Rows.loss {v : Fin m → Q} {r : ℕ} (h : Rows v r) :
    layer Q 2 + r + layer Q 1 ≤ layer Q 1 * layer Q 1 + m := by
  obtain ⟨d,b,p,hd,hp,he⟩ := coords v h.span
  have hb : power k Q 2 ≤ LinearMap.range (mult b) ⊔ power k Q 3 := by
    intro x hx
    obtain ⟨_,⟨a,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp (TenGrowth.second_span v h.span hx)
    exact Submodule.mem_sup.mpr ⟨_,⟨squareMap p a,rfl⟩,_,(power k Q 3).add_mem
      (he a) hz,by rw [← add_assoc]; simp⟩
  have hu : ∀ a ∈ h.space.map (squareMap p), mult b a ∈ power k Q 3 := by
    rintro _ ⟨a,ha,rfl⟩
    simpa using (power k Q 3).sub_mem (h.vanish a ha) (he a)
  have hc := count b hb _ hu
  have hr := rank_after p hp h.space h.symmetric
  have hh := h.rank
  rw [hd]
  have aux {x y z : ℕ} (hc : x+y≤d*d) (hr : z+d≤y+m) (hh : r≤z) :
      x+r+d≤d*d+m := by omega
  exact aux hc hr hh

theorem Rows.second {v : Fin 9 → Q} (h : Rows v 8) (h₁ : layer Q 1 ≤ 5) :
    layer Q 2 ≤ 21 := by
  rcases eq_or_lt_of_le h₁ with he|hl
  · have hh := h.loss
    rw [he] at hh
    omega
  have hd : layer Q 1 ≤ 4 := by omega
  exact (TenGrowth.layer_add Q 1 1).trans ((Nat.mul_le_mul hd hd).trans (by decide))

theorem Rows.sharp {v : Fin 9 → Q} (h : Rows v 9) (h₁ : layer Q 1 ≤ 5) :
    layer Q 2 ≤ 20 := by
  rcases eq_or_lt_of_le h₁ with he|hl
  · have hh := h.loss
    rw [he] at hh
    omega
  have hd : layer Q 1 ≤ 4 := by omega
  exact (TenGrowth.layer_add Q 1 1).trans ((Nat.mul_le_mul hd hd).trans (by decide))

end
end UnitDistance.BinaryTower.CoinFive
