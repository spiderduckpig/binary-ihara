module

public import UnitDistance.GroupAugmentationNilpotence

@[expose] public section

/-! Growth under a finite group surjection. The kernel contributes its
order just once to the dimension of a truncated group algebra. No
nilpotence hypothesis or compatible choice of bases is needed. -/
namespace UnitDistance.BinaryTower.TenGrowth
open GroupAugmentation Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
abbrev k := ZMod 2
variable {G Q : Type} [Group G] [Group Q]

/-- The dimension of the actual augmentation layer over the binary field. -/
def layer (G : Type) [Group G] (i : ℕ) : ℕ :=
  finrank k (power k G i) - finrank k (power k G (i+1))

/-- Choose representatives of a basis of U/V in U. -/
theorem representatives [Fintype G] (U V : Submodule k (A k G)) (h : V ≤ U) :
    ∃ d : ℕ, ∃ b : Fin d → A k G, d + finrank k V = finrank k U ∧
      Submodule.span k (Set.range b) ≤ U ∧ U ≤ Submodule.span k (Set.range b) ⊔ V := by
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl V
  let X := U ⊓ W
  have hs : X ⊔ V = U := by
    refine le_antisymm (sup_le inf_le_left h) ?_
    intro x hx
    have ht : x ∈ V ⊔ W := by rw [hW.sup_eq_top]; trivial
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ht
    have hz' := U.sub_mem hx (h hy)
    rw [add_sub_cancel_left] at hz'
    exact Submodule.mem_sup.mpr ⟨z,⟨hz',hz⟩,y,hy,add_comm _ _⟩
  have hd : Disjoint X V := hW.disjoint.symm.mono_left inf_le_right
  let b := Module.finBasis k X
  refine ⟨_,X.subtype ∘ b,?_,?_⟩
  · have he := Submodule.finrank_sup_add_finrank_inf_eq X V
    rw [hs,hd.eq_bot,finrank_bot,add_zero] at he
    exact he.symm
  · rw [Set.range_comp,Submodule.span_image,b.span_eq,Submodule.map_subtype_top,hs]
    exact ⟨inf_le_left,le_rfl⟩

/-- Products of the two indicated powers span the power at the sum of the degrees. -/
theorem add_le (i j : ℕ) (S : Submodule k (A k G))
    (h : ∀ a ∈ power k G i, ∀ b ∈ power k G j, a*b ∈ S) :
    power k G (i+j) ≤ S := by
  induction j generalizing S with
  | zero =>
    intro a ha
    simpa using h a ha 1 (by trivial)
  | succ j ih =>
    rw [← Nat.add_assoc]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    let R : A k G →ₗ[k] A k G :=
      ⟨⟨fun z => z*y,fun _ _ => add_mul ..⟩,fun _ _ => smul_mul_assoc ..⟩
    apply ih (S.comap R) _ hx
    intro a ha b hb
    change a*b*y ∈ S
    rw [mul_assoc]
    exact h a ha _ (mul_mem_succ k G hb hy)

/-- Products of spanning families span all products of their linear combinations. -/
theorem products {d e : ℕ} (u : Fin d → A k G) (v : Fin e → A k G)
    {a b : A k G} (ha : a ∈ Submodule.span k (Set.range u))
    (hb : b ∈ Submodule.span k (Set.range v)) :
    a*b ∈ Submodule.span k (Set.range fun p : Fin d × Fin e => u p.1 * v p.2) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨j,rfl⟩ := hb
      exact Submodule.subset_span ⟨(i,j),rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- Submultiplicativity for the actual Hilbert coefficients. -/
theorem layer_add (G : Type) [Group G] [Fintype G] (i j : ℕ) :
    layer G (i+j) ≤ layer G i * layer G j := by
  obtain ⟨d,u,hd,hu,hu'⟩ := representatives _ _ (power_succ_le k G i)
  obtain ⟨e,v,he,hv,hv'⟩ := representatives _ _ (power_succ_le k G j)
  let w := fun p : Fin d × Fin e => u p.1 * v p.2
  let S := Submodule.span k (Set.range w)
  let V := power k G (i+j+1)
  have h : power k G (i+j) ≤ S ⊔ V := by
    apply add_le
    intro x hx y hy
    obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp (hu' hx)
    obtain ⟨b,hb,z,hz,rfl⟩ := Submodule.mem_sup.mp (hv' hy)
    rw [add_mul,mul_add a,add_assoc]
    have hcz : c*(b+z) ∈ V := by
      have hh := mul_mem_add k G hc hy
      rw [Nat.add_right_comm i 1 j] at hh
      exact hh
    have haz : a*z ∈ V := by
      have hmul := mul_mem_add k G (hu ha) hz
      rw [← Nat.add_assoc] at hmul
      exact hmul
    exact Submodule.mem_sup.mpr ⟨_,products u v ha hb,_,V.add_mem haz hcz,rfl⟩
  have hr : finrank k S ≤ d*e := by
    have hr := finrank_range_le_card (R := k) w
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hr
    exact hr
  have hf := Submodule.finrank_sup_add_finrank_inf_eq S V
  have hl := Submodule.finrank_mono h
  rw [show layer G i = d by unfold layer; omega,
      show layer G j = e by unfold layer; omega]
  change finrank k (power k G (i+j)) - finrank k V ≤ d*e
  omega

theorem layer_zero (G : Type) [Group G] [Fintype G] : layer G 0 ≤ 1 := by
  let L := (augmentation k G).toLinearMap
  have hr := L.finrank_range_add_finrank_ker
  have hm := Submodule.finrank_le (LinearMap.range L)
  rw [Module.finrank_self] at hm
  rw [layer,power_zero,finrank_top,power_one]
  change finrank k (A k G) - finrank k (LinearMap.ker L) ≤ 1
  omega

theorem induced_surjective (f : G →* Q) (hf : Function.Surjective f) :
    Function.Surjective (induced k G f) := by
  intro y
  induction y using MonoidAlgebra.induction_on with
  | of q =>
    obtain ⟨g,rfl⟩ := hf q
    exact ⟨delta k g,induced_delta k G f g⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | smul r x hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨r • a,map_smul _ _ _⟩

/-- A surjection on groups lifts every element of every augmentation power. -/
theorem power_lift (f : G →* Q) (hf : Function.Surjective f) (n : ℕ) :
    power k Q n ≤ (power k G n).map (induced k G f).toLinearMap := by
  induction n with
  | zero =>
    intro x _
    obtain ⟨a,ha⟩ := induced_surjective f hf x
    exact ⟨a,by trivial,ha⟩
  | succ n ih =>
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,ha,ea⟩ := ih hx
    obtain ⟨b,eb⟩ := induced_surjective f hf y
    subst y
    rw [augmentation_induced] at hy
    change induced k G f a = x at ea
    refine ⟨a*b,mul_mem_succ k G ha hy,?_⟩
    change induced k G f (a*b) = _
    rw [map_mul,ea]

/-- If kernel translations preserve B, taking differences with a section
sends an error of degree j into degree j+1, modulo B. -/
theorem difference (f : G →* Q) (s : Q → G) (hs : Function.RightInverse s f)
    (B : Submodule k (A k G)) (hb : ∀ h : f.ker, ∀ x ∈ B, delta k (h:G)*x ∈ B)
    (j : ℕ) (ih : ∀ x, x ∈ B ⊔ power k G j) (x : A k G) :
    x - MonoidAlgebra.mapDomainLinearMap k k s (induced k G f x) ∈
      B ⊔ power k G (j+1) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change delta k g - MonoidAlgebra.mapDomainLinearMap k k s (induced k G f (delta k g)) ∈ _
    rw [induced_delta]
    let h : f.ker := ⟨g*(s (f g))⁻¹,by
      change f _ = 1
      rw [map_mul,map_inv,hs (f g),mul_inv_cancel]⟩
    have he : delta k g - MonoidAlgebra.mapDomainLinearMap k k s (delta k (f g)) =
        (delta k (h:G) - 1)*delta k (s (f g)) := by
      rw [sub_mul,one_mul,delta_mul]
      simp [h,delta]
    rw [he]
    obtain ⟨a,ha,b,hb',he'⟩ := Submodule.mem_sup.mp (ih (delta k (s (f g))))
    rw [← he',mul_add]
    apply Submodule.mem_sup.mpr
    refine ⟨_,?_,_,?_,rfl⟩
    · rw [sub_mul,one_mul]
      exact B.sub_mem (hb h a ha) ha
    · have hx : delta k (h:G)-1 ∈ power k G 1 := by simp [power_one]
      have hm := mul_mem_add k G hx hb'
      rw [Nat.add_comm] at hm
      exact hm
  | add x y hx hy =>
    rw [map_add,map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | smul r x hx =>
    rw [map_smul,map_smul,← smul_sub]
    exact Submodule.smul_mem _ r hx

/-- Lift representatives for the truncated algebra of Q, and take just
one copy of the lifts per element of the kernel, at every cutoff. -/
theorem cover (f : G →* Q) (hf : Function.Surjective f) (n d : ℕ) (u : Fin d → A k Q)
    (hu : ⊤ ≤ Submodule.span k (Set.range u) ⊔ power k Q n) :
    ∃ w : f.ker × Fin d → A k G,
      Submodule.span k (Set.range w) ⊔ power k G n = ⊤ := by
  obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp hf
  let L := MonoidAlgebra.mapDomainLinearMap k k s
  let w := fun p : f.ker × Fin d => delta k (p.1:G) * L (u p.2)
  let S := Submodule.span k (Set.range w)
  let B := S ⊔ power k G n
  have stable (h : f.ker) (x : A k G) (hx : x ∈ S) : delta k (h:G)*x ∈ S := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a,i⟩,rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨(h*a,i),?_⟩
      simp only [w,Subgroup.coe_mul,← mul_assoc,delta_mul]
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact S.smul_mem r ha
  have hb (h : f.ker) (x : A k G) (hx : x ∈ B) : delta k (h:G)*x ∈ B := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [mul_add]
    exact Submodule.mem_sup.mpr ⟨_,stable h a ha,_,mul_mem_left k G _ _ _ hb,rfl⟩
  have lift : Submodule.span k (Set.range u) ≤ S.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (show L (u i) ∈ Set.range w from
      ⟨(1,i),by simp [w]⟩)
  have full (j : ℕ) (x : A k G) : x ∈ B ⊔ power k G j := by
    induction j generalizing x with
    | zero => simp
    | succ j ih =>
      obtain ⟨a,ha,b,hb',he⟩ := Submodule.mem_sup.mp (hu
        (show induced k G f x ∈ (⊤ : Submodule k (A k Q)) by trivial))
      obtain ⟨y,hy,ey⟩ := power_lift f hf n hb'
      change induced k G f y = b at ey
      have hx := difference f s hs B hb j ih (x-y)
      rw [map_sub,ey,← he,add_sub_cancel_right] at hx
      have hz : L a + y ∈ B := Submodule.mem_sup.mpr ⟨_,lift ha,_,hy,rfl⟩
      have ht := (B ⊔ power k G (j+1)).add_mem hx
        (show L a + y ∈ B ⊔ power k G (j+1) from Submodule.mem_sup_left hz)
      change x-y-L a + (L a+y) ∈ _ at ht
      rwa [← add_assoc,sub_add_cancel,sub_add_cancel] at ht
  refine ⟨w,top_unique ?_⟩
  intro x _
  have h := full n x
  rw [sup_eq_left.mpr (show power k G n ≤ B from le_sup_right)] at h
  exact h

/-- Codimension of the nth power, hence dimension of the truncated algebra. -/
def truncDim (G : Type) [Group G] (n : ℕ) :=
  finrank k (A k G) - finrank k (power k G n)

theorem trunc_le [Fintype G] [Fintype Q] (f : G →* Q) (hf : Function.Surjective f)
    (n : ℕ) : truncDim G n ≤ Nat.card f.ker * truncDim Q n := by
  obtain ⟨d,u,hd,_,hu⟩ := representatives _ _ (le_top : power k Q n ≤ ⊤)
  obtain ⟨w,hw⟩ := cover f hf n d u hu
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span k (Set.range w)) (power k G n)
  rw [hw,finrank_top] at h
  rw [finrank_top] at hd
  have hr : finrank k (Submodule.span k (Set.range w)) ≤ Fintype.card (f.ker × Fin d) :=
    finrank_range_le_card w
  rw [Fintype.card_prod,Fintype.card_fin,← Nat.card_eq_fintype_card] at hr
  rw [show truncDim Q n = d by unfold truncDim; omega]
  unfold truncDim
  omega

theorem trunc_succ [Fintype G] (n : ℕ) :
    truncDim G (n+1) = truncDim G n + layer G n := by
  have h := Submodule.finrank_mono (power_succ_le k G n)
  have h' := Submodule.finrank_le (power k G n)
  unfold truncDim layer
  omega

/-- If the first layer drops even once, the numerical degree-two
hypothesis is automatic. -/
theorem small_first [Fintype Q] (h : layer Q 1 ≤ 6) : layer Q 2 ≤ 39 :=
  (layer_add Q 1 1).trans ((Nat.mul_le_mul h h).trans (by decide))

/-- The rank calculation only needs ten independent relations among at
most 49 products. The two six-dimensional families may overlap. -/
theorem two_families [Fintype Q] {W : Type} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (p : W →ₗ[k] A k Q)
    (hp : power k Q 2 ≤ LinearMap.range p ⊔ power k Q 3)
    (hw : finrank k W ≤ 49) (U V : Submodule k W)
    (hu : U ≤ (power k Q 3).comap p) (hv : V ≤ (power k Q 3).comap p)
    (du : 6 ≤ finrank k U) (dv : 6 ≤ finrank k V)
    (ho : finrank k (U ⊓ V : Submodule k W) ≤ 2) :
    layer Q 2 ≤ 39 := by
  obtain ⟨C,hC⟩ := Submodule.exists_isCompl (U ⊔ V)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hd := Submodule.finrank_add_eq_of_isCompl hC
  have hc : finrank k C ≤ 39 := by omega
  have h : power k Q 2 ≤ C.map p ⊔ power k Q 3 := by
    intro x hx
    obtain ⟨_,⟨y,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp (hp hx)
    have hy : y ∈ (U ⊔ V) ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    have hh : p a ∈ power k Q 3 := (sup_le hu hv) ha
    rw [map_add,add_comm (p a),add_assoc]
    exact Submodule.mem_sup.mpr ⟨_,⟨_,hb,rfl⟩,_,(power k Q 3).add_mem hh hz,rfl⟩
  have hf := Submodule.finrank_sup_add_finrank_inf_eq (C.map p) (power k Q 3)
  have hm := Submodule.finrank_mono h
  have hr := Submodule.finrank_map_le p C
  change finrank k (power k Q 2) - finrank k (power k Q 3) ≤ 39
  omega

end
end UnitDistance.BinaryTower.TenGrowth