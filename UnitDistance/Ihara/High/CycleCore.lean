module

public import UnitDistance.BinaryTower.CyclingLift
public import UnitDistance.Ihara.High.Cycling
public import UnitDistance.Ihara.High.Anchors

@[expose] public section

/-! Specialization and reduction of the cyclic algebras at breaks above two. -/
namespace UnitDistance.Ihara.High.Cycling
open UnitDistance.BinaryTower.Slope (Weights atScale qc_value)
open UnitDistance.BinaryTower.Slope.Weights
open UnitDistance.BinaryTower.Presentation hiding label weight law longer char scale_depth
open UnitDistance.BinaryTower.Presentation.Cycling
  (equation map_eq orb_weight clock orbit points determine original shifts killed)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
variable {R : Type} [Ring R] {W : ℕ → AddSubgroup R} {x : ℕ → R}
    {L H r : ℕ} (d : ℕ) {C : High.Cut}

theorem law (C : High.Cut) (L : ℕ) (x : ℕ → R) :
    Anchors C x L ↔ ∀ i j m, label C L j m → atScale (shiftLetters x i) L j m = 0 := by
  constructor
  · intro h i j m hl
    rcases hl with ⟨rfl,rfl⟩ | ⟨hj,hm,h₁,h₂,hw⟩
    · exact h.fourth i
    · exact h.sparse _ _ _ hj hm h₁ h₂ hw
  · intro h
    exact ⟨fun i => h i _ _ (.inl ⟨rfl,rfl⟩),
      fun i j m hj hm h₁ h₂ hw => h i j m (.inr ⟨hj,hm,h₁,h₂,hw⟩)⟩

theorem longer [CharP R 2] (g : Weights W x) (hn : W (L+1) = ⊥)
    (h : Anchors C x L) {M : ℕ} (hm : L ≤ M) : Anchors C x M := by
  rw [law]
  intro i j m hl
  by_cases hd : label C L j m
  · have hp : 0 < m := by
      rcases hd with ⟨_,rfl⟩ | ⟨_,hw,_⟩ <;> omega
    have he := (g.shifted i).adapt hn hm j hp
    rw [qc_value _ (by positivity),show shiftLetters (shiftLetters x i) (M-L) =
      shiftLetters x (M-L+i) by funext q; simp [shiftLetters,add_assoc]] at he
    exact he.trans ((law C L x).mp h _ _ _ hd)
  have he := g.anti (High.deep_label hl hd) (High.scale_depth g i M j m)
  rwa [hn,AddSubgroup.mem_bot] at he

theorem all_bound (C : High.Cut) (H : ℕ) {n : ℕ} (hl : n ≤ L+1) (hn : n ≤ 3) :
    constraints d C L H ⊆ ↑(level (X : Fin (d+2) → Free (Fin (d+2))) n) := by
  rintro z (h|⟨s,j,m,h,rfl⟩)
  · exact down X hl h
  let : CharP (Free (Fin (d+2))) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Free (Fin (d+2)))).injective 2
  exact down X (hn.trans (High.at_least_three h)) (High.scale_depth (orb_weight X H) s L j m)

theorem all_quad (C : High.Cut) (H : ℕ) (hl : 0 < L) :
    constraints d C L H ⊆ ↑(level (X : Fin (d+2) → Free (Fin (d+2))) 2) :=
  all_bound d C H (by omega) (by decide)

theorem all_three (C : High.Cut) (H : ℕ) (hl : 2 ≤ L) :
    constraints d C L H ⊆ ↑(level (X : Fin (d+2) → Free (Fin (d+2))) 3) :=
  all_bound d C H (by omega) le_rfl

theorem char (C : High.Cut) (H : ℕ) (hl : 0 < L) : CharP (D d C L H) 2 :=
  UnitDistance.BinaryTower.Presentation.char _ (fun _ h => down X (by decide : 1 ≤ 2) (all_quad d C H hl h))

theorem unit_pow (C : High.Cut) (hl : 0 < L) (hr : L < 2^r) :
    clock (letters d C L (2^r)) ^ (2^r) = 1 := by
  let := char d C (2^r) hl
  exact killed _ (terminal _ _ _ _) hr

theorem equations (C : High.Cut) (L H : ℕ) :
    Anchors C (orbit H (letters d C L H)) L := by
  rw [law]
  intro s j m h
  let q := project (constraints d C L H)
  have hz : q (equation d X H L s j m) = 0 := vanishes _ (.inr ⟨s,j,m,h,rfl⟩)
  exact (map_eq d q.toRingHom X s j m).symm.trans hz

variable [Algebra k R]

theorem specialize (z : Fin (d+2) → R) (hn : level z (L+1) = ⊥)
    (ha : Anchors C (orbit H z) L) :
    ∃ ψ : D d C L H →ₐ[k] R, ∀ i, ψ (letters d C L H i) = z i := by
  apply lift
  rintro a (hz|⟨s,j,m,h,rfl⟩)
  · have hs : eval z a ∈ (level X (L+1)).map (eval z).toLinearMap := ⟨a,hz,rfl⟩
    rw [map_level,show eval z ∘ X = z by funext i; exact eval_X z i,hn] at hs
    exact hs
  · have he := map_eq d (H:=H) (L:=L) (eval z).toRingHom X s j m
    rw [show (eval z).toRingHom ∘ X = z by funext i; exact eval_X z i] at he
    exact he.trans ((law _ _ _).mp ha s j m h)

theorem lift_to [CharP R 2] {W : ℕ → AddSubgroup R} {x : ℕ → R} {u : R} {M : ℕ}
    (g : Weights W x) (hn : W (M+1) = ⊥) (ha : Anchors C x M) (hu : u-1 ∈ W 1)
    (hs : ∀ i, u * x (i+(d+1)) = x i * u) (hc : u^H = 1) (hp : 0 < H) (hm : M ≤ L) :
    ∃ ψ : D d C L H →ₐ[k] R, ∀ i, ψ (letters d C L H i) = points d x u i := by
  have ht : level (points d x u) (L+1) = ⊥ := by
    apply bot_unique
    intro z hz
    have hy (i : Fin (d+2)) : points d x u i ∈ W 1 := by
      rw [points]
      split
      · exact g.letters _
      · exact hu
    have hv := UnitDistance.BinaryTower.Presentation.Periodic.respect (D:=W) (points d x u)
      ⟨g.unit,g.anti,g.mul,fun _ => AddSubgroup.zero_mem _⟩ hy (L+1) hz
    have hh := g.anti (Nat.succ_le_succ hm) hv
    rw [hn,AddSubgroup.mem_bot] at hh
    exact hh
  apply specialize d _ ht
  rw [determine d hp hc hs]
  exact longer g hn ha hm

theorem reduce (C : High.Cut) {M s : ℕ} (hp : 0 < M) (hm : M ≤ L)
    (hs : M < 2^s) (hr : M < 2^r) :
    ∃ π : D d C L (2^r) →ₐ[k] D d C M (2^s),
      (∀ i, π (letters d C L (2^r) i) = letters d C M (2^s) i) ∧
      (∀ n, (F d C L (2^r) n).map π.toLinearMap = F d C M (2^s) n) ∧
      Function.Surjective π := by
  let := char d C (2^s) hp
  have hu := killed (letters d C M (2^s)) (terminal _ _ _ _) hr
  obtain ⟨π,hπ⟩ := lift_to d (orb_weight _ _) (show (F d C M (2^s) (M+1)).toAddSubgroup = ⊥ by
      rw [terminal]; rfl) (equations d C M (2^s))
    (by rw [clock,add_sub_cancel_left]; exact letter _ _)
    (shifts (by positivity) (unit_pow d C hp hs)) hu (by positivity) hm
  rw [original d] at hπ
  have e : π ∘ letters d C L (2^r) = letters d C M (2^s) := funext hπ
  have h (n) : (F d C L (2^r) n).map π.toLinearMap = F d C M (2^s) n := by
    unfold F; rw [map_level,e]
  refine ⟨π,hπ,h,?_⟩
  have h₀ := h 0
  unfold F letters at h₀
  rw [whole,whole,Submodule.map_top,LinearMap.range_eq_top] at h₀
  exact h₀

end
end UnitDistance.Ihara.High.Cycling
