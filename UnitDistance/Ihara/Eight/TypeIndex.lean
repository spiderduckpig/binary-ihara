module

public import UnitDistance.Ihara.Eight.TypePeriod

@[expose] public section

/-!
# Classification of the exact rows at the binary cut

At a fixed level there are at most two odd numerators. The threshold
for m-1 distinguishes the anchor from its companion. For a companion
the code supplies both the order at m-3 and the next occupied bit p.
-/

namespace UnitDistance.Ihara.Eight
open High.Profile (entry)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def Code.rawOrder : Code → ℕ
  | .inl _ => 4
  | .inr (n,b,a) => 10*n + d b + (if a = 0 then 0 else 1)

namespace TypePeriod

variable {j m n a : ℕ} {b : Fin 3}

def matchesRow (j m : ℕ) (u : Code) : Prop :=
  u.valid ∧ u.level = j ∧ u.rawOrder = High.weight j m ∧
  (u.anchor = false ↔ cut.a*2^j < cut.b*(m-1)) ∧
  (u.anchor = true → 0 < j ∧ m%2 = 1 ∧ m < 3*2^j ∧ High.weight j m = u.shift) ∧
  (u.anchor = false → 3 < m ∧ u.p ≤ 9 ∧ cut.a*2^j < cut.b*(m-1) ∧
    cut.b < (cut.b*(m-1)-cut.a*2^j)*2^u.p ∧
    (cut.b*(m-1)-cut.a*2^j)*2^u.p < 2*cut.b ∧
    High.weight j (m-3)+3 = u.shift)

instance (j m : ℕ) (u : Code) : Decidable (matchesRow j m u) := by
  unfold matchesRow
  infer_instance

private theorem initial_table : ∀ i : Fin 23, ∀ a : Fin 3,
    let v := High.Profile.candidate cut i.val a.val
    entry cut i.val v → matchesRow i.val v (typeIndex i.val v) := by
  decide +kernel

theorem base (hj : j < 23) (h : entry cut j m) :
    matchesRow j m (typeIndex j m) := by
  obtain ⟨a,ha,rfl⟩ := High.Profile.candidate_exists h
  exact initial_table ⟨j,hj⟩ ⟨a,ha⟩ h

theorem step (hj : 10 ≤ j) (h : entry cut j m)
    (hr : matchesRow j m (.inr (n,b,a))) :
    matchesRow (j+13) (m+2^j*24554) (.inr (n+1,b,a)) := by
  obtain ⟨hl,hu⟩ := late hj h
  have : 0 < 2^j := by positivity
  have hm : 1 ≤ m := by omega
  have hv := weight_shift (by omega) hu
  have he : Code.level (.inr (n+1,b,a)) = Code.level (.inr (n,b,a)) + 13 := by
    simp only [Code.level,Nat.mul_succ]
    ac_rfl
  have hw : Code.rawOrder (.inr (n+1,b,a)) = Code.rawOrder (.inr (n,b,a)) + 10 := by
    simp only [Code.rawOrder,Nat.mul_succ]
    ac_rfl
  have hd : Code.shift (.inr (n+1,b,a)) = Code.shift (.inr (n,b,a)) + 10 := by
    simp only [Code.shift,Nat.mul_succ]
    ac_rfl
  obtain ⟨hg,hj',hw',ht,ha,hc⟩ := hr
  unfold matchesRow
  rw [he,hw,hd,hv,coin_shift hj h,distance_shift hm,threshold_shift hm]
  refine ⟨hg,congrArg (· + 13) hj',congrArg (· + 10) hw',ht,?_,?_⟩
  · intro h₁
    obtain ⟨_,ho,_,hs⟩ := ha h₁
    have hu' := (late (by omega) ((entry_shift (by omega : 0 < j)).mpr h)).2
    exact ⟨by omega,by omega,hu',congrArg (· + 10) hs⟩
  · intro h₁
    obtain ⟨hm',hp,ht',h₁',h₂',hs⟩ := hc h₁
    exact ⟨by omega,hp,ht',h₁',h₂',by omega⟩

theorem classify (h : entry cut j m) : matchesRow j m (typeIndex j m) := by
  induction j using Nat.strong_induction_on generalizing m with
  | h j ih =>
    by_cases hj : j < 23
    · exact base hj h
    obtain ⟨i,rfl⟩ : ∃ i, j = i+13 := ⟨j-13,by omega⟩
    obtain ⟨v,rfl,hv⟩ := previous (by omega) h
    obtain ⟨n,b,a,he,he'⟩ := index_step (by omega) hv
    have hr := ih i (by omega) hv
    rw [he] at hr
    rw [he']
    exact step (by omega) hv hr

theorem unique {j' m' : ℕ} (h : entry cut j m) (h' : entry cut j' m')
    (he : typeIndex j m = typeIndex j' m') : (j,m) = (j',m') := by
  obtain ⟨_,hj,_,hc,_⟩ := classify h
  obtain ⟨_,hj',_,hc',_⟩ := classify h'
  rw [he] at hj hc
  have hh : j = j' := hj.symm.trans hj'
  subst j'
  have hi := hc.symm.trans hc'
  simp only [entry,cut] at h h' hi
  exact Prod.ext rfl (by dsimp; omega)

end TypePeriod

variable {j m j' m' L L' n a : ℕ} {b : Fin 3}

theorem typeIndex_valid (h : High.label cut L j m) : Code.valid (typeIndex j m) :=
  (TypePeriod.classify (High.Profile.entry_of_label h)).1

theorem typeIndex_gap (h : High.label cut L j m)
    (he : typeIndex j m = .inr (n,b,a)) : a ≤ gap b := by
  have hv := typeIndex_valid h
  rw [he] at hv
  exact hv

theorem typeIndex_inj (h : High.label cut L j m) (h' : High.label cut L' j' m')
    (he : typeIndex j m = typeIndex j' m') : (j,m) = (j',m') :=
  TypePeriod.unique (High.Profile.entry_of_label h) (High.Profile.entry_of_label h') he

theorem typeIndex_level (h : High.label cut L j m) : Code.level (typeIndex j m) = j :=
  (TypePeriod.classify (High.Profile.entry_of_label h)).2.1

theorem typeIndex_weight (h : High.label cut L j m) :
    Code.rawOrder (typeIndex j m) = High.weight j m :=
  (TypePeriod.classify (High.Profile.entry_of_label h)).2.2.1

theorem typeIndex_anchor (h : High.label cut L j m)
    (ha : Code.anchor (typeIndex j m) = true) :
    0 < j ∧ m%2 = 1 ∧ m < 3*2^j ∧ High.weight j m = Code.shift (typeIndex j m) :=
  (TypePeriod.classify (High.Profile.entry_of_label h)).2.2.2.2.1 ha

theorem typeIndex_companion (h : High.label cut L j m)
    (ha : Code.anchor (typeIndex j m) = false) :
    let p := Code.p (typeIndex j m)
    3 < m ∧ p ≤ 9 ∧ cut.a*2^j < cut.b*(m-1) ∧
    cut.b < (cut.b*(m-1)-cut.a*2^j)*2^p ∧
    (cut.b*(m-1)-cut.a*2^j)*2^p < 2*cut.b ∧
    High.weight j (m-3)+3 = Code.shift (typeIndex j m) :=
  (TypePeriod.classify (High.Profile.entry_of_label h)).2.2.2.2.2 ha

end UnitDistance.Ihara.Eight
