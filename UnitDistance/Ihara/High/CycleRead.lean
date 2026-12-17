module

public import UnitDistance.Ihara.High.CycleTerms
public import UnitDistance.BinaryTower.CyclingRead

@[expose] public section

/-! Detect the translation coordinate once at the highest precision. -/
namespace UnitDistance.Ihara.High.Cycling
open UnitDistance.BinaryTower.Presentation hiding char
open UnitDistance.BinaryTower.Presentation.Cycling
  (mapped orbit clock coeR Signal expand tensor_map galois rotate undo
   period orb_weight turn orbit_linear idx seed modulo_linear initial)
open UnitDistance.BinaryTower.Slope.Coordinates (field param conjugated coord)
open UnitDistance.BinaryTower.Ramification.Compare.Transport
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
noncomputable section

section
variable {M F K B : Type} [Field M] [Field F] [Field K] [Field B] [Algebra F K] [Algebra B M]
    [Algebra k M] {d L r : ℕ} {C : Cut}

theorem specialize_all {T : Type} [Field T] {e : PowerSeries k →+* K} {i : T →+* K}
    {v : T →+* M} (H : Subgroup Gal(M/B)) [H.Normal] {w : H → T →+* M} {n : H → ℕ}
    (hr : L < 2^r) (p : H →* Space M d C L r)
    (hs : ∀ σ, Signal e i v (w σ) (alphabet d C L r) (tick d C L r) (n σ) (p σ))
    (hb : ∀ (γ : Gal(M/B)), ∃ a, IsUnit a ∧ ∀ σ : H,
      p (MulAut.conjNormal γ σ) * a = a * Tensor.α _ γ (p σ)) :
    ∃ π : ∀ j, H →* Space M d C j r,
      Compatible L e i v w n π ∧ (∀ g, π 0 g = 1) ∧
      ∀ j (γ : Gal(M/B)) (σ : H), π j σ = 1 → π j (MulAut.conjNormal γ σ) = 1 := by
  have step (j : ℕ) : ∃ p' : H →* Space M d C j r,
      (0 < j → j ≤ L → ∀ σ,
        Signal e i v (w σ) (alphabet d C j r) (tick d C j r) (n σ) (p' σ)) ∧
      (j = 0 → ∀ g, p' g = 1) ∧
      ∀ (γ : Gal(M/B)) (σ : H), p' σ = 1 → p' (MulAut.conjNormal γ σ) = 1 := by
    by_cases hj : 0 < j ∧ j ≤ L
    · obtain ⟨φ,hx,hu,_,_⟩ := reduction d C hj.1 hj.2 (by omega : j < 2^r)
      let q := expand M φ
      refine ⟨q.toMonoidHom.comp p,fun _ _ σ => ?_,fun h => by omega,?_⟩
      · have h := (hs σ).map φ
        rw [hx,hu] at h
        exact h
      intro γ σ h
      obtain ⟨a,ha,hb⟩ := hb γ
      change q (p σ) = 1 at h
      change q (p (MulAut.conjNormal γ σ)) = 1
      apply (ha.map q).mul_right_cancel
      rw [← map_mul,hb,map_mul,tensor_map φ,show expand M φ (p σ) = 1 from h,
        map_one,mul_one,one_mul]
    exact ⟨1,fun hj' hl => (hj ⟨hj',hl⟩).elim,fun _ _ => rfl,fun _ _ _ => rfl⟩
  choose π h using step
  exact ⟨π,fun j => (h j).1,(h 0).2.1 rfl,fun j => (h j).2.2⟩

theorem systems [CharP M 2] (H : Subgroup Gal(M/B)) [H.Normal]
    (e : PowerSeries k →+* K) (hl : 0 < L) (hr : L < 2^r)
    (v : field F e (alphabet d C L r) ((d+1)*2^r) →+* M)
    (hX : e PowerSeries.X ∈ (⊥ : IntermediateField F K))
    (hs : ∀ σ : Gal(M/B), σ (v (param F e _ _ hX)) = v (param F e _ _ hX))
    (n : H → ℕ) (ho : n 1 = 0) (hm : ∀ σ γ, n (σ*γ) ≡ n σ + n γ [MOD 2^r])
    (hn : ∀ σ γ, n (MulAut.conjNormal σ γ) = n γ)
    (ha : ∀ (σ : H) (z : M), z^(2^((d+1)*2^r)) = z → σ.val z = z^(2^((d+1)*n σ))) :
    ∃ π : ∀ j, H →* Space M d C j r,
      Compatible L e (field F e _ _).val.toRingHom v
        (fun σ : H => conjugated e v σ.val) n π ∧ (∀ g, π 0 g = 1) ∧
      ∀ j (γ : Gal(M/B)) (σ : H), π j σ = 1 → π j (MulAut.conjNormal γ σ) = 1 := by
  let x := letters d C L (2^r)
  let : CharP (D d C L (2^r)) 2 := char d C _ hl
  have hp : 0 < 2^r := by positivity
  have hu := unit_pow d C hl hr
  have ht : ∀ a, clock x * rotate hp hu a = a * clock x := by
    intro a
    change clock x * (clock x ^ (2^r-1)*a*clock x) = _
    rw [← mul_assoc,← mul_assoc,(undo hp hu).1,one_mul]
  have he : (level x 0).toAddSubgroup = ⊤ := by rw [whole]; rfl
  have hc : (level x (L+1)).toAddSubgroup = ⊥ := by rw [show level x (L+1) = ⊥ from terminal _ _ _ _]; rfl
  obtain ⟨p,hs',hb⟩ := galois H e (by positivity : 0 < (d+1)*2^r)
    (period hu) v (orb_weight x _) he hc hX hs (rotate hp hu) (turn hp hu)
    (clock x) ht hu n ho hm hn ha
  exact specialize_all H hr p hs' hb
end

variable {M K F' B : Type} [Field M] [Field K] [Field F'] [Algebra F' K] [Field B]
    [Algebra B M] [CharP M 2] [Algebra k M]
    {d r L : ℕ} {C : Cut} {e : PowerSeries k →+* K}
    {u : ℕ → D d C L (2^r) →+ k}

theorem cycle_dual (d : ℕ) (C : Cut) (hl : 0 < L) (hr : L < 2^r) :
    ∃ f : ℕ → D d C L (2^r) →+ k,
      UnitDistance.BinaryTower.Slope.Coordinates.Dual (fun n => (F d C L (2^r) n).toAddSubgroup) (alphabet d C L r) (d+1) f := by
  choose u hu using distinct _ (all_quad d C (2^r) hl)
  refine ⟨fun j => (u (idx d j)).toAddMonoidHom,fun j _ a ha => (hu _).1 ha,
    fun j _ => (hu _).2.1,?_⟩
  intro j hj i
  let x := letters d C L (2^r)
  have h := LinearMap.mem_ker.mp ((hu (idx d j)).1
    (orbit_linear x (by positivity) (unit_pow d C hl hr) i))
  rw [map_sub,sub_eq_zero] at h
  change u (idx d j) (orbit (2^r) x i) = _
  rw [h]
  exact ((hu _).2.2 _).trans (by simp [idx,Fin.ext_iff,Nat.mod_eq_of_lt hj])

theorem read_family
    (hl : 0 < L) (hr : L < 2^r)
    (hu : UnitDistance.BinaryTower.Slope.Coordinates.Dual (fun n => (F d C L (2^r) n).toAddSubgroup)
      (alphabet d C L r) (d+1) u)
    (v : field F' e (alphabet d C L r) ((d+1)*2^r) →+* M)
    (H : Subgroup Gal(M/B)) (z : H → ℕ) (π : ∀ m, H →* Space M d C m r)
    (hc : Compatible L e (field F' e _ _).val.toRingHom v
      (fun σ : H => conjugated e v σ.val) z π) :
    let Y := v (coord F' e (by positivity : 0 < (d+1)*2^r)
      (period (unit_pow d C hl hr)) (u 0))
    ∀ m, 0 < m → m ≤ L → LinearTerm (fun σ : H => σ.val Y - Y) z (π m) := by
  intro Y
  let x := letters d C L (2^r)
  let : CharP (D d C L (2^r)) 2 := char d C _ hl
  have he : (level x (L+1)).toAddSubgroup = ⊥ := by
    rw [show level x (L+1) = ⊥ from terminal _ _ _ _]; rfl
  have hp := unit_pow d C hl hr
  have hs := seed B e (by positivity : 0 < (d+1)*2^r) (period hp) v
    (orb_weight x _) he hu (Nat.succ_pos d) (modulo_linear x (by positivity) hp)
  have top : LinearTerm (fun σ : H => σ.val Y - Y) z (π L) := by
    intro σ
    obtain ⟨b,hb,hπ⟩ := hc L hl le_rfl σ
    have ht : b - 1 - translate d C L r (σ.val Y - Y) ∈ layers M d C L r 2 := by
      have h := hs σ.val b hb
      have hx (i : Fin (d+1)) :
          orbit (2^r) x i.val = x i.castSucc := initial x _ i.isLt
      change b - 1 - (∑ i : Fin (d+1), (σ.val Y - Y)^(2^i.val) •
        coeR M _ (orbit (2^r) x i.val)) ∈ layers M d C L r 2 at h
      simp_rw [hx] at h
      exact h
    rw [hπ]
    exact add_clock ht _
  intro m hm hle
  obtain ⟨φ,hx,ht,hφ,_⟩ := reduction d C hm hle (by omega : m < 2^r)
  exact top.reduce φ hφ (fun σ =>
    (hc L hl le_rfl σ).restrict (hc m hm hle σ) φ hx ht)

end
end UnitDistance.Ihara.High.Cycling
