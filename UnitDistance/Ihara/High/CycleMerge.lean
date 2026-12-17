module

public import UnitDistance.Ihara.High.CycleCore
public import UnitDistance.Ihara.High.Fusion
public import UnitDistance.BinaryTower.CyclingTensor

@[expose] public section

/-!
# Tensor specialization at twice the target precision

Two commuting specializations give the fused alphabet and the product
clock. For the tensor square, truncation of each factor at m implies
truncation of the combined filtration at 2m.
-/
namespace UnitDistance.Ihara.High.Cycling
open UnitDistance.BinaryTower.Presentation hiding law longer char
open UnitDistance.BinaryTower.Presentation.Cycling
  (clock orbit both through points points_clock shifts rotate determine mapped
   orb_weight inL inR inL_mem inR_mem paired apart cut)
open UnitDistance.BinaryTower.Slope (Weights)
open UnitDistance.BinaryTower.Slope.Fusion (merge separated)
open UnitDistance.Ihara.High.Fusion (merged)
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
noncomputable section

section Merge
variable {R S : Type} [Ring R] [Ring S] {L H : ℕ} (d : ℕ) {C : High.Cut}

theorem also {y : ℕ → R} (φ : R →+* S) (h : Anchors C y L) :
    Anchors C (φ ∘ y) L := by
  rw [law]
  intro i j m hl
  rw [← scale_map,(law _ _ _).mp h i j m hl,map_zero]

variable [Algebra k R] [Algebra k S] [CharP S 2]
variable {x : Fin (d+2) → R} {l r' : R →ₐ[k] S} {W : ℕ → AddSubgroup S}

theorem fuse (hp : 0 < H) (hc : clock x ^ H = 1) (he : Anchors C (orbit H x) L)
    (g : Weights W (l ∘ orbit H x)) (g₂ : Weights W (r' ∘ orbit H x))
    (hn : W (L+1) = ⊥) (hm : ∀ a b, Commute (l a) (r' b))
    (hl : l (x (Fin.last (d+1))) ∈ W 1) (hr : r' (x (Fin.last (d+1))) ∈ W 1) :
    ∃ δ : D d C L H →ₐ[k] S,
      δ ∘ orbit H (letters d C L H) =
        merge L ((d+1)*H) (l ∘ orbit H x) (r' ∘ orbit H x) ∧
      δ (clock (letters d C L H)) = l (clock x) * r' (clock x) := by
  let y := l ∘ orbit H x
  let z := r' ∘ orbit H x
  let v := l (clock x) * r' (clock x)
  have hv : v^H=1 := both (by rw [← map_pow,hc,map_one]) (by rw [← map_pow,hc,map_one]) (hm _ _)
  have hy (i : ℕ) : v * y (i+(d+1)) = y i * v := by
    dsimp only [v,y,Function.comp_apply]
    rw [mul_assoc,← (hm _ _).eq,← mul_assoc,← map_mul,shifts hp hc,map_mul,mul_assoc]
  have hz (i : ℕ) : v * z (i+(d+1)) = z i * v := by
    dsimp only [v,z,Function.comp_apply]
    rw [mul_assoc,← map_mul,shifts hp hc,map_mul,← mul_assoc,(hm _ _).eq,mul_assoc]
  have hh : 0 < (d+1)*H := by positivity
  let w := merge L ((d+1)*H) y z
  have hh₁ : Weights W w := UnitDistance.BinaryTower.Slope.Fusion.weights g g₂ _
  have he' : Anchors C w L :=
    merged (separated l.toRingHom r'.toRingHom (fun a b => hm a b) _ _)
      (also l.toRingHom he) (also r'.toRingHom he) g g₂ hn hh
  let t := points d y v
  have ht : clock t ^ H = 1 := by rw [show clock t = v from points_clock d _ _,hv]
  have hz' (i : ℕ) : z (i+(d+1)) = rotate hp ht (z i) := by
    have h := through d hp hv hz i
    change z (i+(d+1)) = clock (points d z v)^(H-1)*z i*clock (points d z v) at h
    change z (i+(d+1)) = clock (points d y v)^(H-1)*z i*clock (points d y v)
    rw [points_clock] at h ⊢
    exact h
  have hw (i : ℕ) : v * w (i+(d+1)) = w i * v := by
    have hs : w (i+(d+1)) = rotate hp ht (w i) :=
      UnitDistance.BinaryTower.Slope.Fusion.shift g g₂ hn hh (rotate hp ht) (through d hp hv hy) hz' i
    rw [hs]
    change v * (clock t ^ (H-1) * w i * clock t) = w i * v
    rw [show clock t = v from points_clock d _ _,← mul_assoc v (v^(H-1)*w i) v,
      ← mul_assoc v (v^(H-1)) (w i),← pow_succ' v,Nat.sub_add_cancel hp,hv,one_mul]
  have hv₁ : v-1 ∈ W 1 := by
    have hid : v - 1 = l (x (Fin.last (d+1))) + r' (x (Fin.last (d+1))) +
        l (x (Fin.last (d+1))) * r' (x (Fin.last (d+1))) := by
      simp only [v,clock,map_add,map_one,mul_add,add_mul,one_mul,mul_one]
      abel
    rw [hid]
    exact (W 1).add_mem ((W 1).add_mem hl hr) (g.anti (by decide : 1 ≤ 1+1) (g.mul hl hr))
  obtain ⟨δ,hδ⟩ := lift_to d hh₁ hn he' hv₁ hw hv hp le_rfl
  have eq : δ.toRingHom ∘ letters d C L H = points d w v := funext hδ
  refine ⟨δ,?_,?_⟩
  · exact (mapped δ.toRingHom (letters d C L H)).trans (by
      rw [eq,determine d hp hv hw])
  · rw [clock,map_add,map_one,hδ]
    exact points_clock d w v

end Merge

variable {m : ℕ}
variable (d : ℕ) (C : High.Cut)

theorem diagonal (hm : 0 < m) {r : ℕ} (hr : m < 2^r) :
    let A := D d C m (2^r)
    let w := orbit (2^r) (letters d C m (2^r))
    let u := clock (letters d C m (2^r))
    ∃ δ : D d C (2*m) (2^r) →ₐ[k] A ⊗[k] A,
      δ ∘ orbit (2^r) (letters d C (2*m) (2^r)) =
        merge (2*m) ((d+1)*2^r) (inL A ∘ w) (inR A ∘ w) ∧
      δ (clock (letters d C (2*m) (2^r))) = inL A u * inR A u := by
  intro A w u
  let : CharP A 2 := High.Cycling.char d C _ hm
  obtain ⟨f,_,hu⟩ := Double.aug (B:=constraints d C m (2^r))
    (fun _ h => down X (by decide : 1 ≤ 2) (all_quad d C (2^r) hm h))
  let : Nontrivial (A ⊗[k] A) := by
    refine ⟨1 ⊗ₜ[k] (1:A),0,fun h => ?_⟩
    have eq := congrArg (Double.pair f f) h
    rw [Double.value,hu,mul_one,map_zero] at eq
    exact one_ne_zero eq
  let : CharP (A ⊗[k] A) 2 :=
    charP_of_injective_algebraMap (algebraMap k (A ⊗[k] A)).injective 2
  let x := letters d C m (2^r)
  have g := orb_weight x (2^r)
  have ht : level x (m+1) = ⊥ := terminal d C m (2^r)
  have hn : (level x (m+1)).toAddSubgroup = ⊥ := by rw [ht]; rfl
  have he := longer g hn (equations d C _ _) (show m ≤ 2*m by omega)
  exact fuse d (by positivity) (unit_pow d C hm hr) he
    (paired g (inL A) (fun _ h => inL_mem h))
    (paired g (inR A) (fun _ h => inR_mem h)) (cut ht) apart
    (inL_mem (letter x _)) (inR_mem (letter x _))

end
end UnitDistance.Ihara.High.Cycling
