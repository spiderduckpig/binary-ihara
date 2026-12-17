module

public import UnitDistance.BinaryTower.FusionAction

@[expose] public section

/-! Changing the finite coefficient ring or its basis transports the same system of coordinates. This gives specialization and tensor identities over a single coordinate field. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates.Fuse
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open PowerSeries Finset
noncomputable section
variable {R : Type*} [Ring R] {I : Type*} [Fintype I] (b : Frame I R)

variable {S D K M A : Type*} [Ring S] [Field D] [Field K] [Field M] [Ring A] [Algebra M A]
    {J : Type*} [Fintype J] (c : Frame J S) (φ : R →+* S) (p : (R →+ k) →+ D)

def transfer : (S →+ k) →+ D where
  toFun f := p (f.comp φ.toAddMonoidHom)
  map_zero' := by change p 0 = 0; rw [map_zero]
  map_add' f g := by
    change p (f.comp φ.toAddMonoidHom + g.comp φ.toAddMonoidHom) = _
    rw [map_add]

theorem transfer_rep {x : ℕ → R} {e : PowerSeries k →+* K} {i : D →+* K}
    (h : Represents e i (series x).val p) :
    Represents e i (series (φ ∘ x)).val (transfer φ p) := by
  intro f
  change i (p (f.comp φ.toAddMonoidHom)) = _
  rw [h,read_series,read_series]
  apply congrArg e
  ext n
  rw [scalar,scalar,coeff_mk,coeff_mk,← map_pc]
  rfl

theorem transfer_entry (v : D →+* M) (f : S →+ k) :
    v ((transfer φ p) f) = ∑ i, if f (φ (b.vec i)) = 1 then v (p (b.read i)) else 0 := by
  change v (p (f.comp φ.toAddMonoidHom)) = _
  rw [b.dual (f.comp φ.toAddMonoidHom),map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  change v (p (if f (φ (b.vec i)) = 1 then b.read i else 0)) = _
  split <;> simp

theorem transfer_image (ι : S →+* A) (v : D →+* M) :
    image c ι v (transfer φ p) = image b (ι.comp φ) v p := by
  change (∑ j, v (transfer φ p (c.read j)) • ι (c.vec j)) =
    ∑ i, v (p (b.read i)) • ι (φ (b.vec i))
  simp only [transfer_entry b φ p v,sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv => rhs; rw [← c.expand (φ (b.vec i)),map_sum,smul_sum]
  apply sum_congr rfl
  intro j _
  split <;> simp

variable {A' : Type*} [Ring A'] [Algebra M A'] (v : D →+* M)

theorem map_image (ι : R →+* A) (ι' : S →+* A') (ψ : A →ₐ[M] A')
    (he : ∀ r, ψ (ι r) = ι' (φ r)) :
    ψ (image b ι v p) = image c ι' v (transfer φ p) := by
  rw [transfer_image b c φ]
  change ψ (∑ i, v (p (b.read i)) • ι (b.vec i)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,he]
  rfl

variable {F : Type*} [Field F] [Algebra F K]
    (e : PowerSeries k →+* K) {x : ℕ → R} {N : ℕ}
    (hN : 0 < N) (hx : ∀ j, x (j+N) = x j)

theorem original :
    Represents e (field F e x N).val.toRingHom (series x).val (readAt F e hN hx 0) := by
  intro f
  rw [read_series]
  rfl

theorem native (ι : R →+* A) (v : field F e x N →+* M) :
    image b ι v (readAt F e hN hx 0) = solution b ι e hN hx v 0 := rfl

end

end UnitDistance.BinaryTower.Slope.Coordinates.Fuse
