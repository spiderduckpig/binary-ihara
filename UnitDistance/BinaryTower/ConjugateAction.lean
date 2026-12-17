module

public import UnitDistance.BinaryTower.LowerCoordinates

@[expose] public section

/-!
# An exponent bound on the action on all conjugates

Once an automorphism fixes the constant roots, one squaring of the
automorphism suffices per filtration step. The statement holds for
every embedding of the finite coordinate field.
-/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

variable {F M : Type*} [Field F] [Field M] [Algebra F M] [CharP M 2]
    {N : ℕ} (σ : M ≃ₐ[F] M)

def fixesRoots (N : ℕ) : Prop := ∀ a : M, a^(2^N) = a → σ a = a

theorem fixesRoots.power (h : fixesRoots σ N) (n : ℕ) : fixesRoots (σ^n) N := by
  intro a ha
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,AlgEquiv.mul_apply,h a ha,ih]

theorem double (h : fixesRoots σ N) (a : M)
    (ha : σ (a-a^(2^N)) = a-a^(2^N)) : σ (σ a) = a := by
  have hr : (σ a-a)^(2^N) = σ a-a := by
    rw [sub_pow_char_pow (p:=2) (n:=N)]
    rw [map_sub,map_pow] at ha
    linear_combination -ha
  have hh := h _ hr
  rw [map_sub] at hh
  have ht := twice (σ a)
  have hu := twice a
  linear_combination hh + ht - hu

variable {K : Type*} [Field K] [Algebra F K] [CharP K 2] [CharP F 2]
    (e : PowerSeries k →+* K) {R : Type*} [Ring R] [CharP R 2]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ}

theorem fix_step (hσ : fixesRoots σ N) (hX : e X ∈ (⊥ : IntermediateField F K))
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (hN : 0 < N)
    (g : Weights W x) (hx : ∀ i, x (i+N) = x i)
    (v : field F e x N →ₐ[F] M) (n : ℕ) (j : ℕ) (f : R →+ k) (hf : kills W f n) :
    (σ^(2^n)) (v ⟨_,belongs e hN hx j f⟩) = v ⟨_,belongs e hN hx j f⟩ := by
  induction n generalizing j f with
  | zero =>
    have he : (⟨_,belongs e hN hx j f⟩ : field F e x N) = 0 := by
      apply Subtype.ext
      change e (scalar (shiftLetters x j) f) = 0
      have hz : scalar (shiftLetters x j) f = 0 := by
        ext b
        rw [scalar,coeff_mk,map_zero]
        exact hf _ (by rw [h₀]; trivial)
      rw [hz,map_zero]
    simp [he]
  | succ n ih =>
    let D := field F e x N
    let w := (σ^(2^n)).toAlgHom.comp v
    let E := equalField D w v
    let z : D := ⟨_,belongs e hN hx j f⟩
    have he : e (scalar (shiftLetters x j) f) - e (scalar (shiftLetters x j) f)^(2^N) ∈ E := by
      refine lower e ((show (⊥ : IntermediateField F K) ≤ E from bot_le) hX) h₀ hl (g.shifted j) (periodic_shift hx j) hf ?_
      intro i b hb
      have ht : shiftLetters (shiftLetters x j) i = shiftLetters x (i+j) := by
        funext r; simp only [shiftLetters,Nat.add_assoc]
      rw [ht]
      exact (equal_iff D w v (belongs e hN hx _ _)).mpr (ih _ _ hb)
    have hy := (equal_iff D w v (a:=((z-z^(2^N):D):K)) (z-z^(2^N)).property).mp he
    change (σ^(2^n)) (v (z-z^(2^N))) = v (z-z^(2^N)) at hy
    rw [map_sub v,map_pow v] at hy
    rw [pow_succ',mul_comm 2, pow_mul,pow_two,AlgEquiv.mul_apply]
    exact double _ (fixesRoots.power _ hσ _) _ hy

theorem fix_field (hσ : fixesRoots σ N) (hX : e X ∈ (⊥ : IntermediateField F K))
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (hN : 0 < N)
    (g : Weights W x) (hx : ∀ i, x (i+N) = x i)
    (v : field F e x N →ₐ[F] M) (a : field F e x N) :
    (σ^(2^(L+1))) (v a) = v a := by
  let D := field F e x N
  let w := (σ^(2^(L+1))).toAlgHom.comp v
  have he : D ≤ equalField D w v := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,f⟩,rfl⟩
    apply (equal_iff D w v (belongs e hN hx i.val f)).mpr
    apply fix_step σ e hσ hX h₀ hl hN g hx v
    intro z hz
    rw [hl,AddSubgroup.mem_bot] at hz
    rw [hz,map_zero]
  exact (equal_iff D w v a.property).mp (he a.property)

end
end UnitDistance.BinaryTower.Slope.Coordinates
