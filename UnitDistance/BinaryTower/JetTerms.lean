module

public import UnitDistance.BinaryTower.Point
public import UnitDistance.BinaryTower.Anchors
public import UnitDistance.BinaryTower.Stretch

@[expose] public section

/-! Rewrite each Taylor coefficient as a finite sum over the coordinate
field. The bound on the exponent of the parameter is uniform in the
shift and the functional. -/
namespace UnitDistance.BinaryTower.Slope.Hasse
open PowerSeries Finset Coordinates Weights
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

variable {R : Type*} [Ring R] {x : ℕ → R} {W : ℕ → AddSubgroup R}
    {A : Cut} {L N : ℕ}

theorem shifted_anchors (h : Anchors A x L) (j : ℕ) :
    Anchors A (shiftLetters x j) L := by
  have he (i : ℕ) : shiftLetters (shiftLetters x j) i = shiftLetters x (i+j) := by
    funext n; simp only [shiftLetters,Nat.add_assoc]
  constructor
  · intro i; rw [he]; exact h.square _
  · intro i; rw [he]; exact h.sparse _

theorem jet_eq (x : ℕ → R) (f : R →+ k) (a d : ℕ)
    (hd : ∀ b, d < b → value (series x) a b = 0) :
    D a (scalar x f) =
      ∑ b ∈ range (d+1), X^b * scalar x (left f (value (series x) a b)) := by
  ext n
  rw [D_coeff,scalar,coeff_mk,← pc_coeff,← map_nsmul,← D_coeff,← flow_right,
    coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum,map_sum]
  apply sum_congr_of_eq_on_inter
  · intro i _ hi
    rw [mem_range] at hi
    have hh : coeff i (flow (series x) a) = 0 := hd i (by omega)
    dsimp only
    rw [hh,zero_mul,map_zero]
  · intro i _ hi
    rw [mem_range] at hi
    rw [coeff_X_pow_mul',ite_eq_right (by omega)]
  · intro i hi _
    rw [coeff_X_pow_mul',ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi)),
      scalar,coeff_mk,pc_coeff]
    rfl

def width (A : Cut) (L a : ℕ) := (A.a*a + slack A (L+1) L L) / A.b

theorem width_le {a b : ℕ} (hb : b ∈ range (width A L a + 1)) :
    A.b*b ≤ A.a*a + slack A (L+1) L L := by
  rw [mul_comm,← Nat.le_div_iff_mul_le A.den]
  exact Nat.le_of_lt_succ (mem_range.mp hb)

variable (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    (e : PowerSeries k →+* K) (hN : 0 < N) (hx : ∀ i, x (i+N) = x i)
    (hX : e X ∈ (⊥ : IntermediateField F K))

def jet (A : Cut) (L j : ℕ) (f : R →+ k) : PowerSeries (field F e x N) :=
  PowerSeries.mk fun a => ∑ b ∈ range (width A L a + 1),
    param F e x N hX ^ b * readAt F e hN hx j (left f (value (series (shiftLetters x j)) a b))

variable [CharP R 2] {F}

theorem jet_map (g : Weights W x) (hn : W (L+1) = ⊥) (h : Anchors A x L)
    (j : ℕ) (f : R →+ k) :
    PowerSeries.map (field F e x N).val.toRingHom (jet F e hN hx hX A L j f) =
      PowerSeries.map e (stretch (1+X) (scalar (shiftLetters x j) f)) := by
  have hb (a b : ℕ) (ht : width A L a < b) : value (series (shiftLetters x j)) a b = 0 := by
    apply (shifted_anchors h j).pole_bound (g.shifted j) hn
    rw [mul_comm A.b]
    exact (Nat.div_lt_iff_lt_mul A.den).mp ht
  ext a
  rw [coeff_map,jet,coeff_mk,coeff_map,positive,jet_eq _ _ a _ (hb a),map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_pow,map_mul,map_pow]
  rfl

end
end UnitDistance.BinaryTower.Slope.Hasse
