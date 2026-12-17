module

public import UnitDistance.Ihara.Three.OperatorsCut
public import UnitDistance.Ihara.Three.OperatorsWeight
public import UnitDistance.Ihara.Ranks.Shapes

@[expose] public section

/-!
# Evaluation and reversal on the cyclic orbit

Reversing a free Taylor coefficient and evaluating it gives the same
element as computing the coefficient on the reversed orbit in the
opposite ring.
-/
namespace UnitDistance.Ihara.Three.Operators
open UnitDistance.BinaryTower.Presentation
open UnitDistance.BinaryTower.Slope
open MulOpposite Finset
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

variable {R B : Type} [Ring R] [Ring B] {d a m : ℕ}

theorem map_value [CharP R 2] [CharP B 2] (f : R →+* B) (y : ℕ → R) (a u : ℕ) :
    f (value (series y) a u) = value (series (f ∘ y)) a u := by
  by_cases ha : 0 < a
  · rw [qc_value _ ha,qc_value _ ha,map_qc]
  rw [show a = 0 by omega,value,value,flow_zero,flow_zero,
    PowerSeries.coeff_one,PowerSeries.coeff_one]
  split <;> simp

theorem q_lt (x : ℕ → B) (h : m < a) [CharP B 2] : q x a m = 0 := by
  rw [q,P,qc_value _ (by omega),qc_lt _ h,unop_zero]

theorem q_power (x : ℕ → B) (i : ℕ) [CharP B 2] : q x (2^i) (2^i) = x i := by
  rw [q,P,qc_value _ (by positivity),qc_diag _ (by positivity),pc_power,unop_op]

theorem q_odd (x : ℕ → B) (i : ℕ) (hm : 1 < m) (ho : m%2 = 1) [CharP B 2] :
    q x (2^i) (m * 2^i) = 0 := by
  have he : 2^i*m ≠ UnitDistance.BinaryTower.Trace.Raw.low (2^i*m) := by
    rw [low_mul i ho]
    exact (lt_mul_of_one_lt_right (by positivity : 0 < 2^i) hm).ne'
  have hp : 0 < m := by omega
  have hz := normalized (fun j => op (x j)) (b:=2^i*m) (by positivity) he
  rw [low_mul i ho] at hz
  rw [q,P,Nat.mul_comm m,hz,unop_zero]

variable (r : ℕ)

theorem revOrbit_X (i : ℕ) :
    revOrbit r (X : Fin (d+2) → _) i = rev (Cycling.orbit (2^r) X i) := by
  let f := (eval (fun i : Fin (d+2) => op (X i))).toRingHom
  have h : f ∘ X = fun i => op (X i) := funext (eval_X _)
  have he := Cycling.mapped (H:=2^r) f X
  rw [h] at he
  exact congrArg unop (congrFun he i).symm

theorem orbit_free (i : ℕ) :
    revOrbit r (X : Fin (d+2) → _) i ∈ level X 1 := by
  rw [revOrbit_X]
  exact rev_level ((Cycling.orb_weight _ _).letters _)

local instance char_free : CharP (Free (Fin (d+2))) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (Free (Fin (d+2)))).injective 2

theorem q_revOrbit_X (a u : ℕ) :
    q (revOrbit r (X : Fin (d+2) → _)) a u =
      rev (value (series (Cycling.orbit (2^r) X)) a u) := by
  let f := (eval (fun i : Fin (d+2) => op (X i))).toRingHom
  have h : f ∘ X = fun i => op (X i) := funext (eval_X _)
  have he := map_value f (Cycling.orbit (2^r) X) a u
  rw [Cycling.mapped,h] at he
  exact congrArg unop he.symm

theorem orbit_filtered : Ranks.Filtered (level (X : Fin (d+2) → _)) :=
  ⟨down X,all_words _,fun ha hb => mul ha hb⟩

theorem q_free (ha : 0 < a) (u : ℕ) :
    q (revOrbit r (X : Fin (d+2) → _)) a u ∈ level X 1 := by
  rw [q_revOrbit_X,qc_value _ ha]
  exact rev_level ((Cycling.orb_weight _ _).aug _ _)

variable [Algebra (ZMod 2) B] (x : Fin (d+2) → B)

/-- The universal derivative row at Taylor order a and weight u. -/
def Δ (a u : ℕ) := Ranks.D x (q (revOrbit r X) a u)

theorem eval_revOrbit (i : ℕ) : eval x (revOrbit r X i) = revOrbit r x i := by
  let f := (eval (fun j => op (x j))).toRingHom
  have h : f ∘ X = fun j => op (x j) := funext (eval_X _)
  have he := Cycling.mapped (H:=2^r) f X
  rw [h] at he
  rw [revOrbit_X,eval_rev]
  exact congrArg unop (congrFun he i)

variable [CharP B 2]

theorem eval_q (a u : ℕ) : eval x (q (revOrbit r X) a u) = q (revOrbit r x) a u := by
  let f := (eval (fun j => op (x j))).toRingHom
  have h : f ∘ X = fun j => op (x j) := funext (eval_X _)
  have he := map_value f (Cycling.orbit (2^r) X) a u
  rw [Cycling.mapped,h] at he
  rw [q_revOrbit_X,eval_rev]
  exact congrArg unop he

theorem eval_entry (a v u : ℕ) :
    eval x (entry (revOrbit r X) a v u) = entry (revOrbit r x) a v u := by
  simp only [entry,map_sum,apply_ite (eval x),eval_q,map_zero]

theorem revOrbit_filtered {K : Type} [Field K] [Algebra K B] {F : ℕ → Submodule K B}
    (hf : Ranks.Filtered F) (hx : ∀ j, x j ∈ F 1) (i : ℕ) : revOrbit r x i ∈ F 1 :=
  eval_revOrbit r x i ▸ hf.eval_mem hx (orbit_free r i)

theorem revOrbit_mem {K : Type} [Field K] [Algebra K B] {F : ℕ → Submodule K B}
    (hf : Ranks.Filtered F) (hx : ∀ j, x j ∈ F 1) (i : ℕ) : revOrbit r x i ∈ F 1 :=
  revOrbit_filtered r x hf hx i

end
end UnitDistance.Ihara.Three.Operators
