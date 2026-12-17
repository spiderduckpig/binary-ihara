module

public import UnitDistance.BinaryTower.BaseDepth
public import UnitDistance.BinaryTower.OrbitBound

@[expose] public section

/-! Compare the orbit polynomial before and after a ring homomorphism.
This applies both to the Taylor expansion and to Frobenius. -/
namespace UnitDistance.BinaryTower.Slope.Hasse
open PowerSeries Finset Coordinates Depth
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section

variable {E ι : Type} [Field E] [Fintype ι]

def orbitPoly (x : ι → E) : Polynomial E :=
  ∏ i, (Polynomial.X - Polynomial.C (x i))

theorem orbit_deg (x : ι → E) : (orbitPoly x).natDegree = Fintype.card ι := by
  unfold orbitPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
  simp

theorem orbit_eval {V : Type} [CommRing V] (x : ι → E) (f : E →+* V) (z : V) :
    (∏ i, (z - f (x i))) =
      ∑ j ∈ range (Fintype.card ι + 1), f ((orbitPoly x).coeff j) * z^j := by
  rw [← Polynomial.eval₂_eq_sum_range' f (by rw [orbit_deg]; omega : (orbitPoly x).natDegree <
    Fintype.card ι + 1)]
  simp [orbitPoly,Polynomial.eval₂_finsetProd,Polynomial.eval₂_sub]

theorem variation {V : Type} [CommRing V] (x : ι → E) (f g : E →+* V) (o : ι) :
    (∏ i, (g (x o) - f (x i))) =
      ∑ j ∈ range (Fintype.card ι + 1), (f ((orbitPoly x).coeff j) - g ((orbitPoly x).coeff j)) *
        g (x o)^j := by
  have he := orbit_eval x g (g (x o))
  rw [prod_eq_zero (mem_univ o) (sub_self _)] at he
  simp only [sub_mul,sum_sub_distrib,← he,sub_zero,orbit_eval]

variable {B : Type} [Field B] [Algebra (Laurent B) E] {D : Depth E} {u r : ℤ}
    (d : BaseDepth B D u) (T : Expansion B E) (x : ι → E) (o : ι)

theorem orbit_diff :
    orbit (T.op (x o)) x = ∑ j ∈ range (Fintype.card ι + 1),
      diff T ((orbitPoly x).coeff j) * T.op (x o)^j := variation x PowerSeries.C T.op o

include d in
theorem orbit_control (hr : 0 ≤ r)
    (hi : ∀ j, ∃ f : PowerSeries B, embedSeries B E f = (orbitPoly x).coeff j) :
    D.Control r u (T.op (x o)) x := by
  intro m hm hy
  rw [orbit_diff]
  apply lower_sum
  intro i hi'
  obtain ⟨f,hf⟩ := hi i
  rw [← hf]
  apply ((difference d T hr f).mul (hy.pow i)).weaken
  have hh : (i:ℤ) ≤ Fintype.card ι := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi')
  exact add_le_add le_rfl (mul_le_mul_of_nonpos_right hh hm)

theorem orbit_first :
    coeff 1 (orbit (T.op (x o)) x) =
      ∑ j ∈ range (Fintype.card ι + 1), coeff 1 (diff T ((orbitPoly x).coeff j)) * (x o)^j := by
  rw [orbit_diff,map_sum]
  apply sum_congr rfl
  intro j _
  simp [coeff_one_mul,diff,T.start]

theorem over_pow_diff {a b : E} (ha : D.Over 0 a) (hb : D.Over 0 b)
    (hd : D.Over 1 (a-b)) (i : ℕ) : D.Over 1 (a^i-b^i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero,sub_self]; exact D.zero _
  | succ i ih =>
    rw [pow_succ,pow_succ,show a^i*a-b^i*b = (a^i-b^i)*a+b^i*(a-b) by ring]
    exact ((ih.mul ha).weaken (by omega)).add (((hb.pow _).mul hd).weaken (by simp))

include d in
theorem orbit_first_at [CharP E 2] (hi : ∀ j, ∃ f : PowerSeries B,
    embedSeries B E f = (orbitPoly x).coeff j) (n : ℕ) (hn : 0 < n)
    (hB : ∀ b : B, b^(2^n) = b) (hx : D.Over 0 (x o))
    (hh : D.Over 1 ((x o)^(2^n) - x o))
    (hv : D.At u (∏ i, ((x o)^(2^n) - x i))) :
    D.At u (coeff 1 (orbit (T.op (x o)) x)) := by
  rw [orbit_first]
  have he := variation x (RingHom.id E) (iterateFrobenius E 2 n) o
  simp only [RingHom.id_apply,iterateFrobenius_def] at he
  rw [he] at hv
  apply hv.transfer
  rw [← sum_sub_distrib]
  apply over_sum
  intro i _
  obtain ⟨f,hf⟩ := hi i
  rw [← hf]
  let z := embedSeries B E f
  let a := x o
  let b := a^(2^n)
  let c := coeff 1 (diff T z)
  have hb : D.Over 0 b := (hx.pow _).weaken (by simp)
  have hd : D.Over u c := by
    unfold c z
    rw [diff,map_sub,coeff_C,ite_eq_right one_ne_zero,zero_sub]
    exact (positive_order d T _ _ (by decide)).neg
  have h₁ := (time_difference d T f n hn hB).mul (hb.pow i)
  have h₂ := hd.mul (over_pow_diff hb hx hh i)
  change D.Over (u+1) ((z - z^(2^n))*b^i - c*a^i)
  rw [show (z - z^(2^n))*b^i - c*a^i =
      ((z-z^(2^n))-c)*b^i + c*(b^i-a^i) by ring]
  exact (h₁.weaken (by simp)).add h₂

end
end UnitDistance.BinaryTower.Slope.Hasse
