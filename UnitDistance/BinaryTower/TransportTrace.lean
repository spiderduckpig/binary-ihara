module

public import UnitDistance.BinaryTower.TransportDigits

@[expose] public section

/-! Compute the Artin–Schreier characters directly in the chosen
equal-characteristic extension. A single translated element suffices
for all the coefficients simultaneously. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open ValuationTheory.DiscreteValuationField

section
variable {E : Type} [Field E]

def trace (n : ℕ) (x : E) : E := ∑ i ∈ Finset.range n, x^(2^i)

theorem trace_map {B : Type} [Field B] (f : B →+* E) (n : ℕ) (x : B) :
    f (trace n x) = trace n (f x) := by simp only [trace,map_sum,map_pow]

variable [CharP E 2]

theorem twice (x : E) : x + x = 0 := by
  have h : (2:E) = 0 := by simpa using (CharP.cast_eq_zero E 2)
  rw [← two_mul,h,zero_mul]

theorem trace_add (n : ℕ) (x y : E) :
    trace n (x+y) = trace n x + trace n y := by
  rw [trace,trace,trace,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [iterateFrobenius_def] using map_add (iterateFrobenius E 2 i) x y

theorem trace_equation (n : ℕ) (x : E) :
    trace n x ^ 2 + trace n x = x^(2^n) + x := by
  induction n with
  | zero => simp [trace,twice]
  | succ n ih =>
    have hh : trace (n+1) x = trace n x + x^(2^n) := Finset.sum_range_succ _ n
    have he : (trace n x + x^(2^n))^2 = trace n x ^ 2 + (x^(2^n))^2 := by
      simpa only [iterateFrobenius_def,pow_one] using
        map_add (iterateFrobenius E 2 1) (trace n x) (x^(2^n))
    rw [hh,he,pow_succ 2 n,pow_mul]
    linear_combination ih + twice (x^(2^n))

theorem trace_binary {n : ℕ} {x : E} (hx : x^(2^n) = x) :
    trace n x = 0 ∨ trace n x = 1 := by
  have h : trace n x * (trace n x - 1) = 0 := by
    have he := trace_equation n x
    rw [hx,twice] at he
    linear_combination he - twice (trace n x)
  rwa [mul_eq_zero,sub_eq_zero] at h

theorem trace_shift {n : ℕ} {x : E} (hx : x^(2^n) = x) (k : ℕ) :
    trace n (x^(2^k)) = trace n x := by
  have hf := trace_map (iterateFrobenius E 2 k) n x
  simp only [iterateFrobenius_def] at hf
  rw [← hf]
  rcases trace_binary hx with h | h
  · rw [h,zero_pow (by positivity : (2:ℕ)^k ≠ 0)]
  · rw [h,one_pow]

theorem trace_pole {n : ℕ} {t b Y : E} (hb : b^(2^n) = b)
    (hY : t * (Y^(2^n) + Y) = 1) :
    (t*trace n (b*Y))^2 + t*(t*trace n (b*Y)) + t*b = 0 := by
  have he := trace_equation n (b*Y)
  rw [mul_pow,hb] at he
  linear_combination t^2*he + t*b*hY + twice (t*b)

theorem trace_action (γ : E ≃+* E) {t b α Y : E} (n : ℕ)
    (ht : γ t = t) (hb : γ b = b) (ha : γ Y = Y + α) :
    γ (t*trace n (b*Y)) - t*trace n (b*Y) = t*trace n (b*α) := by
  change γ.toRingHom _ - _ = _
  rw [map_mul,trace_map,map_mul]
  change γ t * trace n (γ b * γ Y) - _ = _
  rw [ht,hb,ha,mul_add,trace_add,mul_add,add_sub_cancel_left]

end

variable {E : Type} [Field E] (T : CompleteDVF.{0,0} E)
local notation "O" => T.valuationSubring

theorem integral {t b : O} {w : E} (he : w^2 + (t:E)*w + (t:E)*(b:E) = 0) :
    ∃ y : O, (y:E) = w := by
  by_cases hw : T.valuation w ≤ 1
  · exact ⟨⟨w,hw⟩,rfl⟩
  have hn : w ≠ 0 := fun h => hw (by rw [h,map_zero]; exact zero_le_one)
  have hv : T.valuation w⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_not_ge hw)
  let v : O := ⟨w⁻¹,hv⟩
  refine ⟨-(t+t*b*v),?_⟩
  change -((t:E)+(t:E)*(b:E)*w⁻¹) = w
  apply mul_right_cancel₀ hn
  rw [neg_mul,add_mul,mul_assoc _ w⁻¹ w,inv_mul_cancel₀ hn,mul_one]
  linear_combination -he

variable [CharP E 2] {B : Type} [Field B]

theorem jump (ι : B →+* O) (Γ : E ≃+* E) (γ : O ≃+* O)
    (hγ : ∀ y : O, Γ (y:E) = (γ y:E))
    {n : ℕ} {t : O} {b α : B} {Y : E} (hb : b^(2^n) = b)
    (hY : (t:E) * (Y^(2^n) + Y) = 1) (ht : γ t = t) (hf : γ (ι b) = ι b)
    (ha : Γ Y = Y + (ι α:E)) :
    ∃ y : O, Jump γ t (ι b) (ι (trace n (b*α))) y := by
  let j : B →+* E := (algebraMap O E).comp ι
  have hj : j b ^ (2^n) = j b := by rw [← map_pow,hb]
  have he := trace_pole hj hY
  obtain ⟨y,hy⟩ := integral T (t:=t) (b:=ι b) he
  refine ⟨y,⟨Subtype.ext ?_,Subtype.ext ?_⟩⟩
  · change (y:E)^2 + (t:E)*(y:E) + (t:E)*j b = 0
    rw [hy]
    exact he
  change (γ y:E) - (y:E) = (t:E)*j (trace n (b*α))
  rw [← hγ,hy,trace_map,map_mul j]
  exact trace_action Γ n (by rw [hγ,ht])
    (show Γ (ι b:E) = (ι b:E) by rw [hγ,hf]) ha

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
