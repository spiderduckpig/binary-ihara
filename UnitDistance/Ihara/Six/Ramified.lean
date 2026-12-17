module

public import UnitDistance.Ihara.Six.Substitute
public import UnitDistance.Ihara.Six.Family

@[expose] public section

/-!
# A quadratic local model from an explicit uniformizer

Write t for the old variable. If tⁿ z has order one after translation,
the two integral coefficients are detected on opposite
parities of the valuation. The same calculation excludes a local root.
-/

namespace UnitDistance.Ihara.Six
open Seed Series LaurentSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {R : Type} [Field R] [CharP R 2] [Algebra k R] [Finite R]
  {c : R⸨X⸩} {n : ℕ}

structure Ram (c : R⸨X⸩) (n : ℕ) where
  σ : Substitution R
  shift : R⸨X⸩
  z : R⸨X⸩
  eq : z^2+z = σ.e c
  parameter : val R (σ.e (param R)^n * (z - σ.e shift)) = val R (param R)

namespace Ram
variable (r : Ram c n)

omit [CharP R 2] [Algebra k R] [Finite R] in
theorem test (a b : R⸨X⸩) :
    val R (r.σ.e a + r.σ.e b*r.z) ≤ 1 ↔
      val R (a+b*r.shift) ≤ 1 ∧ val R (b/param R^n) ≤ 1 := by
  let π := r.σ.e (param R)^n * (r.z - r.σ.e r.shift)
  have hp : val R π = val R (param R) := r.parameter
  have hi : 0 < val R π := ((val R).pos_iff.mpr (param_ne R)).trans_eq hp.symm
  have hg (x : R⸨X⸩) : Local.OnGrid (val R) (val R π ^ 2) (r.σ.e x) := by
    rw [hp]; exact r.σ.grid _
  have he : r.σ.e a + r.σ.e b * r.z =
      r.σ.e (a+b*r.shift) + r.σ.e (b/param R^n) * π := by
    have ht := (map_ne_zero_iff r.σ.e r.σ.e.injective).mpr (param_ne R)
    have hd : r.σ.e (b/param R^n) * π = r.σ.e b * (r.z-r.σ.e r.shift) := by
      rw [map_div₀,map_pow]
      unfold π
      rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ ht)]
    rw [hd,map_add,map_mul]
    ring
  rw [he,Local.regular_pair hi (hp.trans_lt (param_small R))
    (hg _) (hg _),r.σ.above _,r.σ.above _]

include r in
omit [Algebra k R] [Finite R] in
theorem no_root (hn : 0 < n) : ∀ a, a^2+a ≠ c := by
  intro a ha
  have hq : (r.σ.e a + r.z) * (r.σ.e a + r.z + 1) = 0 := by
    have he := congrArg r.σ.e ha
    rw [map_add,map_pow] at he
    rw [mul_add,mul_one,← pow_two,add_pow_char (p:=2),add_add_add_comm,he,r.eq,Code.twice]
  have hv : val R (r.σ.e a + r.σ.e 1 * r.z) ≤ 1 := by
    rw [map_one,one_mul]
    rcases mul_eq_zero.mp hq with h|h
    · simp [h]
    · rw [eq_neg_of_add_eq_zero_left h]
      simp
  have hp := ((r.test a 1).mp hv).2
  rw [one_div,map_inv₀,map_pow] at hp
  exact hp.not_gt ((one_lt_inv₀ (pow_pos ((val R).pos_iff.mpr (param_ne R)) _)).mpr
    (pow_lt_one₀ zero_le (param_small R) hn.ne'))

omit [Algebra k R] [Finite R] in
theorem dense (hn : 0 < n) (x : R⸨X⸩) :
    ∃ a b, val R (x - (r.σ.e a + r.σ.e b * r.z)) ≤ 1 := by
  obtain ⟨u⟩ := Quad.exists_of_no_root (r.no_root hn)
  obtain ⟨g,he,hz⟩ := u.extend r.σ.e r.z r.eq
  let p := u.ι (param R)^n * (u.y-u.ι r.shift)
  have hp : val R (g p) = val R (param R) := by
    unfold p
    rw [map_mul g,map_pow g,map_sub g,he,hz,he,r.parameter]
  have hd : Approx (fun _ : Unit => g) p := by
    refine ⟨fun _ => hp,?_⟩
    intro z
    refine ⟨u.ι (inc R (PowerSeries.C (z ()))),?_⟩
    rintro ⟨⟩
    rw [he,r.σ.fixed]
    exact ⟨_,rfl,PowerSeries.constantCoeff_C _⟩
  obtain ⟨w,hw⟩ := hd.dense (fun _ => x)
  obtain ⟨a,b,rfl⟩ := u.represent w
  have hv : val R (x - g (u.ι a + u.ι b * u.y)) ≤ 1 := hw ()
  rw [map_add g,map_mul g,he,he,hz] at hv
  exact ⟨a,b,hv⟩

def model (hn : 0 < n) : Family c where
  J := Unit
  N := R
  n := n
  shift := r.shift
  incl := r.σ.e
  z _ := r.z
  equation _ := r.eq
  above := r.σ.above
  test a b := ⟨fun h => (r.test a b).mp (h ()),fun h _ => (r.test a b).mpr h⟩
  onto w := by
    obtain ⟨a,b,h⟩ := r.dense hn (w ())
    exact ⟨a,b,fun _ => h⟩

omit [Algebra k R] [Finite R] in
def translate (r : Ram c n) {d : R⸨X⸩} (w : R⸨X⸩) (h : c = d + (w^2+w)) : Ram d n where
  σ := r.σ
  shift := r.shift + w
  z := r.z + r.σ.e w
  eq := by
    rw [add_pow_char (p:=2),add_add_add_comm,r.eq,← map_pow,← map_add,← map_add]
    exact congrArg r.σ.e (show c + (w^2+w) = d by rw [h,add_assoc,Code.twice,add_zero])
  parameter := by rw [map_add,add_sub_add_right_eq_sub,r.parameter]

end Ram
end
end UnitDistance.Ihara.Six
