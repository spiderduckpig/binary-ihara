module

public import UnitDistance.BinaryTower.Depth
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-! The normalized additive valuation of the DVR, extended to its fraction
field and scaled to integer weights. -/
namespace UnitDistance.BinaryTower.Slope.Depth
open IsDiscreteValuationRing
set_option autoImplicit false
set_option maxHeartbeats 940000
noncomputable section

variable (O E : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field E] [Algebra O E] [IsFractionRing O E]

def ord (a : O) : ℤ := (addVal O a).toNat

variable {O E}

theorem ord_mul {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) :
    ord O (a*b) = ord O a + ord O b := by
  simp only [ord,addVal_mul,ENat.toNat_add (mt addVal_eq_top_iff.mp ha)
    (mt addVal_eq_top_iff.mp hb),Nat.cast_add]

theorem ord_add {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a+b ≠ 0) :
    min (ord O a) (ord O b) ≤ ord O (a+b) := by
  have he := addVal_add (a:=a) (b:=b)
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (mt addVal_eq_top_iff.mp ha)
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (mt addVal_eq_top_iff.mp hb)
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (mt addVal_eq_top_iff.mp hab)
  rw [← hm,← hn,← hk] at he
  simp only [ord,← hm,← hn,← hk,ENat.toNat_coe]
  rw [min_le_iff,ENat.natCast_le_natCast,ENat.natCast_le_natCast] at he
  omega

variable (O E)

theorem numerator (x : E) : ∃ a b : O, b ≠ 0 ∧
    algebraMap O E a = x * algebraMap O E b := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective O x
  have h := mem_nonZeroDivisors_iff_ne_zero.mp hb
  exact ⟨a,b,h,(div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective O E)).mpr h)).mp he⟩

def fraction (x : E) : ℤ :=
  let a := (numerator O E x).choose
  let b := (numerator O E x).choose_spec.choose
  ord O a - ord O b

variable {O E}

theorem numerator_ne {x : E} {a b : O} (hx : x ≠ 0) (hb : b ≠ 0)
    (he : algebraMap O E a = x * algebraMap O E b) : a ≠ 0 := by
  apply (map_ne_zero_iff _ (IsFractionRing.injective O E)).mp
  rw [he]
  exact mul_ne_zero hx ((map_ne_zero_iff _ (IsFractionRing.injective O E)).mpr hb)

theorem fraction_eq {x : E} {a b : O} (hx : x ≠ 0) (hb : b ≠ 0)
    (he : algebraMap O E a = x * algebraMap O E b) :
    fraction O E x = ord O a - ord O b := by
  let c := (numerator O E x).choose
  let d := (numerator O E x).choose_spec.choose
  have hd : d ≠ 0 := (numerator O E x).choose_spec.choose_spec.1
  have hh : algebraMap O E c = x * algebraMap O E d :=
    (numerator O E x).choose_spec.choose_spec.2
  have h : a*d = c*b := by
    apply IsFractionRing.injective O E
    rw [map_mul,map_mul,he,hh]; ring
  have ht := congrArg (ord O) h
  rw [ord_mul (numerator_ne hx hb he) hd,ord_mul (numerator_ne hx hd hh) hb] at ht
  change ord O c - ord O d = _
  omega

variable (O E)

theorem fraction_map {a : O} (ha : a ≠ 0) :
    fraction O E (algebraMap O E a) = ord O a := by
  have h := (map_ne_zero_iff _ (IsFractionRing.injective O E)).mpr ha
  rw [fraction_eq (a:=a) h (one_ne_zero : (1:O) ≠ 0) (by simp)]
  simp [ord]

def normalized : Depth E where
  v := fraction O E
  one := by simpa [ord] using fraction_map O E one_ne_zero
  neg x := by
    by_cases hx : x = 0
    · rw [hx,neg_zero]
    obtain ⟨a,b,hb,he⟩ := numerator O E x
    rw [fraction_eq hx hb he, fraction_eq (a:=-a) (neg_ne_zero.mpr hx) hb
      (by rw [map_neg,he,neg_mul])]
    simp [ord]
  mul x y hx hy := by
    obtain ⟨a,b,hb,he⟩ := numerator O E x
    obtain ⟨c,d,hd,hf⟩ := numerator O E y
    rw [fraction_eq hx hb he,fraction_eq hy hd hf,
      fraction_eq (a:=a*c) (mul_ne_zero hx hy) (mul_ne_zero hb hd)
        (by rw [map_mul,map_mul,he,hf]; ring),
      ord_mul (numerator_ne hx hb he) (numerator_ne hy hd hf),ord_mul hb hd]
    ring
  add x y hx hy hxy := by
    obtain ⟨a,b,hb,he⟩ := numerator O E x
    obtain ⟨c,d,hd,hf⟩ := numerator O E y
    have hh : algebraMap O E (a*d+c*b) = (x+y) * algebraMap O E (b*d) := by
      rw [map_add,map_mul,map_mul,map_mul,he,hf]; ring
    have ha := numerator_ne hx hb he
    have hc := numerator_ne hy hd hf
    have hu := ord_add (mul_ne_zero ha hd) (mul_ne_zero hc hb)
      (numerator_ne hxy (mul_ne_zero hb hd) hh)
    rw [ord_mul ha hd,ord_mul hc hb] at hu
    rw [fraction_eq hx hb he,fraction_eq hy hd hf,
      fraction_eq hxy (mul_ne_zero hb hd) hh,ord_mul hb hd]
    omega

variable {O E}

def scale (D : Depth E) (b : ℕ) : Depth E where
  v x := (b:ℤ)*D.v x
  one := by rw [D.one,mul_zero]
  neg x := by rw [D.neg]
  mul x y hx hy := by rw [D.mul x y hx hy,mul_add]
  add x y hx hy hxy := by
    have h := mul_le_mul_of_nonneg_left (D.add x y hx hy hxy) (Int.natCast_nonneg b)
    rwa [mul_min_of_nonneg _ _ (Int.natCast_nonneg b)] at h

theorem At.scale {D : Depth E} {x : E} {k : ℤ} (h : D.At k x) (b : ℕ) :
    (D.scale b).At (k*b) x := ⟨h.1,by simp [Depth.scale,h.2,mul_comm]⟩

theorem Over.scale {D : Depth E} {x : E} {k : ℤ} (h : D.Over k x) (b : ℕ) :
    (D.scale b).Over (k*b) x := by
  intro hx
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (h hx) (Int.natCast_nonneg _)

end
end UnitDistance.BinaryTower.Slope.Depth
