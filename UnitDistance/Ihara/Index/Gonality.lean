module

public import UnitDistance.Ihara.Index.SimplePoles

@[expose] public section

/-!
# A linear bound on marked binary places

Take three disjoint sets of g+1 marked places. For each set choose a
nonconstant function with simple poles confined to that set. In the
product of their three expressions x² − x, a possible double pole is
cancelled by the zeros of the two other factors. Thus the product is
a nonzero constant. At any further marked place it must vanish.
-/

namespace UnitDistance.Ihara.Index
open Curve Triangular SimplePoles Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K I : Type} [Field K]

section Local

variable {v : Place K} {b x y z : v.L}

private theorem regular (hx : v.ν x ≤ 1) : v.ν (x^2-x) ≤ 1 := by
  apply v.ν.map_sub_le _ hx
  rw [map_pow]
  exact pow_le_one₀ zero_le hx

private theorem cancel (hb : 1 < v.ν b)
    (hs : ∀ a, v.ν a ≤ 1 → v.ν (b*(a^2-a)) ≤ 1)
    (hx : v.ν x ≤ v.ν b) (hy : v.ν y ≤ 1) (hz : v.ν z ≤ 1) :
    v.ν ((x^2-x)*(y^2-y)*(z^2-z)) ≤ 1 := by
  have h : v.ν (x^2-x) ≤ (v.ν b)^2 := by
    apply v.ν.map_sub_le _ (hx.trans (le_self_pow₀ hb.le (by decide)))
    rw [map_pow]
    exact pow_le_pow_left₀ zero_le hx _
  calc
    _ = v.ν (x^2-x) * v.ν (y^2-y) * v.ν (z^2-z) := by rw [map_mul,map_mul]
    _ ≤ (v.ν b)^2 * v.ν (y^2-y) * v.ν (z^2-z) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h zero_le) zero_le
    _ = v.ν (b*(y^2-y)) * v.ν (b*(z^2-z)) := by
      rw [map_mul,map_mul,sq]
      ac_rfl
    _ ≤ 1 := (mul_le_of_le_one_right zero_le (hs z hz)).trans (hs y hy)

private theorem spare (hb : 1 < v.ν b)
    (hs : ∀ a, v.ν a ≤ 1 → v.ν (b*(a^2-a)) ≤ 1)
    (hx : v.ν x ≤ 1) (hy : v.ν y ≤ 1) (hz : v.ν z ≤ 1) :
    v.ν ((x^2-x)*(y^2-y)*(z^2-z)) < 1 := by
  have h : v.ν (x^2-x) < 1 := by
    by_contra! hn
    have he := hs x hx
    rw [map_mul] at he
    exact hb.not_ge ((le_mul_of_one_le_right zero_le hn).trans he)
  rw [map_mul,map_mul]
  exact (mul_le_of_le_one_right zero_le (regular hz)).trans_lt
    ((mul_le_of_le_one_right zero_le (regular hy)).trans_lt h)

end Local

variable [Algebra F K] {P : I → Place K} {t : K}

/-- Three disjoint supports leave no spare marked place. -/
private theorem no_spare (pt : Points t)
    (ho : ∀ w ∈ overlap t, (∀ i, (P i).ν ((P i).loc w) ≤ 1) → w ∈ other t)
    {u : ∀ i, (P i).L} {T A B C : Finset I}
    (hu : ∀ i ∈ T, 1 < (P i).ν (u i) ∧
      ∀ a, (P i).ν a ≤ 1 → (P i).ν (u i * (a^2-a)) ≤ 1)
    (hA : A ⊆ T) (hB : B ⊆ T \ A) (hC : C ⊆ (T \ A) \ B)
    {x y z : K} (hx : Supported P u t A x) (hy : Supported P u t B y)
    (hz : Supported P u t C z) {q : I} (hq : q ∈ ((T \ A) \ B) \ C) : False := by
  let w := (x^2-x)*(y^2-y)*(z^2-z)
  have hw : w ∈ affine t := by
    let R := normalization {t}
    have h (a : K) (ha : a ∈ affine t) : a^2-a ∈ R := R.sub_mem (R.pow_mem ha 2) ha
    exact R.mul_mem (R.mul_mem (h x hx.affine_mem) (h y hy.affine_mem)) (h z hz.affine_mem)
  have hreg (i : I) : (P i).ν ((P i).loc w) ≤ 1 := by
    simp only [w,map_mul (P i).loc,map_sub,map_pow]
    by_cases ha : i ∈ A
    · have hb : i ∉ B := fun h => (Finset.mem_sdiff.mp (hB h)).2 ha
      have hc : i ∉ C := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hC h)).1).2 ha
      obtain ⟨hl,hs⟩ := hu i (hA ha)
      exact cancel hl hs (hx.pole i ha) (hy.regular i hb) (hz.regular i hc)
    by_cases hb : i ∈ B
    · have hc : i ∉ C := fun h => (Finset.mem_sdiff.mp (hC h)).2 hb
      obtain ⟨hl,hs⟩ := hu i (Finset.mem_sdiff.mp (hB hb)).1
      rw [mul_comm ((P i).loc x ^ 2 - (P i).loc x)]
      exact cancel hl hs (hy.pole i hb) (hx.regular i ha) (hz.regular i hc)
    by_cases hc : i ∈ C
    · obtain ⟨hl,hs⟩ := hu i (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hC hc)).1).1
      rw [mul_comm,← mul_assoc]
      exact cancel hl hs (hz.pole i hc) (hx.regular i ha) (hy.regular i hb)
    rw [map_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le (regular (hz.regular i hc))).trans
      ((mul_le_of_le_one_right zero_le (regular (hy.regular i hb))).trans (regular (hx.regular i ha)))
  have hsmall : (P q).ν ((P q).loc w) < 1 := by
    obtain ⟨hq,hc⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hq,hb⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hq,ha⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hl,hs⟩ := hu q hq
    simp only [w,map_mul (P q).loc,map_sub,map_pow]
    exact spare hl hs (hx.regular q ha) (hy.regular q hb) (hz.regular q hc)
  have hw' := ho w (affine_le t hw) hreg
  obtain ⟨c,he⟩ := constant_field pt w (intersection_algebraic hw hw')
  rcases bit c with rfl|rfl
  · rw [map_zero] at he
    exact mul_ne_zero (mul_ne_zero hx.nonzero hy.nonzero) hz.nonzero he.symm
  · rw [map_one] at he
    rw [← he,map_one,map_one] at hsmall
    exact lt_irrefl _ hsmall

/-- If the Euler index of the principal-parts map is g−1, the number
of marked rational places with a binary residue parameter is at most 3g+3. -/
theorem gonality [Finite I] (hp : ∀ i, (P i).Pole t)
    (ho : ∀ w ∈ overlap t, (∀ i, (P i).ν ((P i).loc w) ≤ 1) → w ∈ other t)
    {d : ℤ} (h : Euler ((Place.read P).domRestrict (affine t)) d)
    {g n : ℕ} (j : Fin n ↪ I) (r : ∀ a, (P (j a)).Rational)
    (hd : ∀ a, ∃ b : (P (j a)).L, 1 < (P (j a)).ν b ∧
      ∀ x, (P (j a)).ν x ≤ 1 → (P (j a)).ν (b*(x^2-x)) ≤ 1)
    (hg : d+1 = g) : n ≤ 3*g+3 := by
  by_contra! hn
  let a : Fin n := ⟨0,by omega⟩
  obtain ⟨hf,he⟩ := Place.index_genus hp ho h (r a)
  have hdim : finrank F (Place.Space P ⧸ (affine t).map (Place.read P)) = g :=
    Int.ofNat_inj.mp (he.trans hg)
  let T := Finset.univ.map j
  have hT : T.card = n := by simp [T]
  have hu' (i : I) : ∃ b : (P i).L, i ∈ T → 1 < (P i).ν b ∧
      ∀ x, (P i).ν x ≤ 1 → (P i).ν (b*(x^2-x)) ≤ 1 := by
    by_cases hi : i ∈ T
    · obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨b,hb⟩ := hd c
      exact ⟨b,fun _ => hb⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose u hu using hu'
  have find (s : Finset I) (hs : s ⊆ T) (hc : s.card = g+1) :
      ∃ x, Supported P u t s x := by
    apply exists_supported (fun i hi => (hu i (hs hi)).1)
    omega
  obtain ⟨A,hA,eA⟩ := Finset.exists_subset_card_eq (show g+1 ≤ T.card by omega)
  have e₁ := Finset.card_sdiff_of_subset hA
  obtain ⟨B,hB,eB⟩ := Finset.exists_subset_card_eq (show g+1 ≤ (T \ A).card by omega)
  have e₂ := Finset.card_sdiff_of_subset hB
  obtain ⟨C,hC,eC⟩ := Finset.exists_subset_card_eq (show g+1 ≤ ((T \ A) \ B).card by omega)
  have e₃ := Finset.card_sdiff_of_subset hC
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (((T \ A) \ B) \ C).card by omega)
  obtain ⟨x,hx⟩ := find A hA eA
  obtain ⟨y,hy⟩ := find B (hB.trans Finset.sdiff_subset) eB
  obtain ⟨z,hz⟩ := find C ((hC.trans Finset.sdiff_subset).trans Finset.sdiff_subset) eC
  exact no_spare ((r a).point (hp _)) ho hu hA hB hC hx hy hz hq

end
end UnitDistance.Ihara.Index
