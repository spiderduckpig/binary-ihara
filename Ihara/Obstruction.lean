module

public import Ihara.Hilbert

@[expose] public section

/-!
# A finite group obstruction for local restrictions

If the restriction dimension inequalities hold at every regular filtration
level, the numerical test must be positive. The contraposition exhibits a
specific module in which the dimension inequality fails. This part is
independent of the geometry of the base.
-/

namespace Ihara

open Module Finset
noncomputable section
set_option autoImplicit false

variable (k : Type*) [Field k] {S G : Type*} [Fintype S] [Group G] [Fintype G]
    {P : S → Type*} [∀ v, Group (P v)] [∀ v, Fintype (P v)]

/-- The left side of the tower test, with c = number of local conditions minus one. -/
def test (c : ℕ) (t : ℚ) (H : S → ℚ) : ℚ :=
  1 + (c : ℚ) * t - ∑ v, (1 - 1 / H v)

def cutoff (G : Type*) [Fintype G] (P : S → Type*) [∀ v, Fintype (P v)] : ℕ :=
  Fintype.card G + ∑ v, Fintype.card (P v)

theorem obstruction (f : ∀ v, P v →* G) (c : ℕ) {t : ℚ} (ht : 0 < t) (ht' : t < 1)
    (H : S → ℚ) (hH : ∀ v, 0 < H v) (hl : ∀ v, H v ≤ hilbert k (P v) t)
    (h : ∀ n, (∑ v, z k (f v) n) ≤ z k (MonoidHom.id G) n + c * dim k G n) :
    1 ≤ hilbert k G t * test c t H := by
  let m := cutoff G P
  have hg : Fintype.card G ≤ m := Nat.le_add_right _ _
  have hp (v : S) : Fintype.card (P v) ≤ m := by
    have hc : Fintype.card (P v) ≤ ∑ w, Fintype.card (P w) :=
      single_le_sum (f := fun w => Fintype.card (P w)) (fun _ _ => Nat.zero_le _) (mem_univ v)
    exact hc.trans (Nat.le_add_left _ _)
  have hG := hilbert_pos k G ht
  have localLE (v : S) :
      hilbert k G t * (1 - 1 / H v) ≤ mass t m (counts k (f v)) :=
    (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (one_div_le_one_div_of_le (hH v) (hl v)) 1) hG.le).trans
      (local_estimate k (f v) ht ht' m (hp v) hg)
  have hq (n : ℕ) :
      (∑ v, counts k (f v) n) ≤ counts k (MonoidHom.id G) n + (c:ℚ) * dims k G n := by
    unfold counts dims
    exact_mod_cast h n
  have hw := mass_mono ht ht' m hq
  rw [mass_sum t m univ (fun v => counts k (f v)), mass_add, mass_scale,
    mass_identity k t m hg, mass_dims k G t m hg] at hw
  have hall := (Finset.sum_le_sum (s := univ) fun v _ => localLE v).trans hw
  rw [← Finset.mul_sum] at hall
  unfold test
  linarith only [hall]

theorem deficit (f : ∀ v, P v →* G) (c : ℕ) {t : ℚ} (ht : 0 < t) (ht' : t < 1)
    (H : S → ℚ) (hH : ∀ v, 0 < H v) (hl : ∀ v, H v ≤ hilbert k (P v) t)
    (hneg : test c t H ≤ 0) :
    ∃ n, z k (MonoidHom.id G) n + c * dim k G n < ∑ v, z k (f v) n := by
  by_contra! h
  have he := obstruction k f c ht ht' H hH hl h
  exact (not_lt_of_ge (he.trans (mul_nonpos_of_nonneg_of_nonpos (hilbert_pos k G ht).le hneg)))
    zero_lt_one

end
end Ihara
