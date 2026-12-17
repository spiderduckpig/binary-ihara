module

public import UnitDistance.Ihara.AdicLift

@[expose] public section

/-!
# Adic solutions of triangular quadratic systems

The equation in row i is Zᵢ² = Aᵢ + Bᵢ yᵢ + Lᵢ Zᵢ. The constant term Aᵢ
can depend only on earlier coordinates. Bᵢ is a unit at the origin, and
Lᵢ and Zᵢ are small there. All coefficients preserve congruences.
-/
namespace UnitDistance.Ihara.Adic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {R : Type} [CommRing R] {I : Ideal R} {k n : ℕ}

abbrev Row (k : ℕ) (R : Type) := Fin k → R

def Adjacent (I : Ideal R) (n : ℕ) (x y : Row k R) : Prop :=
  ∀ i, Near I n (x i) (y i)

structure System (k : ℕ) (I : Ideal R) where
  A : Fin k → Row k R → R
  B : Fin k → Row k R → R
  L : Fin k → Row k R → R
  Z : Fin k → Row k R → R
  cA : ∀ i n x y, (∀ j, j < i → Near I n (x j) (y j)) → Near I n (A i x) (A i y)
  cB : ∀ i n x y, Adjacent I n x y → Near I n (B i x) (B i y)
  cL : ∀ i n x y, Adjacent I n x y → Near I n (L i x) (L i y)
  cZ : ∀ i n x y, Adjacent I n x y → Near I n (Z i x) (Z i y)
  initA : ∀ i, A i 0 = 0
  initB : ∀ i, IsUnit (B i 0)
  initL : ∀ i, L i 0 = 0
  initZ : ∀ i, Z i 0 ∈ I

namespace System
variable (s : System k I)

def Eqn (n : ℕ) (x : Row k R) (i : Fin k) : Prop :=
  Near I n ((s.Z i x)^2) (s.A i x + s.B i x*x i + s.L i x*s.Z i x)

def OK (n : ℕ) (x : Row k R) : Prop := Adjacent I 1 x 0 ∧ ∀ i, s.Eqn n x i

theorem start : s.OK 1 0 := by
  refine ⟨fun _ => Near.refl _,fun i => ?_⟩
  have h := (Near.small.mpr (s.initZ i)).pow 2
  simpa [Eqn,s.initA,s.initL] using h

theorem transfer (n : ℕ) (hn : 1 ≤ n) (x y : Row k R) (h : s.OK n x)
    (w : Adjacent I n y x) : s.OK n y := by
  refine ⟨fun i => ((w i).weaker hn).trans (h.left i),fun i => ?_⟩
  have hz := s.cZ i n _ _ w
  have ha := s.cA i n y x (fun j _ => w j)
  have hb := s.cB i n _ _ w
  have hl := s.cL i n _ _ w
  exact (hz.pow 2).trans ((h.right i).trans
    (((ha.add (hb.mul (w i))).add (hl.mul hz)).symm))

theorem triangle {i : Fin k} (x y : Row k R) (h : ∀ j, j < i → x j = y j)
    [IsAdicComplete I R] : s.A i x = s.A i y := by
  apply Near.eq (I:=I)
  exact fun m => s.cA i (m+1) x y (fun j hj => by rw [h j hj])

variable [IsAdicComplete I R]

theorem update (n : ℕ) (hn : 1 ≤ n) (x : Row k R) (h : s.OK n x)
    (y : Row k R) (hy : Adjacent I n y x) (i : Fin k) :
    ∃ t, Near I n t (x i) ∧ ∀ z, Adjacent I n z x → (∀ j, j < i → z j = y j) →
      z i = t → s.Eqn (n+1) z i := by
  have ha := s.cA i n y x (fun j _ => hy j)
  have hb := (s.cB i _ _ _ h.left).unit (s.initB i)
  have hl : s.L i x ∈ I := by
    have he := s.cL i _ _ _ h.left
    rw [s.initL] at he
    exact Near.small.mp he
  have hz : s.Z i x ∈ I := Near.small.mp
    ((s.cZ i _ _ _ h.left).trans (Near.small.mpr (s.initZ i)))
  obtain ⟨t,ht,_,hs⟩ := correct hn ha hb hl (Near.small.mp (h.left i)) hz (h.right i)
  refine ⟨t,ht,?_⟩
  intro z hzx hzy he
  rw [Eqn,s.triangle z y hzy,he]
  exact hs _ _ _ (s.cB _ _ _ _ hzx) (s.cL _ _ _ _ hzx) (s.cZ _ _ _ _ hzx)

theorem extend (n : ℕ) (hn : 1 ≤ n) (x : Row k R) (h : s.OK n x)
    (m : ℕ) (hm : m ≤ k) :
    ∃ y, Adjacent I n y x ∧ ∀ z, Adjacent I n z x →
      (∀ i : Fin k, i.val < m → z i = y i) → ∀ i : Fin k, i.val < m → s.Eqn (n+1) z i := by
  induction m with
  | zero => exact ⟨x,fun _ => Near.refl _,fun _ _ _ _ h0 => (Nat.not_lt_zero _ h0).elim⟩
  | succ m ih =>
    obtain ⟨y,hy,hprev⟩ := ih (by omega)
    let i : Fin k := ⟨m,hm⟩
    obtain ⟨t,ht,hu⟩ := s.update _ hn x h y hy i
    let u := Function.update y i t
    have hui : u i = t := Function.update_self _ _ _
    have hue (j : Fin k) (hj : j.val < m) : u j = y j :=
      Function.update_of_ne (show j ≠ i from ne_of_lt (show j < i from hj)) _ _
    have hux : Adjacent I n u x := by
      intro j
      by_cases he : j = i
      · rw [he,hui]
        exact ht
      · rw [show u j = y j from Function.update_of_ne he _ _]
        exact hy j
    refine ⟨u,hux,?_⟩
    intro z hz hzu j hj
    have hzy (a : Fin k) (ha : a.val < m) : z a = y a :=
      (hzu a (by omega)).trans (hue a ha)
    by_cases he : j.val < m
    · exact hprev z hz hzy j he
    · have hji : j = i := Fin.ext (show j.val = m by omega)
      rw [hji]
      exact hu z hz hzy ((hzu i (Nat.lt_succ_self _)).trans hui)

theorem step (n : ℕ) (hn : 1 ≤ n) (x : Row k R) (h : s.OK n x) :
    ∃ y, s.OK (n+1) y ∧ Adjacent I n y x := by
  obtain ⟨y,hy,he⟩ := s.extend n hn x h k le_rfl
  exact ⟨y,⟨(s.transfer n hn x y h hy).left,fun i => he y hy (fun _ _ => rfl) i i.isLt⟩,hy⟩

theorem solve :
    ∃ y : Row k R, (∀ i, y i ∈ I) ∧
      ∀ i, s.Z i y ^ 2 = s.A i y + s.B i y*y i + s.L i y*s.Z i y := by
  obtain ⟨y,hy⟩ := lift_system (I:=I) s.OK 0 s.start s.step s.transfer
  exact ⟨y,fun i => Near.small.mp ((hy 0).left i),
    fun i => Near.eq (I:=I) (fun n => (hy n).right i)⟩

end System
end
end UnitDistance.Ihara.Adic
