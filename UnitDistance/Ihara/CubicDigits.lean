module

public import UnitDistance.Ihara.GridPair

@[expose] public section

/-!
# The exact obstruction space at the ramified cubic

On any old coefficient field choose its uniformizer p. The first n
residues obtained by division by p detect the sublattice of multiples
of l whenever l has the same value as pⁿ.
-/
namespace UnitDistance.Ihara.Series
open Seed Local LaurentSeries PowerSeries Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {K : Type} [Field K] [Algebra k K] [CharP K 2]

scoped instance (priority := high) seriesModule (K : Type) [Field K] [CharP K 2] :
    Module k K⸨X⸩ := (seriesPrime K).toModule

def coefficient : K⸨X⸩ →ₗ[k] K :=
  AddMonoidHom.toZModLinearMap 2 {
    toFun := fun z => z.coeff 0
    map_zero' := rfl
    map_add' _ _ := HahnSeries.coeff_add }

theorem Red.coeff {z : K⸨X⸩} {r : K} (h : Red z r) : coefficient z = r := by
  obtain ⟨f,rfl,rfl⟩ := h
  exact (coeff_coe_powerSeries f 0).trans (PowerSeries.coeff_zero_eq_constantCoeff_apply f)

theorem coeff_zero {z : K⸨X⸩} (h : val K z ≤ 1) : coefficient z = 0 ↔ val K z < 1 := by
  refine ⟨?_,fun hz => (Red.small.mpr hz).coeff⟩
  intro he
  obtain ⟨r,hr⟩ := Red.of_integral h
  exact Red.small.mp ((hr.coeff.symm.trans he) ▸ hr)

variable {M F : Type} [AddCommGroup M] [Module k M] [Field F] [Algebra F K⸨X⸩]
  {f : M →ₗ[k] K⸨X⸩} {S : IntermediateField F K⸨X⸩}
  {p l : K⸨X⸩}

theorem digits (h : Coords f S) (hg : Grid (val K) f p)
    (hp : p ∈ S) (hu : 0 < val K p) (hs : val K p < 1)
    (hr : ∀ r : K, ∃ z, Red (f z) r) :
    ∃ d : Digits k M K, (∀ x, x ∈ d.whole ↔ val K (f x) ≤ 1) ∧
      ∀ x, f (d.shift x) = f x / p := by
  obtain ⟨u,hdiv,hmul⟩ := h.divide hp ((val K).ne_zero_iff.mp hu.ne')
  let W := (Line.integers (val K)).comap f
  have hit (r : K) : ∃ z ∈ W, coefficient (f z) = r := by
    obtain ⟨z,hz⟩ := hr r
    exact ⟨z,hz.bound,hz.coeff⟩
  have he (x : M) (hx : x ∈ W) : u.symm x ∈ W := by
    change val K (f (u.symm x)) ≤ 1
    rw [hmul,map_mul]
    exact mul_le_one₀ hx zero_le hs.le
  have hz (x : M) (hx : x ∈ W) : coefficient (f x) = 0 ↔ u x ∈ W := by
    change _ ↔ val K (f (u x)) ≤ 1
    rw [hdiv,coeff_zero hx,(hg x).divide hu hs]
  exact ⟨⟨W,u,he,coefficient.comp f,hit,hz⟩,fun _ => Iff.rfl,hdiv⟩

theorem jet_obstruction (h : Coords f S) (hg : Grid (val K) f p)
    (hp : p ∈ S) (hu : 0 < val K p) (hs : val K p < 1)
    (hr : ∀ r : K, ∃ z, Red (f z) r) (n : ℕ) (hl : val K l = val K p ^ n) :
    ∃ m : M →ₗ[k] (Fin n → K),
      (∀ r, ∃ z, val K (f z) ≤ 1 ∧ m z = r) ∧
      (∀ z, val K (f z / l) ≤ 1 ↔ m z = 0 ∧ val K (f z) ≤ 1) := by
  obtain ⟨d,hd,hdiv⟩ := digits h hg hp hu hs hr
  have hh (m : ℕ) (z : M) : f ((d.move ^ m) z) = f z / p^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',Module.End.mul_apply]
      change f (d.shift ((d.move ^ m) z)) = _
      rw [hdiv,ih,div_div,pow_succ]
  refine ⟨d.jet n,?_,?_⟩
  · intro r
    obtain ⟨z,hz,he⟩ := d.jet_onto n r
    exact ⟨z,(hd _).mp hz,he⟩
  · intro z
    rw [map_div₀,hl,← map_pow,← map_div₀,← hh,← hd,d.jet_kernel,hd,and_comm]

end
end UnitDistance.Ihara.Series
