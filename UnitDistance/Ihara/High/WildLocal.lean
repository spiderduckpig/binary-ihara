module

public import UnitDistance.Ihara.High.WildPeriod
public import UnitDistance.Ihara.High.TransportBreak
public import UnitDistance.Ihara.Wild.Frobenius
public import Mathlib.FieldTheory.Finite.Extension

@[expose] public section

/-!
# Bounded local representations over arbitrary binary residue fields

This constructs an actual finite Galois extension of the Laurent series
field in characteristic two. Its upper ramification groups vanish beyond
the given rational cut, and its Galois group simultaneously spans the
prescribed Taylor algebras. The resulting representations may all be
viewed over any common overfield after choosing the local embeddings.
-/
namespace UnitDistance.Ihara.High.Wild
open UnitDistance.BinaryTower hiding Cut
open UnitDistance.BinaryTower.Presentation
open UnitDistance.BinaryTower.Presentation.Cycling (period orb_weight seed_root)
open UnitDistance.Ihara.High.Cycling
open UnitDistance.Ihara.Wild (change change_iterate exponents translations)
open Slope Slope.Coordinates Slope.Coordinates.Place
open Ramification.Local (laurentBase)
open Ramification.Compare.Transport
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option Elab.async false
noncomputable section

set_option warn.classDefReducibility false in
attribute [local instance] Slope.Coordinates.Place.inclusion
variable {d L r : ℕ} {C : Cut}
    {B : Type} [Field B] [Fintype B] [CharP B 2]

private theorem at_field {E U : Type} [Field E] [Field U] [Fintype U] [Algebra B U]
    [Algebra (Laurent B) E] [IsGalois (Laurent B) E] [CharP E 2] [Algebra Presentation.k E]
    (hb : Fintype.card B = 2^(d+1)) (hU : Fintype.card U = 2^((d+1)*2^r))
    (hl : 0 < L) (hr : L < 2^r)
    (i : Laurent U →ₐ[Laurent B] E)
    (v : ground B (alphabet d C L r) ((d+1)*2^r) →+* E)
    (hv : algebraMap (Laurent B) E (s B) * v (pole B (alphabet d C L r) ((d+1)*2^r)) = 1) :
    ∃ π : ∀ m, Gal(E/Laurent B) →* Space E d C m r, Coherent d C L r π ∧
      ∀ m, 0 < m → m ≤ L → ∀ g, (Tensor.Φ _ E)^[(d+1)*2^m] (π m g) = π m g := by
  let x := alphabet d C L r
  let N := (d+1)*2^r
  let : CharP (D d C L (2^r)) 2 := High.Cycling.char d C _ hl
  let : CharP (Laurent B) 2 := charP_of_injective_ringHom (algebraMap B (Laurent B)).injective 2
  have hN : 0 < N := by unfold N; positivity
  have hx : ∀ j, x (j+N) = x j := period (unit_pow d C hl hr)
  obtain ⟨u,hu⟩ := cycle_dual d C hl hr
  let y : ground B x N := coord (rational B) (coeffs B) hN hx (u 0)
  have g := orb_weight (letters d C L (2^r)) (2^r)
  have hy : y^(2^(d+1)) + y = pole B x N :=
    seed_root (coeffs B) hN hx (Coordinates.parameter B) g hu (Nat.succ_pos d)
  have hy' : algebraMap (Laurent B) E (s B) * ((v y)^(2^(d+1)) + v y) = 1 := by
    rw [← map_pow,← map_add,hy]
    exact hv
  have hs (σ : Gal(E/Laurent B)) : σ (v (pole B x N)) = v (pole B x N) := by
    have h : v (pole B x N) = (algebraMap (Laurent B) E (s B))⁻¹ :=
      (inv_eq_of_mul_eq_one_right hv).symm
    rw [h,map_inv₀,σ.commutes]
  obtain ⟨n,hn⟩ := exponents i hb hU (by omega)
  let H : Subgroup Gal(E/Laurent B) := ⊤
  let z (σ : H) := n σ.val
  obtain ⟨π,hπ,hzero,_⟩ := systems H (coeffs B) hl hr v (Coordinates.parameter B) hs
    z hn.one (fun σ γ => hn.add _ _) (fun σ γ => hn.conj _ _) (fun σ => hn.act _)
  have hspan (m : ℕ) (hm : 0 < m) (hmL : m ≤ L) : Submodule.span E (Set.range (π m)) = ⊤ := by
    have hlin := read_family hl hr hu v H z π hπ m hm hmL
    apply hlin.span _ ((algebraMap (Laurent B) E).comp (const B)) hb
    · intro t
      obtain ⟨τ,ht,hy⟩ := translations i hn hb (Nat.succ_pos _) hy' t
      exact ⟨⟨τ,trivial⟩,ht,hy⟩
    obtain ⟨σ,hσ⟩ := hn.step
    exact ⟨⟨σ,trivial⟩,hσ⟩
  have hc := coherent hπ hr (a:=pole B x N) rfl (fun σ => (hs σ.val).symm) hzero hspan
  let p : Gal(E/Laurent B) →* H := (Subgroup.topEquiv).symm.toMonoidHom
  refine ⟨_,hc.reindex p (Subgroup.topEquiv.symm.surjective),?_⟩
  intro m hm hmL g
  obtain ⟨φ,hφ,ht⟩ := hc.lower m L hm hmL le_rfl
  change (Tensor.Φ _ E)^[(d+1)*2^m] (π m (p g)) = π m (p g)
  rw [← ht (p g)]
  exact signal_fixed hl hr (Coordinates.parameter B) (hs (p g).val)
    (hπ L hl le_rfl (p g)) hm φ hφ

/-- Every prescribed residue field is allowed. The group is the full
Galois group of one extension, independently of the later coefficient field. -/
theorem local_periodic (B : Type) [Field B] [Fintype B] [CharP B 2]
    (d : ℕ) (C : Cut) (hb : Fintype.card B = 2^(d+1)) (hl : 0 < L) (hr : L < 2^r) :
    let K := Laurent B
    ∃ E : IntermediateField K (AlgebraicClosure K),
      ∃ _fin : FiniteDimensional K E, IsGalois K E ∧ IsPGroup 2 Gal(E/K) ∧
      High.Limited (laurentBase B) (E:=E) C ∧
      ∀ (M : Type) [Field M] [Algebra Presentation.k M] [CharP M 2], (E →+* M) →
        ∃ π : ∀ m, Gal(E/K) →* Space M d C m r, Coherent d C L r π ∧
          ∀ m, 0 < m → m ≤ L → ∀ g, (Tensor.Φ _ M)^[(d+1)*2^m] (π m g) = π m g := by
  intro K
  let U := FiniteField.Extension B 2 (2^r)
  let : Fintype U := Fintype.ofFinite U
  have hU : Fintype.card U = 2^((d+1)*2^r) := by
    rw [← Nat.card_eq_fintype_card,FiniteField.natCard_extension,
      Nat.card_eq_fintype_card,hb,pow_mul]
  let x := alphabet d C L r
  let N := (d+1)*2^r
  let : CharP (D d C L (2^r)) 2 := High.Cycling.char d C _ hl
  have hx : ∀ j, x (j+N) = x j := period (unit_pow d C hl hr)
  have g := orb_weight (letters d C L (2^r)) (2^r)
  have h₀ : (F d C L (2^r) 0).toAddSubgroup = ⊤ := by unfold F letters; rw [Presentation.whole]; rfl
  have he : (F d C L (2^r) (L+1)).toAddSubgroup = ⊥ := by rw [terminal]; rfl
  obtain ⟨E,hf,hg,hp,hlim,⟨i⟩,_,v,hv⟩ := High.bounded_field
    B U (Nat.succ_pos d) r hb hU h₀ he g (equations d C _ _) hx
  let : CharP E 2 := charP_of_injective_ringHom ((algebraMap K E).comp (const B)).injective 2
  let : Algebra Presentation.k E := ZMod.algebra _ _
  obtain ⟨π,hπ,hσ⟩ := at_field hb hU hl hr i v hv
  refine ⟨E,hf,hg,hp,hlim,?_⟩
  intro M _ _ _ j
  refine ⟨_,hπ.extend j,?_⟩
  intro m hm hmL g
  change (Tensor.Φ _ M)^[(d+1)*2^m] (change j _ (π m g)) = change j _ (π m g)
  rw [← change_iterate,hσ m hm hmL g]

end
end UnitDistance.Ihara.High.Wild
