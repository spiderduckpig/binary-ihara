module

public import UnitDistance.BinaryTower.LocalGalois
public import UnitDistance.BinaryTower.TransportResidue

@[expose] public section

/-! Periodic local realization over any binary residue field.
The argument of PeriodConstants, PlacePower and LocalGalois uses
the residue degree only for the initial action on constants. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


open Slope Slope.Coordinates Slope.Coordinates.Place
open IntermediateField
set_option maxHeartbeats 2400000

section
variable {F M B : Type} [Field F] [Field M] [Algebra F M]
    [Field B] [Fintype B]

theorem fixed_roots {d : ℕ} (i : B →+* F) (hB : Fintype.card B = 2^d)
    (σ : M ≃ₐ[F] M) : fixesRoots σ d := by
  intro z hz
  obtain ⟨b,rfl⟩ := field_range ((algebraMap F M).comp i) (show z ^ Fintype.card B = z by
    rw [hB]; exact hz)
  exact σ.commutes (i b)

theorem period_constants [CharP M 2] {d : ℕ} (σ : M ≃ₐ[F] M) (h : fixesRoots σ d) (r : ℕ) :
    fixesRoots (σ^(2^r)) (d*2^r) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ,← mul_assoc,pow_mul]
    exact twice_constants _ ih

end

section

variable {F : Type} [Field F]
    (K : Type) [Field K] [Algebra F K]
    {M : Type} [Field M] [CharP M 2] [Algebra F M] [Algebra K M] [IsScalarTower F K M]
    {C : Type} [Field C] (i : C →+* M)
variable [CharP K 2] [CharP F 2] {U : Type} [Field U] [Algebra F U] [CharP U 2]
    (e : PowerSeries k →+* U) {R : Type} [Ring R] [CharP R 2] [Fintype C]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ}

theorem base_power {d : ℕ} (hd : 0 < d) (r : ℕ) (v : field F e x (d*2^r) →ₐ[F] M)
    (hC : Fintype.card C = 2^(d*2^r))
    (hX : e PowerSeries.X ∈ (⊥ : IntermediateField F U))
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x)
    (hx : ∀ j, x (j+d*2^r) = x j)
    (hc : ∀ σ : Gal((normalClosure K (composite K i v) M)/K), fixesRoots σ d) :
    IsPGroup 2 Gal((normalClosure K (composite K i v) M)/K) := by
  let P := composite K i v
  let E := normalClosure K P M
  let : CharP E 2 := charP_of_injective_ringHom (algebraMap K E).injective 2
  refine isPGroup_iff_pow_pow_eq_one.mpr (fun σ => ⟨r+(L+1),?_⟩)
  rw [pow_add,pow_mul]
  have hq := period_constants σ (hc σ) r
  apply closure_ext
  intro w
  apply composite_ext K i v w
  · intro a
    apply fixesRoots.power _ hq
    rw [← map_pow w]
    congr 1
    apply Subtype.ext
    change (i a)^(2^(d*2^r)) = i a
    rw [← map_pow,← hC,FiniteField.pow_card]
  · intro a
    let u : field F e x (d*2^r) →ₐ[F] E := (w.restrictScalars F).comp (values K i v)
    have he := fix_field ((σ^(2^r)).restrictScalars F) e (N:=d*2^r) hq
      hX h₀ hl (by positivity) g hx u a
    rw [← AlgEquiv.restrictScalarsHom_apply,← map_pow] at he
    exact he

end

section

variable {F U : Type} [Field F] [Field U] [Algebra F U] [CharP F 2] [CharP U 2]
    (K : Type) [Field K] [Algebra F K] [CharP K 2]
    {M : Type} [Field M] [Algebra F M] [Algebra K M] [IsScalarTower F K M]
    [CharP M 2] [Normal K M] [IsAlgClosed M]
    {C B : Type} [Field C] [Field B] [Fintype C] [Fintype B]
    (i : C →+* M) (j : B →+* K) (e : PowerSeries k →+* U)
    {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ}

include j in
theorem realization {n : ℕ} (hn' : 0 < n) (r : ℕ)
    (hB : Fintype.card B = 2^n) (hC : Fintype.card C = 2^(n*2^r))
    (hX : e PowerSeries.X ∈ (⊥ : IntermediateField F U))
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x)
    (hx : ∀ d, x (d+n*2^r) = x d)
    (a : field F e x (n*2^r)) (t : K)
    (hp : ∃ y : F, algebraMap F (field F e x (n*2^r)) y = a ∧ t * algebraMap F K y = 1) :
    ∃ E : IntermediateField K M, FiniteDimensional K E ∧ IsGalois K E ∧ IsPGroup 2 Gal(E/K) ∧
      (∀ c, i c ∈ E) ∧ Generated K E a t (n*2^r) ∧
      ∃ w : field F e x (n*2^r) →+* E, algebraMap K E t * w a = 1 := by
  let N := n*2^r
  have hn : 0 < N := by unfold N; positivity
  let D := field F e x N
  have hh : e PowerSeries.X ∈ separableClosure F U :=
    (show (⊥ : IntermediateField F U) ≤ _ from bot_le) hX
  let : FiniteDimensional F D := finite_field e hh h₀ hl hn g hx
  let : Algebra.IsSeparable F D := field_separable e hh h₀ hl hn g hx
  let v : D →ₐ[F] M := IsAlgClosed.lift (R:=F)
  have hv : algebraMap K M t * v a = 1 := by
    obtain ⟨y,hy,ht⟩ := hp
    rw [← hy,v.commutes,IsScalarTower.algebraMap_apply F K M,← map_mul,ht,map_one]
  let P := composite K i v
  let E := normalClosure K P M
  obtain ⟨hf,hsep⟩ := finite_sep K i v hn hC
  let : Algebra.IsSeparable K E := normal_separable
  let w : D →+* E := v.toRingHom.codRestrict E.toSubring
    (fun z => contains_closure K i v (contains_values K i v z))
  exact ⟨E,inferInstance,⟨⟩,base_power K i e hn' r v hC hX h₀ hl g hx (fixed_roots j hB),
    fun c => contains_closure K i v (contains_constants K i v c),
    generated K i v hC hv,w,Subtype.ext hv⟩

end

section

variable {F U : Type} [Field F] [Field U] [Algebra F U] [CharP F 2] [CharP U 2]
    (K : Type) [Field K] [CharP K 2]
    {M : Type} [Field M] [Algebra K M]
    [CharP M 2] [Normal K M] [IsAlgClosed M]
    {C B : Type} [Field C] [Field B] [Fintype C] [Fintype B]
    (i : C →+* M) (j : B →+* K) (e : PowerSeries k →+* U)
    {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ}

include j in
theorem realization_at (q : F →+* K) {n : ℕ} (hn' : 0 < n) (r : ℕ)
    (hB : Fintype.card B = 2^n) (hC : Fintype.card C = 2^(n*2^r))
    (hX : e PowerSeries.X ∈ (⊥ : IntermediateField F U))
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x)
    (hx : ∀ d, x (d+n*2^r) = x d)
    (a : field F e x (n*2^r)) (t : K)
    (hp : ∃ y : F, algebraMap F (field F e x (n*2^r)) y = a ∧ t * q y = 1) :
    ∃ E : IntermediateField K M, FiniteDimensional K E ∧ IsGalois K E ∧ IsPGroup 2 Gal(E/K) ∧
      (∀ c, i c ∈ E) ∧ Generated K E a t (n*2^r) ∧
      ∃ w : field F e x (n*2^r) →+* E, algebraMap K E t * w a = 1 := by
  letI : Algebra F K := q.toAlgebra
  letI : Algebra F M := ((algebraMap K M).comp q).toAlgebra
  let : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Transport.realization K i j e hn' r hB hC hX h₀ hl g hx a t hp

end

variable (B C : Type) [Field B] [Field C] [Algebra B C] [Fintype B] [Fintype C]
attribute [local instance] Slope.Coordinates.Place.inclusion
variable [CharP B 2] {R : Type} [Ring R] [CharP R 2] [Finite R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {L : ℕ}

theorem local_field {h : ℕ} (hh : 0 < h) (r : ℕ) (hB : Fintype.card B = 2^h) (hC : Fintype.card C = 2^(h*2^r))
    (h₀ : W 0 = ⊤) (hl : W (L+1) = ⊥) (g : Weights W x)
    (hx : ∀ d, x (d+h*2^r) = x d) :
    let K := Laurent B
    let N := h*2^r
    ∃ E : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K E ∧ IsGalois K E ∧ IsPGroup 2 Gal(E/K) ∧
      Nonempty (Laurent C →ₐ[K] E) ∧ Generated K E (pole B x N) (s B) N ∧
      ∃ w : ground B x N →+* E, algebraMap K E (s B) * w (pole B x N) = 1 := by
  intro K N
  let M := AlgebraicClosure K
  let F := rational B
  let : CharP F 2 := charP_of_injective_ringHom (algebraMap B F).injective 2
  let : CharP K 2 := charP_of_injective_ringHom (algebraMap B K).injective 2
  let : CharP M 2 := charP_of_injective_ringHom (algebraMap K M).injective 2
  let : FiniteDimensional K (Laurent C) := finite B C
  obtain ⟨i⟩ := closed_lift (F:=K) (M:=M) (D:=Laurent C)
  obtain ⟨q,hq⟩ := reciprocal B
  have he : algebraMap F (ground B x N) (generator B) = pole B x N := by
    apply Subtype.ext
    exact (coeffs_X B).symm
  have ht : s B * q (generator B) = 1 := by
    rw [hq,mul_inv_cancel₀ (s_nonzero B)]
  obtain ⟨E,hf,ha,hp,hs,hg,hw⟩ := Transport.realization_at K (i.toRingHom.comp (const C)) (const B)
    (coeffs B) q hh r hB hC (Coordinates.parameter B) h₀ hl g hx (pole B x N) (s B) ⟨_,he,ht⟩
  exact ⟨E,hf,ha,hp,extend_constants B C i E hs,hg,hw⟩

end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
