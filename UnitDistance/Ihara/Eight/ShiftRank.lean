module

public import UnitDistance.Ihara.Eight.Shift
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-!
# Comparing folded rows with finite families of shifts

At each step the specialization sees the folded rows and kills an
injective copy of the preceding space. Both assertions descend modulo
each filtration step. Only the finite row spaces need finite dimension,
and the specialization is allowed to depend on the number of shifts.
-/
namespace UnitDistance.Ihara.Eight
open Three (Flag)
open Ranks Module
noncomputable section
set_option autoImplicit false

variable {K B ι κ : Type} [Field K] [Ring B] [Algebra K B]
    {F : Flag K B} {R : Submodule K (κ → B)} {V : ℕ → Submodule K (ι → B)}
    {s L : ℕ} {t : ℚ}

section Linear

variable {A D : Type} [AddCommGroup A] [Module K A] [AddCommGroup D] [Module K D]

theorem sub_id_comap (P : Submodule K A) (u : Module.End K A)
    (hu : ∀ b, u b - b ∈ P ↔ b ∈ P) : P.comap (u - LinearMap.id) = P := by
  ext b
  rw [Submodule.mem_comap,LinearMap.sub_apply,LinearMap.id_apply]
  exact hu b

/-- Reflection of membership is precisely the injectivity needed after reduction. -/
theorem sub_id_injective (P : Submodule K A) (u : Module.End K A)
    (hu : ∀ b, u b - b ∈ P ↔ b ∈ P) :
    Function.Injective (P.mapQ P (u - LinearMap.id) (sub_id_comap P u hu).ge) := by
  rw [← LinearMap.ker_eq_bot,Submodule.ker_mapQ,sub_id_comap P u hu,Submodule.mkQ_map_self]

/-- Count a subspace of the image together with an injection into the kernel. -/
private theorem rank_step (X Y : Submodule K A) [FiniteDimensional K Y]
    (Z : Submodule K D) (d : Module.End K A) (f : A →ₗ[K] D)
    (hd : Function.Injective d) (hz : Z ≤ Y.map f)
    (hy : ∀ x ∈ X, d x ∈ Y) (hk : ∀ x ∈ X, f (d x) = 0) :
    finrank K Z + finrank K X ≤ finrank K Y := by
  let g : X →ₗ[K] Y := (d.domRestrict X).codRestrict Y (fun x => hy _ x.property)
  let e : X →ₗ[K] LinearMap.ker (f.domRestrict Y) :=
    g.codRestrict _ (fun x => hk _ x.property)
  have he : Function.Injective e := by
    intro x y h
    exact Subtype.ext (hd (congrArg (fun z : LinearMap.ker (f.domRestrict Y) => z.val.val) h))
  have hr := (f.domRestrict Y).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hr
  exact (Nat.add_le_add (Submodule.finrank_mono hz)
    (LinearMap.finrank_le_finrank_of_injective he)).trans_eq hr

end Linear

/-- A single rank increase, measured in the quotient at level n. -/
theorem shift_seen_step {X Y : Submodule K (ι → B)} [FiniteDimensional K Y]
    (u : Module.End K (ι → B)) (ℓ : (ι → B) →ₗ[K] (κ → B)) (n : ℕ)
    (hu : ∀ b, u b - b ∈ W F n ↔ b ∈ W F n)
    (hℓ : ∀ b ∈ W F n, ℓ b ∈ W F n)
    (hR : R ≤ Y.map ℓ) (hy : ∀ b ∈ X, u b - b ∈ Y)
    (hk : ∀ b ∈ X, ℓ (u b - b) = 0) :
    seen F R n + seen F X n ≤ seen F Y n := by
  let P := W (ι:=ι) F n
  let Q := W (ι:=κ) F n
  let f := P.mapQ Q ℓ (fun b hb => hℓ b hb)
  unfold seen
  rw [← Nat.cast_add,Nat.cast_le]
  refine rank_step (X.map P.mkQ) (Y.map P.mkQ) (R.map Q.mkQ) _ f
    (sub_id_injective P u hu) ?_ ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨b,hb,rfl⟩ := hR hz
    exact ⟨P.mkQ b,⟨b,hb,rfl⟩,rfl⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact ⟨u b - b,hy b hb,rfl⟩
  · rintro _ ⟨b,hb,rfl⟩
    change Q.mkQ (ℓ (u b - b)) = 0
    rw [hk b hb,map_zero]

theorem shift_seen [∀ j, FiniteDimensional K (V j)]
    (u : Module.End K (ι → B)) (ℓ : (ι → B) →ₗ[K] (κ → B))
    (hu : ∀ n b, u b - b ∈ W F n ↔ b ∈ W F n)
    (hℓ : ∀ n, ∀ b ∈ W F n, ℓ b ∈ W F n)
    (hR : R ≤ (V 1).map ℓ)
    (h₁ : ∀ p < s, V 1 ≤ V (p+1))
    (h₂ : ∀ p < s, ∀ b ∈ V p, u b - b ∈ V (p+1))
    (h₃ : ∀ p < s, ∀ b ∈ V p, ℓ (u b - b) = 0) (n : ℕ) :
    (s : ℚ) * seen F R n ≤ seen F (V s) n := by
  induction s with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    unfold seen
    positivity
  | succ p ih =>
    have hp := ih (fun j hj => h₁ j (Nat.lt_succ_of_lt hj))
      (fun j hj => h₂ j (Nat.lt_succ_of_lt hj)) (fun j hj => h₃ j (Nat.lt_succ_of_lt hj))
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    have hpp := Nat.lt_succ_self p
    exact (add_le_add le_rfl hp).trans (shift_seen_step u ℓ n (hu n) (hℓ n)
      (hR.trans (Submodule.map_mono (h₁ p hpp))) (h₂ p hpp) (h₃ p hpp))

theorem shift_cost [∀ j, FiniteDimensional K (V j)] (ht : 0 < t) (ht' : t < 1)
    (u : Module.End K (ι → B)) (ℓ : (ι → B) →ₗ[K] (κ → B))
    (hu : ∀ n b, u b - b ∈ W F n ↔ b ∈ W F n)
    (hℓ : ∀ n, ∀ b ∈ W F n, ℓ b ∈ W F n)
    (hR : R ≤ (V 1).map ℓ)
    (h₁ : ∀ p < s, V 1 ≤ V (p+1))
    (h₂ : ∀ p < s, ∀ b ∈ V p, u b - b ∈ V (p+1))
    (h₃ : ∀ p < s, ∀ b ∈ V p, ℓ (u b - b) = 0) :
    (s : ℚ) * cost F R t L ≤ cost F (V s) t L := by
  unfold cost
  rw [← _root_.Ihara.mass_scale]
  exact _root_.Ihara.mass_mono ht ht' L (shift_seen u ℓ hu hℓ hR h₁ h₂ h₃)

/-- The clock shift has no nonzero fixed point at any filtration level. -/
theorem U_sub_injective (hf : Filtered F) (r : ℕ) (x : Fin 8 → B) (n : ℕ) :
    Function.Injective ((W (ι:=ℕ) F n).mapQ (W F n)
      ((U r x).restrictScalars K - LinearMap.id)
      (sub_id_comap _ ((U r x).restrictScalars K) (fun _ => U_sub_mem hf r x)).ge) :=
  sub_id_injective _ ((U r x).restrictScalars K) (fun _ => U_sub_mem hf r x)

theorem U_shift_cost {V : ℕ → Submodule K (ℕ → B)} [∀ j, FiniteDimensional K (V j)]
    (hf : Filtered F) (ht : 0 < t) (ht' : t < 1)
    (r : ℕ) (x : Fin 8 → B) (ℓ : (ℕ → B) →ₗ[B] (κ → B))
    (hℓ : ∀ n, ∀ b ∈ W F n, ℓ b ∈ W F n)
    (hR : R ≤ (V 1).map (ℓ.restrictScalars K))
    (h₁ : ∀ p < s, V 1 ≤ V (p+1))
    (h₂ : ∀ p < s, ∀ b ∈ V p, U r x b - b ∈ V (p+1))
    (h₃ : ∀ p < s, ∀ b ∈ V p, ℓ (U r x b - b) = 0) :
    (s : ℚ) * cost F R t L ≤ cost F (V s) t L :=
  shift_cost ht ht' ((U r x).restrictScalars K) (ℓ.restrictScalars K)
    (fun _ _ => U_sub_mem hf r x) hℓ hR h₁ h₂ h₃

/-- Monotonicity needs finiteness of the larger row space only. -/
theorem cost_le_of_le {X Y : Submodule K (ι → B)} [FiniteDimensional K Y]
    (ht : 0 < t) (ht' : t < 1) (h : X ≤ Y) : cost F X t L ≤ cost F Y t L :=
  _root_.Ihara.mass_mono ht ht' L fun _ =>
    Nat.cast_le.mpr (Submodule.finrank_mono (Submodule.map_mono h))

/-- Arbitrarily many complete residue periods absorb the fixed initial cost. -/
theorem cycle_cost_le {A C : ℚ} {P : ℕ → ℚ} {M : ℕ}
    (h : ∀ s : ℕ, (s : ℚ)*A ≤ P (M+7*s))
    (hi : ∀ i, M ≤ i → P (i+1) - P i ≤ C) : A ≤ 7*C := by
  have bound (n : ℕ) : P (M+n) ≤ P M + (n : ℚ)*C := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc,Nat.cast_succ]
      linarith only [ih,hi (M+n) (Nat.le_add_right _ _)]
  by_contra! hlt
  obtain ⟨s,hs⟩ := exists_lt_nsmul (sub_pos.mpr hlt) (P M)
  rw [nsmul_eq_mul] at hs
  have hb := (h s).trans (bound (7*s))
  rw [Nat.cast_mul,Nat.cast_ofNat] at hb
  linarith only [hs,hb]

end
end UnitDistance.Ihara.Eight
