module

public import UnitDistance.BinaryTower.FirstCoordinates

@[expose] public section

/-! Realization of each translation over a base where the formal
variable has a simple pole. The homomorphism need only be given
on the finite coordinate field. -/
namespace UnitDistance.BinaryTower.Slope.Coordinates
open PowerSeries Weights IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

variable (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    (e : PowerSeries k →+* K) {R : Type*} [Ring R]
    {W : ℕ → AddSubgroup R} {x : ℕ → R} {N : ℕ} {f : ℕ → R →+ k}

def coord (hN : 0 < N) (hx : ∀ j, x (j+N) = x j) (l : R →+ k) : field F e x N :=
  ⟨e (scalar x l),belongs e hN hx 0 l⟩

def param (x : ℕ → R) (N : ℕ) (hX : e X ∈ (⊥ : IntermediateField F K)) :
    field F e x N :=
  ⟨e X,(show (⊥ : IntermediateField F K) ≤ field F e x N from bot_le) hX⟩

variable {F} [CharP R 2]

theorem coord_power (g : Weights W x) (h : Dual W x N f) (hN : 0 < N)
    (hx : ∀ j, x (j+N) = x j) (i : ℕ) (hi : i < N) :
    coord F e hN hx (f i) = (coord F e hN hx (f 0))^(2^i) := by
  apply Subtype.ext
  change e (scalar x (f i)) = e (scalar x (f 0))^(2^i)
  rw [successors g h hi,map_pow]

theorem coord_root (g : Weights W x) (h : Dual W x N f) (hN : 0 < N)
    (hx : ∀ j, x (j+N) = x j) (hX : e X ∈ (⊥ : IntermediateField F K)) :
    coord F e hN hx (f 0) - (coord F e hN hx (f 0))^(2^N) = param F e x N hX := by
  have hh := first_period g (h.kills 0 hN)
    (fun j hj => by rw [h.letters _ hN,Nat.mod_eq_of_lt hj]) hN hx
  apply Subtype.ext
  change e (scalar x (f 0)) - (e (scalar x (f 0)))^(2^N) = e X
  rw [← map_pow,← map_sub,hh]

variable {O K' M : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Field K'] [Algebra O K'] [IsFractionRing O K']
    [Field M] [Algebra K' M] [Normal K' M] [CharP M 2]

theorem translate {t : O} {P : Ideal O} (hp : P.IsPrime) (ht : t ∈ P) (hu : t ∉ P^2)
    (g : Weights W x) (h : Dual W x N f) (hN : 0 < N)
    (hx : ∀ j, x (j+N) = x j) (hX : e X ∈ (⊥ : IntermediateField F K))
    (v : field F e x N →+* M)
    (hs : algebraMap K' M (algebraMap O K' t) * v (param F e x N hX) = 1)
    {z : M} (hz : z^(2^N) = z) :
    ∃ σ : Gal(M/K'), ∀ i < N, σ (v (coord F e hN hx (f i))) =
      v (coord F e hN hx (f i)) + z^(2^i) := by
  rw [← coord_root e g h hN hx hX,map_sub,map_pow] at hs
  obtain ⟨σ,hσ⟩ := Pole.translations hp ht hu hN hs hz
  refine ⟨σ,fun i hi => ?_⟩
  rw [coord_power e g h hN hx _ hi,map_pow,map_pow,hσ,add_pow_char_pow (p:=2) (n:=i)]

end
end UnitDistance.BinaryTower.Slope.Coordinates
