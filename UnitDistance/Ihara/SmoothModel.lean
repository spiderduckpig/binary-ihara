module

public import UnitDistance.Ihara.RationalReduction

@[expose] public section

/-!
# Local models at the five smooth primes

The unramified finite parameters are translated by a residue root.
At infinity use the inverse parameter. The same map of global fields
is used for lattice detection and for approximation.
-/
namespace UnitDistance.Ihara.Residue
open Series Seed LaurentSeries Curve
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1900

variable {A K I : Type} [Field A] [Algebra k A] [Field K] [CharP K 2] [Algebra k K]
  {x : A} {d : ℕ} {p : Polynomial k}

structure Model (h : Transcendental k x) (q : Family I K d p) where
  t : K⸨X⸩
  ht : Transcendental k t
  chart : Chart q t
  π : Seed.rational x
  origin : Origin q (specialize h ht) π

namespace Model
variable (h : Transcendental k x)

def finite [Finite I] [Finite K] (q : Family I K d p) : Model h q where
  t := inc K (shifted q.a)
  ht := shifted_transc _
  chart := fun i => Classical.choice (q.lifts i)
  π := (gen x) ^ (2^d : ℕ) + gen x
  origin := by
    let s := inc K (shifted q.a)
    have hs : Transcendental k s := shifted_transc _
    have hr : Red s q.a := ⟨_,rfl,shifted_at _⟩
    constructor
    · rw [map_add,map_pow,specialize_gen]
      exact shifted_value _ q.card _
    · intro z hz
      exact reduce_rational hs hr (rational_mem h hs (rational_x s) z) hz
    · have hr' : Red (specialize h hs (gen x)) q.a := by rw [specialize_gen]; exact hr
      exact red_fraction _ hr'

def infinity : Model h (split false) where
  t := (param k)⁻¹
  ht := infinity_transc k
  chart := fun i => Classical.choice (by rw [infinity_first]; exact smooth_infinity i)
  π := (gen x)⁻¹
  origin := by
    have hs := transcendental_small (val k) (param_ne k) (param_small k)
    have hr : Red (param k) (split false).a := Red.small.mpr (param_small _)
    constructor
    · rw [map_inv₀,specialize_gen,inv_inv]
    · intro z hz
      exact reduce_rational hs hr
        (rational_mem h (infinity_transc k) (inv_mem (rational_x _)) z) hz
    · have hr' : Red (specialize h (infinity_transc k) (gen x)⁻¹) (split false).a := by
        rw [map_inv₀,specialize_gen,inv_inv]
        exact hr
      exact red_fraction _ hr'

variable {h} {q : Family I K d p} (m : Model h q)
  [CharP A 2] (u : Roots x)

def base := specialize h m.ht

def emb : I → u.baseField →+* K⸨X⸩ := Chart.loc m.chart u h m.ht

def places (i : I) : Place u.baseField := place (m.emb u i)

theorem parameter (i : I) : m.emb u i (rationalIn u.baseField (gen x)) = m.t := by
  rw [emb,Chart.scalar,specialize_gen]

variable [Finite I] [Finite K]

theorem approx : Approx (m.emb u) (rationalIn u.baseField m.π) :=
  Chart.approx m.chart u h m.ht m.origin

theorem onto [Algebra k u.baseField] : Function.Surjective (Place.read (m.places u)) :=
  (m.approx u).onto_parts

theorem criterion (z : Block (Seed.rational x)) :
    (∀ i, val K (m.emb u i (u.encode z)) ≤ 1) ↔
    all (fun b => val K (m.base b) ≤ 1) z :=
  Chart.criterion m.chart u h m.ht m.origin z

end Model

end
end UnitDistance.Ihara.Residue
