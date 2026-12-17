module

public import UnitDistance.Ihara.Eight.Signatures
public import UnitDistance.Ihara.Eight.Coordinate.Pullback
public import UnitDistance.Ihara.Eight.Symbols.Interface

@[expose] public section

/-! Assemble the binary readings for any relations with the prescribed
truncations after rotation and deletion of the eighth letter. -/
namespace UnitDistance.Ihara.Eight
open UnitDistance.BinaryTower.Presentation
set_option autoImplicit false

theorem readings_of_relation {R : Set (Free (Fin 8))} (n : ℕ)
    (hrel : Coordinate.Relations R n) : Symbols.Readings R n := by
  letI : CharP (Free (Fin 8)) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Free (Fin 8))).injective 2
  intro i hi
  obtain ⟨l,hR,hd,hl⟩ := Coordinate.pullback_of_relation n hrel (W:=probes i)
    (probes_degree hi) (probes_length hi) (probes_nodup hi) (probes_res hi) (probes_valid hi)
  exact ⟨l,hR,hd,read_slot (fun t => if t < 7 then Three.seq X n t else 0) l hi hl⟩

end UnitDistance.Ihara.Eight
