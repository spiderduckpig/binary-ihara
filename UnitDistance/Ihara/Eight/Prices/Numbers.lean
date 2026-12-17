module

public import UnitDistance.Ihara.Eight.Prices.Delay

@[expose] public section

/-! Exact rational evaluation of the recurring prices. Omitting the first
discount at the three anchors or the terminal companion gives the opposite sign. -/

namespace UnitDistance.Ihara.Eight.Prices
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem R_eq : R =
    5811931011254589728284002019218727617127802597685728192209666479717361462381801046192137366310843299338826712111875032981539660891705067887664149177662419594560253477323130825172997948179516394755379056954164710106319966672 /
    138324258599045843801837866938901648051454523545767045444246128978439132029500234340584257265884029669422466534196471682601506977081747481491548274734022646894923918973890996221287629241529324934019446866590182825168963115625 := by decide +kernel

theorem R_interval :
    42016715434 / 10^12 < R ∧ R < 42016715435 / 10^12 := by
  rw [R_eq]
  decide +kernel

theorem score : 1 - 3*t + 7*R =
    -88391525473020199593788675273754062594623778445432251784341519390948474520423885702337554693866223056113509954675776724425840931431107394565972252076630702907709882494877108905316134363158482772150317959624893690561421 /
    138324258599045843801837866938901648051454523545767045444246128978439132029500234340584257265884029669422466534196471682601506977081747481491548274734022646894923918973890996221287629241529324934019446866590182825168963115625 := by
  rw [R_eq]
  decide +kernel

theorem interval :
    -6391 / 10^10 < 1 - 3*t + 7*R ∧ 1 - 3*t + 7*R < -6390 / 10^10 := by
  rw [score]
  decide +kernel

theorem sign : 1 - 3*t + 7*R < 0 := interval.2.trans (by decide +kernel)

/-- Exact increase from replacing the three anchor factors by one in every period. -/
def anchorLoss (x : ℚ) : ℚ :=
  (x^11+x^13+x^13)*(1-cstar x)/(1-x^10)

theorem without_anchors : 24/10^6 < 1 - 3*t + 7*(R + anchorLoss t) := by
  rw [R_eq]
  decide +kernel

theorem price_eq (x : ℚ) : price x = initialPrice x +
    (x^11*V x 3 + x^13*(V x 1 + V x 9))/(1-x^10) := by
  simp only [price, periodPrice, mul_add, add_assoc]

/-- Total weight of terminal companions, one in the initial block
and one at the end of each recurring group. -/
def terminalWeight (x : ℚ) : ℚ :=
  x^13 + (x^15+x^15+x^23)/(1-x^10)

def oneLetter (x : ℚ) (k : ℕ) : ℚ := if k = 0 then x/h x else u x k

def oneLetterV (x : ℚ) (g : ℕ) : ℚ :=
  cstar x + ∑ a ∈ Finset.range g, x^(a+2)*oneLetter x (g-1-a)

def oneLetterPrice (x : ℚ) : ℚ :=
  (∑ j ∈ Finset.range 10, x^(j+4)*oneLetter x (9-j)) +
    (x^11*oneLetterV x 3 + x^13*(oneLetterV x 1 + oneLetterV x 9))/(1-x^10)

theorem oneLetter_eq : oneLetterPrice t = R + terminalWeight t * terminalGain t := by
  rw [R_eq]
  decide +kernel

theorem without_terminal_pair : 11/10^6 < 1 - 3*t + 7*oneLetterPrice t := by
  rw [oneLetter_eq, R_eq]
  decide +kernel

theorem genus_ratio : (10:ℚ)/(7*(4-19/8191)) = 16382/45843 := by decide +kernel

theorem cut_ratio :
    (10:ℚ)/(7*(1+(Eight.cut.a:ℚ)/Eight.cut.b)) = 16382/45843 := by decide +kernel

end UnitDistance.Ihara.Eight.Prices
