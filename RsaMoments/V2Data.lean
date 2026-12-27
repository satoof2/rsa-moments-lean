module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Group.List.Basic

public section
namespace RsaMoments.V2Data

-- Moments use J = K - 1. Floors and contacts use K itself.
@[expose] def pairs (starts : List ℕ) : List ℕ :=
  starts.flatMap fun k => [k, k + 1]

@[expose] def scale : ℚ := 1000000000000000000

@[expose] def squareA : List ℕ := [1, 4, 24, 176, 1504, 14560, 156768, 1852512, 23783264, 329070176, 4874845920, 76898357216, 1285734871520, 22695759641440, 421508294003424, 8211642378316768, 167364445511114976, 3560240252651011168, 78878527424904451936, 1816656795391695861216, 43418078418877652081888, 1075147693272697666058016]

@[expose] def squareFloors : List (ℕ × ℚ) := [
  (5, 4449964308523983878329171 / 153199707593494882320000000),
  (6, 65710369074440884305055243849 / 3192244192798166219313600000000),
  (7, 6419112022245968004010165528399 / 473203256814786992510016000000000),
  (8, 452834680293237365594763214499260441 / 49483456069193294290513010640000000000),
  (9, 7614143634736939996600756592692032547 / 1166767806263083991692096250880000000000),
  (10, 280069455160873154414662475607215809 / 113284859681460006006897830400000000000),
  (11, 128537433254294330937397210953013841851 / 82218665468813473590390848448000000000000)]

@[expose] def honeyA : List ℕ := [1, 3, 12, 60, 360, 2472, 18912, 158544, 1437552, 13969680, 144533376, 1584022800, 18314804832, 222651689904, 2837730813264, 37820533962096, 525902538421632, 7614003311242176, 114562881881103072, 1788392017006200000, 28919894073544651008, 483757677458629477872, 8359623688347830509104, 149055118134018605944896, 2739179607322878478939680, 51826780365813127829803008]

@[expose] def honeyFloors : List (ℕ × ℚ) := [
  (8, 207678925803599281411246855797919502028661 / 11135207464111795059863790165499576320000000),
  (9, 87254027138547897619222637076520462716973 / 9825183056569230935173932498970214400000000),
  (10, 257625224182655063013557390126339499710973297733 / 46258648189019830398072111331020683555635200000000),
  (11, 6392555771145675979823109996015066146795474990103617537 / 1988831367817225662582200894374730582999584210944000000000),
  (12, 117873451662311810592379896225885907401795758924040003439249 / 60435613189545944821716629677812125590899865210060800000000000),
  (13, 66047547266385123401 / 95876952323105394524160),
  (15, 661067033269838082479 / 3231408393112070704332800),
  (16, 3395450148201390386581 / 30673134356493483638784000),
  (17, 11722929208852319690579 / 213668636605777736368128000)]

namespace square22

@[expose] def A : List ℕ := squareA
@[expose] def floors := squareFloors

theorem indices : A.length = 22 ∧ A[0]? = some 1 ∧
    floors.map Prod.fst = [5, 6, 7, 8, 9, 10, 11] := by decide

theorem mass_nonneg : ∀ x ∈ floors, 0 ≤ x.2 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem mass_sum : (floors.map Prod.snd).sum ≤ 1 := by decide +kernel

@[expose] def lowerStarts : List ℕ := [1, 3, 6, 9, 12, 17, 22, 28, 36, 45, 57]
@[expose] def lowerRoots : List ℕ := [1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 17, 18, 22, 23, 28, 29, 36, 37, 45, 46, 57, 58]
@[expose] def lower : ℚ := 1725718429013002643765027764079099375253856747223494057 / 4739398672558582085118196892125069600590030336000000000
@[expose] def lowerDigits : ℕ := 364121811276401252

theorem lower_pairs : lowerRoots = pairs lowerStarts ∧
    lowerRoots.length = 22 ∧ lowerRoots.Pairwise (· < ·) ∧
    (∀ k ∈ lowerRoots, 0 < k) := by decide +kernel

@[expose] def upperStarts : List ℕ := [2, 4, 7, 11, 15, 20, 26, 34, 43, 55]
@[expose] def upperRoots : List ℕ := [1, 2, 3, 4, 5, 7, 8, 11, 12, 15, 16, 20, 21, 26, 27, 34, 35, 43, 44, 55, 56]
@[expose] def upper : ℚ := 43227999813095172773292113435062353480537555530306707 / 118709819779369304039994427604363462261145600000000000
@[expose] def upperDigits : ℕ := 364148474771821777

theorem upper_pairs : upperRoots = 1 :: pairs upperStarts ∧
    upperRoots.length = 21 ∧ upperRoots.Pairwise (· < ·) ∧
    (∀ k ∈ upperRoots, 0 < k) := by decide +kernel

theorem rounding :
    (lowerDigits : ℚ) ≤ lower * scale ∧ lower * scale < (lowerDigits : ℚ) + 1 ∧
    (upperDigits : ℚ) - 1 < upper * scale ∧ upper * scale ≤ (upperDigits : ℚ) := by
  decide +kernel

theorem width : upper - lower < 267 / 10^7 ∧
    ((upperDigits : ℚ) - lowerDigits) / scale < 267 / 10^7 := by decide +kernel

end square22

namespace honey25

@[expose] def A : List ℕ := honeyA.take 25
@[expose] def floors := honeyFloors

theorem indices : A.length = 25 ∧ A[0]? = some 1 ∧
    floors.map Prod.fst = [8, 9, 10, 11, 12, 13, 15, 16, 17] := by decide

theorem mass_nonneg : ∀ x ∈ floors, 0 ≤ x.2 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem mass_sum : (floors.map Prod.snd).sum ≤ 1 := by decide +kernel

@[expose] def lowerStarts : List ℕ := [1, 3, 5, 7, 10, 13, 17, 21, 26, 32, 39, 49]
@[expose] def lowerRoots : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 17, 18, 21, 22, 26, 27, 32, 33, 39, 40, 49, 50]
@[expose] def lower : ℚ := 1906865936262023092521284807881722152203937946780801554859188293845506850843007 / 5029459042373601711071264627325707824660691381379705699332772719493120000000000
@[expose] def lowerDigits : ℕ := 379139370695043424

theorem lower_pairs : lowerRoots = pairs lowerStarts ∧
    lowerRoots.length = 24 ∧ lowerRoots.Pairwise (· < ·) ∧
    (∀ k ∈ lowerRoots, 0 < k) := by decide +kernel

@[expose] def upperStarts : List ℕ := [2, 4, 6, 8, 11, 14, 18, 23, 28, 34, 41, 51]
@[expose] def upperRoots : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 18, 19, 23, 24, 28, 29, 34, 35, 41, 42, 51, 52]
@[expose] def upper : ℚ := 94674676477988929413060107152787065657015053859918906822789288157 / 249709355812789586405734577887069483141369643807768208998400000000
@[expose] def upperDigits : ℕ := 379139484661390858

theorem upper_pairs : upperRoots = 1 :: pairs upperStarts ∧
    upperRoots.length = 25 ∧ upperRoots.Pairwise (· < ·) ∧
    (∀ k ∈ upperRoots, 0 < k) := by decide +kernel

theorem rounding :
    (lowerDigits : ℚ) ≤ lower * scale ∧ lower * scale < (lowerDigits : ℚ) + 1 ∧
    (upperDigits : ℚ) - 1 < upper * scale ∧ upper * scale ≤ (upperDigits : ℚ) := by
  decide +kernel

end honey25

namespace honey26

@[expose] def A : List ℕ := honeyA
@[expose] def floors := honeyFloors

theorem indices : A.length = 26 ∧ A[0]? = some 1 ∧
    floors.map Prod.fst = [8, 9, 10, 11, 12, 13, 15, 16, 17] := by decide

theorem mass_nonneg : ∀ x ∈ floors, 0 ≤ x.2 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem mass_sum : (floors.map Prod.snd).sum ≤ 1 := by decide +kernel

@[expose] def lowerStarts : List ℕ := [1, 3, 5, 7, 10, 13, 16, 20, 24, 30, 36, 43, 53]
@[expose] def lowerRoots : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 17, 20, 21, 24, 25, 30, 31, 36, 37, 43, 44, 53, 54]
@[expose] def lower : ℚ := 15399852033034672333170257532371762813722075582004985506480873035655431635272207 / 40617912445672832403033526054598831331333144907731822331730778390528000000000000
@[expose] def lowerDigits : ℕ := 379139426567828750

theorem lower_pairs : lowerRoots = pairs lowerStarts ∧
    lowerRoots.length = 26 ∧ lowerRoots.Pairwise (· < ·) ∧
    (∀ k ∈ lowerRoots, 0 < k) := by decide +kernel

@[expose] def upperStarts : List ℕ := [2, 4, 6, 8, 11, 14, 18, 23, 28, 34, 41, 51]
@[expose] def upperRoots : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 18, 19, 23, 24, 28, 29, 34, 35, 41, 42, 51, 52]
@[expose] def upper : ℚ := 94674676477988929413060107152787065657015053859918906822789288157 / 249709355812789586405734577887069483141369643807768208998400000000
@[expose] def upperDigits : ℕ := 379139484661390858

theorem upper_pairs : upperRoots = 1 :: pairs upperStarts ∧
    upperRoots.length = 25 ∧ upperRoots.Pairwise (· < ·) ∧
    (∀ k ∈ upperRoots, 0 < k) := by decide +kernel

theorem rounding :
    (lowerDigits : ℚ) ≤ lower * scale ∧ lower * scale < (lowerDigits : ℚ) + 1 ∧
    (upperDigits : ℚ) - 1 < upper * scale ∧ upper * scale ≤ (upperDigits : ℚ) := by
  decide +kernel

theorem width : upper - lower < 581 / 10^10 ∧
    ((upperDigits : ℚ) - lowerDigits) / scale < 581 / 10^10 := by decide +kernel

end honey26

theorem honey_prefix : honey25.A = honey26.A.take 25 := rfl
theorem honey_floors : honey25.floors = honey26.floors := rfl
theorem honey_upper : honey25.upper = honey26.upper := rfl
theorem honey_upper_digits : honey25.upperDigits = honey26.upperDigits := rfl
theorem honey_upper_roots : honey25.upperRoots = honey26.upperRoots := rfl

end RsaMoments.V2Data
