import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Hom.Basic

/-!
# Hardin's order-27 recurrence for OEIS A200662

Source: https://oeis.org/A200662 (R. H. Hardin, 20 November 2011).

A state records the last three letters in chronological order. We count
extensions of an arbitrary history, including histories that cannot arise
from an empty prefix. The finite certificate is checked one step at a time.
-/

namespace N1P5

/-- A ternary letter, ordered as 0, 1, 2. -/
abbrev Digit := Fin 3

/-- A vector of integer values indexed by the previous three letters. -/
abbrev Values := Digit → Digit → Digit → ℤ

/-- Indicator for a word obeying the lower bound at every position.
The three arguments before the word give its preceding letters, oldest
first. Missing letters at the beginning of a full word are zero. -/
def indicator : (n : ℕ) → Digit → Digit → Digit → (Fin n → Digit) → ℤ
  | 0, _, _, _, _ => 1
  | n + 1, x, y, z, w =>
    if (x.val + y.val + z.val) % 3 ≤ (w 0).val then
      indicator n y z (w 0) (fun i => w i.succ)
    else 0

/-- Number of admissible length-n continuations of each possible history. -/
def extensions (n : ℕ) : Values :=
  fun x y z => ∑ w : Fin n → Digit, indicator n x y z w

/-- A200662 counts length-n ternary words whose letters are at least the
sum of the preceding (up to) three letters modulo 3. Include the empty word. -/
def a (n : ℕ) : ℤ := extensions n 0 0 0

/-- Contribution of one possible next digit to a continuation count. -/
def next (v : Values) (x y z d : Digit) : ℤ :=
  if (x.val + y.val + z.val) % 3 ≤ d.val then v y z d else 0

/-- Add the counts for exactly those next letters permitted by the rule. -/
def transfer : Values →+ Values where
  toFun v x y z := next v x y z 0 + next v x y z 1 + next v x y z 2
  map_zero' := by funext x y z; simp [next]
  map_add' u v := by
    funext x y z
    have h (d : Digit) : next (u+v) x y z d = next u x y z d + next v x y z d := by
      unfold next
      split <;> simp
    simp only [h, Pi.add_apply]
    ac_rfl

theorem extensions_zero : extensions 0 = fun _ _ _ => 1 := by
  funext x y z
  simp [extensions, indicator]

theorem extensions_succ (n : ℕ) : extensions (n+1) = transfer (extensions n) := by
  funext x y z
  unfold extensions
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Digit)), Fintype.sum_prod_type]
  have h (d : Digit) :
      (∑ w : Fin n → Digit, indicator (n+1) x y z (Fin.cons d w)) =
        next (extensions n) x y z d := by
    simp only [indicator, Fin.cons_zero, Fin.cons_succ, next, extensions]
    split <;> simp_all
  simp only [Fin.consEquiv_apply, h, Fin.sum_univ_three]
  rfl

/-- Read a certificate in lexicographic order of the histories (x,y,z). -/
private def tab (entries : List ℤ) : Values :=
  fun x y z => entries.getD (9*x.val + 3*y.val + z.val) 0

private theorem values_ext {u v : Values}
    (h : ∀ x y z : Digit, u x y z = v x y z) : u = v :=
  funext fun x => funext fun y => funext fun z => h x y z

/-- Candidate numbers of continuations of length 0, by preceding history. -/
private def v0 : Values := tab
  [1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem cert0 : extensions 0 = v0 := by
  rw [extensions_zero]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 1, by preceding history. -/
private def v1 : Values := tab
  [3, 2, 1, 2, 1, 3, 1, 3, 2,
   2, 1, 3, 1, 3, 2, 3, 2, 1,
   1, 3, 2, 3, 2, 1, 2, 1, 3]

private theorem cert1 : extensions 1 = v1 := by
  rw [show 1 = 0 + 1 from rfl, extensions_succ, cert0]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 2, by preceding history. -/
private def v2 : Values := tab
  [6, 4, 2, 4, 2, 6, 2, 6, 4,
   3, 3, 6, 3, 6, 3, 6, 3, 3,
   1, 6, 5, 6, 5, 1, 5, 1, 6]

private theorem cert2 : extensions 2 = v2 := by
  rw [show 2 = 1 + 1 from rfl, extensions_succ, cert1]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 3, by preceding history. -/
private def v3 : Values := tab
  [12, 8, 4, 9, 3, 12, 5, 12, 7,
   6, 6, 12, 6, 12, 6, 12, 6, 6,
   2, 12, 10, 12, 9, 3, 11, 1, 12]

private theorem cert3 : extensions 3 = v3 := by
  rw [show 3 = 2 + 1 from rfl, extensions_succ, cert2]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 4, by preceding history. -/
private def v4 : Values := tab
  [24, 15, 7, 18, 6, 24, 10, 24, 13,
   12, 12, 24, 12, 24, 12, 24, 12, 12,
   4, 24, 19, 24, 18, 6, 22, 3, 24]

private theorem cert4 : extensions 4 = v4 := by
  rw [show 4 = 3 + 1 from rfl, extensions_succ, cert3]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 5, by preceding history. -/
private def v5 : Values := tab
  [46, 30, 13, 36, 12, 48, 19, 48, 27,
   22, 24, 47, 24, 48, 24, 47, 24, 24,
   7, 48, 37, 48, 36, 12, 43, 6, 49]

private theorem cert5 : extensions 5 = v5 := by
  rw [show 5 = 4 + 1 from rfl, extensions_succ, cert4]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 6, by preceding history. -/
private def v6 : Values := tab
  [89, 60, 27, 71, 24, 95, 37, 96, 55,
   43, 48, 94, 47, 96, 48, 92, 48, 49,
   13, 96, 75, 93, 72, 24, 85, 12, 98]

private theorem cert6 : extensions 6 = v6 := by
  rw [show 6 = 5 + 1 from rfl, extensions_succ, cert5]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 7, by preceding history. -/
private def v7 : Values := tab
  [176, 119, 55, 142, 48, 189, 75, 189, 110,
   87, 95, 188, 94, 191, 97, 184, 96, 98,
   27, 190, 151, 185, 144, 49, 171, 24, 195]

private theorem cert7 : extensions 7 = v7 := by
  rw [show 7 = 6 + 1 from rfl, extensions_succ, cert6]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 8, by preceding history. -/
private def v8 : Values := tab
  [350, 237, 110, 283, 97, 378, 151, 378, 219,
   174, 189, 374, 188, 382, 194, 368, 193, 195,
   55, 379, 299, 370, 288, 98, 341, 49, 390]

private theorem cert8 : extensions 8 = v8 := by
  rw [show 8 = 7 + 1 from rfl, extensions_succ, cert7]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 9, by preceding history. -/
private def v9 : Values := tab
  [697, 475, 219, 563, 194, 756, 299, 756, 439,
   347, 378, 748, 374, 764, 388, 733, 386, 390,
   110, 758, 597, 737, 576, 195, 678, 98, 780]

private theorem cert9 : extensions 9 = v9 := by
  rw [show 9 = 8 + 1 from rfl, extensions_succ, cert8]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 10, by preceding history. -/
private def v10 : Values := tab
  [1391, 950, 439, 1126, 388, 1509, 597, 1508, 878,
   694, 756, 1494, 748, 1526, 776, 1465, 771, 780,
   219, 1513, 1195, 1473, 1152, 390, 1355, 195, 1556]

private theorem cert10 : extensions 10 = v10 := by
  rw [show 10 = 9 + 1 from rfl, extensions_succ, cert9]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 11, by preceding history. -/
private def v11 : Values := tab
  [2780, 1897, 878, 2250, 776, 3016, 1195, 3015, 1751,
   1389, 1509, 2983, 1494, 3050, 1551, 2927, 1542, 1556,
   439, 3023, 2386, 2944, 2302, 780, 2708, 390, 3106]

private theorem cert11 : extensions 11 = v11 := by
  rw [show 11 = 10 + 1 from rfl, extensions_succ, cert10]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 12, by preceding history. -/
private def v12 : Values := tab
  [5555, 3792, 1751, 4492, 1551, 6025, 2386, 6026, 3496,
   2775, 3016, 5961, 2983, 6095, 3098, 5848, 3082, 3106,
   878, 6042, 4766, 5881, 4601, 1556, 5409, 780, 6204]

private theorem cert12 : extensions 12 = v12 := by
  rw [show 12 = 11 + 1 from rfl, extensions_succ, cert11]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 13, by preceding history. -/
private def v13 : Values := tab
  [11098, 7576, 3496, 8977, 3098, 12036, 4766, 12038, 6984,
   5543, 6025, 11908, 5961, 12176, 6188, 11686, 6157, 6204,
   1751, 12068, 9522, 11752, 9193, 3106, 10808, 1556, 12393]

private theorem cert13 : extensions 13 = v13 := by
  rw [show 13 = 12 + 1 from rfl, extensions_succ, cert12]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 14, by preceding history. -/
private def v14 : Values := tab
  [22170, 15134, 6984, 17933, 6188, 24047, 9522, 24051, 13949,
   11072, 12036, 23788, 11908, 24325, 12361, 23341, 12299, 12393,
   3496, 24111, 19022, 23476, 18364, 6204, 21590, 3106, 24757]

private theorem cert14 : extensions 14 = v14 := by
  rw [show 14 = 13 + 1 from rfl, extensions_succ, cert13]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 15, by preceding history. -/
private def v15 : Values := tab
  [44288, 30235, 13949, 35824, 12361, 48033, 19022, 48044, 27863,
   22118, 24047, 47522, 23788, 48594, 24692, 46629, 24568, 24757,
   6984, 48168, 38000, 46896, 36686, 12393, 43133, 6204, 49453]

private theorem cert15 : extensions 15 = v15 := by
  rw [show 15 = 14 + 1 from rfl, extensions_succ, cert14]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 16, by preceding history. -/
private def v16 : Values := tab
  [88472, 60394, 27863, 71569, 24692, 95954, 38000, 95975, 55657,
   44184, 48033, 94929, 47522, 97074, 49325, 93152, 49079, 49453,
   13949, 96218, 75907, 93687, 73286, 24757, 86168, 12393, 98790]

private theorem cert16 : extensions 16 = v16 := by
  rw [show 16 = 15 + 1 from rfl, extensions_succ, cert15]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 17, by preceding history. -/
private def v17 : Values := tab
  [176729, 120646, 55657, 142962, 49325, 191684, 75907, 191730, 111183,
   88257, 95954, 189632, 94929, 193921, 98532, 186074, 98043, 98790,
   27863, 192215, 151632, 187146, 146399, 49453, 172125, 24757, 197351]

private theorem cert17 : extensions 17 = v17 := by
  rw [show 17 = 16 + 1 from rfl, extensions_succ, cert16]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 18, by preceding history. -/
private def v18 : Values := tab
  [353032, 241009, 111183, 285586, 98532, 382907, 151632, 382998, 222108,
   176303, 191684, 378820, 189632, 387382, 196833, 371710, 195852, 197351,
   55657, 383971, 302913, 373843, 292453, 98790, 343847, 49453, 394233]

private theorem cert18 : extensions 18 = v18 := by
  rw [show 18 = 17 + 1 from rfl, extensions_succ, cert17]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 19, by preceding history. -/
private def v19 : Values := tab
  [705224, 481439, 222108, 570504, 196833, 764913, 302913, 765086, 443686,
   352192, 382907, 756738, 378820, 773847, 393203, 742541, 391243, 394233,
   111183, 767025, 605106, 746807, 584215, 197351, 686884, 98790, 787533]

private theorem cert19 : extensions 19 = v19 := by
  rw [show 19 = 18 + 1 from rfl, extensions_succ, cert18]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 20, by preceding history. -/
private def v20 : Values := tab
  [1408771, 961746, 443686, 1139645, 393203, 1528017, 605106, 1528373, 886323,
   703547, 764913, 1511685, 756738, 1545870, 785476, 1483314, 781566, 787533,
   222108, 1532250, 1208772, 1491837, 1167050, 394233, 1372131, 197351, 1573207]

private theorem cert20 : extensions 20 = v20 := by
  rw [show 20 = 19 + 1 from rfl, extensions_succ, cert19]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 21, by preceding history. -/
private def v21 : Values := tab
  [2814203, 1921220, 886323, 2276598, 785476, 3052413, 1208772, 3053120, 1770558,
   1405432, 1528017, 3019802, 1511685, 3088084, 1569099, 2963130, 1561283, 1573207,
   443686, 3060865, 2414696, 2980145, 2331346, 787533, 2741022, 394233, 3142689]

private theorem cert21 : extensions 21 = v21 := by
  rw [show 21 = 20 + 1 from rfl, extensions_succ, cert20]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 22, by preceding history. -/
private def v22 : Values := tab
  [5621746, 3837889, 1770558, 4547819, 1569099, 6097620, 2414696, 6099024, 3536922,
   2807543, 3052413, 6032450, 3019802, 6168868, 3134490, 5919247, 3118879, 3142689,
   886323, 6114487, 4823678, 5953251, 4657183, 1573207, 5475561, 787533, 6277944]

private theorem cert22 : extensions 22 = v22 := by
  rw [show 22 = 21 + 1 from rfl, extensions_succ, cert21]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 23, by preceding history. -/
private def v23 : Values := tab
  [11230193, 7666719, 3536922, 9084863, 3134490, 12180815, 4823678, 12183641, 7065477,
   5608447, 6097620, 12050642, 6032450, 12323160, 6261568, 11824488, 6230390, 6277944,
   1770558, 12214538, 9635946, 11892406, 9303358, 3142689, 10938165, 1573207, 12541038]

private theorem cert23 : extensions 23 = v23 := by
  rw [show 23 = 22 + 1 from rfl, extensions_succ, cert22]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 24, by preceding history. -/
private def v24 : Values := tab
  [22433834, 15315305, 7065477, 18148262, 6261568, 24332822, 9635946, 24338453, 14114245,
   11203641, 12180815, 24072796, 12050642, 24617178, 12508334, 23621042, 12446047, 12541038,
   3536922, 24400168, 19249118, 23756709, 18584728, 6277944, 21850484, 3142689, 25052410]

private theorem cert24 : extensions 24 = v24 := by
  rw [show 24 = 23 + 1 from rfl, extensions_succ, cert23]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 25, by preceding history. -/
private def v25 : Values := tab
  [44814616, 30594390, 14114245, 36253611, 12508334, 48608127, 19249118, 48619381, 28195099,
   22380782, 24332822, 48088644, 24072796, 49176154, 24987085, 47186208, 24862672, 25052410,
   7065477, 48742652, 38452698, 47457252, 37125512, 12541038, 43649286, 6277944, 50045583]

private theorem cert25 : extensions 25 = v25 := by
  rw [show 25 = 24 + 1 from rfl, extensions_succ, cert24]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 26, by preceding history. -/
private def v26 : Values := tab
  [89523251, 61116461, 28195099, 72421466, 24987085, 97101290, 38452698, 97123802, 56323527,
   44708635, 48608127, 96063598, 48088644, 98236035, 49915082, 94260827, 49666550, 50045583,
   14114245, 97370072, 76814480, 94802248, 74163239, 25052410, 87195350, 12541038, 99972813]

private theorem cert26 : extensions 26 = v26 := by
  rw [show 26 = 25 + 1 from rfl, extensions_succ, cert25]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 27, by preceding history. -/
private def v27 : Values := tab
  [178834811, 122088375, 56323527, 144671725, 49915082, 193972960, 76814480, 194017897, 112513851,
   89311560, 97101290, 191900027, 96063598, 196239761, 99712133, 188298797, 99215649, 99972813,
   28195099, 194509841, 153447329, 189380360, 148151117, 50045583, 174184552, 25052410, 199709201]

private theorem cert27 : extensions 27 = v27 := by
  rw [show 27 = 26 + 1 from rfl, extensions_succ, cert26]
  apply values_ext
  decide +kernel

/-- The same order-27 relation holds simultaneously for every initial history. -/
theorem all_histories (n : ℕ) :
    extensions (n+27) =
      3 • extensions (n+26) - 3 • extensions (n+25) + 4 • extensions (n+24)
      - 6 • extensions (n+23) + 7 • extensions (n+22) - 9 • extensions (n+21)
      + 8 • extensions (n+20) - 6 • extensions (n+19) + 5 • extensions (n+18)
      - 4 • extensions (n+17) + 5 • extensions (n+16) - 5 • extensions (n+15)
      + 2 • extensions (n+13) - 3 • extensions (n+12) + 2 • extensions (n+11)
      + extensions (n+10) - 2 • extensions (n+9) + 5 • extensions (n+8)
      - 3 • extensions (n+7) + extensions (n+6) - extensions (n+5)
      - extensions (n+3) + extensions (n+2) - extensions (n+1)
      + extensions n := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, cert0, cert1, cert2, cert3, cert5, cert6, cert7, cert8,
      cert9, cert10, cert11, cert12, cert13, cert15, cert16, cert17, cert18,
      cert19, cert20, cert21, cert22, cert23, cert24, cert25, cert26, cert27]
    apply values_ext
    decide +kernel
  | succ n ih =>
    have h := congrArg transfer ih
    simp only [map_add, map_sub, map_nsmul, ← extensions_succ] at h
    exact h

/-- Hardin's empirical recurrence in OEIS A200662. Since a(0) counts the
empty word, the identity also holds one step before the offset requires. -/
theorem hardin (n : ℕ) :
    a (n+27) =
      3 * a (n+26) - 3 * a (n+25) + 4 * a (n+24)
      - 6 * a (n+23) + 7 * a (n+22) - 9 * a (n+21)
      + 8 * a (n+20) - 6 * a (n+19) + 5 * a (n+18)
      - 4 * a (n+17) + 5 * a (n+16) - 5 * a (n+15)
      + 2 * a (n+13) - 3 * a (n+12) + 2 * a (n+11)
      + a (n+10) - 2 * a (n+9) + 5 * a (n+8)
      - 3 * a (n+7) + a (n+6) - a (n+5)
      - a (n+3) + a (n+2) - a (n+1)
      + a n := by
  have h := congrFun (congrFun (congrFun (all_histories n) 0) 0) 0
  simpa only [a, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul,
    Nat.cast_ofNat] using h


/- We also certify that the order is necessary. A linear combination
of 27 consecutive rows of the Hankel matrix kills the first 26 columns
and separates the last one. -/

/-- Candidate numbers of continuations of length 28, by preceding history. -/
private def v28 : Values := tab
  [357246713, 243888042, 112513851, 289001317, 99712133, 387487259, 153447329, 387577060, 224761611,
   178411902, 193972960, 383346228, 191900027, 392015492, 199188462, 376152269, 198196700, 199709201,
   56323527, 388559767, 306531748, 378312877, 295951894, 99972813, 347957170, 50045583, 398946163]

private theorem cert28 : extensions 28 = v28 := by
  rw [show 28 = 27 + 1 from rfl, extensions_succ, cert27]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 29, by preceding history. -/
private def v29 : Values := tab
  [713648606, 487199392, 224761611, 577319188, 199188462, 774058170, 306531748, 774237584, 448991746,
   356401893, 387487259, 765786000, 383346228, 783103981, 397905901, 751415042, 395924707, 398946163,
   112513851, 776200709, 612338671, 755731090, 591203954, 199709201, 695091515, 99972813, 796948916]

private theorem cert29 : extensions 29 = v29 := by
  rw [show 29 = 28 + 1 from rfl, extensions_succ, cert28]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 30, by preceding history. -/
private def v30 : Values := tab
  [1425609609, 973246632, 448991746, 1153273259, 397905901, 1546285912, 612338671, 1546644245, 896921729,
   711961003, 774058170, 1529761078, 765786000, 1564356110, 794870870, 1501053231, 790913155, 796948916,
   224761611, 1550565820, 1223229330, 1509675152, 1181009882, 398946163, 1388539380, 199709201, 1592013244]

private theorem cert30 : extensions 30 = v30 := by
  rw [show 30 = 29 + 1 from rfl, extensions_succ, cert29]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 31, by preceding history. -/
private def v31 : Values := tab
  [2847847987, 1944191813, 896921729, 2303819248, 794870870, 3088915302, 1223229330, 3089631197, 1791722445,
   1422238378, 1546285912, 3055904645, 1529761078, 3125012980, 1587862071, 2998556761, 1579956045, 1592013244,
   448991746, 3097465072, 2443565974, 3015780251, 2359226980, 796948916, 2773795150, 398946163, 3180261825]

private theorem cert31 : extensions 31 = v31 := by
  rw [show 31 = 30 + 1 from rfl, extensions_succ, cert30]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 32, by preceding history. -/
private def v32 : Values := tab
  [5688961529, 3883786172, 1791722445, 4602190557, 1587862071, 6170526050, 2443565974, 6171956147, 3579207988,
   2841113542, 3088915302, 6104582972, 3055904645, 6242636129, 3171969289, 5990022792, 3156175896, 3180261825,
   896921729, 6187605420, 4881353642, 6024428935, 4712875051, 1592013244, 5541031046, 796948916, 6353003138]

private theorem cert32 : extensions 32 = v32 := by
  rw [show 32 = 31 + 1 from rfl, extensions_succ, cert31]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 33, by preceding history. -/
private def v33 : Values := tab
  [11364470146, 7758388121, 3579207988, 9193498274, 3171969289, 12326460513, 4881353642, 12329317230, 7149952054,
   5675508617, 6170526050, 12194730109, 6104582972, 12470510063, 6336437721, 11965880791, 6304888295, 6353003138,
   1791722445, 12360578678, 9751164135, 12034611816, 9414605418, 3180261825, 11068959062, 1592013244, 12690983100]

private theorem cert33 : extensions 33 = v33 := by
  rw [show 33 = 32 + 1 from rfl, extensions_succ, cert32]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 34, by preceding history. -/
private def v34 : Values := tab
  [22702066255, 15498429802, 7149952054, 18365256159, 6336437721, 24623772224, 9751164135, 24629479059, 14282996344,
   11337596109, 12326460513, 24360622926, 12194730109, 24911530756, 12657891433, 23903465258, 12594867243, 12690983100,
   3579207988, 24691928076, 19479269284, 24040764776, 18806947784, 6353003138, 22111742813, 3180261825, 25351955406]

private theorem cert34 : extensions 34 = v34 := by
  rw [show 34 = 33 + 1 from rfl, extensions_succ, cert33]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 35, by preceding history. -/
private def v35 : Values := tab
  [45350448111, 30960209945, 14282996344, 36687083439, 12657891433, 49189315601, 19479269284, 49200715698, 28532217231,
   22648381856, 24623772224, 48663639538, 24360622926, 49764152298, 25285850343, 47750405348, 25159950922, 25351955406,
   7149952054, 49325466104, 38912475403, 48024679548, 37569422189, 12690983100, 44171197360, 6353003138, 50643960044]

private theorem cert35 : extensions 35 = v35 := by
  rw [show 35 = 34 + 1 from rfl, extensions_succ, cert34]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 36, by preceding history. -/
private def v36 : Values := tab
  [90593654400, 61847207034, 28532217231, 73287411762, 25285850343, 98262311676, 38912475403, 98285084837, 56996963182,
   45243206289, 49189315601, 97212202213, 48663639538, 99410625567, 50511906328, 95387893561, 50260405289, 50643960044,
   14282996344, 98534290473, 77732932929, 95935793618, 75050002641, 25351955406, 88237941507, 12690983100, 101168160542]

private theorem cert36 : extensions 36 = v36 := by
  rw [show 36 = 35 + 1 from rfl, extensions_succ, cert35]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 37, by preceding history. -/
private def v37 : Values := tab
  [180973078665, 123548162019, 56996963182, 146401517814, 50511906328, 196292258894, 77732932929, 196337751665, 113859143642,
   90379424265, 98262311676, 194194523422, 97212202213, 198586171433, 100904365333, 190550219746, 100401958047, 101168160542,
   28532217231, 196835573781, 155282048019, 191644724103, 149922531895, 50643960044, 176267223402, 25351955406, 202097085149]

private theorem cert37 : extensions 37 = v37 := by
  rw [show 37 = 36 + 1 from rfl, extensions_succ, cert36]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 38, by preceding history. -/
private def v38 : Values := tab
  [361518203866, 246804165222, 113859143642, 292456835098, 100904365333, 392120338335, 155282048019, 392211216042, 227449040555,
   180545125201, 196292258894, 387929828236, 194194523422, 396702738979, 201570118589, 380649839031, 200566491939, 202097085149,
   56996963182, 393205683036, 310196895307, 382836259363, 299490536766, 101168160542, 352117621800, 50643960044, 403716263957]

private theorem cert38 : extensions 38 = v38 := by
  rw [show 38 = 37 + 1 from rfl, extensions_succ, cert37]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 39, by preceding history. -/
private def v39 : Values := tab
  [722181512730, 493024703668, 227449040555, 584222087130, 201570118589, 783313416119, 310196895307, 783494956671, 454360224001,
   360663308864, 392120338335, 774942304616, 387929828236, 792467380990, 402663577088, 760399541525, 400658697308, 403716263957,
   113859143642, 785481538766, 619660256597, 764767212331, 598272857568, 202097085149, 703402578343, 101168160542, 806477845801]

private theorem cert39 : extensions 39 = v39 := by
  rw [show 39 = 38 + 1 from rfl, extensions_succ, cert38]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 40, by preceding history. -/
private def v40 : Values := tab
  [1442655256953, 984883534708, 454360224001, 1167062642951, 402663577088, 1564774502790, 619660256597, 1565137155048, 907646006343,
   720473744223, 783313416119, 1548052075979, 774942304616, 1583060786314, 804374961265, 1519000939005, 800369942717, 806477845801,
   227449040555, 1569105621838, 1237855180672, 1527725951815, 1195130958078, 403716263957, 1405141795363, 202097085149, 1611048584686]

private theorem cert40 : extensions 40 = v40 := by
  rw [show 40 = 39 + 1 from rfl, extensions_succ, cert39]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 41, by preceding history. -/
private def v41 : Values := tab
  [2881899015662, 1967438079878, 907646006343, 2331365492098, 804374961265, 3125848727523, 1237855180672, 3126573173850, 1813145669835,
   1439243758709, 1564774502790, 3092443417988, 1548052075979, 3162378052195, 1606847788518, 3034409843065, 1598847222035, 1611048584686,
   454360224001, 3134500722829, 2472783161391, 3051839236321, 2387435747579, 806477845801, 2806960802510, 403716263957, 3218287465198]

private theorem cert41 : extensions 41 = v41 := by
  rw [show 41 = 40 + 1 from rfl, extensions_succ, cert40]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 42, by preceding history. -/
private def v42 : Values := tab
  [5756983101883, 3930223688788, 1813145669835, 4657217920778, 1606847788518, 6244305649786, 2472783161391, 6245752829701, 3622003729155,
   2875084086221, 3125848727523, 6177574024357, 3092443417988, 6317277916692, 3209895806721, 6061644108221, 3193913593380, 3218287465198,
   907646006343, 6261589180886, 4939718843685, 6096461679487, 4769225840713, 1611048584686, 5607283884220, 806477845801, 6428964531665]

private theorem cert42 : extensions 42 = v42 := by
  rw [show 42 = 41 + 1 from rfl, extensions_succ, cert41]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 43, by preceding history. -/
private def v43 : Values := tab
  [11500352460506, 7851153438304, 3622003729155, 9303422751880, 3209895806721, 12473845166799, 4939718843685, 12476736104886, 7235442377466,
   5743369358623, 6244305649786, 12340539720247, 6177574024357, 12619617141401, 6412201058578, 12108954030914, 6380274425399, 6428964531665,
   1813145669835, 12508371359082, 9867756558856, 12178506838101, 9527173723413, 3218287465198, 11201308024571, 1611048584686, 12842726261686]

private theorem cert43 : extensions 43 = v43 := by
  rw [show 43 = 42 + 1 from rfl, extensions_succ, cert42]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 44, by preceding history. -/
private def v44 : Values := tab
  [22973509627965, 15683740973520, 7235442377466, 18584845370033, 6412201058578, 24918192987978, 9867756558856, 24923968026712, 14453774846372,
   11473157167459, 12473845166799, 24651897326037, 12340539720247, 25209392224336, 12809238957064, 24189273587773, 12745461188611, 12842726261686,
   3622003729155, 24987163725400, 19712178482352, 24328214728656, 19031818199979, 6428964531665, 22376127917938, 3218287465198, 25655082870943]

private theorem cert44 : extensions 44 = v44 := by
  rw [show 44 = 43 + 1 from rfl, extensions_succ, cert43]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 45, by preceding history. -/
private def v45 : Values := tab
  [45892692978951, 31330394046556, 14453774846372, 37125742492836, 12809238957064, 49777461038070, 19712178482352, 49788997460300, 28873370336141,
   22919183350986, 24918192987978, 49245499431940, 24651897326037, 50359170901647, 25588187450297, 48321345936907, 25460782731644, 25655082870943,
   7235442377466, 49915239416589, 39377742873084, 48598899660295, 38018631181400, 12842726261686, 44699342207752, 6428964531665, 51249498254079]

private theorem cert45 : extensions 45 = v45 := by
  rw [show 45 = 44 + 1 from rfl, extensions_succ, cert44]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 46, by preceding history. -/
private def v46 : Values := tab
  [91676861871879, 62586699995134, 28873370336141, 74163692419918, 25588187450297, 99437211539494, 39377742873084, 99460257103381, 57678462785744,
   45784168892928, 49777461038070, 98374546278793, 49245499431940, 100599255677981, 51115865602587, 96528424667139, 50861357443086, 51249498254079,
   14453774846372, 99712442487970, 78662367796441, 97082875770904, 75947358351944, 25655082870943, 89292982289673, 12842726261686, 102377804993496]

private theorem cert46 : extensions 46 = v46 := by
  rw [show 46 = 45 + 1 from rfl, extensions_succ, cert45]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 47, by preceding history. -/
private def v47 : Values := tab
  [183136932203154, 125025398989791, 57678462785744, 148152007316863, 51115865602587, 198639280364304, 78662367796441, 198685316993791, 115220531255182,
   91460070331275, 99437211539494, 196516462762209, 98374546278793, 200960620712508, 102110855697165, 192828585130783, 101602441222887, 102377804993496,
   28873370336141, 199189091409709, 157138719889125, 193936176209791, 151715121280568, 51249498254079, 178374810284411, 25655082870943, 204513513544855]

private theorem cert47 : extensions 47 = v47 := by
  rw [show 47 = 46 + 1 from rfl, extensions_succ, cert46]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 48, by preceding history. -/
private def v48 : Values := tab
  [365840793978689, 249755145966891, 115220531255182, 295953674301703, 102110855697165, 396808831347166, 157138719889125, 396900795744438, 230168596415798,
   182703861775535, 198639280364304, 392568216045414, 196516462762209, 401446022688466, 203980246216383, 385201181634975, 202964619534647, 204513513544855,
   57678462785744, 397907153283754, 313905848248973, 387413744632978, 303071476409673, 102377804993496, 356327811298834, 51249498254079, 408543406700209]

private theorem cert48 : extensions 48 = v48 := by
  rw [show 48 = 47 + 1 from rfl, extensions_succ, cert47]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 49, by preceding history. -/
private def v49 : Values := tab
  [730816471200762, 498919687044331, 230168596415798, 591207496409718, 203980246216383, 792679314714477, 313905848248973, 792863026036147, 459792904954288,
   364975677222073, 396808831347166, 784208112049361, 392568216045414, 801942731667058, 407478133079502, 769491464318471, 405449281403169, 408543406700209,
   115220531255182, 794873361346034, 627069392160236, 773911358185253, 605426268904849, 204513513544855, 711813001532727, 102377804993496, 816120716253122]

private theorem cert49 : extensions 49 = v49 := by
  rw [show 49 = 48 + 1 from rfl, extensions_succ, cert48]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 50, by preceding history. -/
private def v50 : Values := tab
  [1459904754660891, 996659560930860, 459792904954288, 1181016943396527, 407478133079502, 1583484152421849, 627069392160236, 1583851140634957, 918498521246618,
   729088283460129, 792679314714477, 1566561779239408, 784208112049361, 1601989080791974, 813992688103378, 1537163284761452, 809939782449704, 816120716253122,
   230168596415798, 1587867057340578, 1252655930990435, 1545992620618600, 1209420864746560, 408543406700209, 1421942753506270, 204513513544855, 1630311522779345]

private theorem cert50 : extensions 50 = v50 := by
  rw [show 50 = 49 + 1 from rfl, extensions_succ, cert49]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 51, by preceding history. -/
private def v51 : Values := tab
  [2916357220546039, 1990962285501351, 918498521246618, 2359241093953885, 813992688103378, 3163223783464278, 1252655930990435, 3163956892065369, 1834825036324200,
   1456452465885148, 1583484152421849, 3129419054041811, 1566561779239408, 3200189880944713, 1626060498702826, 3070691584746811, 1617964271446769, 1630311522779345,
   459792904954288, 3171979228897878, 2502349661881575, 3088329377414014, 2415981768895352, 816120716253122, 2840522988331013, 408543406700209, 3256767789830470]

private theorem cert51 : extensions 51 = v51 := by
  rw [show 51 = 50 + 1 from rfl, extensions_succ, cert50]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 52, by preceding history. -/
private def v52 : Values := tab
  [5825818027294008, 3977216471567656, 1834825036324200, 4712903206463660, 1626060498702826, 6318967378972925, 2502349661881575, 6320431862562488, 3665311196530679,
   2909460806747969, 3163223783464278, 6251437859380004, 3129419054041811, 6392812158886947, 3248275794226114, 6134121795733741, 3232102485148474, 3256767789830470,
   918498521246618, 6336457565521541, 4998781928389569, 6169355672348808, 4826250379647539, 1630311522779345, 5674328890779453, 816120716253122, 6505834184861692]

private theorem cert52 : extensions 52 = v52 := by
  rw [show 52 = 51 + 1 from rfl, extensions_succ, cert51]
  apply values_ext
  decide +kernel

/-- Candidate numbers of continuations of length 53, by preceding history. -/
private def v53 : Values := tab
  [11637859535185864, 7945027877675751, 3665311196530679, 9414661642844282, 3248275794226114, 12622992070712685, 4998781928389569, 12625917574775692, 7321954901114814,
   5812041507891856, 6318967378972925, 12488092720974742, 6251437859380004, 12770507007154872, 6488870274978944, 12253738015157728, 6456561902426884, 6505834184861692,
   1834825036324200, 12657931084139411, 9985743059093167, 12324122449592251, 9641087953113061, 3256767789830470, 11335239493911110, 1630311522779345, 12996283791894267]

private theorem cert53 : extensions 53 = v53 := by
  rw [show 53 = 52 + 1 from rfl, extensions_succ, cert52]
  apply values_ext
  decide +kernel


/-- Small scalar counts used for the order obstruction, starting at n = 0. -/
private def sample (n : ℕ) : ℤ :=
  [1, 3, 6, 12, 24, 46,
   89, 176, 350, 697, 1391, 2780,
   5555, 11098, 22170, 44288, 88472, 176729,
   353032, 705224, 1408771, 2814203, 5621746, 11230193,
   22433834, 44814616, 89523251, 178834811, 357246713, 713648606,
   1425609609, 2847847987, 5688961529, 11364470146, 22702066255, 45350448111,
   90593654400, 180973078665, 361518203866, 722181512730, 1442655256953, 2881899015662,
   5756983101883, 11500352460506, 22973509627965, 45892692978951, 91676861871879, 183136932203154,
   365840793978689, 730816471200762, 1459904754660891, 2916357220546039, 5825818027294008, 11637859535185864].getD n 0

private theorem sample_agrees (k : ℕ) (hk : k < 54) : a k = sample k := by
  unfold a
  match k with
  | 0 => rw [cert0]; decide +kernel
  | 1 => rw [cert1]; decide +kernel
  | 2 => rw [cert2]; decide +kernel
  | 3 => rw [cert3]; decide +kernel
  | 4 => rw [cert4]; decide +kernel
  | 5 => rw [cert5]; decide +kernel
  | 6 => rw [cert6]; decide +kernel
  | 7 => rw [cert7]; decide +kernel
  | 8 => rw [cert8]; decide +kernel
  | 9 => rw [cert9]; decide +kernel
  | 10 => rw [cert10]; decide +kernel
  | 11 => rw [cert11]; decide +kernel
  | 12 => rw [cert12]; decide +kernel
  | 13 => rw [cert13]; decide +kernel
  | 14 => rw [cert14]; decide +kernel
  | 15 => rw [cert15]; decide +kernel
  | 16 => rw [cert16]; decide +kernel
  | 17 => rw [cert17]; decide +kernel
  | 18 => rw [cert18]; decide +kernel
  | 19 => rw [cert19]; decide +kernel
  | 20 => rw [cert20]; decide +kernel
  | 21 => rw [cert21]; decide +kernel
  | 22 => rw [cert22]; decide +kernel
  | 23 => rw [cert23]; decide +kernel
  | 24 => rw [cert24]; decide +kernel
  | 25 => rw [cert25]; decide +kernel
  | 26 => rw [cert26]; decide +kernel
  | 27 => rw [cert27]; decide +kernel
  | 28 => rw [cert28]; decide +kernel
  | 29 => rw [cert29]; decide +kernel
  | 30 => rw [cert30]; decide +kernel
  | 31 => rw [cert31]; decide +kernel
  | 32 => rw [cert32]; decide +kernel
  | 33 => rw [cert33]; decide +kernel
  | 34 => rw [cert34]; decide +kernel
  | 35 => rw [cert35]; decide +kernel
  | 36 => rw [cert36]; decide +kernel
  | 37 => rw [cert37]; decide +kernel
  | 38 => rw [cert38]; decide +kernel
  | 39 => rw [cert39]; decide +kernel
  | 40 => rw [cert40]; decide +kernel
  | 41 => rw [cert41]; decide +kernel
  | 42 => rw [cert42]; decide +kernel
  | 43 => rw [cert43]; decide +kernel
  | 44 => rw [cert44]; decide +kernel
  | 45 => rw [cert45]; decide +kernel
  | 46 => rw [cert46]; decide +kernel
  | 47 => rw [cert47]; decide +kernel
  | 48 => rw [cert48]; decide +kernel
  | 49 => rw [cert49]; decide +kernel
  | 50 => rw [cert50]; decide +kernel
  | 51 => rw [cert51]; decide +kernel
  | 52 => rw [cert52]; decide +kernel
  | 53 => rw [cert53]; decide +kernel
  | _ + 54 => omega

/-- Integer weights for the row combination of the Hankel matrix. -/
private def weight (i : Fin 27) : ℤ :=
  [41652793023381260, -96144900135738452, 22322603879946161,
   -63551458520565304, 40015042153208017, 47943937920891165,
   -48224333670582201, 60751759588478919, 32159333990874901,
   21580081565230114, 10632378807486083, -61659275297414265,
   25472048627598060, -83396976539227508, 126798461956062093,
   -119362282687618033, 151410096212324246, -103436769494556216,
   91014262975417468, -118855561241368971, 40110826324041973,
   -47856179354666552, 50798623806142336, -2233797489349275,
   7620267609140991, -12741610783047248, 3101899032594595].getD i.val 0

-- The weights were obtained by solving the transposed integer Hankel
-- system over the rationals and clearing denominators. Only the identity
-- below is needed, and it is checked on the certified data in Lean.
private theorem combination :
    ∀ j : Fin 27, (∑ i : Fin 27, weight i * sample (i.val + 1 + j.val)) =
      if j = 26 then 15921272258684357 else 0 := by
  decide +kernel

private theorem column (j : Fin 27) :
    (∑ i : Fin 27, weight i * a (i.val + 1 + j.val)) =
      if j = 26 then 15921272258684357 else 0 := by
  refine Eq.trans ?_ (combination j)
  apply Finset.sum_congr rfl
  intro i _
  rw [sample_agrees _ (by omega : i.val + 1 + j.val < 54)]

/-- No homogeneous integer relation among 27 consecutive terms starting
at positive indices can have a nonzero coefficient on the last term.
Shorter recurrences could be shifted to give such a relation. -/
theorem minimal (c : Fin 27 → ℤ)
    (h : ∀ n : ℕ, (∑ j : Fin 27, c j * a (n + 1 + j.val)) = 0) :
    c 26 = 0 := by
  have e : (∑ j : Fin 27, c j * ∑ i : Fin 27, weight i * a (i.val + 1 + j.val)) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← mul_zero (weight i), ← h i.val, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_left_comm _ _ _
  simp only [column] at e
  rw [Finset.sum_eq_single (26 : Fin 27)] at e
  · simp at e
    exact e
  · intro j _ hj
    simp [hj]
  · simp

/-- The 27 successive terms starting at position n. -/
private def block (n : ℕ) : Fin 27 → ℤ := fun j => a (n + j.val)

/-- Evaluate a proposed constant-coefficient relation on a block. -/
private def evaluate (c : Fin 27 → ℤ) : (Fin 27 → ℤ) →+ ℤ where
  toFun b := ∑ j, c j * b j
  map_zero' := by simp
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]

private theorem block_rule (n : ℕ) :
    block (n+27) =
      3 • block (n+26) - 3 • block (n+25) + 4 • block (n+24)
      - 6 • block (n+23) + 7 • block (n+22) - 9 • block (n+21)
      + 8 • block (n+20) - 6 • block (n+19) + 5 • block (n+18)
      - 4 • block (n+17) + 5 • block (n+16) - 5 • block (n+15)
      + 2 • block (n+13) - 3 • block (n+12) + 2 • block (n+11)
      + block (n+10) - 2 • block (n+9) + 5 • block (n+8)
      - 3 • block (n+7) + block (n+6) - block (n+5)
      - block (n+3) + block (n+2) - block (n+1)
      + block n := by
  funext i
  simp only [block, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.add_right_comm n _ i.val]
  exact hardin (n + i.val)

/-- Even if the relation is only required from some arbitrary cutoff
onwards, there is no integer recurrence of order at most 26 with nonzero
leading coefficient. Its missing initial equations follow backwards from
the unit last coefficient of Hardin's recurrence. Here recurrence means
homogeneous linear recurrence with constant coefficients. -/
theorem minimal_eventually (c : Fin 27 → ℤ) (start : ℕ)
    (h : ∀ n ≥ start, (∑ j : Fin 27, c j * a (n + j.val)) = 0) :
    c 26 = 0 := by
  change ∀ n ≥ start, evaluate c (block n) = 0 at h
  induction start with
  | zero =>
    apply minimal c
    intro n
    exact h (n + 1) (Nat.zero_le _)
  | succ k ih =>
    apply ih
    intro n hn
    rcases Nat.eq_or_lt_of_le hn with e | e
    · subst n
      have eq := congrArg (evaluate c) (block_rule k)
      have late (u : ℕ) : evaluate c (block (k + (u+1))) = 0 :=
        h _ (by omega)
      simp only [map_add, map_sub, map_nsmul] at eq
      rw [late 26, late 25, late 24, late 23, late 22, late 21, late 20, late 19,
        late 18, late 17, late 16, late 15, late 14, late 12, late 11, late 10,
        late 9, late 8, late 7, late 6, late 5, late 4, late 2, late 1, late 0] at eq
      simpa using eq.symm
    · exact h _ e

#print axioms all_histories
#print axioms hardin
#print axioms minimal
#print axioms minimal_eventually

end N1P5
