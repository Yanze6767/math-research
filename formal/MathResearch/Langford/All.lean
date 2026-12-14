import MathResearch.Langford.Cases00
import MathResearch.Langford.Cases01
import MathResearch.Langford.Cases02
import MathResearch.Langford.Cases03
import MathResearch.Langford.Cases10
import MathResearch.Langford.Cases11
import MathResearch.Langford.Cases12
import MathResearch.Langford.Cases13
import MathResearch.Langford.Cases20
import MathResearch.Langford.Cases21
import MathResearch.Langford.Cases22
import MathResearch.Langford.Cases23
import MathResearch.Langford.Cases30

/-!
# Assembling all 104 trees and the parity exclusions
-/

namespace MathResearch.Langford

private theorem excluded {f : Family}
    (h : f.r.c%2 ≠ ((if f.n.c%2 = 0 then 0 else f.a.c) + f.n.c/2)%2) : Required f :=
  fun hp => (h hp).elim

set_option maxHeartbeats 800000 in
theorem region0 : Complete 0 := by
  have h : ∀ x, x < 4 → ∀ y, y < 4 → ∀ z, z < 4 → Required (start 0 x y z) := by
    refine four ?_ ?_ ?_ ?_
    all_goals refine four ?_ ?_ ?_ ?_
    all_goals refine four ?_ ?_ ?_ ?_
    · apply excluded
      decide +kernel
    · exact row0001
    · apply excluded
      decide +kernel
    · exact row0003
    · exact row0010
    · exact row0011
    · exact row0012
    · exact row0013
    · exact row0020
    · apply excluded
      decide +kernel
    · exact row0022
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row0101
    · apply excluded
      decide +kernel
    · exact row0103
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row0120
    · apply excluded
      decide +kernel
    · exact row0122
    · apply excluded
      decide +kernel
    · exact row0130
    · exact row0131
    · exact row0132
    · exact row0133
    · apply excluded
      decide +kernel
    · exact row0201
    · apply excluded
      decide +kernel
    · exact row0203
    · exact row0210
    · exact row0211
    · exact row0212
    · exact row0213
    · exact row0220
    · apply excluded
      decide +kernel
    · exact row0222
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row0301
    · apply excluded
      decide +kernel
    · exact row0303
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row0320
    · apply excluded
      decide +kernel
    · exact row0322
    · apply excluded
      decide +kernel
    · exact row0330
    · exact row0331
    · exact row0332
    · exact row0333
  intro x y z hx hy hz
  exact h x hx y hy z hz

set_option maxHeartbeats 800000 in
theorem region1 : Complete 1 := by
  have h : ∀ x, x < 4 → ∀ y, y < 4 → ∀ z, z < 4 → Required (start 1 x y z) := by
    refine four ?_ ?_ ?_ ?_
    all_goals refine four ?_ ?_ ?_ ?_
    all_goals refine four ?_ ?_ ?_ ?_
    · exact row1000
    · exact row1001
    · exact row1002
    · exact row1003
    · apply excluded
      decide +kernel
    · exact row1011
    · apply excluded
      decide +kernel
    · exact row1013
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row1030
    · apply excluded
      decide +kernel
    · exact row1032
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row1111
    · apply excluded
      decide +kernel
    · exact row1113
    · exact row1120
    · exact row1121
    · exact row1122
    · exact row1123
    · exact row1130
    · apply excluded
      decide +kernel
    · exact row1132
    · apply excluded
      decide +kernel
    · exact row1200
    · exact row1201
    · exact row1202
    · exact row1203
    · apply excluded
      decide +kernel
    · exact row1211
    · apply excluded
      decide +kernel
    · exact row1213
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row1230
    · apply excluded
      decide +kernel
    · exact row1232
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row1311
    · apply excluded
      decide +kernel
    · exact row1313
    · exact row1320
    · exact row1321
    · exact row1322
    · exact row1323
    · exact row1330
    · apply excluded
      decide +kernel
    · exact row1332
    · apply excluded
      decide +kernel
  intro x y z hx hy hz
  exact h x hx y hy z hz

set_option maxHeartbeats 800000 in
theorem region2 : Complete 2 := by
  have h : ∀ x, x < 4 → ∀ y, y < 4 → ∀ z, z < 4 → Required (start 2 x y z) := by
    refine four ?_ ?_ ?_ ?_
    all_goals refine four ?_ ?_ ?_ ?_
    all_goals refine four ?_ ?_ ?_ ?_
    · exact row2000
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row2003
    · exact row2010
    · exact row2011
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row2021
    · exact row2022
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row2032
    · exact row2033
    · exact row2100
    · exact row2101
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row2111
    · exact row2112
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row2122
    · exact row2123
    · exact row2130
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row2133
    · exact row2200
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row2203
    · exact row2210
    · exact row2211
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row2221
    · exact row2222
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row2232
    · exact row2233
    · exact row2300
    · exact row2301
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row2311
    · exact row2312
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row2322
    · exact row2323
    · exact row2330
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row2333
  intro x y z hx hy hz
  exact h x hx y hy z hz

set_option maxHeartbeats 800000 in
theorem region3 : Complete 3 := by
  have h : ∀ x, x < 4 → ∀ y, y < 4 → Required (start 3 x y 0) := by
    refine four ?_ ?_ ?_ ?_
    all_goals refine four ?_ ?_ ?_ ?_
    · exact row3000
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row3030
    · exact row3100
    · exact row3110
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row3200
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
    · exact row3230
    · exact row3300
    · exact row3310
    · apply excluded
      decide +kernel
    · apply excluded
      decide +kernel
  intro x y z hx hy hz
  exact h x hx y hy

end MathResearch.Langford
