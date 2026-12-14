import MathResearch.Langford.Read

/-!
# Certificate trees for region 4
-/

namespace MathResearch.Langford

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem row3000 : Required (start 3 0 0 0) := by
  intro _
  apply verified (strips% "
1
1 1 ABAB 0,0,0,4 1,0,0,4
4 4 BHEICEBDFGHACFIAGD 1,1,0,0 1,1,0,0 0,0,0,2 0,0,0,2 1,1,0,0 1,0,0,0 0,1,0,2 1,0,0,0 0,0,0,2
")
  decide +kernel

theorem row3030 : Required (start 3 0 3 0) := by
  intro _
  apply verified (strips% "
10
6
6
6
10
4 4 BFCBDFACEAED 1,4,4,0 1,4,6,0 0,2,1,0 0,2,3,0 0,2,3,0 2,10,11,0
6
5 5 EFDFGHACEADBGCBH 1,0,0,0 2,6,8,0 0,1,0,0 1,4,4,0 0,3,4,0 2,7,8,0 2,3,4,0 0,4,4,0
4 4 DBGECEBGIDCFHAFAIH 3,0,1,0 0,8,0,0 1,4,0,0 2,4,1,0 2,0,1,0 0,4,0,0 1,0,0,0 2,4,1,0 1,8,0,0
5 5 EFDFGHACEADBGCBH 1,0,0,0 2,4,2,0 4,2,3,0 5,4,4,0 0,2,1,0 6,6,5,0 2,2,1,0 4,4,4,0
5 5 EFGDFHIGACEADBHCBI 1,0,0,0 1,2,0,0 4,3,4,0 4,4,4,0 0,1,0,0 4,5,4,0 1,0,0,0 2,1,0,0 3,4,4,0
6 6 JGHEFCGDIHCJBEADFBAI 1,2,1,0 1,0,0,0 1,0,0,0 2,2,2,0 2,2,1,0 1,2,2,0 3,4,2,0 1,0,1,0 2,2,1,0 2,2,2,0
6 6 JGHEFCGDIHCJBEADFBAI 0,1,0,0 1,0,0,0 1,0,0,0 2,2,2,0 1,1,0,0 1,2,2,0 1,2,0,0 2,1,2,0 1,1,0,0 2,2,2,0
")
  decide +kernel

theorem row3100 : Required (start 3 1 0 0) := by
  intro _
  apply verified (strips% "
4 4 BEICEHBDFGACFIAHGD 0,0,1,0 0,0,1,0 1,2,0,0 0,2,0,0 0,0,1,0 1,0,0,0 0,2,1,0 1,0,0,0 0,2,0,0
")
  decide +kernel

theorem row3110 : Required (start 3 1 1 0) := by
  intro _
  apply verified (strips% "
6
1
3 3 FABCEADFBEDC 1,0,0,2 1,0,0,0 0,0,0,2 1,0,0,0 0,0,0,2 1,0,0,2
6 6 JABKDAEBFCGIJDGHCKEIHF 1,1,0,0 1,0,0,0 1,0,0,0 2,2,0,2 2,1,0,0 1,2,0,2 1,0,0,0 1,2,0,0 3,1,0,2 1,1,0,0 2,2,0,2
10
6
10
5 5 EFGDFHIGACEADBHCBI 1,0,0,0 1,2,4,0 1,3,2,0 1,4,4,0 0,1,2,0 1,5,6,0 1,0,0,0 2,1,2,0 0,4,4,0
6
5 5 EFDFGHACEADBGCBH 1,0,0,0 2,4,6,0 1,2,1,0 2,4,4,0 0,2,3,0 3,6,7,0 2,2,3,0 1,4,4,0
6
5 5 EFDFGHACEADBGCBH 1,0,0,0 4,6,8,0 0,1,0,0 2,4,4,0 1,3,4,0 4,7,8,0 3,3,4,0 1,4,4,0
4 4 DBGECEBGIDCFHAFAIH 3,0,1,0 2,8,0,0 2,4,0,0 3,4,1,0 2,0,1,0 1,4,0,0 1,0,0,0 3,4,1,0 3,8,0,0
5 5 EFGDFHIGACEADBHCBI 1,0,0,0 1,2,0,0 5,3,4,0 5,4,4,0 0,1,0,0 5,5,4,0 1,0,0,0 2,1,0,0 4,4,4,0
4 4 DEFCEGHFABDACGBH 1,0,0,0 5,4,3,0 4,4,2,0 0,0,1,0 3,4,1,0 2,0,2,0 2,0,1,0 3,4,2,0
")
  decide +kernel

theorem row3200 : Required (start 3 2 0 0) := by
  intro _
  apply verified (strips% "
4 4 BHEICEBDFGHACFIAGD 0,0,1,0 0,0,1,0 1,2,0,0 1,2,0,0 0,0,1,0 1,0,0,0 0,2,1,0 1,0,0,0 1,2,0,0
")
  decide +kernel

theorem row3230 : Required (start 3 2 3 0) := by
  intro _
  apply verified (strips% "
6
6 6 JGHEFCGDIHCJBEADFBAI 0,0,1,0 1,0,0,0 1,0,0,0 1,2,2,0 1,0,1,0 0,2,2,0 1,0,2,0 1,2,1,0 1,0,1,0 1,2,2,0
10
6
10
5 5 EFGDFHIGACEADBHCBI 1,0,0,0 1,2,4,0 2,3,2,0 2,4,4,0 0,1,2,0 2,5,6,0 1,0,0,0 2,1,2,0 1,4,4,0
6
5 5 EFDFGHACEADBGCBH 1,0,0,0 2,4,6,0 2,2,1,0 3,4,4,0 0,2,3,0 4,6,7,0 2,2,3,0 2,4,4,0
6
5 5 EFDFGHACEADBGCBH 1,0,0,0 4,6,8,0 1,1,0,0 3,4,4,0 1,3,4,0 5,7,8,0 3,3,4,0 2,4,4,0
4 4 DBGECEBGIDCFHAFAIH 2,0,1,0 4,8,0,0 3,4,0,0 3,4,1,0 1,0,1,0 2,4,0,0 1,0,0,0 3,4,1,0 5,8,0,0
5 5 EFGDFHIGACEADBHCBI 1,0,0,0 1,2,0,0 6,3,4,0 6,4,4,0 0,1,0,0 6,5,4,0 1,0,0,0 2,1,0,0 5,4,4,0
6 6 JGHEFCGDIHCJBEADFBAI 2,2,1,0 1,0,0,0 1,0,0,0 3,2,2,0 3,2,1,0 2,2,2,0 5,4,2,0 1,0,1,0 3,2,1,0 3,2,2,0
")
  decide +kernel

theorem row3300 : Required (start 3 3 0 0) := by
  intro _
  apply verified (strips% "
4 4 BEICEHBDFGACFIAHGD 0,0,1,0 0,0,1,0 2,2,0,0 1,2,0,0 0,0,1,0 1,0,0,0 1,2,1,0 1,0,0,0 1,2,0,0
")
  decide +kernel

theorem row3310 : Required (start 3 3 1 0) := by
  intro _
  apply verified (strips% "
6
1
5 5 IEGDAHFCAGBFIEDHCB 1,0,0,1 1,0,0,0 1,0,0,2 1,0,0,0 0,0,0,1 1,0,0,1 1,0,0,1 1,0,0,1 1,0,0,1
6 6 JABKDAEBFCGIJDGHCKEIHF 1,1,0,0 1,0,0,0 1,0,0,0 3,2,0,2 2,1,0,0 2,2,0,2 1,0,0,0 1,2,0,0 4,1,0,2 1,1,0,0 3,2,0,2
6
4 4 DEFCEGHFABDACGBH 1,0,0,0 3,3,4,0 2,2,4,0 0,1,0,0 1,1,4,0 2,2,0,0 2,1,0,0 1,2,4,0
6
5 5 EFGDFHIGACEADBHCBI 1,0,0,0 1,0,2,0 3,4,3,0 3,4,4,0 0,0,1,0 3,4,5,0 1,0,0,0 2,0,1,0 2,4,4,0
6
5 5 EFDFGHACEADBGCBH 1,0,0,0 2,2,4,0 3,3,2,0 4,4,4,0 0,1,2,0 5,5,6,0 2,1,2,0 3,4,4,0
6
5 5 EFDFGHACEADBGCBH 1,0,0,0 4,4,6,0 2,2,1,0 4,4,4,0 1,2,3,0 6,6,7,0 3,2,3,0 3,4,4,0
6
5 5 EFDFGHACEADBGCBH 1,0,0,0 6,6,8,0 1,1,0,0 4,4,4,0 2,3,4,0 7,7,8,0 4,3,4,0 3,4,4,0
4 4 DBGECEBGIDCFHAFAIH 2,0,1,0 6,8,0,0 4,4,0,0 4,4,1,0 1,0,1,0 3,4,0,0 1,0,0,0 4,4,1,0 7,8,0,0
")
  decide +kernel

end MathResearch.Langford
