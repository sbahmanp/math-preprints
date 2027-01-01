import JExpr

open Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Validation
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Example

open Formula
def unit : ℤ := 1000000000000000
def scale : ℤ := 100000000000000000000000000000000000000000000000000000
def offset : Row 8 := ![508030657961361,861338987026215,94243880873162,995549140383319,272821675887678,962064620057218,110187113470209,993910861206931]
def box : Fin 8 → Row 8 :=
  ![![31893264,27366066,-33857797,-33857797,-919208,-112081,-13095470,-78330897],
    ![39238029,-16140916,19969836,19969836,542163,66107,7723904,46200738],
    ![-1778709,2327182,4163720,4163720,943862,30209,18360926,8018190],
    ![168382,50003235,-394160,-394160,-89351,-2860,-1738141,-759044],
    ![-253454,-5619333,19513871,5872787,15005,272683,181720,1278051],
    ![71874,1593527,46437830,-1665401,-4255,-77327,-51532,-362429],
    ![-363486,786405,-422919,5086437,836978,-5159,-2375299,-1312861],
    ![40297,-87183,46886,49742429,-92789,572,263331,145547]]

def coord (i : Fin 8) : Formula 8 := affine (offset i) (box i)
def point (x : Vec 8) (i : Fin 8) : ℝ := (coord i).eval x / (unit:ℝ)

def test : Fin 8 → Formula 8 :=
  let u := num unit
  let x := coord 0
  let y := coord 1
  let z := coord 2
  let t := coord 3
  let a := coord 4
  let b := coord 5
  let c := coord 6
  let d := coord 7
  let g := sub (mul (num 5) (mul a a)) (mul b b)
  let h := sub (mul (num 69) (mul c c)) (mul d d)
  let sq (a b : Formula 8) := add (mul a a) (mul b b)
  let circle (a b : Formula 8) := mul (mul u u) (sub (sq a b) (mul u u))
  ![circle x y, circle z t, circle a b, circle c d,
    add (mul (mul u u) (sub (mul (num 69) (mul z z)) (mul t t)))
      (mul (num 6) (add (mul (sq a b) h) (mul (mul (num 2) (mul u c)) (add (mul x a) (mul y b))))),
    add (mul (mul u u) (sub (mul (num 5) (mul x x)) (mul y y)))
      (mul (num 70) (add (mul (sq c d) g) (mul (mul (num 2) (mul u a)) (add (mul z c) (mul t d))))),
    add (add (mul (mul (num 2) (mul u u)) (mul x z)) (mul g h))
      (add (mul (mul (num 2) (mul u c)) (sub (mul (num 5) (mul x a)) (mul y b)))
        (mul (mul (num 2) (mul u a)) (sub (mul (num 69) (mul z c)) (mul t d)))),
    sub (add (mul (mul u u) (mul y t)) (mul (num 2) (mul (mul a b) (mul c d))))
      (add (mul (mul d u) (add (mul x b) (mul y a)))
        (mul (mul b u) (add (mul z d) (mul t c))))]

end Example

end FHTransfer.Validation
