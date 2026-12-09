import A066023Kronecker

namespace A066023.Kronecker
open _root_.A066023.Kronecker.Expr
set_option linter.constructorNameAsVariable false

abbrev Rows := List (List ℤ)
def horner (a : Expr) : List Expr → Expr
  | [] => .c 0
  | [v] => v
  | v :: l => .add v (.mul a (horner a l))

def univ (x : Expr) (l : List ℤ) : Expr := horner x (l.map .c)
def polynomial (v : Rows) (x y : Expr) : Expr := horner y (v.map (univ x))

def negE (a : Expr) := Expr.mul (.c (-1)) a
def subE (a b : Expr) := Expr.add a (negE b)
def phi (x : Expr) : Expr := univ x [1,-1,1,-1,1,-1,1]
def G (x : Expr) (a b : ℕ) : Expr := .mul (.pow (.add x (.c 1)) a) (.pow (phi x) b)
def cellNum (K : ℕ) : Expr := .add (.c K) (.mul (.c (K+1)) .y)
def cellDen (H : ℕ) : Expr := .mul (.c H) (.add (.c 1) .y)

def homog (x a d : Expr) : ℕ → Rows → Expr
  | _, [] => .c 0
  | j, [row] => .mul (univ x row) (.pow d j)
  | j, row::tail => .add (.mul (univ x row) (.pow d j)) (.mul a (homog x a d (j-1) tail))

end A066023.Kronecker
