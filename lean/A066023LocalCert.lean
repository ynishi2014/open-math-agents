import A066023PolyTools
import A066023Branches

namespace A066023.Kronecker
open _root_.A066023.Kronecker.Expr
set_option linter.constructorNameAsVariable false

def checkZero (e : Expr) (bits : ℕ := 512) (s : ℕ := 83) : Bool :=
  let B : ℤ := 2^bits
  decide (e.degreeX<s ∧ 0 < B ∧ e.bound < B ∧ e.ev B (B^s)=0)

theorem checkZero_sound {R : Type*} [CommRing R] {e : Expr} {bits s : ℕ} (h : checkZero e bits s=true) (x y : R) :
    e.ev x y=0 := by
  unfold checkZero at h
  rw [decide_eq_true_eq] at h
  exact zero_of_encoding _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2 _ _

theorem equal_of_check {R : Type*} [CommRing R] {f g : Expr} {bits s : ℕ} (h : checkZero (subE f g) bits s=true) (x y : R) :
    f.ev x y=g.ev x y := by
  simpa [subE,negE,ev,←sub_eq_add_neg,sub_eq_zero] using checkZero_sound h x y

theorem horner_ev {R : Type*} [CommRing R] (f : Expr) (v : List Expr) (a b : R) :
    (horner f v).ev a b=v.foldr (fun c s => c.ev a b+ f.ev a b*s) 0 := by
  induction v with
  | nil => simp [horner,ev]
  | cons q v ih => cases v <;> simp_all [horner,ev]

theorem polynomial_comp {R : Type*} [CommRing R] (v : Rows) (f g : Expr) (a b : R) :
    (polynomial v f g).ev a b=(polynomial v .x .y).ev (f.ev a b) (g.ev a b) := by
  have un (q : List ℤ) : (univ f q).ev a b = (univ .x q).ev (f.ev a b) (g.ev a b) := by
    simp [univ,horner_ev,List.foldr_map,ev]
  induction v with
  | nil => simp [polynomial,horner,ev]
  | cons q v ih =>
    simp only [polynomial,horner_ev,List.foldr_map] at ih ⊢
    simp only [List.foldr_cons, un, ev]

def localRhs (F : Expr) : ℕ → Rows → Expr
  | _, [] => .c 0
  | k, a::v => .add (.mul (univ .x a) (.pow F k)) (.mul .y (localRhs F (k-1) v))

theorem localRhs_dvd (F : Expr) (a z q : ℤ) (hf : q∣F.ev a z) (hz : q∣z) (n : ℕ) (v : Rows) :
    q^n ∣ (localRhs F n v).ev a z := by
  induction v generalizing n with
  | nil => simp [localRhs,ev]
  | cons c v ih =>
    simp only [localRhs,ev]
    apply dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hf n) _)
    cases n with
    | zero => simp
    | succ k =>
      rw [pow_succ']
      exact mul_dvd_mul hz (ih k)

def rootE (j : ℕ) := negE (.pow (negE .x) j)
def cycloCert (v : Rows) (j order : ℕ) (q : Rows) := checkZero
    (subE (polynomial v .x (.add .y (rootE j))) (localRhs (phi .x) order q)) 256 165
def linearCert (v : Rows) (order : ℕ) (q : Rows) := checkZero
    (subE (polynomial v (.add .y (.c (-1))) .x) (localRhs (.add (.pow .x 7) (.c 1)) order q)) 256 32

theorem phi_ev {R : Type*} [CommRing R] (a b : R) : (phi .x).ev a b=a^6-a^5+a^4-a^3+a^2-a+1 := by
  simp [phi,univ,horner,ev];ring

theorem cycloCert_sound {v q : Rows} {j order : ℕ} (h : cycloCert v j order q=true) (n m p : ℤ)
    (hf : p∣Branches.phi n) (hy : p∣m-(-(-n)^j)) :
    p^order ∣ (polynomial v .x .y).ev n m := by
  let z := m-(-(-n)^j)
  have hd := localRhs_dvd (phi .x) n z p (by simpa [phi_ev,Branches.phi] using hf) hy order q
  rw [←equal_of_check h n z,polynomial_comp] at hd
  simpa [rootE,negE,ev,z] using hd

theorem linearCert_sound {v q : Rows} {order : ℕ} (h : linearCert v order q=true) (n m p : ℤ)
    (hf : p∣m^7+1) (hy : p∣n+1) : p^order ∣ (polynomial v .x .y).ev n m := by
  have hd := localRhs_dvd (.add (.pow .x 7) (.c 1)) m (n+1) p (by simpa [ev] using hf) hy order q
  rw [←equal_of_check h m (n+1),polynomial_comp] at hd
  simpa [ev] using hd

end A066023.Kronecker
