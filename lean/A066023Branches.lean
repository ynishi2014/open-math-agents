import Mathlib

/-!
# Cyclotomic branches in OEIS A066023

When (m+1)/(n+1) is integral, each prime power of Φ₁₄(n) can select
one of seven residues of that ratio. Inside the conjectured gap, selecting
at most two different residues cannot account for the full divisor.
-/

namespace A066023.Branches

def phi (x : ℤ) := x^6-x^5+x^4-x^3+x^2-x+1

/-- The seven residues s_j = ∑_{k<j} (−x)^k. -/
def root (x : ℤ) : Fin 7 → ℤ :=
  ![0, 1, 1-x, x^2-x+1, -x^3+x^2-x+1,
    x^4-x^3+x^2-x+1, -x^5+x^4-x^3+x^2-x+1]

private def affine (x : ℤ) : Fin 7 → ℤ × ℤ :=
  ![(1,0), (1,-1), (1,x-1), (-1,x^2-x+1), (1,x^3-x^2+x-1),
    (x^2,1-x), (x,-1)]

private def weight (x : ℤ) : Fin 7 → ℤ := ![1,1,1,-1,1,x^2,x]
private def adjustment : Fin 7 → ℤ := ![0,0,0,0,0,1,-1]

private theorem affine_identity (x t : ℤ) (i : Fin 7) :
    (affine x i).1*t+(affine x i).2 =
      weight x i*(t-root x i)+adjustment i*phi x := by
  fin_cases i <;> simp [affine, weight, adjustment, root, phi, Matrix.cons_val] <;> ring

private def quad (x : ℤ) (i j : Fin 7) : ℤ × ℤ × ℤ :=
  if i=4 ∧ j=5 then
    (-1, x^4-2*x^3+2*x^2-2*x+2, x^5-2*x^4+2*x^3-x^2)
  else if i=5 ∧ j=6 then
    (x^2, 1-2*x, x^5-x^4+x^3-x^2+x)
  else
    let (a,b) := affine x i
    let (c,d) := affine x j
    (a*c, a*d+b*c, b*d)

private def eval (q : ℤ × ℤ × ℤ) (t : ℤ) := q.1*t^2+q.2.1*t+q.2.2

private theorem capture (x t : ℤ) (i j : Fin 7)
    (hd : phi x ∣ (t-root x i)*(t-root x j)) : phi x ∣ eval (quad x i j) t := by
  obtain ⟨k,hk⟩ := hd
  by_cases h : i=4 ∧ j=5
  · obtain ⟨rfl,rfl⟩ := h
    refine ⟨-k+(1-x), ?_⟩
    simp [eval, quad, root, Matrix.cons_val] at *
    unfold phi at *
    linear_combination -hk
  by_cases h' : i=5 ∧ j=6
  · obtain ⟨rfl,rfl⟩ := h'
    refine ⟨x^2*k+(-t*x+t+x^5-x^4+x^3-x^2+x), ?_⟩
    simp [eval, quad, root, Matrix.cons_val] at *
    unfold phi at *
    linear_combination x^2*hk
  · let A := weight x i
    let B := weight x j
    let C := adjustment i
    let D := adjustment j
    refine ⟨A*B*k + A*(t-root x i)*D+C*B*(t-root x j)+C*D*phi x, ?_⟩
    have product : eval (quad x i j) t =
        ((affine x i).1*t+(affine x i).2)*((affine x j).1*t+(affine x j).2) := by
      simp [eval, quad, h, h']
      ring
    rw [product, affine_identity, affine_identity]
    dsimp only [A,B,C,D]
    linear_combination weight x i * weight x j * hk

private lemma quadratic_sign (q : ℤ × ℤ × ℤ) (u t : ℤ)
    (hu : 2 < u) (hl : 2 ≤ t) (hr : t ≤ u) (hlow : 0 ≤ eval q 2)
    (hmix : 0 ≤ eval q 2+eval q u-q.1*(u-2)^2) (hhigh : 0 ≤ eval q u) :
    0 ≤ eval q t := by
  have e : (u-2)^2 * eval q t =
      (u-t)^2 * eval q 2 + (u-t)*(t-2)*(eval q 2+eval q u-q.1*(u-2)^2) +
      (t-2)^2 * eval q u := by unfold eval; ring
  have hh : 0 ≤ (u-2)^2 * eval q t := by
    rw [e]
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hlow)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)) hmix))
      (mul_nonneg (sq_nonneg _) hhigh)
  exact nonneg_of_mul_nonneg_right hh (sq_pos_of_pos (sub_pos.mpr hu))

private def below (q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (q.1,q.2.1,q.2.2-1)
private def above (x : ℤ) (q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (-q.1,-q.2.1,phi x-1-q.2.2)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private lemma endpoints (a : ℕ) (i j : Fin 7) (hij : i < j) :
    let x := (a:ℤ)+3
    let u := x^2-x
    let q := quad x i j
    ∀ z ∈ [below q, above x q], 0 ≤ eval z 2 ∧
      0 ≤ eval z 2+eval z u-z.1*(u-2)^2 ∧ 0 ≤ eval z u := by
  dsimp only
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  fin_cases i <;> fin_cases j
  all_goals try exact False.elim ((by decide : ¬ _) hij)
  all_goals rcases hz with rfl | rfl
  all_goals simp [below, above, eval, quad, affine, phi, Matrix.cons_val]
  all_goals repeat' apply And.intro
  all_goals first | apply sub_nonneg.mp | apply sub_pos.mp
  all_goals (ring_nf; positivity)

/-- Two distinct exponent classes cannot cover Φ₁₄(n) in the integral branch. -/
theorem no_two_branches {n t : ℕ} (hn : 2 ≤ n) (hl : 2 ≤ t)
    (hr : t+n ≤ n^2) (i j : Fin 7) (hij : i < j) :
    ¬ phi n ∣ ((t:ℤ)-root n i)*(t-root n j) := by
  intro hd
  have hv := capture n t i j hd
  by_cases hn2 : n=2
  · subst n
    have ht : t=2 := by omega
    subst t
    exact (by decide : ∀ i j : Fin 7, i<j → ¬ phi 2 ∣ (2-root 2 i)*(2-root 2 j)) i j hij hd
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  have hx : (n:ℤ) = (a:ℤ)+3 := by rw [ha]; push_cast; ring
  let u := (n:ℤ)^2-n
  let q := quad n i j
  have u2 : 2<u := by rw [show u=(n:ℤ)^2-n by rfl,hx]; nlinarith [sq_nonneg (a:ℤ)]
  have lo : 2 ≤ (t:ℤ) := by exact_mod_cast hl
  have hi : (t:ℤ) ≤ u := by
    have hri : (t:ℤ)+n ≤ (n:ℤ)^2 := by exact_mod_cast hr
    dsimp only [u]; omega
  have ep := endpoints a i j hij
  rw [←hx] at ep
  have low := ep (below q) (by simp [q])
  have high := ep (above n q) (by simp [q])
  have hp1 := quadratic_sign _ _ _ u2 lo hi low.1 low.2.1 low.2.2
  have hp2 := quadratic_sign _ _ _ u2 lo hi high.1 high.2.1 high.2.2
  have hb : 0 < eval q t ∧ eval q t < phi n := by
    dsimp [below, above, eval] at hp1 hp2 ⊢
    constructor <;> linarith
  exact (not_lt_of_ge (Int.le_of_dvd hb.1 hv)) hb.2

private def geom (x : ℤ) (k : ℕ) := ∑ i ∈ Finset.range k, (-x)^i

private theorem root_eq_geom (x : ℤ) (i : Fin 7) : root x i = geom x i.val := by
  fin_cases i <;> simp [root, geom, Matrix.cons_val, Finset.sum_range_succ] <;> ring

theorem separates (x : ℤ) (i j : Fin 7) (hij : i < j) :
    IsCoprime (root x j - root x i) (phi x) := by
  have base : IsCoprime (-x) (phi x) := by
    refine ⟨x^5-x^4+x^3-x^2+x-1, 1, ?_⟩
    unfold phi; ring
  have small (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 6) : IsCoprime (geom x k) (phi x) := by
    interval_cases k
    · exact ⟨1,0,by simp [geom]⟩
    · exact ⟨x^5+x^3+x,1,by simp [geom, phi, Finset.sum_range_succ]; ring⟩
    · exact ⟨x-x^4,1,by simp [geom, phi, Finset.sum_range_succ]; ring⟩
    · exact ⟨x^4+1,x,by simp [geom, phi, Finset.sum_range_succ]; ring⟩
    · exact ⟨1-x^5-x^3,x^3+x,by simp [geom, phi, Finset.sum_range_succ]; ring⟩
    · exact ⟨x,1,by simp [geom, phi, Finset.sum_range_succ]; ring⟩
  let d := j.val - i.val
  have hi : i.val+d=j.val := by dsimp [d]; omega
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  have hd6 : d ≤ 6 := by dsimp [d]; omega
  have heq : geom x j.val - geom x i.val = (-x)^i.val * geom x d := by
    rw [←hi]
    simp [geom, Finset.sum_range_add, pow_add, Finset.mul_sum]
  rw [root_eq_geom, root_eq_geom, heq]
  exact base.pow_left.mul_left (small d hd1 hd6)

private theorem seven_branch (x t : ℤ) (hd : (7:ℤ) ∣ phi x) :
    ∃ i : Fin 7, (7:ℤ) ∣ t-root x i := by
  let vals (z : ZMod 7) : Fin 7 → ZMod 7 :=
    ![0,1,1-z,z^2-z+1,-z^3+z^2-z+1,z^4-z^3+z^2-z+1,-z^5+z^4-z^3+z^2-z+1]
  have hcast (i : Fin 7) : (root x i : ZMod 7) = vals (x:ZMod 7) i := by
    fin_cases i <;> simp [root, vals, Matrix.cons_val]
  have hphi := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  unfold phi at hphi
  push_cast at hphi
  have hz : ∀ x t : ZMod 7, x^6-x^5+x^4-x^3+x^2-x+1=0 →
      ∃ i : Fin 7, t=vals x i := by decide
  obtain ⟨i,hi⟩ := hz x t hphi
  refine ⟨i,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast; rw [hcast,hi,sub_self]

theorem seven_square_free (x : ℤ) : ¬ (49:ℤ) ∣ phi x := by
  intro hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  unfold phi at hz
  push_cast at hz
  exact (by decide : ∀ x : ZMod 49, x^6-x^5+x^4-x^3+x^2-x+1≠0) x hz

private theorem split_root_product (x t : ℤ) :
    ((x+1)*t-1)^7+1 =
      (x+1)^7*(∏ i : Fin 7, (t-root x i)) + phi x*(
      (-1)*((x+1)*t)^6 +
      (x^5 + x^3 + x + 6)*((x+1)*t)^5 +
      (x^9 + x^7 - x^6 - 4 * x^5 - 4 * x^3 - 5 * x - 15)*((x+1)*t)^4 +
      (-x^12 - x^10 - 3 * x^9 - x^8 - 4 * x^7 + 3 * x^6 + 6 * x^5 + 6 * x^3 + 10 * x + 20)*((x+1)*t)^3 +
      (-x^14 + 2 * x^12 + 2 * x^10 + 3 * x^9 + 3 * x^8 + 6 * x^7 - 3 * x^6 - 4 * x^5 - 4 * x^3 - 10 * x - 15)*((x+1)*t)^2 +
      (x^15 + 2 * x^14 - x^12 - x^10 - x^9 - 3 * x^8 - 4 * x^7 + x^6 + x^5 + x^3 + 5 * x + 6)*((x+1)*t)^1) := by
  simp [Fin.prod_univ_succ, root, phi]
  ring

/-- Every prime power in the cyclotomic factor chooses a single exponent class. -/
theorem prime_power_branch_local {x t : ℤ} {p e : ℕ} (hp : p.Prime)
    (hf : (p:ℤ)^e ∣ phi x) (hd : (p:ℤ)^e ∣ ((x+1)*t-1)^7+1) :
    ∃ i : Fin 7, (p:ℤ)^e ∣ t-root x i := by
  cases e with
  | zero => exact ⟨0,by simp⟩
  | succ e =>
    have pp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpow : (p:ℤ) ∣ (p:ℤ)^(e+1) := dvd_pow_self _ (by omega)
    have hpf := hpow.trans hf
    by_cases h7 : p=7
    · subst p
      have he : e=0 := by
        by_contra! hh
        exact seven_square_free x ((show (7:ℤ)^2 ∣ 7^(e+1) from
          pow_dvd_pow _ (by omega)).trans hf)
      subst e
      simpa using seven_branch x t hpf
    have hlin : ¬ (p:ℤ) ∣ x+1 := by
      intro hx
      have hdiv : (p:ℤ) ∣ (7:ℤ) := by
        rw [show (7:ℤ) = phi x-(x+1)*(x^5-2*x^4+3*x^3-4*x^2+5*x-6) by unfold phi; ring]
        exact dvd_sub hpf (dvd_mul_of_dvd_left hx _)
      exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast hdiv))
    have hprod : (p:ℤ)^(e+1) ∣ ∏ i : Fin 7, (t-root x i) := by
      have hh := hd
      rw [split_root_product] at hh
      have hrest := (dvd_add_left (dvd_mul_of_dvd_left hf _)).mp hh
      exact pp.pow_dvd_of_dvd_mul_left _ (fun h => hlin (pp.dvd_of_dvd_pow h)) hrest
    obtain ⟨i,_,hi⟩ := (pp.dvd_finsetProd_iff _).mp (hpow.trans hprod)
    have he : ¬ (p:ℤ) ∣ ∏ j ∈ Finset.univ.erase i, (t-root x j) := by
      apply pp.not_dvd_finsetProd
      intro j hj hj'
      have hne := (Finset.mem_erase.mp hj).1
      have hn {a b : Fin 7} (hab : a<b) (ha : (p:ℤ) ∣ t-root x a)
          (hb : (p:ℤ) ∣ t-root x b) : False := by
        obtain ⟨u,v,huv⟩ := separates x a b hab
        have delta : (p:ℤ) ∣ root x b-root x a := by
          rw [show root x b-root x a=(t-root x a)-(t-root x b) by ring]
          exact dvd_sub ha hb
        apply pp.not_dvd_one
        rw [←huv]
        exact dvd_add (dvd_mul_of_dvd_right delta _) (dvd_mul_of_dvd_right hpf _)
      rcases lt_or_gt_of_ne hne with h | h
      · exact hn h hj' hi
      · exact hn h hi hj'
    refine ⟨i,pp.pow_dvd_of_dvd_mul_right _ he ?_⟩
    rwa [Finset.mul_prod_erase _ (fun j : Fin 7 => t-root x j) (Finset.mem_univ i)]


theorem prime_power_branch {x t : ℤ} {p e : ℕ} (hp : p.Prime)
    (hf : (p:ℤ)^e ∣ phi x) (hd : x^7+1 ∣ ((x+1)*t-1)^7+1) :
    ∃ i : Fin 7, (p:ℤ)^e ∣ t-root x i := by
  have h : phi x ∣ x^7+1 := ⟨x+1,by unfold phi; ring⟩
  exact prime_power_branch_local hp hf ((hf.trans h).trans hd)


/-- The unshifted branches are the seven residues −(−n)^j. -/
def rawRoot (x : ℤ) (i : Fin 7) := -(-x)^i.val

lemma raw_root_relation (x : ℤ) (i : Fin 7) :
    (x+1)*root x i = 1+rawRoot x i := by
  fin_cases i <;> simp [root,rawRoot,Matrix.cons_val] <;> ring

/-- The seven residues also describe a prime power without an integral shifted ratio. -/
theorem raw_prime_power_branch {n m p e : ℕ} (hp : p.Prime)
    (hf : (p:ℤ)^e ∣ phi n) (hd : (p:ℤ)^e ∣ (m:ℤ)^7+1) :
    ∃ i : Fin 7, (p:ℤ)^e ∣ (m:ℤ)-rawRoot n i := by
  cases e with
  | zero => exact ⟨0,by simp⟩
  | succ e =>
    have pdiv : (p:ℤ) ∣ (p:ℤ)^(e+1) := dvd_pow_self _ (by omega)
    by_cases h7 : p=7
    · subst p
      have he : e=0 := by
        by_contra! h
        exact seven_square_free n ((show (7:ℤ)^2 ∣ 7^(e+1) from pow_dvd_pow _ (by omega)).trans hf)
      subst e
      refine ⟨0,?_⟩
      simp only [zero_add,pow_one] at hd ⊢
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      push_cast at hz
      have hm := (by decide : ∀ x : ZMod 7, x^7+1=0 → x+1=0) m hz
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa [rawRoot] using hm
    have hlin : ¬ p ∣ n+1 := by
      intro h
      have h' : (p:ℤ) ∣ (n:ℤ)+1 := by exact_mod_cast h
      have hf' := pdiv.trans hf
      have hdiv : (p:ℤ) ∣ 7 := by
        let x : ℤ := n
        rw [show (7:ℤ)=phi x-(x+1)*(x^5-2*x^4+3*x^3-4*x^2+5*x-6) by unfold phi;ring]
        exact dvd_sub hf' (dvd_mul_of_dvd_left h' _)
      exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast hdiv))
    have hg : IsCoprime ((n:ℤ)+1) ((p:ℤ)^(e+1)) := by
      have h := ((hp.coprime_iff_not_dvd.mpr hlin).symm.isCoprime).pow_right (n:=e+1)
      simpa only [Nat.cast_add,Nat.cast_one] using h
    obtain ⟨a,b,hab⟩ := hg
    let t := a*((m:ℤ)+1)
    have hcon : ((n:ℤ)+1)*t-1 ≡ m [ZMOD (p:ℤ)^(e+1)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨b*((m:ℤ)+1),?_⟩
      dsimp only [t]
      linear_combination -((m:ℤ)+1)*hab
    have hlocal := Int.modEq_zero_iff_dvd.mp
      (((hcon.pow 7).add_right 1).trans (Int.modEq_zero_iff_dvd.mpr hd))
    obtain ⟨i,k,hk⟩ := prime_power_branch_local hp hf hlocal
    obtain ⟨v,hv⟩ := hcon.dvd
    refine ⟨i, v+((n:ℤ)+1)*k, ?_⟩
    linear_combination hv + ((n:ℤ)+1)*hk + raw_root_relation n i

private theorem no_single_branch {n t : ℕ} (hn : 2 ≤ n) (hl : 2 ≤ t)
    (hr : t+n ≤ n^2) (i : Fin 7) : ¬ phi n ∣ (t:ℤ)-root n i := by
  intro hv
  by_cases h : i=0
  · subst i
    exact no_two_branches hn hl hr 0 1 (by decide) (dvd_mul_of_dvd_left hv _)
  · exact no_two_branches hn hl hr 0 i (by omega) (dvd_mul_of_dvd_right hv _)

/-- In the integral-ratio branch, a counterexample needs at least three
distinct prime divisors of Φ₁₄(n). Either exponent is allowed to be zero. -/
theorem no_two_prime_powers {n m t p q a b : ℕ} (hn : 2 ≤ n) (hl : n < m)
    (hr : m < n^3) (hm : m+1=t*(n+1)) (hp : p.Prime) (hq : q.Prime)
    (hfac : phi n = (p:ℤ)^a*(q:ℤ)^b) : ¬ n^7+1 ∣ m^7+1 := by
  intro hdiv
  have hmi : (m:ℤ)+1=(t:ℤ)*((n:ℤ)+1) := by exact_mod_cast hm
  have h1 : (n:ℤ) < m := by exact_mod_cast hl
  have h2 : (m:ℤ) < (n:ℤ)^3 := by exact_mod_cast hr
  have h3 : (1:ℤ) < t := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℤ)+1)
    linarith
  have h4 : (t:ℤ) < (n:ℤ)^2-n+1 := by
    apply (mul_lt_mul_iff_left₀ (show (0:ℤ)<n+1 by positivity)).mp
    nlinarith only [hmi,h2]
  have ht : 2 ≤ t := by omega
  have htn : t+n ≤ n^2 := by exact_mod_cast (show (t:ℤ)+n ≤ (n:ℤ)^2 by omega)
  have hm' : ((n:ℤ)+1)*t-1=m := by nlinarith only [hmi]
  have hd : (n:ℤ)^7+1 ∣ (((n:ℤ)+1)*t-1)^7+1 := by rw [hm']; exact_mod_cast hdiv
  by_cases he : p=q
  · subst q
    rw [←pow_add] at hfac
    obtain ⟨i,hi⟩ := prime_power_branch hp (dvd_of_eq hfac.symm) hd
    exact no_single_branch hn ht htn i (hfac.symm ▸ hi)
  have hf : (p:ℤ)^a ∣ phi n := by rw [hfac]; exact dvd_mul_right _ _
  have hg : (q:ℤ)^b ∣ phi n := by rw [hfac]; exact dvd_mul_left _ _
  obtain ⟨i,hi⟩ := prime_power_branch hp hf hd
  obtain ⟨j,hj⟩ := prime_power_branch hq hg hd
  rcases lt_trichotomy i j with hij | hij | hij
  · apply no_two_branches hn ht htn i j hij
    rw [hfac]; exact mul_dvd_mul hi hj
  · subst j
    have hc : IsCoprime ((p:ℤ)^a) ((q:ℤ)^b) :=
      ((Nat.coprime_primes hp hq).mpr he).isCoprime.pow
    apply no_single_branch hn ht htn i
    rw [hfac]; exact hc.mul_dvd hi hj
  · apply no_two_branches hn ht htn j i hij
    rw [hfac, mul_comm _ ((q:ℤ)^b)]; exact mul_dvd_mul hj hi

end A066023.Branches
