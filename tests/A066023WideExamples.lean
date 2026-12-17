import A066023WideTwelfth

open A066023.Parametric Polynomial Filter

example {G H : ℚ[X]} (d : G.natDegree = 10) (e : H.natDegree ≤ 30)
    (dv : G^7-1 ∣ H^7-1) : H=1 ∨ H=G ∨ H=G^2 ∨ H=G^3 :=
  classification_degree_ten G H d e dv

example {G H : ℚ[X]} (d : G.natDegree = 11) (e : H.natDegree ≤ 33)
    (dv : G^7-1 ∣ H^7-1) : H=1 ∨ H=G ∨ H=G^2 ∨ H=G^3 :=
  classification_degree_eleven G H d e dv

example {G H : ℚ[X]} (pos : 0 < G.natDegree) (d : G.natDegree ≤ 11)
    (e : H.natDegree ≤ 3*G.natDegree) (dv : G^7-1 ∣ H^7-1) :
    H=1 ∨ H=G ∨ H=G^2 ∨ H=G^3 :=
  classify_unity_through_eleven pos d e dv

example {g f : ℚ[X]} (pos : 0 < g.natDegree) (d : g.natDegree ≤ 11)
    (e : f.natDegree ≤ 3*g.natDegree) (dv : g^7+1 ∣ f^7+1) :
    f = -1 ∨ f = g ∨ f = -g^2 ∨ f = g^3 :=
  classify_plus_through_eleven pos d e dv

-- Both endpoints of the output degree interval really occur.
example : (1 : ℚ[X]).natDegree = 0 ∧ ((X : ℚ[X])^11)^7-1 ∣ (1 : ℚ[X])^7-1 := by
  simp

example : (((X : ℚ[X])^11)^3).natDegree = 33 ∧
    ((X : ℚ[X])^11)^7-1 ∣ (((X : ℚ[X])^11)^3)^7-1 := by
  constructor
  · rw [natDegree_pow,natDegree_X_pow]
  · refine ⟨((X^11)^7)^2+(X^11)^7+1, ?_⟩
    ring

example {g f : ℚ[X]} (hg : g.natDegree ≤ 11) : (curveIntegerPairs g f).Finite := by
  by_contra h
  have := degree_floor_twelve g f h
  omega

example (cover : PoleCover curveIntermediate) :
    (fun N : ℕ => ((curveExceptions N).ncard : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(1/12 : ℝ)) :=
  (curve_twelfth_from_cover cover).2

