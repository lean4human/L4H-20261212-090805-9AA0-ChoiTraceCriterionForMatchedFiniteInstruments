import Target

open scoped BigOperators Matrix ComplexOrder

namespace ChoiCompression

private theorem branch_entry {A B H : Type*} [Fintype A] [Fintype H]
    (K : H → Matrix B A ℂ) (X : Matrix A A ℂ) (b d : B) :
    matchedFiniteBranch K X b d =
      ∑ i, ∑ j, matchedFiniteChoi K (b, i) (d, j) * X i j := by
  simp only [matchedFiniteBranch, matchedFiniteChoi, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Matrix.mul_assoc, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun h _ => ?_))
  ring

theorem choi_iff_branch {A B H H' : Type*} [Fintype A] [Fintype H] [Fintype H']
    (K : H → Matrix B A ℂ) (L : H' → Matrix B A ℂ) :
    matchedFiniteChoi K = matchedFiniteChoi L ↔
      ∀ X : Matrix A A ℂ, matchedFiniteBranch K X = matchedFiniteBranch L X := by
  constructor
  · intro h X
    ext b d
    rw [branch_entry, branch_entry, h]
  · intro h
    classical
    ext ⟨b, i⟩ ⟨d, j⟩
    have he := congrArg (fun Y : Matrix B B ℂ => Y b d) (h (Matrix.single i j 1))
    simp only [branch_entry] at he
    simpa [Matrix.single_apply, mul_ite, ite_and, Finset.sum_ite_eq] using he

theorem choi_trace {A B H : Type*} [Fintype A] [Fintype B] [Fintype H]
    (K : H → Matrix B A ℂ) :
    (matchedFiniteChoi K).trace = ∑ h, ((K h)ᴴ * K h).trace := by
  simp only [matchedFiniteChoi, Matrix.trace_sum, Matrix.trace_vecMulVec,
    dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Matrix.trace_mul_comm (K h)ᴴ (K h)]
  rfl

variable {I O A B : Type*} [Fintype I] [Fintype O] [Fintype A] [Fintype B]
  [DecidableEq I] [DecidableEq A]
  (J : MatchedFiniteKrausInstrument I O) (U : Matrix I A ℂ)
  (V : Fin J.outcomes → Matrix O B ℂ)

def compressed (a : Fin J.outcomes) (m : Fin J.hidden) : Matrix B A ℂ :=
  (V a)ᴴ * J.kraus a m * U

omit [DecidableEq A] in
theorem left_inverse [DecidableEq B] (a : Fin J.outcomes) (hV : (V a)ᴴ * V a = 1)
    {H : Type*} [Fintype H] (K : H → Matrix B A ℂ)
    (h : ∀ X : Matrix A A ℂ, matchedFiniteBranch (J.kraus a) (U * X * Uᴴ) =
      V a * matchedFiniteBranch K X * (V a)ᴴ) (X : Matrix A A ℂ) :
    matchedFiniteBranch (compressed J U V a) X = matchedFiniteBranch K X := by
  calc
    _ = (V a)ᴴ * matchedFiniteBranch (J.kraus a) (U * X * Uᴴ) * V a := by
      simp only [matchedFiniteBranch, compressed, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by
      rw [h X]
      simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hV, Matrix.one_mul]

private theorem complement_gram [DecidableEq O] [DecidableEq B]
    (W : Matrix O B ℂ) (h : Wᴴ * W = 1) :
    (1 - W * Wᴴ)ᴴ * (1 - W * Wᴴ) = 1 - W * Wᴴ := by
  have hidem : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W Wᴴ, h, Matrix.one_mul]
  rw [Matrix.conjTranspose_sub]
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hidem, sub_self, sub_zero]

private def remainder [DecidableEq O] (a : Fin J.outcomes) (m : Fin J.hidden) :
    Matrix O A ℂ := (1 - V a * (V a)ᴴ) * (J.kraus a m * U)

omit [Fintype A] [DecidableEq A] in
private theorem decomposition [DecidableEq O] [DecidableEq B] (a : Fin J.outcomes)
    (m : Fin J.hidden) (hV : (V a)ᴴ * V a = 1) :
    (compressed J U V a m)ᴴ * compressed J U V a m +
        (remainder J U V a m)ᴴ * remainder J U V a m =
      Uᴴ * ((J.kraus a m)ᴴ * J.kraus a m) * U := by
  let T := J.kraus a m * U
  have hcomp : compressed J U V a m = (V a)ᴴ * T :=
    Matrix.mul_assoc _ _ _
  rw [hcomp, remainder]
  change ((V a)ᴴ * T)ᴴ * ((V a)ᴴ * T) +
      ((1 - V a * (V a)ᴴ) * T)ᴴ * ((1 - V a * (V a)ᴴ) * T) = _
  calc
    _ = Tᴴ * ((V a * (V a)ᴴ) + (1 - V a * (V a)ᴴ)ᴴ * (1 - V a * (V a)ᴴ)) * T := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Tᴴ * T := by rw [complement_gram (V a) hV, add_sub_cancel, Matrix.mul_one]
    _ = _ := by simp only [T, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem normalized_with_trace [DecidableEq B]
    (hU : Uᴴ * U = 1) (hV : ∀ a, (V a)ᴴ * V a = 1)
    (hTrace : (∑ a, (matchedFiniteChoi (compressed J U V a)).trace) = (Fintype.card A : ℂ)) :
    (∑ a, ∑ m, (compressed J U V a m)ᴴ * compressed J U V a m) = 1 ∧
    ∀ a (X : Matrix A A ℂ),
      matchedFiniteBranch (J.kraus a) (U * X * Uᴴ) =
        V a * matchedFiniteBranch (compressed J U V a) X * (V a)ᴴ := by
  classical
  let G : Fin J.outcomes → Fin J.hidden → Matrix A A ℂ :=
    fun a m => (compressed J U V a m)ᴴ * compressed J U V a m
  let R : Fin J.outcomes → Fin J.hidden → Matrix A A ℂ :=
    fun a m => (remainder J U V a m)ᴴ * remainder J U V a m
  have hpair a m : G a m + R a m = Uᴴ * ((J.kraus a m)ᴴ * J.kraus a m) * U :=
    decomposition J U V a m (hV a)
  have htotal : (∑ a, ∑ m, G a m) + (∑ a, ∑ m, R a m) = 1 := by
    simp only [← Finset.sum_add_distrib, hpair, ← Matrix.sum_mul, ← Matrix.mul_sum,
      J.normalized, Matrix.mul_one, hU]
  have hsum := congrArg Matrix.trace htotal
  have hG : (∑ a, ∑ m, (G a m).trace) = (Fintype.card A : ℂ) := by
    simpa only [G, choi_trace] using hTrace
  simp only [Matrix.trace_add, Matrix.trace_sum, Matrix.trace_one, hG, add_eq_left] at hsum
  have hnonneg a m : 0 ≤ (R a m).trace :=
    (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  have hzero a m : remainder J U V a m = 0 := by
    have ha : (∑ k, (R a k).trace) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnonneg i j))).mp
        hsum a (Finset.mem_univ a)
    have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnonneg a k)).mp ha m
      (Finset.mem_univ m)
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hm
  refine ⟨by simpa only [R, hzero, Matrix.mul_zero, Finset.sum_const_zero, add_zero] using htotal,
    fun a X => ?_⟩
  have hfactor (m : Fin J.hidden) : J.kraus a m * U = V a * compressed J U V a m := by
    have hm := hzero a m
    rw [remainder, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hm
    simpa only [compressed, Matrix.mul_assoc] using hm
  calc
    _ = ∑ m, (J.kraus a m * U) * X * (J.kraus a m * U)ᴴ := by
      simp only [matchedFiniteBranch, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      simp only [hfactor, matchedFiniteBranch, Matrix.conjTranspose_mul, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_assoc]

end ChoiCompression
