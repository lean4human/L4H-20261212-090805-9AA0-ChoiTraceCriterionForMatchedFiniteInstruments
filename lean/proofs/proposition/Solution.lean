import Target
import ChoiCompression

open scoped Matrix BigOperators

theorem wishpool_solution : wishpool_target_prop := by
  intro I O A B I' O' _ _ _ _ _ _ _ _ _ _ J U V J' U' V' e hU hV hU' hV'
  let C := ChoiCompression.compressed J U V
  let C' := ChoiCompression.compressed J' U' V'
  constructor
  · rintro ⟨hchoi, htrace⟩
    change ∀ a, matchedFiniteChoi (C a) = matchedFiniteChoi (C' (e a)) at hchoi
    change (∑ a, (matchedFiniteChoi (C a)).trace) = (Fintype.card A : ℂ) at htrace
    have htrace' : (∑ b, (matchedFiniteChoi (C' b)).trace) = (Fintype.card A : ℂ) := by
      rw [← e.sum_comp (fun b => (matchedFiniteChoi (C' b)).trace)]
      simpa only [← hchoi] using htrace
    obtain ⟨hnorm, hactual⟩ := ChoiCompression.normalized_with_trace J U V hU hV htrace
    obtain ⟨_, hactual'⟩ := ChoiCompression.normalized_with_trace J' U' V' hU' hV' htrace'
    let L : MatchedFiniteKrausInstrument A B := ⟨J.outcomes, J.hidden, C, hnorm⟩
    refine ⟨L, Equiv.refl _, fun a X => ⟨hactual a X, ?_⟩, ?_⟩
    · have halign := (ChoiCompression.choi_iff_branch (C a) (C' (e a))).mp (hchoi a) X
      change _ = V' (e a) * matchedFiniteBranch (C a) X * (V' (e a))ᴴ
      rw [halign]
      exact hactual' (e a) X
    · intro L' f' hL' a X
      exact (ChoiCompression.left_inverse J U V a (hV a) (L'.kraus (f' a)) (hL' a) X).symm
  · rintro ⟨L, f, hactual, _⟩
    have hL (a : Fin J.outcomes) : matchedFiniteChoi (C a) = matchedFiniteChoi (L.kraus (f a)) :=
      (ChoiCompression.choi_iff_branch _ _).mpr
        (ChoiCompression.left_inverse J U V a (hV a) _ (fun X => (hactual a X).1))
    have hR (a : Fin J.outcomes) : matchedFiniteChoi (C' (e a)) = matchedFiniteChoi (L.kraus (f a)) :=
      (ChoiCompression.choi_iff_branch _ _).mpr
        (ChoiCompression.left_inverse J' U' V' (e a) (hV' (e a)) _ (fun X => (hactual a X).2))
    refine ⟨fun a => (hL a).trans (hR a).symm, ?_⟩
    change (∑ a, (matchedFiniteChoi (C a)).trace) = (Fintype.card A : ℂ)
    simp_rw [hL, ChoiCompression.choi_trace]
    rw [f.sum_comp (fun b => ∑ m, ((L.kraus b m)ᴴ * L.kraus b m).trace)]
    simpa only [Matrix.trace_sum, Matrix.trace_one] using congrArg Matrix.trace L.normalized
