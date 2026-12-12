-- trureturing-ref: 9cefd19ed60c59d6bd0a4831acdfc702c167234b
import Target
import D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedFiniteInstrument

open scoped BigOperators Matrix
open D5.S3.Quantum.Dynamics.FiniteCausalPortGraph (Instrument branch)
open D5.S3.Quantum.Dynamics.FiniteCausalPortGraph.MatchedFiniteInstrument
  (common_normalized_compression_iff)
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)

private def upstreamInstrument {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    (J : MatchedFiniteKrausInstrument I O) : Instrument I O :=
  ⟨J.outcomes, J.hidden, J.kraus, J.normalized⟩

private def asTargetInstrument {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    (J : Instrument I O) : MatchedFiniteKrausInstrument I O :=
  ⟨J.outcomes, J.hidden, J.kraus, J.normalized⟩

private theorem upstream_branch_eq {I O H : Type*} [Fintype I] [Fintype H]
    (K : H → Matrix O I ℂ) (X : Matrix I I ℂ) :
    branch K X = matchedFiniteBranch K X := by
  simp [branch, matchedFiniteBranch, Matrix.mul_assoc]

private theorem upstream_kraus_map_eq {I O H : Type*} [Fintype I] [Fintype H]
    (K : H → Matrix O I ℂ) (X : Matrix I I ℂ) :
    (MatrixMap.of_kraus K K) X = matchedFiniteBranch K X := by
  simp [matchedFiniteBranch, MatrixMap.of_kraus, LinearMap.sum_apply, Matrix.mul_assoc]

private theorem upstream_choi_eq {A B H : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [Fintype H] (K : H → Matrix B A ℂ) :
    (MatrixMap.of_kraus K K).choi_matrix = matchedFiniteChoi K := by
  rw [MatrixMap.choi_of_kraus]
  first
  | rfl
  | ext p q
    simp [matchedFiniteChoi, Matrix.vecMulVec_apply]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro I O A B I' O' instI instO instA instB instI' instO'
    decI decA decI' decB J U V J' U' V' e hU hV hU' hV'
  dsimp only
  have hCriterion := common_normalized_compression_iff (upstreamInstrument J) U V
    (upstreamInstrument J') U' V' e hU hV hU' hV'
  dsimp only [upstreamInstrument] at hCriterion
  simp only [upstream_choi_eq] at hCriterion
  constructor
  · intro hTests
    obtain ⟨L, f, hActual, hUnique⟩ := hCriterion.mp hTests
    refine ⟨asTargetInstrument L, f, ?_, ?_⟩
    · intro a X
      simpa only [asTargetInstrument, upstream_branch_eq] using hActual a X
    · intro L' f' hLeft a X
      have hLeftUpstream : ∀ c (Y : Matrix A A ℂ),
          branch (J.kraus c) (U * Y * Uᴴ) =
            V c * branch ((upstreamInstrument L').kraus (f' c)) Y * (V c)ᴴ := by
        intro c Y
        simpa only [upstreamInstrument, upstream_branch_eq] using hLeft c Y
      have hMaps := hUnique (upstreamInstrument L') f' hLeftUpstream a
      simpa only [upstreamInstrument, asTargetInstrument, upstream_kraus_map_eq]
        using LinearMap.congr_fun hMaps X
  · rintro ⟨L, f, hActual, hUnique⟩
    apply hCriterion.mpr
    refine ⟨upstreamInstrument L, f, ?_, ?_⟩
    · intro a X
      simpa only [upstreamInstrument, upstream_branch_eq] using hActual a X
    · intro L' f' hLeft a
      apply LinearMap.ext
      intro X
      have hLeftTarget : ∀ c (Y : Matrix A A ℂ),
          matchedFiniteBranch (J.kraus c) (U * Y * Uᴴ) =
            V c * matchedFiniteBranch ((asTargetInstrument L').kraus (f' c)) Y * (V c)ᴴ := by
        intro c Y
        simpa only [asTargetInstrument, upstream_branch_eq] using hLeft c Y
      simpa only [asTargetInstrument, upstreamInstrument, upstream_kraus_map_eq]
        using hUnique (asTargetInstrument L') f' hLeftTarget a X
