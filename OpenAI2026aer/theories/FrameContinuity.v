(** OpenAI (2026), Lemma 2.10. Continuity of the normal frame
    and of its transpose as rectangular operators. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace OrthonormalFamilies
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum LiftBlocks
  GaussianKernel GaussianDifferentiation GaussianField GaussianTrace ChartTrace HorizontalFrame HorizontalChart HorizontalContraction GaussianCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section FrameContinuity.
Variables (R : realType) (m n j : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation E := (R_n R m).
Local Notation F := (R_n R j).
Local Notation hE := (@euclidean_inner_productP R m).
Local Notation hF := (@euclidean_inner_productP R j).
Local Notation H := (inner_metric_space (hom_inner_productP hE hF (@coordinate_basisP R m))).
Local Notation ON := (@euclidean_operator_norm R m j).
Variables (A : set X) (g : X -> Hom E F).

(** Source for [aer_frame_continuous_at]: blueprint eq:lt:height-normal
    and eq:lt:height-gaussian. Pass from operator norm continuity
    on a neighbourhood to the Hilbert space topology on Hom. *)
Lemma aer_frame_continuous_at (a : X) :
  norm_class_zero N ON A g -> A a ->
  {for a, continuous (fun q : X => (g q : H))}.
Proof.
move=> cg aa Z hz.
have [r hr bound] := proj1 (hom_space_nbhs_operator (g a : H) Z) hz.
have [[e [ep inside]] close] := cg a aa.
have [d [dp nearg]] := close _ hr.
apply: (proj2 (metricType_numDomainType.nbhs_mdistP a _)).
have de : 0 < Num.min d e by rewrite lt_min dp ep.
exists (Num.min d e); first exact de.
move=> x dx.
have len : N (x-a) < Num.min d e.
  by move: dx; rewrite /= inner_metric_distanceE -inner_normN opprB.
rewrite lt_min in len; have [nd ne] := andP len.
have high := nearg _ (inside _ ne) nd.
rewrite [a + (x-a)]addrC subrK in high.
exact (bound (g x) high).
Qed.
End FrameContinuity.
