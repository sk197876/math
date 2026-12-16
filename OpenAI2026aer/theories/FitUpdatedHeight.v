(** OpenAI (2026), Lemma 7.1. Support height after a single correction *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.

From Federer Require Import InnerConvex SubmanifoldCoordinateParametrisation
  SubmanifoldParametrisationStraightening NormCoordinateTangent.
From Allard Require Import AllardFiniteTangentProjector.
From Federer Require Import EuclideanHomOperator EuclideanHomRegularity ContinuousOperatorUP
  NormOperatorNormUP HomSpaceNormTopology LinearBasis HomInner HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardProjectionFormula AllardProjectionSmooth.
From OpenAI2026aer Require Import GluedOperator GluedProduct GluedJetPair
  GluedJetSubstitution OperatorCalculus.
From Federer Require Import NormRegularityFiniteSum.
From OpenAI2026aer Require Import GluedProjection.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean GluedTangentProjection FitProjectionMatrix FitGramFormula FitProjectionTrace FitProjectionComplex FitMeanTrace GluedMinimal
  FitWeight FitWiener FitCharacter FitConjugate FitIteration FitMatrix FitMetric FitMetricReal
  FitLaplacian FitGraphJets FitMinimalEquation FitGraphReality FitRealIteration FitVector FitColumns.
From Federer Require Import NormRegularityLocal.
From Federer Require Import ComplexScalarUP ComplexScalarSealed ComplexScalarLaws.
From Federer Require Import CoordinateProjection EuclideanCoordinateTopology.
From Federer Require Import MetricClosedBalls NormDifferentialLocal NormDifferentialDirectional.
From OpenAI2026aer Require Import FailureAffineMinimal FitGraphMinimal.
From OpenAI2026aer Require Import FitAlgebra FitValueSum FitEvaluation FitIdentity FitConcentric.
From OpenAI2026aer Require Import FitCellMinimal.
From OpenAI2026aer Require Import GluedJet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitUpdatedHeight.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation coeff := ({ffun 'I_m -> int} -> ComplexScalars.C R).
Local Notation vec := (@aer_fit_vector R m l).
Local Notation system := (@aer_fit_system R m [the finType of 'I_l]).
Variables (t : int) (a : 'I_l -> coeff) (D ell beta u L C : R).
Variables (f : E m -> E l) (y : E m).
Local Notation scale := (D*ell).
Local Notation update := (fun x => f x+scale *: (vec a (scale^-1 *: (x-y)) : E l)).


(** Source for [aer_fit_updated_height]: blueprint ce:fit.
    Only the value bound for the periodic correction
    enters the support estimate. *)
Lemma aer_fit_updated_height z w :
  2 <= t -> 0 < D -> 0 < ell -> 0 <= u ->
  D*(beta+ l%:R*L) <= C -> system t a (L*u) ->
  N l (w-f z) <= beta*u*scale -> N l (w-update z) <= C*u*ell.
Proof.
move=> high dp ep up size ac prior.
have tp := mulr_gt0 dp ep.
have ac2 : system 2 a (L*u) by move=> i; exact (aer_fit_wiener_order high (le_refl _) (ac i)).
have jet := @aer_fit_vector_jet R m l 0 a (L*u) ac2.
pose h := scale^-1 *: (z-y).
have val := @aer_glued_jet_value R (E m) (E l) (N m) (N l) (GN m) (GN l)
  setT (vec a) 0%N 1 (l%:R*(L*u)) h jet I.
rewrite opprD addrA.
apply: le_trans (inner_norm_triangle (IP l) _ _) _.
rewrite inner_normN inner_normZ (ger0_norm (ltW tp)).
apply: le_trans (lerD prior (ler_wpM2l (ltW tp) val)) _.
have eqn : beta*u*scale+scale*(l%:R*(L*u)) = D*(beta+ l%:R*L)*u*ell by ring.
rewrite eqn.
exact (ler_wpM2r (ltW ep) (ler_wpM2r up size)).
Qed.
End FitUpdatedHeight.
