(** OpenAI (2026), Lemma 7.1. Differentiating a scalar entry of the graph slope *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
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
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean GluedTangentProjection.
From Federer Require Import CoordinateProjection EuclideanCoordinateTopology.
From Federer Require Import EuclideanCoordinateMetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitHessianCoordinates.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation J := (Hom (E m) H).
Local Notation Q := (Hom (E m) R^o).
Local Notation ON := (@euclidean_operator_norm R m l).
Local Notation GO := (@euclidean_operator_norm_is_norm R m l).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R m l)).
Local Notation e := (@coordinate_basis R m).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Variables (r : 'I_l) (b : 'I_m).


(** Source for [aer_fit_slope_entry_linear]: blueprint eq:ce:moment.
    Fix the differentiated column and the range coordinate. *)
Lemma aer_fit_slope_entry_linear :
  linear (fun L : H => (L (e b) r : R^o)).
Proof.
by move=> t L M; rewrite hom_addE hom_scaleE !ffunE.
Qed.

(** Source for [aer_fit_slope_entry]: blueprint eq:ce:moment.
    The chosen slope entry is a continuous linear functional. *)
Definition aer_fit_slope_entry : Hom H R^o :=
  @HomMap R H R^o (fun L => L (e b) r) (asboolT aer_fit_slope_entry_linear).
Local Notation entry := aer_fit_slope_entry.

(** Source for [aer_fit_slope_entry_bound]: blueprint eq:ce:moment.
    Coordinate vectors have unit length. *)
Lemma aer_fit_slope_entry_bound : norm_bounded_linear ON abs entry.
Proof.
exists 1; split; first exact: ler01.
move=> L; rewrite mul1r.
have cap := norm_operator_bound (op L) (e b).
rewrite euclidean_coordinate_unit_norm mulr1 in cap.
exact (le_trans (@euclidean_coordinate_norm_bound R l r _) cap).
Qed.

(** Source for [aer_fit_slope_entry_class]: blueprint eq:ce:moment.
    The projected horizontal variation may be multiplied by
    a slope entry and differentiated by the product rule. *)
Theorem aer_fit_slope_entry_class (F : E m -> H) (M : E m -> J) :
  norm_class (GN m) GO setT F 1%N ->
  (forall x, has_norm_differential (N m) ON setT F x (M x)) ->
  norm_class (GN m) GA setT (fun x => F x (e b) r) 1%N /\
  forall x, has_norm_differential (N m) abs setT (fun y => F y (e b) r) x
    (hom_comp entry (M x)).
Proof.
move=> cf df; split.
- exact (@norm_class_postcompose_linear R (E m) H R^o (N m) ON abs (GN m) GO GA
    setT F entry 1 aer_fit_slope_entry_bound cf).
move=> x.
exact (@norm_differential_postcompose R (E m) H R^o (N m) ON abs (GN m) setT F x _
  entry (df x) aer_fit_slope_entry_bound).
Qed.
End FitHessianCoordinates.
