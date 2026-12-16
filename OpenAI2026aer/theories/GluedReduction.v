(** OpenAI (2026), Proposition 7.3. The fitting and separation estimates suffice for the comparison graph *)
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
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean.
From Federer Require Import NormDifferentialChain NormDifferentialDirectional
  CriticalRelativeDifferentialLaws RelativeClassUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From OpenAI2026aer Require Import GluedTangentProjection TangentRegularity
  TangentTensor TensorTrace MeanField.
From Federer Require Import NormDifferentialSubtraction ProductInnerDifferential
  RealNormUP InnerNormedTopology InnerCauchy InnerNormInequalities HomNormBound.
From Allard Require Import AllardOrthogonalProjectors.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import ComparisonAdaptedProjections.
From OpenAI2026aer Require Import GluedSecondForm LiftMixed RelativeDerivative ShapeTrace.
From OpenAI2026aer Require Import GluedMeanDerivative GluedMinimal GluedJet
  GluedJetSmall GluedGeometric DescentScale.
From Federer Require Import CompleteMetricUP EuclideanOwnNormCompleteness
  CoveringFamilyUP MetricClosedBalls NormLinearDomainLaws MeasureSupport.
From OpenAI2026aer Require Import GluedValue GluedLayers GluedLimit
  GluedCurvatureLimit FailureTent TentGeometry.
From Federer Require Import MetricSubsetBackground MeasureUP PartialFunctionUP
  MeasureApproximateTangentUP.
From Allard Require Import AllardVarifolds AllardLocalVarifolds AllardRectifiableVarifolds AllardCompactnessStatement.
From OpenAI2026aer Require Import GluedFits GluedOrigin GluedOutput InitialInfluence.
From OpenAI2026aer Require Import GluedComparison GluedInitial InwardFailedEntries
  InitialCylinder TypicalPoints.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedReduction.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation H := (Hom (E m) (E l)).
Local Notation J := (Hom (E m) H).
Local Notation P := [the lmodType R of (H*J)%type].
Local Notation ON d s := (@euclidean_operator_norm R d s).
Local Notation GO d s := (@euclidean_operator_norm_is_norm R d s).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation he d := (@coordinate_basisP R d).
Local Notation e d := (@coordinate_basis R d).
Local Notation GH d s := (inner_norm_real_norm (@euclidean_hom_inner_productP R d s)).
Local Notation OJ := (@aer_glued_operator_norm R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation GJ := (@aer_glued_operator_metric R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation oj := (@aer_glued_operator_laws R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation NP := (@aer_glued_product_norm R H J (ON m l) OJ).
Local Notation GP := (@aer_glued_product_metric R H J (ON m l) OJ (GO m l) GJ).
Local Notation Id := (hom_of_linear (linear_id (E m))).
Local Notation L := (fun z : P => j + hom_comp i z.1).
Local Notation Q := (@aer_glued_projection R m l T p q frame).
Local Notation h z v := (p (Q z v)).
Local Notation phi := (@aer_glued_mean R m l T p q frame).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation fields := (@aer_glued_fields R (E m) (E l) (N m) (N l)
  (GN m) (ON m l) OJ (GO m l) GJ).
Variables (a : X n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation ball u := (@metric_open_ball R (X n) a u).
Local Notation base u := (@metric_open_ball R (X m) 0 u).
Local Notation domain s := (base (s/4)).
Variables (Q0 h0 : nat).
Local Notation bad r := (@aer_cylinder R m l a p q r `\` @aer_density_stratum R n m U V Q0).
Local Notation pairs r := (@aer_inward_failed_pairs R n m U V T horizontal (bad r)).
Local Notation start := (@aer_glued_cylinder R m l U V a Q0 p q).


(** Source for [aer_glued_fitting]: blueprint ce:fit and ce:failed.
    The charge is fixed before the choice of cylinder. The
    physical constants in the fits may depend on its radius. *)
Definition aer_glued_fitting :=
  exists eps c u : R, [ /\ 0 < eps, 0 < c, 0 < u &
    forall r, 0 < r <= u -> start eps r ->
      exists (d : nat) (a0 b0 M : R) (F : set (X m * R)),
        [ /\ (m+4 <= d)%N, (h0.+4 <= d)%N,
          [ /\ 0 < a0 <= 1, 0 < b0 & 0 < M ],
          (forall y ell, F (y,ell) -> N m y+ell <= r) &
          pairs r d a0 b0 c M F /\
          @aer_glued_fits R m l T p q frame a mu h0 d F ] ].

(** Source for [aer_glued_reduction]: blueprint ce:center.
    The pairs stay with the same failure set. Only the upper
    bound for the initial radius is decreased. *)
Theorem aer_glued_reduction :
  (0 < m)%N -> (4 <= h0)%N -> is_measure mu ->
  partial_function_graph (@approximate_tangent_plane R n m mu) a T ->
  aer_glued_fitting -> @aer_glued_construction R m l T p q a U V Q0 h0.
Proof.
move=> mp hp mm tangent [eps [c [u [ep cp up choose]]]].
exists eps,c,(Num.min u 1); split=> //.
- by rewrite lt_min up ltr01.
move=> r; rewrite le_min=> /andP[rp /andP[ru r1]] first.
have [d [a0 [b0 [M [F [order large pos room [pair fits]]]]]]] :=
  choose r (introT andP (conj rp ru)) first.
exists d,a0,b0,M,F; split=> // limits.
have bound y ell (fy : F (y,ell)) : ell <= 1.
  apply: le_trans _ (le_trans (room _ _ fy) r1).
  by rewrite lerDr (inner_norm_nonnegative (IP m) _).
exact (@aer_glued_from_fits R m l T p q frame a U V h0 d F mp hp large mm tangent
  limits bound fits).
Qed.
End GluedReduction.
