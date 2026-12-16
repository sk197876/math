(** OpenAI (2026), Lemma 7.2. Uniform tilt bound on the larger graph disk. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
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
From Federer Require Import NormDifferentialConvexBound NormDifferentialSubtraction
  InnerClosedBallConvex CoveringFamilyUP MetricClosedBalls.
From OpenAI2026aer Require Import GluedJet FailureJetBounds FailureGraphPatch FailurePlaneTilt FailureGraphChange FailureRestriction GluedMinimal NearestTube.
From MK2 Require Import ComparisonAdaptedProjections.
From Menne2012 Require Import ProjectionPairGeometry.
From Federer Require Import LipschitzUP TangentConeUP InnerNormInequalities.
From Federer Require Import WhitneyNearestCenters InnerNearestUP NormalConeUP
  MetricLipschitzCompactImage.
From Federer1959 Require Import NearestPointDisplacements NearestPointContinuity NearestPointNormal.
From OpenAI2026aer Require Import ContactNearest GluedNearestPoint.
From Federer Require Import InnerProductUP InnerProductLaws TensorUP.
From Allard Require Import AllardOrthogonalProjectors AllardFiniteTangentProjector.
From OpenAI2026aer Require Import RadialProjection TiltBlock ShapeTrace.
From OpenAI2026aer Require Import FailureWindow.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureGraphTilt.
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
Local Notation P := [the lmodType R of (H* J)%type].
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
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation fields := (@aer_glued_fields R (E m) (E l) (N m) (N l) (GN m)
  (ON m l) OJ (GO m l) GJ).

Variables (f : E m -> E l) (y : X m) (ell k C : R) (d : nat).
Local Notation disk t := (@metric_open_ball R (X m) y (t* ell)).
Local Notation g := (@aer_glued_graph R m l p q 0 f).
Local Notation S := (g @` disk 79 : set (X n)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Variable geom : @aer_failure_graph_patch R m l p q f y ell d k.
Local Notation tube := (aer_failure_patch_nearest geom).
Local Notation U1 := (@aer_failure_window R m l p q y (f y) (76* ell) (ell/2)).

(** Source for [aer_failure_graph_tilt]: blueprint ce:failed,
    eq:ce:charge. The slope bound holds on the larger graph.
    Hence the tilt estimate applies to the tangent planes
    used in the definition of the two entries. *)
Theorem aer_failure_graph_tilt :
    0 < ell -> (3 <= d)%N -> 0 <= C <= 1/8 -> m%:R* C^+2 <= 1/32 ->
    jet (disk 80) f d 1 C -> minimal (disk 80) f ->
    forall x, forall ux : U1 x,
      aer_tilt T (aer_tangent_plane (aer_tube_manifold tube) (aer_tube_range tube ux)) <= 1/32.
Proof.
move=> ep d3 /andP[cn tiny] small jf [L [M [D [fld zero]]]].
have oa := @metric_open_ball_open R (X m) y (79* ell).
have cv := @aer_failure_ball_convex R m y (79* ell).
have sub : disk 79 `<=` disk 80.
  have le : 79* ell < 80* ell by rewrite ltr_pM2r // ltr_nat.
  by move=> z az; exact (lt_trans az le).
have [jg fg _] := @aer_failure_restriction R m l T p q frame (disk 80) (disk 79)
  f L M D d C oa sub jf fld zero.
have cf := norm_class_lower (leq_trans (leqnSn 2) d3) jg.1.
have [_ _ df _ _] := fg.
have bound := @aer_failure_jet_bounds R (E m) (E l) (N m) (N l) (GN m) (GN l)
  (ON m l) OJ (GO m l) GJ (op m l) oj (disk 79) f d C L M D d3 cn jg fg.
suff estimate : forall z, forall sz : S z,
    aer_tilt T (aer_tangent_plane (aer_tube_manifold tube) sz) <= 1/32.
  by move=> x ux; exact (estimate _ (aer_tube_range tube ux)).
move=> z sz.
have [u au eqn] : S z := sz.
move: sz; rewrite -eqn=> sz.
have [le _ _ _] := bound u au.
have [tan _] := @aer_failure_graph_change R m l T p q frame (disk 79) f L oa cv
  cf df u au (le_trans le tiny).
exact (le_trans (@aer_failure_plane_tilt R m l T p q frame S (g u) (L u) C
  (aer_tube_manifold tube) sz (tan u au) cn le) small).
Qed.
End FailureGraphTilt.
