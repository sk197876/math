(** OpenAI (2026), Proposition 7.3. The comparison graph through the centre *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedComparison.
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
Variables (h j0 : nat) (fail : set (X m * R)).
Local Notation tent := (aer_tent fail).
Local Notation k := h.+2.
Local Notation u := (2*j0-1)%N.
Local Notation radius := (aer_scale_radius 2).
Local Notation cell s d x := (domain s `&` [set z | N m (z-x) < radius s d/16]).
Local Notation family := (nat -> X m -> E m -> E l).
Hypotheses (mp : (0 < m)%N) (hp : (4 <= h)%N) (jp : (h.+4 <= j0)%N)
  (mm : is_measure mu) (tangent : partial_function_graph (@approximate_tangent_plane R n m mu) a T)
  (limits : aer_failure_limits fail 2) (bound : forall x r, fail (x,r) -> r <= 1).


(** Source for [aer_glued_from_fits]: blueprint ce:center,
    eq:ce:geometry. On a smaller open ball the comparison graph
    passes through the original point with the prescribed
    horizontal tangent plane. Both geometry estimates hold
    with one constant. *)
Theorem aer_glued_from_fits :
  @aer_glued_fits R m l T p q frame a mu h j0 fail ->
  @aer_glued_comparison R m l p q a U V h fail j0.
Proof.
move=> fits.
have [s [D [C [f [small [dp cp] cf close height]]]]] :=
  @aer_glued_fits_limit R m l T p q frame a mu h j0 fail mp jp limits bound fits.
have sp := (andP small).1.
have sr : 0 < s/4 by rewrite divr_gt0.
have [_ _ origin range] := @aer_glued_base_domain R m (s/4) sr.
have order : (3 <= k)%N by exact (leq_trans (isT : (3 <= 6)%N) (hp : (6 <= h.+2)%N)).
have large : (3 < u)%N.
  have pos : (0 < j0)%N := leq_trans (isT : (1 <= h.+4)%N) jp.
  have jp0 : (1 <= j0)%N := leq_trans (ltn0Sn _) jp.
  have le : (j0 <= u)%N by rewrite mul2n -addnn -addnBA // leq_addr.
  exact (leq_trans (leq_trans (isT : (4 <= h.+4)%N) jp) le).
have ten x : 0 <= tent x <= N m x.
  have [lo hi] := aer_tent_size limits bound x.
  by rewrite (andP lo).1 hi.
have [K [b [kp bp curv]]] :=
  @aer_glued_curvature_limit R m l T p q frame a (domain s) f k u s D tent
    origin (norm_class_lower order cf) order large small dp ten close.
pose r := Num.min b (s/4).
have rp : 0 < r by rewrite /r lt_min bp sr.
have [oa convex zero size] := @aer_glued_base_domain R m r rp.
have sub : base r `<=` domain s.
  move=> x ax; apply/(range _).2.
  by move: ((size x).1 ax); rewrite /r lt_min=> /andP[_ low].
have cap x (ax : base r x) : N m x < b.
  by move: ((size x).1 ax); rewrite /r lt_min=> /andP[low _].
have interior x (ax : base r x) := (norm_domain_interior_neighbourhood (GN m) _ x).2
  ((inner_norm_openP (IP m) _).1 oa _ ax).
have reg := norm_class_open_restriction sub interior cf.
have [value diff] := @aer_glued_origin R m l T p q a frame (base r) k f
  mu fail j0 C mm tangent limits bound (leq_trans (isT : (2 <= h.+4)%N) jp)
  cp zero isT reg height.
have pos x d : 0 <= (tent x)^+d by rewrite exprn_ge0 //; exact (andP (ten x)).1.
exists (base r),f,(C+K); split.
- exact (addr_gt0 cp kp).
- by split.
- by split.
- have [e0 [ep high]] := height.
  exists e0; split=> // z bz sz.
  apply: le_trans (high _ bz sz) _; apply: (ler_wpM2r (pos _ _)).
  by rewrite lerDl (ltW kp).
move=> Xi D0 ht hd y [x ax <-].
have test := curv _ oa convex sub cap Xi D0 ht hd x ax.
rewrite (@aer_glued_graph_cancel R m l T p q a frame f).1.
rewrite -subnDA in test.
apply: le_trans test _; apply: (ler_wpM2r (pos _ _)).
by rewrite lerDr (ltW cp).
Qed.
End GluedComparison.
