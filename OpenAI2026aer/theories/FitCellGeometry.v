(** OpenAI (2026), Lemma 7.1. The compact restriction for one fitting step *)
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
  InnerClosedBallConvex MetricClosedBalls.
From OpenAI2026aer Require Import GluedJet FailureJetBounds.
From OpenAI2026aer Require Import BaseDilation FailureJet FailureTaylor.
From Federer Require Import EuclideanCoordinateMetric NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialArithmetic NormDifferentialSubtraction NormDifferentialLinear.
From Federer Require Import MetricSubsetBackground MeasureUP MeasureBasic MeasureRestriction
  MeasureSupport EuclideanBallVolume.
From Allard Require Import AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement.
From OpenAI2026aer Require Import GluedInitial FitGraphDisplacement FitCellScale
  FitCylinderMass FitPriorLipschitz.
From Federer Require Import InnerNormInequalities.
From OpenAI2026aer Require Import FitCellHeight FitCylinder FailureWindow FitPatchData InitialCylinder.
From Allard Require Import AllardLocalWeightRegularity.
From Federer Require Import TopologicalBorel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitCellGeometry.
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


Variables (a : E n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation L0 := (@metric_subset R GB (pi @^-1` U)).
Local Notation pos := (fun z : L0 => pi (set_val z)).
Variable V : set L0 -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).

Variables (Q : nat) (M r s ell T0 : R) (y : E m).
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q M r).
Local Notation cyl := (@aer_cylinder R m l a p q r).
Local Notation O := (@aer_failure_window R m l p q (p a+y) (q a) (120*ell) r).
Local Notation D := (@aer_failure_carrier R m l p q (p a+y) (q a) (120*ell) r).
Local Notation K := (@aer_failure_carrier R m l p q (p a+y) (q a) (118*ell) (r/2)).
Local Notation bundle := (measure_restrict V (pos @^-1` D)).
Local Notation support x := (measure_support mu x /\ D x).
Local Notation t := (T0*ell).
Local Notation rho := (T0^-1).
Local Notation coord b x := (b^-1 *: (horizontal x-y)).
Local Notation h x := (coord t x).
Local Notation h2 x := (coord (ell/2) x).
Hypotheses (ep : 0 < ell) (es : ell <= s) (rs : r = 512*s) (ys : N m y <= s)
  (dp : 0 < T0) (var : allard_local_varifold V) (initial : start).


(** Source for [aer_fit_cell_domain]: blueprint ce:fit.
    The original cylinder and the smaller window are
    measurable for the weight. Every physical test
    vanishes on the part left out of the window. *)
Lemma aer_fit_cell_domain :
  [ /\ D `<=` cyl, D `<=` U, measure_measurable mu D,
    measure_measurable mu cyl &
    forall x, cyl x -> ~ D x -> 74 <= N m (coord ell x) ].
Proof.
have inc := @aer_fit_cylinder_inclusion R m l p q a r s ell y ep es rs ys.
have [ow wg cd ck kw] := @aer_fit_cylinder_domain R m l T p q a frame r s ell y ep es rs.
have [sub _ _ _] := initial.
split=> //.
- by move=> x dx; apply: sub; exact (inc x dx).
- exact (allard_local_weight_borel_measurable var
    (closed_borel_set (compact_closed (@metric_hausdorff R (X n)) cd))).
- exact (@aer_fit_initial_measurable R m l T p q a U V frame r var).
move=> x [_ vx] dx; rewrite (@aer_fit_cell_norm R m y ell (horizontal x) ep) ler_pdivlMr //.
case: (leP (74*ell) (N m (horizontal x-y)))=> // small.
case: dx; apply/(@aer_fit_cylinder_closed R m l p q a y (120*ell) r x).2; split=> //.
apply: le_trans (ltW small) _; by rewrite ler_pM2r // ler_nat.
Qed.

(** Source for [aer_fit_cell_annulus]: blueprint ce:fit.
    Both kinds of stationarity tests vanish outside the
    compact inner window on the support of the weight. *)
Lemma aer_fit_cell_annulus x :
  measure_support mu x -> D x -> ~ K x ->
  148 < N m (h2 x) /\ 116*rho <= N m (h x) <= 120*rho.
Proof.
move=> sx dx kx.
have [_ bounds _ _] := initial.
have range := @aer_fit_cylinder_annulus R m l p q a U V r s ell y ep es rs ys
  (fun z hz cz => (bounds z hz cz).1) x sx dx kx.
exact (@aer_fit_cell_margin R m T0 ell y dp ep (horizontal x) range).
Qed.

(** Source for [aer_fit_cell_location]: blueprint ce:fit.
    The full compact window lies in the coordinate
    neighbourhood of the prior fit. *)
Lemma aer_fit_cell_location x :
  D x -> N m (horizontal x-y) <= 120*ell /\ N m (h x) < 128*rho.
Proof.
move=> dx.
have inside := ((@aer_fit_cylinder_closed R m l p q a y (120*ell) r x).1 dx).1.
split=> //.
have le : N m (h x) <= 120*rho by rewrite (@aer_fit_cell_radius R m T0 ell y dp ep).
apply: le_lt_trans le _; by rewrite ltr_pM2r ?invr_gt0 // ltr_nat.
Qed.
End FitCellGeometry.
