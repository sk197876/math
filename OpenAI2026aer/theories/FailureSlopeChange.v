(** OpenAI (2026), Lemma 7.2. The derivative of the slope on the disk *)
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
From Federer Require Import FiniteIndependence FiniteSpans OrthonormalFamilies OrthonormalisationUP
  OrthogonalBasisCriteria EuclideanStiefelInnerSplitting FrameImageSpan PositiveGramSchmidtUP
  PositiveGramSchmidt PositiveGramSchmidtSmooth EuclideanFrameAssemblySmooth.
From OpenAI2026aer Require Import GluedJet.
From MK2 Require Import ComparisonAdaptedProjections.
From Menne2012 Require Import ProjectionPairGeometry.
From Federer Require Import LipschitzUP TangentConeUP InnerNormInequalities.
From MK2 Require Import HeightNearestSecondOperator.
From OpenAI2026aer Require Import GluedSecondForm.
From Federer Require Import NormalConeUP InnerProductLaws.
From Federer Require Import ProductInnerDifferential.
From OpenAI2026aer Require Import InwardAffine InwardHigher FailureJetBounds FailureTaylor FailureSlope.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSlopeChange.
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
Local Notation B d := (@euclidean_inner_product R d).
Local Notation ad := (@euclidean_rectangular_adjoint R m l).
Local Notation push L := (j + hom_comp i L).
Local Notation Z := (Hom (E l) (E n)).
Variables (A : set (X m)) (f : E m -> E l) (k : nat) (C : R).
Variables (L : E m -> H) (M : E m -> J) (D : E m -> Hom (E m) J).
Hypotheses (convex : is_inner_convex A) (k3 : (3 <= k)%N)
  (cn : 0 <= C) (jf : jet A f k 1 C) (fld : fields A f L M D).
Variables (y : X m) (P0 G0 : Hom (E m) (E m)).
Hypothesis change : @aer_inward_change R (E m) (N m) P0 G0.
Local Notation phi := (@aer_inward_affine R (E m) y P0).
Local Notation U := (phi @^-1` A).
Local Notation slope := (@aer_failure_slope R (E m) H (N m) (ON m l) (GN m) (GO m l)).

(** Source for [aer_failure_second_difference]: blueprint ce:failed,
    eq:st:gauge-bound. Control the change in the second
    derivative using the bound on the third derivative. *)
Lemma aer_failure_second_difference x z : A x -> A z ->
    OJ (M z-M x) <= 2* C* N m (z-x).
Proof.
move=> ax az.
have [_ _ _ _ dm] := fld.
have bd := @aer_failure_jet_bounds R (E m) (E l) (N m) (N l) (GN m) (GN l)
  (ON m l) OJ (GO m l) GJ (op m l) oj A f k C L M D k3 cn jf fld.
apply: (@norm_differential_convex_bound R (E m) J (N m) OJ (GN m) GJ A A M
  (2* C) convex (mulr_ge0 (ler0n R 2) cn) _ z x az ax).
move=> t at0; exists (D t); split; first exact (dm _ at0).
have [_ _ _ cap] := bd _ at0.
move=> v; have le := cap v.
rewrite product_pair_homE in le.
change (is_true (ON m l (M t v)+OJ (D t v) <= 2* C* N m v)) in le.
by apply: le_trans _ le; rewrite lerDr; exact (real_seminorm_nonnegative (GO m l).1 _).
Qed.

(** Source for [aer_failure_slope_change]: blueprint ce:failed,
    eq:st:gauge-bound. The factor two bounds the stretch of
    the linear map in the change of parameter. *)
Theorem aer_failure_slope_change r :
    U 0 -> C < r -> C <= 1/8 ->
    slope U (fun x => L (phi x)) (fun x => hom_comp (M (phi x)) P0) r.
Proof.
move=> base cr small.
have [cl _ _ dl _] := fld.
have bd := @aer_failure_jet_bounds R (E m) (E l) (N m) (N l) (GN m) (GN l)
  (ON m l) OJ (GO m l) GJ (op m l) oj A f k C L M D k3 cn jf fld.
have stretch v : N m (P0 v) <= 2* N m v.
  apply: le_trans (aer_inward_stretch change v) _.
  by apply: (ler_wpM2r (inner_norm_nonnegative (IP m) _)); lra.
split.
- exact (@aer_inward_preimage_class R (E m) H (N m) (ON m l) (GN m) (GO m l)
    y P0 G0 change A L 2 cl).
- move=> x ux.
  exact (@aer_inward_preimage_differential R (E m) H (N m) (ON m l) (GN m) (GO m l)
    y P0 G0 change A L x _ (dl (phi x) ux)).
- by move=> x ux; have [le _ _ _] := bd (phi x) ux; exact (le_lt_trans le cr).
move=> x ux.
have drop : phi x-phi 0 = P0 x by rewrite /aer_inward_affine (lin0 (hom_linear P0)) add0r addrK.
have one := (@aer_failure_lipschitz R m l A f k C L M D convex k3 cn jf fld
  (phi 0) (phi x) base ux).2.
have two := @aer_failure_second_difference (phi 0) (phi x) base ux.
rewrite drop in one two.
have li v : C* N m (P0 v) <= N m v.
  apply: le_trans (ler_wpM2l cn (stretch v)) _.
  rewrite mulrA -[leRHS]mul1r.
  by apply: (ler_wpM2r (inner_norm_nonnegative (IP m) _)); lra.
split; first exact (le_trans one (li x)).
- move=> v; rewrite hom_compE.
  have [_ le _ _] := bd (phi x) ux.
  exact (le_trans (norm_operator_bound (oj _) _) (le_trans
    (ler_wpM2r (inner_norm_nonnegative (IP m) _) le) (li v))).
move=> v; rewrite !hom_compE -(linB (hom_eval_linear _)).
apply: le_trans (norm_operator_bound (oj _) _) _.
apply: le_trans (ler_wpM2r (inner_norm_nonnegative (IP m) _) two) _.
apply: le_trans (ler_pM (mulr_ge0 (mulr_ge0 (ler0n R 2) cn)
  (inner_norm_nonnegative (IP m) (P0 x))) (inner_norm_nonnegative (IP m) (P0 v))
  (ler_wpM2l (mulr_ge0 (ler0n R 2) cn) (stretch x)) (stretch v)) _.
rewrite -!mulrA [N m x*(2*_)]mulrCA !mulrA.
apply: (ler_wpM2r (inner_norm_nonnegative (IP m) v)).
rewrite -[leRHS]mul1r; apply: (ler_wpM2r (inner_norm_nonnegative (IP m) x)).
by lra.
Qed.
End FailureSlopeChange.
