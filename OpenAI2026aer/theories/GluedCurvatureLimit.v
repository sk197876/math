(** OpenAI (2026), Proposition 7.3. Mean curvature of the limiting graph *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring.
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedCurvatureLimit.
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
Variables (a : X n) (A : set (X m)) (f : E m -> E l).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation g := (@aer_glued_graph R m l p q a f).
Local Notation S := (g @` A : set (X n)).
Local Notation W := (horizontal @^-1` A : set (X n)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation V := (Hom (E n) (E n)).
Local Notation Y := (Hom (E n) V).
Variables (k u : nat) (s price : R) (t : X m -> R).
Local Notation r := (aer_scale_radius 2 s).
Local Notation cell d x := (A `&` [set z | N m (z-x) < r d/16]).
Local Notation err d := (price*(r d)^+u).
Local Notation phi := (@aer_glued_mean R m l T p q frame).
Local Notation HS := (hom_norm (IP n) (IP n) (he n)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation dn := (@aer_normal_derivative R n m).
Local Notation tensor := (@aer_reference_tensor R n m).
Local Notation der := (@aer_tangential_derivative R n m).
Hypotheses (origin : A 0) (cf : norm_class (GN m) (GN l) A f 3%N)
  (kp : (3 <= k)%N) (up : (3 < u)%N) (small : 0 < s <= 1)
  (cp : 0 < price) (tent : forall x, 0 <= t x <= N m x)
  (fits : forall d x, A x -> t x <= r d/4 -> exists h0,
    minimal (cell d x) h0 /\
    jet (cell d x) (fun y => f y-h0 y) k (r d) (err d)).


(** Source for [aer_glued_curvature_limit]: blueprint ce:center,
    eq:ce:geometry. Pass from the comparison with the minimal
    fits to the estimate in terms of the tent. We may restrict
    to any smaller open convex neighbourhood. *)
Theorem aer_glued_curvature_limit :
  exists C b, [ /\ 0 < C, 0 < b &
    forall B : set (X m), open B -> is_inner_convex B -> B `<=` A ->
    (forall x, B x -> N m x < b) -> forall Xi D,
    tensor (g @` B) Xi -> der (g @` B) (aer_mean_field Xi) D ->
    forall x, B x -> N n (aer_mean_field Xi (g x))+HS (dn (g @` B) D (g x))
      <= C*(t x)^+(u-3)%N ].
Proof.
have [F [M [D0 [L0 [K [w [Kp wp fd dl test]]]]]]] :=
  @aer_glued_mean_comparison R m l T p q frame A f origin cf.
have [_ _ df dm _] := fd.
pose G := (1+Num.sqrt (m%:R : R))*K.
have gp : 0 < G by rewrite /G mulr_gt0 // ltr_wpDr // sqrtr_ge0.
have sp := (andP small).1.
have [C [b [Cp bp bw bound]]] :=
  @aer_glued_down_three R s sp u price G w up cp gp wp.
exists C,b; split=> // B ob convex ba base Xi D ht hd x bx.
have inside y (by0 : B y) := (norm_domain_interior_neighbourhood (GN m) B y).2
  ((inner_norm_openP (IP m) B).1 ob y by0).
have cg := norm_class_open_restriction ba inside (norm_class_lower (leqnSn 2) cf).
have dg y (by0 : B y) := norm_differential_restrict ba (inside _ by0)
  (df _ (ba _ by0)).
have dM y (by0 : B y) := norm_differential_restrict ba (inside _ by0)
  (dm _ (ba _ by0)).
have dL := norm_differential_restrict ba (inside _ bx) (dl _ (ba _ bx)).
have eqn := @aer_glued_mean_identity R m l T p q frame a B f ob convex cg F M dg dM
  Xi ht x bx.
rewrite eqn.
have /andP[tp low] := @tent x.
have xb := base _ bx.
apply: (bound _ _ (introT andP (conj tp (le_trans low (ltW xb)))))=> d on tiny.
have ax := ba _ bx.
have /andP[rp rs] := @aer_glued_radius_positive R s sp d.
have range : 0 < r d <= 1 by rewrite rp (le_trans rs (andP small).2).
have pos : 0 < err d by rewrite mulr_gt0 // exprn_gt0.
have sub : cell d x `<=` A := @subIsetl _ _ _.
have member : cell d x x by split=> //; rewrite /= subrr inner_norm0 divr_gt0.
have [h [fit jet0]] := @fits d x ax on.
have [one two] := test _ _ k _ _ x fit kp range (ltW pos) sub member jet0
  (lt_le_trans xb bw) tiny.
have cost := le_trans (inner_norm_nonnegative (IP n) _) one.
have normal := @aer_glued_normal_bound R m l T p q frame a B f ob convex cg F M dg dM
  Xi D ht hd x (L0 x) _ bx dL cost two.
have total (z : R) : G*z = K*z+Num.sqrt (m%:R:R)*(K*z) by rewrite /G; ring.
rewrite total; exact (lerD one normal).
Qed.
End GluedCurvatureLimit.
