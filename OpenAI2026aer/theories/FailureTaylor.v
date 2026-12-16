(** OpenAI (2026), Lemma 7.2. Uniform bounds on the fitting disk *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureTaylor.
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
Variables (A : set (X m)) (f : E m -> E l) (k : nat) (C : R).
Variables (L : E m -> H) (M : E m -> J) (D : E m -> Hom (E m) J).
Hypotheses (convex : is_inner_convex A) (k3 : (3 <= k)%N)
  (cn : 0 <= C) (jf : jet A f k 1 C) (fld : fields A f L M D).

(** Source for [aer_failure_lipschitz]: blueprint ce:failed,
    eq:ce:physicalparameters. Apply the mean value estimate to
    the vertical coordinate and to its first derivative. *)
Lemma aer_failure_lipschitz x y : A x -> A y ->
    N l (f y-f x) <= C* N m (y-x) /\ ON m l (L y-L x) <= C* N m (y-x).
Proof.
move=> ax ay.
have [_ _ df dl _] := fld.
have bd := @aer_failure_jet_bounds R (E m) (E l) (N m) (N l) (GN m) (GN l)
  (ON m l) OJ (GO m l) GJ (op m l) oj A f k C L M D k3 cn jf fld.
split.
- apply: (@norm_differential_convex_bound R (E m) (E l) (N m) (N l)
    (GN m) (GN l) A A f C convex cn _ y x ay ax).
  move=> z az; exists (L z); split; first exact (df _ az).
  move=> v; have [le _ _ _] := bd _ az.
  exact (le_trans (norm_operator_bound (op m l (L z)) v)
    (ler_wpM2r (inner_norm_nonnegative (IP m) _) le)).
apply: (@norm_differential_convex_bound R (E m) H (N m) (ON m l)
  (GN m) (GO m l) A A L C convex cn _ y x ay ax).
move=> z az; exists (M z); split; first exact (dl _ az).
move=> v; have [_ le _ _] := bd _ az.
exact (le_trans (norm_operator_bound (oj (M z)) v)
  (ler_wpM2r (inner_norm_nonnegative (IP m) _) le)).
Qed.

(** Source for [aer_failure_taylor]: blueprint ce:failed,
    eq:ce:physicalparameters. On the intersection of the disk
    with the closed ball of radius |y-x| about x differentiate
    the error in the linear approximation at x. *)
Theorem aer_failure_taylor x y : A x -> A y ->
    N l (f y-f x-L x (y-x)) <= C*(N m (y-x))^+2.
Proof.
move=> ax ay.
have [_ _ df _ _] := fld.
pose r := N m (y-x).
pose B := @metric_closed_ball R (X m) x r.
pose U := A `&` B.
have rn : 0 <= r := inner_norm_nonnegative (IP m) _.
have ux : U x by split=> //; rewrite /B /metric_closed_ball /= mdistxx.
have uy : U y by split=> //; rewrite /B /metric_closed_ball /= metric_sym inner_metric_distanceE lexx.
have cu : is_inner_convex U.
  move=> s t [as0 bs] [at0 bt] d dn d1; split; first exact (@convex _ _ as0 at0 _ dn d1).
  exact (@inner_metric_closed_ball_convex R (E m) (@euclidean_inner_product R m)
    (IP m) x r _ _ bs bt _ dn d1).
have bound z (uz : U z) : exists Z : H,
    has_norm_differential (N m) (N l) A (fun s => f s - L x s) z Z /\
    forall v, N l (Z v) <= C* r* N m v.
  have [az bz] := uz.
  have zx : N m (z-x) <= r.
    by move: bz; rewrite /B /metric_closed_ball /= metric_sym inner_metric_distanceE.
  have dl := norm_differential_linear (GN m) (GN l)
    (norm_differential_interior (df _ az)) (norm_differential_bounded (df _ ax)).
  exists (L z-L x); split; first exact (norm_differential_subtract (GN m) (GN l) (df _ az) dl).
  move=> v; apply: le_trans (norm_operator_bound (op m l (L z-L x)) v) _.
  exact (ler_wpM2r (inner_norm_nonnegative (IP m) _) (le_trans
    (aer_failure_lipschitz ax az).2 (ler_wpM2l cn zx))).
have le := @norm_differential_convex_bound R (E m) (E l) (N m) (N l)
  (GN m) (GN l) A U (fun s => f s-L x s) (C* r) cu (mulr_ge0 cn rn) bound y x uy ux.
have same (i1 i2 i3 i4 : E l) : i1-i2-(i3-i4) = i1-i3-(i2-i4).
  by rewrite !opprB !addrA [i1-i2+i4]addrAC [i1-i3+i4]addrAC addrAC.
by rewrite (linB (hom_linear _)) same expr2 mulrA.
Qed.
End FailureTaylor.
