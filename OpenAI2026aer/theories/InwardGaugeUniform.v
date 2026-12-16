(** OpenAI (2026), Lemma 8.1. The normal gauge on every cell. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  BaseDistance InwardChartRadius InwardTangent InwardAffine InwardOpenChart
  InwardSignedCentre InwardHigher.
From OpenAI2026aer Require Import ChartCoordinates.
From Federer Require Import InnerConvex CoveringFamilyUP InnerNormedTopology
  EuclideanClosedSupportTubeNorm.
From Federer Require Import TensorUP Bilinear RealNormUP NormRegularityOperations
  NormDifferentialLocal NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws
  InnerNormInequalities NormOperatorNormUP ContinuousOperatorUP
  EuclideanRectangularAdjoint NormalConeUP.
From OpenAI2026aer Require Import InwardGaugeLipschitz InwardGaugeExponential
  InwardGaugeSkew InwardGaugeRotation InwardGaugeConnection InwardCellCharts.
From Federer Require Import NormMetric NormRegularityLocal InnerNormTopologyAdapters
  NormClassOneRestriction NormClassOneActualField NormBoundedLinearTopology.
From OpenAI2026aer Require Import InwardGaugeEstimate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGaugeUniform.
Variables (R : realType) (n m j : nat).
Local Notation c := (n-m)%N.
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation Z := (R_n R c).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R c).
Local Notation B := (@euclidean_inner_product R n).
Local Notation BZ := (@euclidean_inner_product R c).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation NZ := (inner_norm hZ).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GZ := (inner_norm_real_norm hZ).
Local Notation H := (Hom Z Z).
Local Notation ZV := (Hom Z V).
Local Notation O := (@euclidean_operator_norm R c c).
Local Notation G := (@euclidean_operator_norm_is_norm R c c).
Local Notation oz := (@euclidean_operator_norm R c n).
Local Notation gz := (@euclidean_operator_norm_is_norm R c n).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R c n)).
Local Notation opp := (continuous_operator_norm_laws (@euclidean_hom_operator_space R c c)).
Local Notation adj := (@euclidean_rectangular_adjoint R c n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation Id := (hom_of_linear (linear_id Z)).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (inner_metric_space hA).
Local Notation Nor S y := (inner_normal_cone N B S y).
Variables (A : set Y) (S : set X) (psi : T -> V) (F : T -> ZV).
Local Notation ob := (@metric_open_ball R Y).
Local Notation ball l := (ob 0 (33* l/8)).
Local Notation change := (@aer_inward_change R T NT).
Local Notation frames Q k := (@aer_inward_shifted_frames R n m S Q psi j k).
Hypotheses (jp : (2 <= j-2)%N) (zero : A 0)
  (reg : norm_class GT gz A F (j-2)%N)
  (span : forall x, A x -> range (F x) = Nor S (psi x))
  (orth : forall x, A x -> forall v w, B (F x v) (F x w) = BZ v w).


(** Source for [aer_inward_gauge_distortion]: blueprint st:centre.
    Both appearances of the affine map are bounded by six fifths,
    and the square of this factor is at most two. *)
Lemma aer_inward_gauge_distortion (L a b x y : R) :
  1 <= L -> 0 <= a -> 0 <= b -> 0 <= x -> 0 <= y ->
  a <= (6/5)*x -> b <= (6/5)*y ->
  L*a <= (2*L)*x /\ L*a*b <= (2*L)*x*y.
Proof.
move=> lp an bn xn yn ax by0.
have nn := le_trans ler01 lp.
split; first by apply: (le_trans (ler_wpM2l nn ax)); nra.
apply: (le_trans (ler_pM (mulr_ge0 nn an) bn (ler_wpM2l nn ax) by0)).
have eqn : L*((6/5)*x)*((6/5)*y) = (L*(6/5)*(6/5))*x*y by ring.
rewrite eqn; apply: ler_wpM2r=> //; apply: ler_wpM2r=> //; lra.
Qed.

(** Source for [aer_inward_gauge_uniform]: blueprint eq:in:bulksigned
    and st:centre. On a sufficiently small neighbourhood the
    old frame gives all the shifted frames. The neighbourhood
    and the bound are independent of the cover. *)
Theorem aer_inward_gauge_uniform :
  exists d K, 0 < d /\ 1 <= K /\ (forall x, NT x < d -> A x) /\
    forall Q : set Y, (forall x, Q x -> NT x < d) -> forall k, K <= k -> frames Q k.
Proof.
have first := leq_trans (leqnSn 1) jp.
have [D field] := (@norm_class_firstP R T ZV NT oz GT gz A F).1 (norm_class_lower first reg).
have diff x (ax : A x) := norm_class_one_differential field ax.
have [L [b [lp bp enter high close]]] := @aer_inward_gauge_lipschitz R T ZV NT oz GT gz A F D
  zero (norm_class_lower jp reg) diff.
have big : 1 <= 2*L by lra.
have [a [K [ap [kp gauge]]]] := @aer_inward_gauge_estimate R n m j (2*L) big first.
pose d := Num.min b (a/3).
have dp : 0 < d by rewrite /d lt_min bp; lra.
have db : d <= b by rewrite /d ge_min lexx.
have da : d <= a/3 by rewrite /d ge_min lexx orbT.
exists d,K; split=> //; split=> //; split.
- move=> x nx; exact (enter x (lt_le_trans nx db)).
move=> Q inside k kk z P G0 l ci lt room.
have [_ opn _ _ into] := @aer_inward_shifted_ball R m z P G0 l ci lt.
pose f := aer_inward_affine z P.
have orig : ball l 0 by rewrite /metric_open_ball /= inner_metric_distanceE subrr inner_norm0; lra.
have small x (bx : ball l x) : NT (f x) < d := inside _ (room _ (into _ bx)).
have inc x (bx : ball l x) : NT (f x) < b := lt_le_trans (small _ bx) db.
have sub : ball l `<=` (f @^-1` A) by move=> x bx; exact (enter _ (inc _ bx)).
have centered x : f x-f 0 = P x by rewrite /f /aer_inward_affine (lin0 (hom_linear _)) add0r addrK.
have int x (bx : ball l x) := (norm_domain_interior_neighbourhood GT (ball l) x).2
  ((inner_norm_openP hA (ball l)).1 opn x bx).
have little x (bx : ball l x) : NT x < a.
  have inv := aer_inward_inverse_stretch ci (P x).
  rewrite (aer_inward_cancel ci) -(centered x) in inv.
  have tri := inner_norm_triangle hA (f x) (- f 0); rewrite inner_normN in tri.
  have nx := small _ bx.
  have nz := small _ orig.
  lra.
pose B0 := fun x => F (f x).
pose J := fun x => hom_comp (D (f x)) P.
have smooth := @aer_inward_preimage_class R T ZV NT oz GT gz z P G0 ci A F _ reg.
have cr := @norm_class_open_restriction R T ZV NT oz GT gz _ (ball l) B0 _ sub int smooth.
have dr x (bx : ball l x) : has_norm_differential NT oz (ball l) B0 x (J x).
  have dex := @aer_inward_preimage_differential R T ZV NT oz GT gz z P G0 ci A F x _
    (diff _ (sub _ bx)).
  exact (norm_differential_restrict sub (int _ bx) dex).
have bound x u := @aer_inward_gauge_distortion L (NT (P x)) (NT (P u)) (NT x) (NT u)
  lp (inner_norm_nonnegative hA _) (inner_norm_nonnegative hA _)
  (inner_norm_nonnegative hA _) (inner_norm_nonnegative hA _)
  (aer_inward_stretch ci x) (aer_inward_stretch ci u).
apply: (gauge (ball l) S (fun x => psi (f x)) B0 J k orig little kk cr dr).
- by move=> x bx; exact (@span _ (sub _ bx)).
- by move=> x bx; exact (@orth _ (sub _ bx)).
- move=> x bx u; rewrite /J hom_compE.
  exact (le_trans (high _ (inc _ bx) _) (bound u u).1).
move=> x bx.
have [short lip] := close _ _ (inc _ bx) (inc _ orig).
rewrite centered in short lip.
split; first exact (le_trans short (bound x x).1).
move=> u; rewrite /J !hom_compE.
exact (le_trans (lip (P u)) (bound x u).2).
Qed.
End InwardGaugeUniform.
