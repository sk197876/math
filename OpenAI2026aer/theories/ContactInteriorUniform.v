(** OpenAI (2026), proof of Proposition 4.3.
    Uniform constants for the induction on inherited charts. *)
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
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  InwardSignedEstimate InwardHigher ChartVariation.
From Federer Require Import EuclideanRectangularAdjoint NormalConeUP InnerConvex.

From OpenAI2026aer Require Import InwardSignedCentre.
From Federer Require Import MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import ContactSignedCentre IntegralCauchy WeightedImage.
From OpenAI2026aer Require Import ContactInterior ContactSmallThreshold
  ContactSmallTest InwardSelection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContactInteriorUniform.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).

Variables (curved : bool) (j : nat) (k kappa : R).
Local Notation interior q := (@aer_contact_signed_interior R n m curved j q k kappa).

(** Source for [aer_contact_interior_increase]: blueprint
    eq:ct:child-parameter, final paragraph. The reference
    charge is nonnegative on every admissible test. *)
Lemma aer_contact_interior_increase q c t C u :
    c <= C -> t <= u -> interior q c t -> interior q C u.
Proof.
move=> high later est S U W A K phi psi tube Xi D V P sigma p0 b z l
  surface geo chart ow oa convex image ck ka reg diff ref0 iso frame var bn height upper sub
  F0 P0 N0 lp room v start size phys w a d test action iv.
have bound := est S U W A K phi psi tube Xi D V P sigma p0 b z l
  surface geo chart ow oa convex image ck ka reg diff ref0 iso frame var bn height upper sub
  lp room v (le_trans later start) size phys w a d test action iv.
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
pose F := fun z : bundle U => point S (pt (set_val z)).
have mm := @aer_weighted_image_measure R (bundle U) X V integral.1.1 F
  (@aer_tube_weight R n m S U Xi D curved) (@aer_tube_weight_nonnegative R n m S U Xi D curved).
have dn : 0 <= d.
  apply: (aer_real_integral_nonnegative mm iv).
  apply: (measure_almost_everywhere_mono mm _ (measure_almost_everywhere_true mm))=> x _.
  case: (pselect ((psi @` K) x))=> px.
  - rewrite /= (aer_chart_lift_on _ _ px); exact (andP (aer_inward_signed_range test _)).1.
  by rewrite /= (aer_chart_lift_off _ _ px).
apply: le_trans bound.
by rewrite lerD2l lerN2; exact (ler_wpM2r dn high).
Qed.

(** Source for [aer_contact_interior_uniform]: blueprint
    eq:ct:child-parameter. There are finitely many positive
    multiplicities strictly smaller than the original one.
    Allow arbitrary prescribed lower bounds for the coefficient
    and for the starting parameter. *)
Theorem aer_contact_interior_uniform (Q : nat) (a b : R) :
    (forall q, (0 < q < Q)%N -> exists c t, interior q c t) ->
    exists C u, [ /\ a <= C, b <= u &
      forall q, (0 < q < Q)%N -> interior q C u ].
Proof.
elim: Q=> [|Q ih] all.
- by exists a,b; split=> // q; rewrite ltn0 andbF.
have [c [t [ac bt old]]] := ih (fun q h =>
  all q (introT andP (conj (andP h).1 (ltn_trans (andP h).2 (ltnSn Q))))).
case: (posnP Q)=> [zero|pos].
- exists c,t; split=> // q /andP[qp ltq].
  rewrite zero ltnS leqn0 in ltq.
  by move: qp; rewrite (eqP ltq).
have [d [v top]] := all Q (introT andP (conj pos (ltnSn Q))).
exists (Num.max c d),(Num.max t v); split.
- by rewrite le_max ac.
- by rewrite le_max bt.
have lc : c <= Num.max c d by rewrite le_max lexx.
have ld : d <= Num.max c d by rewrite le_max lexx orbT.
have lt0 : t <= Num.max t v by rewrite le_max lexx.
have lv : v <= Num.max t v by rewrite le_max lexx orbT.
move=> q /andP[qp small].
rewrite ltnS leq_eqVlt in small.
case/orP: small=> [/eqP ->|ltq].
- exact (aer_contact_interior_increase ld lv top).
exact (aer_contact_interior_increase lc lt0
  (old q (introT andP (conj qp ltq)))).
Qed.
End ContactInteriorUniform.

Section InheritedUniform.
Variables (R : realType) (n m : nat) (curved : bool) (j q : nat).
Variables (k kappa A0 L1 t0 D : R).
Local Notation interior u := (@aer_contact_signed_interior R n m curved j u k kappa).
Local Notation c := (@aer_inward_scalar_constant R m k A0 L1 * (1+q%:R)).
Local Notation scales t := (@aer_contact_small_scales R m q A0 L1 t0 t D (1+c)).
Local Notation K := (@aer_contact_small_loss R m (1+c)).

(** Source for [aer_contact_inherited_uniform]: blueprint
    eq:ct:b-choice, eq:ct:group-budget-sum and
    eq:ct:child-parameter. Fix the constants in order, first
    for the smaller multiplicities and then for the scalar
    exception and the exponential comparison. *)
Theorem aer_contact_inherited_uniform (C0 : R) :
    (1 < q)%N -> 0 < A0 -> 0 <= L1 -> 0 < t0 ->
    (forall p, (0 < p < q)%N -> exists C t, interior p C t) ->
    exists C t T0, [ /\ C0 <= C, 1 < T0, 0 < K,
      (forall p, (0 < p < q)%N -> interior p C t) &
      forall T, T0 <= T -> scales t T ].
Proof.
move=> qp ap ln tp each.
have [C [t [large _ signed]]] :=
  @aer_contact_interior_uniform R n m curved j k kappa q C0 0 each.
have [nn _] := @aer_inward_scalar_cost R m k A0 L1 ap ln q.
have cn : 0 <= 1+c := addr_ge0 ler01 (mulr_ge0 nn (addr_ge0 ler01 (ler0n R q))).
have [T0 [lo choice0]] := @aer_contact_small_threshold R m q A0 L1 t0 t D (1+c)
  qp ap ln tp cn.
exists C,t,T0; split=> //.
exact (@aer_contact_small_loss_positive R m _ cn).
Qed.
End InheritedUniform.
