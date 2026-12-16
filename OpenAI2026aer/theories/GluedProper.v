(** OpenAI (2026), Proposition 7.3. Properness of the projection over a small graph patch *)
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
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative NearestTube
  ProjectionMass ReferenceWeight SelectionChart BaseDistance InwardChartRadius
  ChartCoordinates InwardDistance InwardDistancePatch InwardDistanceBounds.
From Federer Require Import CoveringFamilyUP MeasureRestriction.
From Allard Require Import AllardLocalLimitStationary.
From Federer Require Import MetricDensities PositiveMetricDensityCarrier MeasureAlmostUP
  InnerNearestUP InnerConvex InnerNormTopologyAdapters NormRegularityLocal NormRegularityOperations.
From Federer1959 Require Import NearestPointDisplacements.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import InnerNormInequalities MeasureSupportLaws.
From OpenAI2026aer Require Import FailureTent InitialInfluence TentGeometry CurvaturePower.
From OpenAI2026aer Require Import OpenTube BorelJacobian ChartRestriction InwardOpenSurface LiftCurvature.
From Allard Require Import AllardLocalFirstVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedProper.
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
Variable k : R.
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).


Variables (S U W I : set X) (tube : @aer_nearest_tube R n m S U k)
  (V : set (bundle I) -> \bar R).
Local Notation p := (point S).
Local Notation T0 := (S `&` W).
Local Notation q := (point T0).
Local Notation O := (U `&` (p @^-1` W)).
Local Notation V0 := (@allard_local_open_restrict R n m I O V).
Local Notation mu := (@local_varifold_weight R n m I V).
Local Notation mu0 := (@local_varifold_weight R n m O V0).
Local Notation variation := (@allard_local_total_first_variation R n m I V).
Local Notation carrier := (O `&` measure_support mu0).
Hypotheses (ow : open W) (ui : U `<=` I)
  (integral : is_local_integral_varifold V) (stationary : variation I = 0%E).
Local Notation oo := (@aer_inward_open_domain R n m S U W k tube ow).
Local Notation nearest := (@aer_inward_open_nearest R n m S U W k tube).


(** Source for [aer_glued_support]: blueprint ce:center and
    st:setting. The restricted weight agrees with the original
    one in a neighbourhood of each point of the smaller tube. *)
Lemma aer_glued_support x :
  O x -> (measure_support mu0 x <-> measure_support mu x).
Proof. exact (@aer_open_support R n m I O V oo integral.1 x). Qed.

(** Source for [aer_glued_proper]: blueprint ce:center,
    eq:ce:geometry, and st:setting, eq:st:proper. Keep all the
    support over the small patch inside a fixed compact subset
    of the larger tube. There the original projection is continuous. *)
Theorem aer_glued_proper (K : set X) :
  compact K -> K `<=` U -> (forall x, O x -> measure_support mu x -> K x) ->
  @aer_proper_on_support R n m O V0 q T0.
Proof.
move=> ck ku inside C cc ct.
have closed0 := compact_closed (@metric_hausdorff R X) ck.
have c0 := compact_closed (@metric_hausdorff R X) cc.
have [D smooth] := (@norm_class_firstP R E E N N GN GN U p).1 (aer_nearest_class_one tube).1.
have pre : closed (K `&` (p @^-1` C)).
  suff op : open (~` (K `&` (p @^-1` C))).
    by have h := open_closedC op; rewrite setCK in h.
  rewrite openE=> x off.
  case: (pselect (K x))=> kx; last first.
    apply: (filterS _ (open_nbhs_nbhs (conj (closed_openC closed0) kx))).
    by move=> y out [hy _]; apply: out.
  have out : (~` C) (p x) by move=> hit; apply: off; split.
  have near := open_nbhs_nbhs (conj (closed_openC c0) out).
  have preimage0 : nbhs x (p @^-1` (~` C)) :=
    @aer_class_one_continuous_at R n U p D smooth x (ku _ kx) _ near.
  apply: (filterS _ preimage0).
  by move=> y neg [_ hit]; apply: neg.
have eq : carrier `&` (q @^-1` C) = measure_support mu `&` (K `&` (p @^-1` C)).
  apply/seteqP; split=> x.
  - move=> [[ox sx] ax].
    have support := (aer_glued_support ox).1 sx.
    split=> //; split; first exact (inside _ ox support).
    by move: ax; rewrite /preimage /= (nearest ox).2.
  move=> [sx [kx hit]].
  have ox : O x := conj (ku _ kx) (ct _ hit).2.
  split; first exact (conj ox ((aer_glued_support ox).2 sx)).
  by rewrite /preimage /= (nearest ox).2.
rewrite eq.
apply: (subclosed_compact (closedI (@measure_support_closed R X mu) pre) ck).
by move=> x [_ []].
Qed.

(** Source for [aer_glued_tube]: blueprint ce:center and
    st:setting. Apply the open restriction once to the original
    varifold. The field representing the second fundamental form
    and the derivative of its trace are unchanged. *)
Theorem aer_glued_tube (K : set X) (Xi : E -> J) (D : E -> H) :
  compact K -> K `<=` U -> (forall x, O x -> measure_support mu x -> K x) ->
  @is_euclidean_submanifold R n m 3 S ->
  @aer_reference_tensor R n m S Xi ->
  @aer_tangential_derivative R n m S (aer_mean_field Xi) D ->
  @aer_tensor_derivative_bound R n S k Xi ->
  exists P, aer_selection_tube k T0 Xi D true V0 P.
Proof.
move=> ck ku inside smooth tensor derivative bound.
have sub : O `<=` I by move=> x [ux _]; exact (@ui x ux).
have [i z] := @aer_open_integral_stationary R n m I O V sub oo integral stationary.
have [P diff] := (@norm_class_firstP R E E N N GN GN O q).1
  (aer_nearest_class_one (@aer_inward_open_tube R n m S U W k tube ow)).1.
exists P; split; first exact (aer_open_submanifold smooth ow).
split; first exact (@aer_inward_open_tensor R n m S U W k tube ow Xi tensor).
split; first exact (@aer_inward_open_curvature R n m S U W k tube ow Xi D derivative).
split; first by done.
split; first exact (@aer_inward_open_tensor_bound R n S W k ow Xi bound).
split=> //; split=> //; split=> //.
exact (aer_glued_proper ck ku inside).
Qed.

(** Source for [aer_glued_support_bound]: blueprint ce:center,
    eq:ce:geometry. The support over a patch of ambient radius
    two times r lies in the closed ball of radius four times r. *)
Lemma aer_glued_support_bound (b : X) (r : R) :
  (forall x, U x -> measure_support mu x -> N (x-p x) <= N (x-b)/2) ->
  (forall y, T0 y -> N (y-b) <= 2*r) ->
  forall x, O x -> measure_support mu x -> @metric_closed_ball R X b (4*r) x.
Proof.
move=> high size x [ux wx] sx.
have le := high _ ux sx.
have cap := size _ (conj (aer_tube_range tube ux) wx).
have tri := inner_norm_triangle hB (x-p x) (p x-b).
rewrite addrA subrK in tri.
by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE; lra.
Qed.
End GluedProper.
