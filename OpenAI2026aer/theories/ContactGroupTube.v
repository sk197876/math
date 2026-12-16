(** OpenAI (2026), proof of Proposition 4.3.
    The same projection and reference tensor on each group. *)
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
  SelectionChart ChartRestriction InwardOpenSurface OpenTube TiltBlock ShapeTrace.
From Federer Require Import MeasureRestriction NormClassOneRestriction
  NormDifferentialLocal NormLinearDomainLaws NormBoundedLinearTopology
  NormMetric InnerNearestUP BorelRegularMeasureUP RadonMeasureUP.
From Allard Require Import AllardLocalIntegralDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GroupTube.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation bundle A := (@metric_subset R GB (pt @^-1` A)).
Variables (S U W : set X) (k : R).
Local Notation base := (S `&` W).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation q := (@federer1959_nearest_point R n (closure base)).
Hypotheses (tube : @aer_nearest_tube R n m S U k) (ow : open W).
Variable V : set (bundle U) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation carrier := (U `&` measure_support mu).
Variables (Xi : E -> J) (D : E -> H) (curved : bool) (P : E -> H).
Hypothesis geo : aer_selection_tube k S Xi D curved V P.
Variable O : set X.
Hypotheses (oo : open O) (incl : O `<=` (U `&` (p @^-1` W))).
Local Notation L := (bundle U).
Local Notation L0 := (bundle O).
Local Notation pos := (fun z : L => pt (set_val z)).
Local Notation pos0 := (fun z : L0 => pt (set_val z)).
Local Notation V0 := (@allard_local_open_restrict R n m U O V).
Local Notation mu0 := (@local_varifold_weight R n m O V0).
Local Notation carrier0 := (O `&` measure_support mu0).

(** Source for [aer_contact_group_nearest]: blueprint
    ct:separated, after eq:ct:bottom-sup. The nearest point
    belongs to the new base throughout the open restriction. *)
Lemma aer_contact_group_nearest x : O x -> q x = p x.
Proof.
move=> ox.
exact (@aer_inward_open_nearest R n m S U W k tube x (@incl _ ox)).2.
Qed.

(** Source for [aer_contact_group_tube]: blueprint ct:separated,
    before eq:ct:group-budget. Retain the same curvature bound. *)
Theorem aer_contact_group_tube : @aer_nearest_tube R n m base O k.
Proof.
have full := @aer_inward_open_tube R n m S U W k tube ow.
constructor.
- exact (aer_tube_manifold full).
- exact (aer_tube_curvature full).
- exact (aer_tube_form full).
- exact oo.
- move=> x ox; exact (aer_tube_unique full (@incl _ ox)).
- move=> x ox; exact (aer_tube_range full (@incl _ ox)).
move=> x ox; exact (aer_tube_thin full (@incl _ ox)).
Qed.

(** Source for [aer_contact_group_carrier]: blueprint
    ct:separated, before eq:ct:group-budget. *)
Lemma aer_contact_group_carrier x : carrier0 x -> carrier x.
Proof.
move=> [ox sx].
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
exact (conj (@incl _ ox).1
  ((@aer_open_support R n m U O V oo integral.1 x ox).1 sx)).
Qed.

(** Source for [aer_contact_group_height]: blueprint
    eq:ct:child-parameter. Physical heights do not change. *)
Lemma aer_contact_group_height (A : set X) (b : R) :
    (forall x, carrier x -> A (p x) -> N (x-p x) <= b) ->
    forall x, carrier0 x -> A (q x) -> N (x-q x) <= b.
Proof.
move=> high x cx; rewrite (aer_contact_group_nearest cx.1).
exact (high x (aer_contact_group_carrier cx)).
Qed.

(** Source for [aer_contact_group_selection]: blueprint
    ct:separated, before eq:ct:group-budget. Properness of
    projection on the support is the only additional condition
    once the open restriction has been made. *)
Theorem aer_contact_group_selection :
    @aer_proper_on_support R n m O V0 p base ->
    aer_selection_tube k base Xi D curved V0 P.
Proof.
move=> proper.
have [smooth [tensor [derivative [flat [bound [integral [zero [_ diff]]]]]]]] := geo.
have [i z] := @aer_open_integral_stationary R n m U O V
  (fun x ox => (@incl _ ox).1) oo integral zero.
split; first exact (aer_open_submanifold smooth ow).
split; first exact (@aer_inward_open_tensor R n m S U W k tube ow Xi tensor).
split; first exact (@aer_inward_open_curvature R n m S U W k tube ow Xi D derivative).
split; first by move=> flag y by0; exact (flat flag _ by0.1).
split; first exact (@aer_inward_open_tensor_bound R n S W k ow Xi bound).
split=> //; split=> //; split.
- move=> C cc cs.
  have same : carrier0 `&` (q @^-1` C) = carrier0 `&` (p @^-1` C).
    by apply/seteqP; split=> x [cx ax]; split=> //;
      move: ax; rewrite /preimage /= (aer_contact_group_nearest cx.1).
  by rewrite same; exact (proper C cc cs).
have inside x (ox : O x) := (norm_domain_interior_neighbourhood GN O x).2
  (open_nbhs_nbhs (conj oo ox)).
exact (norm_class_one_field_open_restriction incl inside
  (@aer_inward_open_differential R n m S U W k tube ow P diff)).
Qed.

(** Source for [aer_contact_group_embed]: blueprint
    ct:separated, before eq:ct:group-budget. *)
Definition aer_contact_group_embed (z : L0) : L :=
  exist _ (set_val z) (mem_set (@incl _ (set_valP z)).1).
Local Notation i := aer_contact_group_embed.

(** Source for [aer_contact_group_embed_value]: blueprint
    eq:ct:group-budget-sum. Tilt and curvature are computed
    on the same tangent planes before and after the restriction. *)
Lemma aer_contact_group_embed_value (z : L0) :
    [ /\ q (pos0 z) = p (pos (i z)),
      aer_tube_tilt aer_contact_group_tube z = aer_tube_tilt tube (i z) &
      @aer_tube_weight R n m base O Xi D curved z =
        @aer_tube_weight R n m S U Xi D curved (i z) ].
Proof.
have ox : O (pos0 z) := set_valP z.
have same := aer_contact_group_nearest ox.
have loc := @incl _ ox.
have by0 : base (p (pos0 z)) := conj (aer_tube_range tube loc.1) loc.2.
have proj := @aer_inward_open_projector R n m S U W k tube ow _ by0.
split; first exact same.
- by rewrite /aer_tube_tilt /aer_tilt !aer_tangent_planeE same proj.
by rewrite /aer_tube_weight /aer_reference_weight /aer_normal_derivative same proj.
Qed.

(** Source for [aer_contact_group_embed_measure]: blueprint
    eq:ct:group-budget-sum. The image under the inclusion is
    the restriction of the original measure on the bundle. *)
Lemma aer_contact_group_embed_measure :
    measure_pushforward i V0 = measure_restrict V (pos @^-1` O).
Proof.
apply: funext=> A.
rewrite /measure_pushforward /measure_restrict /allard_local_open_restrict
  /allard_local_to_ambient /measure_pushforward.
congr V; apply/seteqP; split=> z.
- move=> [w aw eqn].
  have eqz : i w = z by apply: val_inj; exact eqn.
  by rewrite -eqz; split=> //; exact: (set_valP w).
move=> [oz az].
pose w := (exist _ (set_val z) (mem_set oz) : L0).
have eqn : i w = z by apply: val_inj.
by exists w=> //; rewrite /preimage /= eqn.
Qed.
End GroupTube.
