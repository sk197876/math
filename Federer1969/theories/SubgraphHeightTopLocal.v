(** Federer (1969), 4.5.9(12), p. 489. The signed characteristic
    subgraph current is locally flat because each compact truncation
    is the signed top rectifiable density on that piece. The local
    representatives agree on every test supported in the truncation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  NormDifferentialUP NormOpenDomainLaws NormBoundedLinearTopology
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanCompactLebesgueData
  MeasureUP MeasureBasic MeasureFiniteClosure
  CurrentSpaces CurrentBoundary CurrentDegreeTransport CurrentPointEvaluation
  CurrentSupportAgreement CurrentSupportGeometry SmoothCompactSet
  FlatCurrentsUP LocallyFlatPointCriterion CurrentRectifiableSimpleDensityFlat
  EuclideanCharacteristicLocalNullAgreement
  BoundaryRectifiabilityLocalReplacement
  NormalTopSlabForm SubgraphCurrentHead SubgraphCurrentRegionBorel
  SubgraphCurrentBoundary SubgraphHeightSliceField.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightTopLocal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 N setT hU m).
Local Notation DT := (@current_test_space R h2 N setT hU N).
Local Notation cv m := (@current_value R h2 N setT hU m).
Local Notation spt := (@current_support R h2 N setT hU N).
Local Notation tspt := (@current_test_support R h2 N N setT hU).
Local Notation Leb := (@euclidean_lebesgue_measure R N).
Local Notation sign := ((-1 : R) ^+ n).
Local Notation char A hA := (@subgraph_current_characteristic R h2 n A hA).

Variable f : Z -> R.
Local Notation G := (@subgraph_current_region R n f).
Local Notation hG := (subgraph_current_region_measurable f).1.

(** Source for [subgraph_signed_top]: the signed characteristic
    top current (-1)^n E^(n+1) restricted G in the proof of Federer
    4.5.9(12), p. 489. *)
Definition subgraph_signed_top : C N :=
  sign *: @subgraph_current_region_current R h2 n f.

(** Source for [subgraph_signed_top_boundary]: the signed subgraph
    boundary of Federer 4.5.9, p. 482, is the boundary of the top
    input used on p. 489, with degrees identified by addn1. *)
Lemma subgraph_signed_top_boundary :
  @current_boundary R h2 N n setT hU
    (@current_degree_transport R h2 N setT hU N n.+1 (addn1 n)
      subgraph_signed_top) = @subgraph_current_boundary R h2 n f.
Proof.
rewrite /subgraph_signed_top /subgraph_current_boundary !linearZ.
by [].
Qed.

Variable K : smooth_compact_set hNX setT.

(** Source for [subgraph_height_top_compact_region]: the compactly
    truncated subgraph piece to which 4.3.8, p. 444, applies in the
    proof of Federer 4.5.9(12), p. 489. *)
Definition subgraph_height_top_compact_region : set X :=
  G `&` smooth_compact_carrier K.

(** Source for [subgraph_height_top_compact_region_measurable]:
    the original compact truncation of the measurable G stays
    Lebesgue measurable by 2.2.3, p. 61, in Federer 4.5.9(12), p. 489. *)
Lemma subgraph_height_top_compact_region_measurable :
  measure_measurable Leb subgraph_height_top_compact_region.
Proof.
exact: (@measure_measurable_intersection R X Leb
  (euclidean_lebesgue_is_measure R N) G (smooth_compact_carrier K) hG
  (@euclidean_smooth_compact_lebesgue_measurable R N setT K)).
Qed.

(** Source for [subgraph_signed_top_compact]: the signed top current
    of the truncated G, used in applying 4.3.8, p. 444, to the
    locally flat current of Federer 4.5.9(12), p. 489. *)
Definition subgraph_signed_top_compact : C N :=
  sign *: char subgraph_height_top_compact_region
    subgraph_height_top_compact_region_measurable.

(** Source for [subgraph_signed_top_compact_agreement]: the compact
    truncation on p. 489 of Federer 4.5.9 agrees with the full
    signed characteristic current on tests supported in K. *)
Lemma subgraph_signed_top_compact_agreement (phi : DT) :
  tspt phi `<=` smooth_compact_carrier K ->
  cv N subgraph_signed_top phi = cv N subgraph_signed_top_compact phi.
Proof.
move=> hSupp.
rewrite /subgraph_signed_top /subgraph_signed_top_compact !current_value_scale.
congr (sign * _).
move: phi hSupp.
rewrite /subgraph_current_region_current /subgraph_current_characteristic
  /subgraph_current_characteristic_cast.
generalize (Prop_irrelevance hFull hU).
generalize hU.
move=> h e; case: h / e=> phi hSupp.
apply: (@euclidean_characteristic_current_local_null_agreement
  R h2 N G subgraph_height_top_compact_region
  (smooth_compact_carrier K) set0 hG
  subgraph_height_top_compact_region_measurable).
- exact: measure_empty (euclidean_lebesgue_is_measure R N).
- by move=> x hx _; split; [move=> hxG; split | move=> []].
- exact: hSupp.
Qed.

(** Source for [subgraph_signed_top_compact_flat]: the signed
    characteristic piece of the top current in 4.5.9(12), p. 489,
    is compactly supported flat by its original field of 4.1.30. *)
Lemma subgraph_signed_top_compact_flat :
  @is_flat_current R h2 N N setT hU subgraph_signed_top_compact.
Proof.
have hField := @subgraph_height_top_field_rectifiable R h2 n
  subgraph_height_top_compact_region K
  subgraph_height_top_compact_region_measurable
  (fun _ hx => hx.2).
have hAct := @subgraph_height_top_characteristic_source R h2 n
  subgraph_height_top_compact_region
  subgraph_height_top_compact_region_measurable.
exact: current_rectifiable_simple_density_flat hField hAct.
Qed.

End SubgraphHeightTopLocal.

(** Source for [subgraph_signed_top_locally_flat]: the original signed
    characteristic top current in Federer 4.5.9(12), p. 489, is
    locally flat by its compact characteristic germs (4.1.12, p. 368). *)
Lemma subgraph_signed_top_locally_flat (R : realType)
    (h2 : (1 + 1 : R) != 0) n (f : R_n R n -> R) :
  @is_locally_flat_current R h2 (n + 1) (n + 1) setT
    (@normal_top_whole_interior R n) (@subgraph_signed_top R h2 n f).
Proof.
set N := (n + 1)%N.
pose NX := inner_norm (@euclidean_inner_productP R N).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R N).
pose XT := real_norm_metric_space hNX.
pose hU := @normal_top_whole_interior R n.
pose T := @subgraph_signed_top R h2 n f.
apply: (@locally_flat_point_criterion R h2 N N setT hU T).2=> x _.
pose K := @closed_ball_index R N x 1.
pose Q := @subgraph_signed_top_compact R h2 n f K.
exists Q; split; first exact: subgraph_signed_top_compact_flat.
pose W := [set y : XT | NX (y - x) < 1].
have hW : open W.
  rewrite openE=> y hy.
  apply: (@norm_domain_interior_neighbourhood R (R_n R N) NX hNX W y).1.
  exact: (@norm_open_ball_domain_interior R (R_n R N) NX hNX x 1 y hy).
have hxW : W x.
  change (NX (x - x) < 1).
  have e : NX 0 = 0 := real_seminorm_zero hNX.1.
  by rewrite subrr e ltr01.
have hWK : W `<=` smooth_compact_carrier K by move=> y hy; exact: ltW hy.
have hBound := @current_support_difference_agreement R h2 N N setT hU
  T Q W hW (fun phi hPhi =>
    @subgraph_signed_top_compact_agreement R h2 n f K phi
      (subset_trans hPhi hWK)).
move=> hSpt; exact: (hBound x hSpt).2 hxW.
Qed.
