(** Federer (1969), 4.3.9 (1), pp. 445–446: the time product, its
    boundary, and the time inclusions and projection used in the proof. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanOneCoordinate EuclideanBlockLinearMaps
  EuclideanCartesianMap LipschitzUP LipschitzBasic MetricLocalLipschitzComposition
  CurrentSpaces CurrentBoundary CurrentDirac DiracCurrentBounds SmoothCompactSet
  CurrentCartesianDomain CurrentCartesianCompact CurrentCartesianProductSealed
  CurrentCartesianPointInclusion CurrentCartesianPointInclusionProper
  CurrentCartesianPointProduct CurrentCartesianProjections
  CurrentHomotopyUP CurrentHomotopyDomain CurrentHomotopyTimeSegment
  OrientedSegmentNormal OrientedSegmentProductBoundary
  NormalCurrentsUP FlatCurrentsUP FlatCurrentBoundary FlatCurrentUnion
  FlatCurrentCartesianNormalFactor CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzComposition
  CurrentFlatIdentityPushforward CurrentLipschitzPushforwardExtensional
  CurrentFlatSmoothPushforward MapSliceSmoothLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_time_full_interval]: the time interval of
    Federer 4.3.9, p. 445, is the whole real line. Supporting lemma
    for using the time segment of 4.1.9, p. 363. *)
Lemma slice_time_full_interval (R : realType) :
  @is_homotopy_parameter_interval R setT.
Proof. constructor; first exact: openT. all: by []. Qed.

Section SliceTimeProducts.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable N : nat.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R N.+1).
Local Notation Nrm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNrm d :=
  (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hNrm d)).
Local Notation A := (@current_homotopy_time_domain R setT).
Local Notation hA :=
  (@current_homotopy_time_domain_open R setT (slice_time_full_interval R)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (Nrm N) U x.
Local Notation V := (@current_homotopy_product_domain R N setT U).
Local Notation hV := (@current_cartesian_domain_open R 1 N A U hA hU).
Local Notation C m := (@current_space R h2 N U hU m).
Local Notation CZ m := (@current_space R h2 N.+1 V hV m).
Local Notation CA m := (@current_space R h2 1 A hA m).
Local Notation B m := (@current_boundary R h2 N m U hU).
Local Notation BZ m := (@current_boundary R h2 N.+1 m V hV).
Local Notation Flat m := (@is_flat_current R h2 N m U hU).
Local Notation FlatZ m := (@is_flat_current R h2 N.+1 m V hV).
Local Notation FlatK m K := (@is_flat_current_supported_in R h2 N m U hU K).
Local Notation P i j :=
  (@CartesianCurrentProduct.value R h2 1 N i j A U hA hU).
Local Notation Time := (@current_homotopy_time_segment R setT
  (slice_time_full_interval R) h2).
Local Notation a t := (@euclidean_one_embed R t).
Local Notation D t := (@dirac_current R h2 1 A hA (a t)).

(** Source for [slice_time_product]: the original Cartesian product
    of the oriented unit interval and T in Federer 4.3.9, p. 445,
    formed by 4.1.8, pp. 360–362. *)
Definition slice_time_product m (T : C m) : CZ m.+1 := P 1 m Time T.

(** Source for [slice_time_point_product]: the image of T under
    the fixed-time inclusion in Federer 4.3.9, p. 445, represented as
    the Cartesian point product by 4.1.8, p. 362. *)
Definition slice_time_point_product m (t : R) (T : C m) : CZ m :=
  P 0 m (D t) T.

(** Source for [slice_time_boundary_product]: the product
    the time product of the boundary in Federer 4.3.9 (1), p. 445. In degree
    zero this term is the zero current, by 4.1.8, p. 362. *)
Definition slice_time_boundary_product m : C m -> CZ m :=
  match m as j return C j -> CZ j with
  | 0%N => fun _ => 0
  | j.+1 => fun T => slice_time_product (B j T)
  end.

(** Source for [slice_time_product_boundary]: the boundary of the
    time product is the difference of the endpoint images minus
    the time product of the boundary. Supporting application of
    Federer 4.1.8, p. 362, in the proof of 4.3.9 (1), p. 445. *)
Lemma slice_time_product_boundary m (T : C m) :
  BZ m (slice_time_product T) =
    slice_time_point_product 1 T - slice_time_point_product 0 T -
      slice_time_boundary_product T.
Proof.
case: m T=> [|m] T.
- rewrite /slice_time_boundary_product subr0.
  exact: (@oriented_segment_product_boundary_zero R h2 1 N A U hA hU
    (a 0) (a 1) (@current_homotopy_time_segment_domain R setT
      (slice_time_full_interval R)) T).
- exact: (@oriented_segment_product_boundary_positive R h2 1 N A U hA hU
    (a 0) (a 1) (@current_homotopy_time_segment_domain R setT
      (slice_time_full_interval R)) m T).
Qed.

(** Source for [slice_time_normal_factor_flat]: the products with
    ([0,1]) and with a point remain flat in Federer 4.3.9,
    p. 445. Supporting application of 4.1.12, p. 369. *)
Local Lemma slice_time_normal_factor_flat i m (S : CA i) (T : C m) :
  @is_normal_current R h2 1 A hA i S -> Flat m T ->
  FlatZ (i + m)%N (P i m S T).
Proof.
move=> hS [K hK].
pose KS := @Build_smooth_compact_set R (R_n R 1) (Nrm 1) (hNrm 1) A
  (@current_support R h2 1 A hA i S) (fun _ _ => Logic.I) hS.2.
pose J := @Build_smooth_compact_set R Z (Nrm N.+1) (hNrm N.+1) V
  (@euclidean_cartesian_set R 1 N (smooth_compact_carrier KS)
    (smooth_compact_carrier K))
  (fun z hz => conj Logic.I (smooth_compact_in_domain K _ hz.2))
  (@current_cartesian_compact R 1 N _ _ (smooth_compact_is_compact KS)
    (smooth_compact_is_compact K)).
exists J.
exact: (@flat_current_cartesian_normal_factor R h2 1 N i m A U hA hU
  KS K J erefl S T (conj hS (fun _ hx => hx)) hK).
Qed.

(** Source for [slice_time_product_flat]: flatness of the product
    of the unit interval and T in Federer 4.3.9 (1), p. 445, by 4.1.12,
    p. 369, and normality of the segment. *)
Lemma slice_time_product_flat m (T : C m) :
  Flat m T -> FlatZ m.+1 (slice_time_product T).
Proof.
move=> hT.
apply: (@slice_time_normal_factor_flat 1 m Time T)=> //.
exact: (@oriented_segment_current_normal R h2 1 A hA
  (a 0) (a 1) (@current_homotopy_time_segment_domain R setT
    (slice_time_full_interval R))).
Qed.

(** Source for [slice_time_point_product_flat]: flatness of the
    endpoint image in Federer 4.3.9 (1), p. 445, by the normal-factor
    Cartesian product in 4.1.12, p. 369. *)
Lemma slice_time_point_product_flat m t (T : C m) :
  Flat m T -> FlatZ m (slice_time_point_product t T).
Proof.
move=> hT.
apply: (@slice_time_normal_factor_flat 0 m (D t) T)=> //.
exact: (@dirac_current_normal R h2 1 A hA (a t) Logic.I).
Qed.

(** Source for [slice_time_boundary_product_flat]: flatness of
    the time product of the boundary in Federer 4.3.9 (1), p. 445,
    by the boundary and product laws of 4.1.12, pp. 368–369. *)
Lemma slice_time_boundary_product_flat m (T : C m) :
  Flat m T -> FlatZ m (slice_time_boundary_product T).
Proof.
case: m T=> [|m] T.
- move=> _; exact: flat_current_zero.
- move=> [K hK]; apply: slice_time_product_flat.
  exists K; exact: flat_current_boundary_supported hK.
Qed.

Local Notation q := (@euclidean_last_block_map R 1 N).
Local Notation e t := (@current_cartesian_point_inclusion R 1 N (a t)).

(** Source for [slice_time_projection_image]: the projection q
    of Federer 4.3.9, p. 445, sends the time-space domain into U.
    Supporting lemma. *)
Lemma slice_time_projection_image z : V z -> U (q z).
Proof. by move=> hz; exact: hz.2. Qed.

(** Source for [slice_time_projection_local]: the projection q
    in Federer 4.3.9, p. 445, is locally Lipschitzian. Supporting
    lemma by the smooth projection of 4.1.8, p. 360. *)
Lemma slice_time_projection_local :
  @is_locally_metric_lipschitz R (M N.+1) (M N) V q.
Proof.
apply: map_slice_smooth_local_lipschitz.
exact: (@current_cartesian_last_projection_smooth R 1 N A U hA hU).
Qed.

(** Source for [slice_time_projected_current]: the pushforward by q in Federer
    4.3.9, pp. 445–446, on a compactly supported flat current,
    using the original pushforward of 4.1.14, p. 371. *)
Definition slice_time_projected_current m (S : CZ m) (hS : FlatZ m S) :=
  @CurrentFlatLipschitzPushforward.value R h2 N.+1 N m V U hV hU q
    slice_time_projection_image slice_time_projection_local S hS.

(** Source for [slice_time_inclusion_image]: the fixed-time inclusion
    e_t takes U into the time-space domain in Federer 4.3.9,
    p. 445. Supporting lemma. *)
Definition slice_time_inclusion_image t : forall x, U x -> V (e t x) :=
  fun x hx => @current_cartesian_point_inclusion_image R 1 N A U
    (a t) Logic.I x hx.

(** Source for [slice_time_inclusion_local]: the fixed-time inclusion
    e_t in Federer 4.3.9, p. 445, is locally Lipschitzian by
    the smooth inclusion of 4.1.8, p. 362. Supporting lemma. *)
Lemma slice_time_inclusion_local t :
  @is_locally_metric_lipschitz R (M N) (M N.+1) U (e t).
Proof.
apply: map_slice_smooth_local_lipschitz.
exact: (@current_cartesian_point_inclusion_smooth R 1 N U hU (a t)).
Qed.

Local Notation I m t S hS :=
  (@CurrentFlatLipschitzPushforward.value R h2 N N.+1 m U V hU hV
    (e t) (slice_time_inclusion_image t) (slice_time_inclusion_local t) S hS).

(** Source for [slice_time_point_product_pushforward]: the actual
    flat pushforward under e_t in Federer 4.3.9 (1), p. 445,
    is the Cartesian point product of 4.1.8, p. 362. *)
Lemma slice_time_point_product_pushforward m t (S : C m) (hS : Flat m S) :
  I m t S hS = slice_time_point_product t S.
Proof.
pose hSmooth := @current_cartesian_point_inclusion_smooth R 1 N U hU (a t).
pose hProper := @current_cartesian_point_inclusion_proper R h2 1 N m A U
  hA hU (a t) Logic.I S.
rewrite (@current_flat_lipschitz_pushforward_smooth R h2 N N.+1 m U V hU hV
  (e t) (slice_time_inclusion_image t) (slice_time_inclusion_local t)
  S hS hSmooth hProper).
exact: esym (@current_cartesian_point_product R h2 1 N m A U hA hU
  (a t) Logic.I S).
Qed.

(** Source for [slice_time_projected_point_product]: projection after fixed-time inclusion preserves S
    in the proof of Federer 4.3.9 (1), p. 445. It follows from
    the composition being the identity by 4.1.14, p. 371. *)
Lemma slice_time_projected_point_product m t (S : C m) (hS : Flat m S)
    (hP : FlatZ m (slice_time_point_product t S)) :
  slice_time_projected_current hP = S.
Proof.
pose hI := @CurrentFlatLipschitzPushforward.laws R h2 N N.+1 m U V hU hV
  (e t) (slice_time_inclusion_image t) (slice_time_inclusion_local t) S hS.
have hEq := slice_time_point_product_pushforward t hS.
rewrite /slice_time_projected_current
  (@current_flat_lipschitz_pushforward_congruence R h2 N.+1 N m V U hV hU
    q slice_time_projection_image slice_time_projection_local _ _ hP hI.1
      (esym hEq)).
rewrite -(@current_flat_lipschitz_pushforward_composition R h2 N N.+1 N m
  U V U hU hV hU (e t) q (slice_time_inclusion_image t)
  slice_time_projection_image (slice_time_inclusion_local t)
  slice_time_projection_local S hS).
have hIdLocal : @is_locally_metric_lipschitz R (M N) (M N) U id.
  apply: metric_lipschitz_is_local.
  apply: (@metric_lipschitz_of_bound R (M N) (M N) U id 1).
  split; first exact: Num.Theory.ler01.
  by move=> x y _ _; rewrite mul1r.
rewrite (@current_flat_lipschitz_pushforward_domain_agreement R h2 N N m U U
  hU hU (fun x => q (e t x)) id _ (fun x hx => hx) _ hIdLocal
  (fun x _ => @current_cartesian_point_inclusion_left_inverse R 1 N (a t) x)
  S hS).
exact: current_flat_lipschitz_identity_pushforward.
Qed.
End SliceTimeProducts.
