(** Federer (1969), 4.3.9 (1), p. 445: the homotopy identity
    for slices of arbitrary compactly supported flat currents. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanBlockLinearMaps CurrentCartesianDomain
  CurrentCartesianPointInclusion CurrentHomotopyUP CurrentHomotopyDomain
  LipschitzUP LipschitzConstantSealed OpenLocalLipschitzCompact
  MetricLocalLipschitzComposition CurrentSpaces CurrentBoundary SmoothCompactSet
  FlatCurrentsUP FlatCurrentBoundary FlatCurrentUnion
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MapSliceDefinition MapSliceSliceLaws SlicePropertiesFlat
  SlicePropertiesImageSlice SliceTimeProducts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTimeFormula.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n : nat.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R N.+1).
Local Notation Y := (R_n R n).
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
Local Notation BZ m := (@current_boundary R h2 N.+1 m V hV).
Local Notation Flat m := (@is_flat_current R h2 N m U hU).
Local Notation FlatZ m := (@is_flat_current R h2 N.+1 m V hV).
Local Notation FlatK m K := (@is_flat_current_supported_in R h2 N m U hU K).
Local Notation Point t T := (slice_time_point_product t T).
Local Notation Whole T := (slice_time_product T).
Local Notation Edge T := (slice_time_boundary_product T).
Local Notation q := (@euclidean_last_block_map R 1 N).
Local Notation e t := (@current_cartesian_point_inclusion R 1 N
  (@euclidean_one_embed R t)).
Local Notation he t := (@slice_time_inclusion_image R N U t).
Local Notation heL t := (@slice_time_inclusion_local R N U hU t).
Local Notation hq := (@slice_time_projection_image R N U).
Local Notation hqL := (@slice_time_projection_local R N U hU).
Local Notation Project m S hS :=
  (@slice_time_projected_current R h2 N U hU m S hS).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).

Variable h : Z -> Y.
Hypothesis hL : @is_locally_metric_lipschitz R (M N.+1) (M n) V h.
Local Notation ht t := (fun x : X => h (e t x)).
Local Notation htL t :=
  (@metric_local_lipschitz_composition R (M N) (M N.+1) (M n) U V
    (e t) h (he t) (heL t) hL).
Local Notation Sh k T hT y :=
  (@map_slice R h2 N.+1 n k V hV h hL T hT y).
Local Notation St k t T hT y :=
  (@map_slice R h2 N n k U hU (ht t) (htL t) T hT y).
Local Notation At k T hT y S :=
  (@is_map_slice_at R h2 N.+1 n k V hV h hL T hT y S).

(** Source for [slice_time_slice_flat_ae]: the time-space slices in
    Federer 4.3.9 (1), p. 445, exist and are flat almost everywhere
    by 4.3.2(4), p. 438. Supporting lemma. *)
Local Lemma slice_time_slice_flat_ae k (Q : CZ (k+n)) (hQ : FlatZ (k+n) Q) :
  measure_almost_everywhere Leb [set y |
    At k Q hQ y (Sh k Q hQ y) /\ FlatZ k (Sh k Q hQ y)].
Proof.
have [K hK] := hQ.
have hLip := @norm_open_local_lipschitz_compact R Z Y (Nrm N.+1) (Nrm n)
  (hNrm N.+1) (hNrm n) V h (smooth_compact_carrier K) hV hL
  (smooth_compact_is_compact K) (smooth_compact_in_domain K).
have hF := @federer_4_3_2_4 R h2 N.+1 n V hV h hL K _
  (LipschitzConstant.laws hLip) k Q hK hQ.
apply: (measure_almost_everywhere_mono hLeb _ hF)=> y [hAt hK'].
by split=> //; exists K.
Qed.

(** Source for [slice_time_slice_current_eq]: the map slice of
    Federer 4.3.1, p. 437, depends on the current, independently of
    its flatness evidence. Supporting lemma for 4.3.9, p. 445. *)
Local Lemma slice_time_slice_current_eq k (Q S : CZ (k+n))
    (hQ : FlatZ (k+n) Q) (hS : FlatZ (k+n) S) y :
  Q = S -> Sh k Q hQ y = Sh k S hS y.
Proof. by move=> hQS; subst S; rewrite (Prop_irrelevance hQ hS). Qed.

(** Source for [slice_time_endpoint_slice]: the slice at time t
    is the projection of the slice of the endpoint image, as in the
    first line of the proof of Federer 4.3.9 (1), p. 445. The two
    identities used are 4.3.2(7), p. 438, and the projection-inclusion identity. *)
Local Lemma slice_time_endpoint_slice k (K : smooth_compact_set (hNrm N) U)
    (T : C (k+n)) (hTK : FlatK (k+n) K T) (hT : Flat (k+n) T) t
    (hPt : FlatZ (k+n) (Point t T)) :
  measure_almost_everywhere Leb [set y |
    exists hZ : FlatZ k (Sh k (Point t T) hPt y),
      Project k (Sh k (Point t T) hPt y) hZ = St k t T hT y].
Proof.
pose I d S hS := @CurrentFlatLipschitzPushforward.value R h2 N N.+1 d
  U V hU hV (e t) (he t) (heL t) S hS.
have hI d S hS := (@CurrentFlatLipschitzPushforward.laws R h2 N N.+1 d
  U V hU hV (e t) (he t) (heL t) S hS).1.
have hMain := @federer_4_3_2_7_slice R h2 N N.+1 n k U hU V hV
  (e t) (he t) (heL t) h hL K T hTK hT (hI (k+n)%N T hT).
apply: (measure_almost_everywhere_mono hLeb _ hMain)=> y [hS hEy].
pose S := St k t T hT y.
have hProduct : Point t S = Sh k (Point t T) hPt y.
  rewrite -(slice_time_point_product_pushforward t hS) hEy.
  exact: (@slice_time_slice_current_eq k (I (k+n)%N T hT) (Point t T)
    (hI (k+n)%N T hT) hPt y (slice_time_point_product_pushforward t hT)).
have hP := @slice_time_point_product_flat R h2 N U hU k t S hS.
have hZ : FlatZ k (Sh k (Point t T) hPt y) by rewrite -hProduct.
exists hZ.
rewrite /slice_time_projected_current
  (@current_flat_lipschitz_pushforward_congruence R h2 N.+1 N k V U hV hU
    q hq hqL _ _ hZ hP (esym hProduct)).
exact: (@slice_time_projected_point_product R h2 N U hU k t S hS hP).
Qed.

(** Source for [federer_4_3_9_1]: the difference of the two endpoint
    slices equals the projection of the sum of the boundary-product
    slice and (-1)^n times the boundary of the product slice, for
    Lebesgue almost all y, Federer 4.3.9 (1), p. 445. The proof uses
    the time-product boundary of 4.1.8 and the slice boundary of
    4.3.1. The time product of the boundary is zero in degree zero. *)
Theorem federer_4_3_9_1 k (K : smooth_compact_set (hNrm N) U)
    (T : C (k+n)) (hTK : FlatK (k+n) K T) (hT : Flat (k+n) T) :
  let hWhole := @slice_time_product_flat R h2 N U hU (k+n) T hT in
  let hEdge := @slice_time_boundary_product_flat R h2 N U hU (k+n) T hT in
  measure_almost_everywhere Leb [set y |
    let W := Sh k.+1 (Whole T) hWhole y in
    let E := Sh k (Edge T) hEdge y in
    exists hZ : FlatZ k (E + (-1)^+n *: BZ k W),
      St k 1 T hT y - St k 0 T hT y =
        Project k (E + (-1)^+n *: BZ k W) hZ].
Proof.
move=> hWhole hEdge.
pose P := Whole T.
pose E := Edge T.
pose P0 := Point 0 T.
pose P1 := Point 1 T.
pose h0 := @slice_time_point_product_flat R h2 N U hU (k+n) 0 T hT.
pose h1 := @slice_time_point_product_flat R h2 N U hU (k+n) 1 T hT.
have hB : FlatZ (k+n) (BZ (k+n) P).
  have [J hJ] := hWhole.
  exists J; exact: flat_current_boundary_supported hJ.
have hEnds := measure_almost_everywhere_and hLeb
  (@slice_time_endpoint_slice k K T hTK hT 0 h0)
  (@slice_time_endpoint_slice k K T hTK hT 1 h1).
have hSlices := measure_almost_everywhere_and hLeb
  (@slice_time_slice_flat_ae k P0 h0) (@slice_time_slice_flat_ae k P1 h1).
have hTerms := measure_almost_everywhere_and hLeb
  (@slice_time_slice_flat_ae k E hEdge) (@slice_time_slice_flat_ae k.+1 P hWhole).
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hEnds
    (measure_almost_everywhere_and hLeb hSlices hTerms))).
move=> y [[[hQ0 hLeft] [hQ1 hRight]] [[[hAt0 _] [hAt1 _]] [[hE _] [hP _]]]].
pose Z0 := Sh k P0 h0 y.
pose Z1 := Sh k P1 h1 y.
pose W := Sh k.+1 P hWhole y.
pose S := Sh k E hEdge y + (-1)^+n *: BZ k W.
have hAtB := (@federer_4_3_1_slice_boundary R h2 N.+1 n V hV h hL k
  P hWhole hB y W hP).1.
pose D := P1 - P0.
have hD : FlatZ (k+n) D.
  rewrite /D addrC -scaleN1r.
  exact: flat_current_linear_combination h0 h1.
have hD0 : D = (-1:R) *: P0 + P1 by rewrite /D scaleN1r addrC.
have hD1 : D = (1:R) *: E + BZ (k+n) P.
  by rewrite scale1r /P /E slice_time_product_boundary addrC subrK.
have hSD := @slice_at_linear R h2 N.+1 n V hV h hL k (-1)
  P0 P1 D h0 h1 hD y Z0 Z1 hD0 hAt0 hAt1.
have hSS := @slice_at_linear R h2 N.+1 n V hV h hL k 1
  E (BZ (k+n) P) D hEdge hB hD y _ _ hD1 hE hAtB.
have hEq : Z1 - Z0 = S.
  by move: (map_slice_at_unique hSD hSS); rewrite /S scaleN1r
    [- Z0 + Z1]addrC scale1r.
have hDiff : FlatZ k (Z1 - Z0).
  rewrite addrC -scaleN1r; exact: flat_current_linear_combination hQ0 hQ1.
have hSum : FlatZ k S by rewrite -hEq.
exists hSum.
rewrite /slice_time_projected_current
  -(@current_flat_lipschitz_pushforward_congruence R h2 N.+1 N k V U hV hU
    q hq hqL _ _ hDiff hSum hEq).
rewrite /slice_time_projected_current in hRight hLeft.
by rewrite (@current_flat_lipschitz_pushforward_subtract R h2 N.+1 N k
  V U hV hU q hq hqL _ _ hQ1 hQ0 hDiff) hRight hLeft.
Qed.
End SliceTimeFormula.
