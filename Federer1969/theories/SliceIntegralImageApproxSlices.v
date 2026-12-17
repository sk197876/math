(** Federer (1969), 4.3.11, p. 448: slices of a rectifiable image
    approximant remain in the original compact index. Use 4.3.6,
    p. 443, on the convex hull of each simplex generator, then the
    image identity of 4.3.2(7), p. 438. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet LipschitzUP LipschitzBasic LipschitzConstantSealed
  OpenLocalLipschitzCompact MetricLocalLipschitzComposition
  CurrentSpaces CurrentSupportExtensionality CurrentSupportGeometry
  FlatCurrentsUP FlatCurrentFinite FlatCurrentUnion FlatCurrentImageSubgroup
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  GeneratedAdditiveSubgroupUP TopologicalGroupUP
  PolyhedralCurrentGenerators PolyhedralCurrentAlgebra PolyhedralCurrentFlat
  RectifiableCurrentApproximationUP RectifiableImageIntegral
  RectifiableCurrentBasic RectifiableCurrentWitnesses RectifiableCurrentAlgebra RectifiableCurrentNegate
  RectifiableCurrentPushforward IntegralCurrentMonotone
  IntegralCurrentClassesUP IntegralCurrentInclusions
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MapSliceDefinition MapSliceSliceLaws SlicePropertiesFlat SlicePropertiesImageSlice
  SliceIntegralClasses SliceIntegralConvexIndex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralImageApproxSlices.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n k : nat.
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hNX d)).
Variable U : set (R_n R N).
Hypothesis hU : forall x, U x -> norm_domain_interior (NX N) U x.
Variable K : smooth_compact_set (hNX N) U.
Variable f : R_n R N -> R_n R n.
Hypothesis hf : @is_locally_metric_lipschitz R (M N) (M n) U f.
Local Notation p := (k+n)%N.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation Flat := (@is_flat_current R h2 N p U hU).
Local Notation Slice T hT := (@map_slice R h2 N n k U hU f hf T hT).
Local Notation At T hT y := (@is_map_slice_at R h2 N n k U hU f hf T hT y).
Local Notation Rect := (@is_rectifiable_current_supported_in R h2 N k U hU K).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).

(** Source for [Good]: supporting step for the integral slice classes of
    Federer 4.3.6, p. 443, and addition of the slices of the generators for
    4.3.11, p. 448. *)
Local Definition Good (Q : C p) := exists hQ : Flat Q,
  measure_almost_everywhere Leb [set y | At Q hQ y (Slice Q hQ y) /\ Rect (Slice Q hQ y)].

(** Source for [slice_integral_approx_zero]: supporting step for the integral
    slice classes of Federer 4.3.6, p. 443, and addition of the slices of the
    generators for 4.3.11, p. 448. *)
Local Lemma slice_integral_approx_zero : Good 0.
Proof.
pose h0 := @flat_current_zero R h2 N p U hU.
exists h0.
have h0K := @rectifiable_current_flat_supported R h2 N p U hU K 0
  (@rectifiable_current_zero R h2 N p U hU K).
have hLip := @norm_open_local_lipschitz_compact R (R_n R N) (R_n R n)
  (NX N) (NX n) (hNX N) (hNX n) U f (smooth_compact_carrier K) hU hf
  (smooth_compact_is_compact K) (smooth_compact_in_domain K).
have hAE := @federer_4_3_2_4 R h2 N n U hU f hf K _
  (LipschitzConstant.laws hLip) k 0 h0K h0.
apply: (measure_almost_everywhere_mono hLeb _ hAE)=> y [hy _]; split=> //.
have hS := @federer_4_3_1_slice_support R h2 N n U hU f hf k 0 h0 y _ hy.
have hOff : @current_support R h2 N U hU k (Slice 0 h0 y) `<=` set0.
  move=> x hx.
  exact: ((@current_empty_support_iff_zero R h2 N p U hU 0).2 erefl x (hS x hx).2).
rewrite ((@current_empty_support_iff_zero R h2 N k U hU (Slice 0 h0 y)).1 hOff).
exact: rectifiable_current_zero.
Qed.

(** Source for [slice_integral_approx_linear]: supporting step for the
    integral slice classes of Federer 4.3.6, p. 443, and addition of the
    slices of the generators for 4.3.11, p. 448. *)
Local Lemma slice_integral_approx_linear (A B : C p) (e : R) :
  (e = 1 \/ e = -1) -> Good A -> Good B -> Good (e*:A+B).
Proof.
move=> hSign [hA hAE] [hB hBE].
pose hQ := @flat_current_linear_combination R h2 N p U hU e A B hA hB.
exists hQ.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hAE hBE))=> y [[ha hRA] [hb hRB]].
have hAt := @slice_at_linear R h2 N n U hU f hf k e A B _ hA hB hQ y _ _ erefl ha hb.
change (At _ hQ y (Slice _ hQ y) /\ Rect (Slice _ hQ y)).
rewrite (map_slice_at_eq hAt); split=> //.
apply: rectifiable_current_add hRB.
case: hSign=> ->; first by rewrite scale1r.
by rewrite scaleN1r; exact: rectifiable_current_negate.
Qed.

(** Source for [slice_integral_approx_subgroup]: supporting step for the
    integral slice classes of Federer 4.3.6, p. 443, and addition of the
    slices of the generators for 4.3.11, p. 448. *)
Local Lemma slice_integral_approx_subgroup :
  is_subgroup (fun A B : C p => A+B) (fun A => -A) 0 Good.
Proof.
constructor; first exact: slice_integral_approx_zero.
- move=> A B hA hB.
  by have h := @slice_integral_approx_linear A B 1 (or_introl erefl) hA hB; rewrite scale1r in h.
- move=> A hA.
  have h := @slice_integral_approx_linear A 0 (-1) (or_intror erefl)
    hA slice_integral_approx_zero.
  by rewrite scaleN1r addr0 in h.
Qed.

(** Source for [slice_integral_image_approximant_slices]: the
    finite signed generators of 4.1.22, p. 379, are enough for the
    same-index assertion in 4.3.11, p. 448. The arbitrary compact
    image of a generator hull need not be a neighbourhood retract. *)
Theorem slice_integral_image_approximant_slices (Q : C p) (hQ : Flat Q) :
  @is_rectifiable_image_approximant R h2 N p U hU K Q ->
  measure_almost_everywhere Leb [set y | At Q hQ y (Slice Q hQ y) /\ Rect (Slice Q hQ y)].
Proof.
move=> hApprox.
case: hApprox=> d [Z [hZ [L [g [hImage [hLip [P [hP [hLK hValue]]]]]]]]].
pose hG := metric_lipschitz_is_local hLip.
pose F x := f (g x).
pose hF := @metric_local_lipschitz_composition R (M d) (M N) (M n)
  Z U g f hImage hG hf.
pose FlatZ j := @is_flat_current R h2 d j Z hZ.
pose Push j := @CurrentFlatLipschitzPushforward.value R h2 d N j Z U hZ hU g hImage hG.
pose GoodZ (A : @current_space R h2 d Z hZ p) := exists hA : FlatZ p A, Good (Push p A hA).
have hSub := @flat_current_image_subgroup R h2 d N p Z U hZ hU
  g hImage hG Good slice_integral_approx_subgroup.
have hGen : @polyhedral_simplex_generators R h2 d p Z hZ L `<=` GoodZ.
  move=> A [v [hv <-]].
  pose S := @open_oriented_simplex_current R h2 d p Z hZ v.
  pose C := @polyhedral_simplex_vertex_hull R d p v.
  have hCZ : C `<=` Z by move=> x hx; exact: smooth_compact_in_domain L x (hv x hx).
  pose J := @slice_integral_simplex_compact_index R d Z p v hCZ.
  have hJLK x : smooth_compact_carrier J x -> smooth_compact_carrier K (g x).
    by move=> hx; exact: hLK x (hv x hx).
  have hRet := @slice_integral_simplex_index_retract R d Z p v hCZ.
  have hSP := @integral_polyhedral_current_generator R h2 d p Z hZ J v (@subset_refl _ C).
  have hSI := @integral_polyhedral_current_integral_supported R h2 d Z hZ J p S hSP.
  have hRS := integral_current_is_rectifiable_supported hSI.
  have hSK := rectifiable_current_flat_supported hRS.
  pose hS : FlatZ p S := ex_intro _ J hSK.
  exists hS.
  pose W := Push p S hS.
  have hWK := rectifiable_current_flat_supported
    (@rectifiable_current_lipschitz_pushforward R h2 d N p
      Z U hZ hU g hImage hG J S hS hRS).
  pose hW := (@CurrentFlatLipschitzPushforward.laws R h2 d N p Z U hZ hU
    g hImage hG S hS).1.
  exists hW.
  have hNat := @federer_4_3_2_7_slice R h2 d N n k Z hZ U hU g hImage hG f hf J S hSK hS hW.
  have hSR := @slice_rectifiable_supported R h2 d n Z hZ F hF J hRet k S hS
    hRS.
  pose Jg := @current_lipschitz_compact_image R d N Z U hZ g hImage hG J.
  have hJg : smooth_compact_carrier Jg `<=` smooth_compact_carrier K.
    rewrite /Jg current_lipschitz_compact_image_carrier.
    by move=> x [z hz <-]; exact: hJLK z hz.
  have hLW := @norm_open_local_lipschitz_compact R (R_n R N) (R_n R n)
    (NX N) (NX n) (hNX N) (hNX n) U f (smooth_compact_carrier Jg) hU hf
    (smooth_compact_is_compact Jg) (smooth_compact_in_domain Jg).
  have hAt := @federer_4_3_2_4 R h2 N n U hU f hf Jg _
    (LipschitzConstant.laws hLW) k W hWK hW.
  apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb hAt
    (measure_almost_everywhere_and hLeb hNat hSR))).
  move=> y [[hy _] [[hSy hEq] [_ hR]]]; split=> //.
  rewrite -hEq.
  apply: (@rectifiable_current_compact_monotone R h2 N U hU Jg K hJg k).
  exact: (@rectifiable_current_lipschitz_pushforward R h2 d N k Z U hZ hU
    g hImage hG J _ hSy hR).
have [hPFlat [hImageFlat hAE]] :=
  (@generated_additive_subgroup_least _ _ _
    (@integral_polyhedral_current_class_laws R h2 d p Z hZ L)
    GoodZ hSub hGen P hP).
have hPush : Push p P hPFlat = Q.
  pose h0 : FlatZ p P := ex_intro _ L
    (@integral_polyhedral_current_flat_supported R h2 d p Z hZ L P hP).
  have hPf : hPFlat = h0 := Prop_irrelevance _ _.
  by rewrite hPf; exact: hValue.
move: hImageFlat hAE; rewrite hPush=> hQ0.
by rewrite (Prop_irrelevance hQ0 hQ).
Qed.
End SliceIntegralImageApproxSlices.
