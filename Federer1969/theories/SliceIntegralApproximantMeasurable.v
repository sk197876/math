(** Federer (1969), 4.3.11, p. 448: the integral flat slice
    representatives for the approximants of 4.1.24, p. 380.
    The finite signed generator sums use 4.1.22, p. 379, and the
    slice linearity of 4.3.1, p. 437. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  LipschitzUP LipschitzBasic LipschitzConstantSealed OpenLocalLipschitzCompact
  CurrentSpaces CurrentSupportExtensionality CurrentSupportGeometry
  FlatCurrentsUP FlatCurrentUnion FlatCurrentImageSubgroup
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  GeneratedAdditiveSubgroupUP TopologicalGroupUP
  PolyhedralCurrentGenerators PolyhedralCurrentAlgebra PolyhedralCurrentFlat
  RectifiableCurrentApproximationUP RectifiableCurrentBasic RectifiableCurrentAlgebra RectifiableCurrentWitnesses
  RectifiableCurrentPushforward IntegralCurrentInclusions IntegralCurrentGroupSpaces
  IntegralFlatCurrentMetric InnerConvex ConvexHullUP ConvexHull
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableTotalBasic PartialFunctionBasic
  MapSliceDefinition MapSliceSliceLaws SlicePropertiesFlat
  SliceIntegralConvexIndex SliceIntegralGaugeMaps SliceIntegralCompactMeasurable
  SliceIntegralConvexImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralApproximantMeasurable.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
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
Local Notation G := (@integral_flat_current_metric R h2 N k U hU K).
Local Notation inc := (@integral_flat_current_inclusion R h2 N k U hU K).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).

(** Source for [slice_integral_compact_field]: supporting step for the
    summability of the slices in Federer 4.3.2(5), pp. 438–439, used with
    compact normal-mass layers for the integral flat bound in 4.3.11, p. 448. *)
Definition slice_integral_compact_field (u : M n -> G) : Prop :=
  is_measure_measurable_function Leb (partial_function_total u) /\
  exists (I : countType) (D : I -> set G),
    (forall i, compact (D i)) /\ measure_almost_everywhere Leb [set y | exists i, D i (u y)].
Local Notation CompactField := slice_integral_compact_field.

(** Source for [compact_field_zero]: supporting step for the summability of
    the slices in Federer 4.3.2(5), pp. 438–439, used with compact normal-mass
    layers for the integral flat bound in 4.3.11, p. 448. *)
Local Lemma compact_field_zero : CompactField (fun _ => 0).
Proof.
split; first exact: (@measurable_total_constant R (M n) G Leb hLeb (0:G)).
exists [the countType of (nat : Type)], (fun _ : nat => [set (0 : G)]); split.
- by move=> i; exact: compact_set1.
by apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_true hLeb))=> y _; exists 0%N.
Qed.

(** Source for [compact_field_subtract]: supporting step for the summability
    of the slices in Federer 4.3.2(5), pp. 438–439, used with compact normal-
    mass layers for the integral flat bound in 4.3.11, p. 448. *)
Local Lemma compact_field_subtract u v :
  CompactField u -> CompactField v -> CompactField (fun y => u y-v y).
Proof.
move=> [hu [I [A [hA hU']]]] [hv [J [B [hB hV']]]].
pose F (z : G*G) : G := z.1-z.2.
have hF := @slice_integral_flat_subtract_continuous R h2 N k U hU K.
have [h [hCompact hCover]] := @slice_compact_fields_continuous R (M n) G G G Leb hLeb 0 0
  I J A B hA hB u v F hF hu hv hU' hV'.
split; first exact: h.
by exists [the countType of (I*J)%type], (fun ij => F @` (A ij.1 `*` B ij.2)); split=> // ij; exact: hCompact.
Qed.

(** Source for [compact_field_add]: supporting step for the summability of the
    slices in Federer 4.3.2(5), pp. 438–439, used with compact normal-mass
    layers for the integral flat bound in 4.3.11, p. 448. *)
Local Lemma compact_field_add u v :
  CompactField u -> CompactField v -> CompactField (fun y => u y+v y).
Proof.
move=> hu hv.
have h := compact_field_subtract hu (compact_field_subtract compact_field_zero hv).
have e : (fun y : M n => u y-(0-v y)) = (fun y => u y+v y).
  by apply: funext=> y; rewrite sub0r opprK.
by rewrite e in h.
Qed.

(** Source for [Good]: supporting step for the summability of the slices in
    Federer 4.3.2(5), pp. 438–439, used with compact normal-mass layers for
    the integral flat bound in 4.3.11, p. 448. *)
Local Definition Good (Q : C p) := exists hQ : Flat Q, exists u : M n -> G,
  CompactField u /\ measure_almost_everywhere Leb [set y | At Q hQ y (Slice Q hQ y) /\ inc (u y) = Slice Q hQ y].

(** Source for [slice_integral_measurable_zero]: supporting step for the
    summability of the slices in Federer 4.3.2(5), pp. 438–439, used with
    compact normal-mass layers for the integral flat bound in 4.3.11, p. 448. *)
Local Lemma slice_integral_measurable_zero : Good 0.
Proof.
pose h0 := @flat_current_zero R h2 N p U hU.
exists h0, (fun _ => 0); split; first exact: compact_field_zero.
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
by rewrite raddf0 ((@current_empty_support_iff_zero R h2 N k U hU (Slice 0 h0 y)).1 hOff).
Qed.

(** Source for [slice_integral_measurable_linear]: supporting step for the
    summability of the slices in Federer 4.3.2(5), pp. 438–439, used with
    compact normal-mass layers for the integral flat bound in 4.3.11, p. 448. *)
Local Lemma slice_integral_measurable_linear (A B : C p) (e : R) :
  (e = 1 \/ e = -1) -> Good A -> Good B -> Good (e*:A+B).
Proof.
move=> hSign [hA [u [hU' hAE]]] [hB [v [hV' hBE]]].
pose hQ := @flat_current_linear_combination R h2 N p U hU e A B hA hB.
pose eu (y : M n) : G := if e == 1 then u y else -u y.
have hNeg : (-1:R) < 0 by rewrite oppr_lt0 ltr01.
have hNe : (-1:R) != 1 by rewrite (lt_eqF (lt_trans hNeg ltr01)).
have hEu : CompactField eu.
  rewrite /eu; case: hSign=> ->; first by rewrite eqxx.
  rewrite (negPf hNe).
  have h := compact_field_subtract compact_field_zero hU'.
  have eU : (fun y : M n => 0-u y) = (fun y => -u y) by apply: funext=> y; rewrite sub0r.
  by rewrite -eU.
exists hQ, (fun y => eu y+v y); split; first exact: compact_field_add hEu hV'.
apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb hAE hBE))=> y [[ha eA] [hb eB]].
have hAt := @slice_at_linear R h2 N n U hU f hf k e A B _ hA hB hQ y _ _ erefl ha hb.
change (At _ hQ y (Slice _ hQ y) /\ inc (eu y+v y) = Slice _ hQ y).
rewrite (map_slice_at_eq hAt); split=> //.
rewrite raddfD eB /eu.
case: hSign=> ->; first by rewrite eqxx scale1r eA.
by rewrite (negPf hNe) scaleN1r raddfN eA.
Qed.

(** Source for [slice_integral_measurable_subgroup]: supporting step for the
    summability of the slices in Federer 4.3.2(5), pp. 438–439, used with
    compact normal-mass layers for the integral flat bound in 4.3.11, p. 448. *)
Local Lemma slice_integral_measurable_subgroup :
  is_subgroup (fun A B : C p => A+B) (fun A => -A) 0 Good.
Proof.
constructor; first exact: slice_integral_measurable_zero.
- move=> A B hA hB.
  by have h := @slice_integral_measurable_linear A B 1 (or_introl erefl) hA hB; rewrite scale1r in h.
move=> A hA.
have h := @slice_integral_measurable_linear A 0 (-1) (or_intror erefl)
  hA slice_integral_measurable_zero.
by rewrite scaleN1r addr0 in h.
Qed.

(** Source for [slice_integral_approximant_measurable]: apply the
    compact-source result to every signed generator of 4.1.22,
    p. 379, in the approximation in 4.1.24, p. 380. *)
Theorem slice_integral_approximant_measurable (Q : C p) (hQ : Flat Q) :
  @is_rectifiable_image_approximant R h2 N p U hU K Q ->
  exists u : M n -> G, CompactField u /\ measure_almost_everywhere Leb [set y | inc (u y) = Slice Q hQ y].
Proof.
move=> hApprox.
have h : Good Q.
  case: hApprox=> d [Z [hZ [L [g [hImage [hLip [P [hP [hLK hValue]]]]]]]]].
  pose hG := metric_lipschitz_is_local hLip.
  pose FlatZ i := @is_flat_current R h2 d i Z hZ.
  pose push i := @CurrentFlatLipschitzPushforward.value R h2 d N i Z U hZ hU g hImage hG.
  pose GoodZ (A : @current_space R h2 d Z hZ p) := exists hA : FlatZ p A, Good (push p A hA).
  have hSub := @flat_current_image_subgroup R h2 d N p Z U hZ hU
    g hImage hG Good slice_integral_measurable_subgroup.
  have hGen : @polyhedral_simplex_generators R h2 d p Z hZ L `<=` GoodZ.
    move=> A [x [hL <-]].
    pose S := @open_oriented_simplex_current R h2 d p Z hZ x.
    pose D := @polyhedral_simplex_vertex_hull R d p x.
    have hDZ : D `<=` Z by move=> z hz; exact: smooth_compact_in_domain L z (hL z hz).
    pose J := @slice_integral_simplex_compact_index R d Z p x hDZ.
    have hJK z : smooth_compact_carrier J z -> smooth_compact_carrier K (g z).
      by move=> hz; exact: hLK z (hL z hz).
    have hJ : smooth_compact_carrier J !=set0.
      exists (x ord0); apply: convex_hull_includes; by exists ord0.
    have hConvex : is_inner_convex (smooth_compact_carrier J) :=
      @convex_hull_convex R (R_n R d) [set z | exists i, x i=z].
    have hSP := @integral_polyhedral_current_generator R h2 d p Z hZ J x (@subset_refl _ D).
    have hSI := @integral_polyhedral_current_integral_supported R h2 d Z hZ J p S hSP.
    pose hSK := rectifiable_current_flat_supported (integral_current_is_rectifiable_supported hSI).
    pose hS : FlatZ p S := ex_intro _ J hSK.
    pose W := push p S hS.
    pose hW := (@CurrentFlatLipschitzPushforward.laws R h2 d N p Z U hZ hU g hImage hG S hS).1.
    have [u [C0 [hC0 [hu hU']]]] := @slice_integral_convex_image_measurable R h2 d N n k
      Z U hZ hU J K hJ hConvex g hImage hG hJK f hf S hSI.
    exists hS, hW, u; split.
    - split; first exact: hu.
      exists [the countType of (nat : Type)], C0; split; first exact: hC0.
      by apply: (measure_almost_everywhere_mono hLeb _ hU')=> y [_ hY].
    pose Jg := @current_lipschitz_compact_image R d N Z U hZ g hImage hG J.
    have hWK := rectifiable_current_flat_supported
      (@rectifiable_current_lipschitz_pushforward R h2 d N p Z U hZ hU g hImage hG J S hS
        (integral_current_is_rectifiable_supported hSI)).
    have hLW := @norm_open_local_lipschitz_compact R (R_n R N) (R_n R n)
      (NX N) (NX n) (hNX N) (hNX n) U f (smooth_compact_carrier Jg) hU hf
      (smooth_compact_is_compact Jg) (smooth_compact_in_domain Jg).
    have hAt := @federer_4_3_2_4 R h2 N n U hU f hf Jg _
      (LipschitzConstant.laws hLW) k W hWK hW.
    by apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb hAt hU'))=> y [[hy _] [eY _]].
  have [hPflat hGood] := (@generated_additive_subgroup_least _ _ _
    (@integral_polyhedral_current_class_laws R h2 d p Z hZ L) GoodZ hSub hGen P hP).
  have hPush : push p P hPflat = Q.
    pose h0 : FlatZ p P := ex_intro _ L
      (@integral_polyhedral_current_flat_supported R h2 d p Z hZ L P hP).
    by rewrite (Prop_irrelevance hPflat h0); exact: hValue.
  by rewrite -hPush.
case: h=> hF [u [hu hU']].
exists u; split=> //.
rewrite (Prop_irrelevance hQ hF).
by apply: (measure_almost_everywhere_mono hLeb _ hU')=> y [_ hY].
Qed.
End SliceIntegralApproximantMeasurable.
