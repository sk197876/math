(** Federer (1969), 4.3.11, pp. 448–449: the projected variation
    of a compact transverse portion is bounded by Lebesgue measure.
    Apply 3.1.18, pp. 229–230, in the coordinates of 3.1.22,
    pp. 235–236, and 2.10.19(1), p. 181, before the product
    rectangle estimate of 2.6.5, p. 120. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormClassZeroTopology NormClassOneCompactLipschitz
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates FiniteNormEquivalence EuclideanSubmanifoldUP TangentConeUP
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanProductBox
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanDistributionMeasureContext
  TopologicalProductMaps TopologicalBorel BorelRegularMeasureUP
  LipschitzUP MetricClosedBalls MetricOpenShrinking CompactFiniteCover
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureFiniteUnionBound
  MeasureAbsoluteContinuity RegularMeasureUP HausdorffMeasure HausdorffUpperMetricDensity
  MetricDensities SliceTransverseManifoldChart SliceTransverseChartGrowth.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope fset_scope.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ProjectedVariation.
Variable R : realType.
Variables N n k : nat.
Local Notation m := (n+k)%N.
Local Notation E d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Local Notation IT d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation X := (E N).
Local Notation Y := (E n).
Local Notation Z := (E m).
Local Notation H := (@hausdorff_measure R (IT N) m).
Local Notation Leb d := (@euclidean_lebesgue_measure R d).
Local Notation hLeb d := (euclidean_lebesgue_is_measure R d).
Local Notation p := (@euclidean_first_block_map R n k).
Local Notation q := (@euclidean_last_block R n k).
Variables (U A S : set (XT N)) (f : X->Y) (D : X->Hom X Y).
Variable mu : set (IT N)->\bar R.
Hypotheses (hA : @is_euclidean_submanifold R N m 1%N A)
  (hf : is_norm_class_one_field (NX N) (NX n) U f D)
  (hS : @compact (XT N) S) (hSU : S `<=` U) (hSA : S `<=` A)
  (hRank : forall x, S x -> forall y : Y,
    exists v, norm_tangent_cone (NX N) A x v /\ D x v=y)
  (hm : is_measure mu) (hr : is_regular_measure mu).
Variable b : R.
Hypothesis hb : 0 < b.
Hypothesis hd : forall x, S x -> (@upper_metric_density R (IT N) m mu x<b%:E)%E.

(** Source for [slice_transverse_local_projected_variation]:
    the chart estimate underlying the assertion with exponent one
    in Federer 4.3.11, p. 448. *)
Local Lemma slice_transverse_local_projected_variation x : S x ->
  exists (O : set (XT N)) (c : R), open O /\ O x /\ 0<=c /\
    forall B : set (IT n), measure_measurable (Leb n) B ->
      (mu ((f @^-1` B) `&` (S `&` O))<=c%:E*Leb n B)%E.
Proof.
move=> hx.
have [V [u [s [Phi [Psi [J [hs [hxV [hVU [hPhi [hJ [ePhi [ePsi [hIn [hOut hD]]]]]]]]]]]]]]] :=
  @slice_transverse_manifold_chart R N n k U A f D hA hf x (@hSU x hx) (@hSA x hx) (@hRank x hx).
pose W := @euclidean_product_box R n k u s.
have hW : @open (XT m) W :=
  @norm_class_zero_domain_open R Z X (NX m) (NX N) (hNX m) W Psi (norm_class_one_zero hJ).
have hu : W u.
  exact: (@euclidean_product_box_center R n k u s hs).
have [r [hr0 hR]] := @metric_open_contains_closed_ball R (XT m) W u hW hu.
pose K := @metric_closed_ball R (XT m) u r.
pose O0 := [set v : XT m | mdist (u : XT m) v<r].
pose O := V `&` (Phi @^-1` O0).
have hO0 : @open (XT m) O0 := @metric_open_ball_open R (XT m) u r.
have hPhi0 : norm_class_zero (NX N) (NX m) V Phi.
  by have [DP hDP] := hPhi; exact: (norm_class_one_zero hDP).
have hV := @norm_class_zero_domain_open R X Z (NX N) (NX m) (hNX N) V Phi hPhi0.
have hO : @open (XT N) O.
  rewrite openE=> a [haV haO].
  have hN := @norm_class_zero_continuous_at R X Z (NX N) (NX m) (hNX N) (hNX m)
    V Phi a hPhi0 haV O0 (open_nbhs_nbhs (conj hO0 haO)).
  exact: (@filterI _ _ (nbhs_filter a) _ _ (open_nbhs_nbhs (conj hV haV)) hN).
have hxO : O x.
  split=> //.
  change (is_true (mdist (u : XT m) (Phi x)<r)); by rewrite ePhi mdistxx.
have hK : @compact (XT m) K.
  have eK : K = [set v : XT m | NX m (v-u)<=r].
    have e v : mdist (u : XT m) v=NX m (v-u).
      by rewrite real_norm_metric_distanceE (real_seminorm_subtract (hNX m).1).
    apply/seteqP; split=> v.
    - change (is_true (mdist (u : XT m) v<=r) -> is_true (NX m (v-u)<=r)).
      by rewrite e.
    change (is_true (NX m (v-u)<=r) -> is_true (mdist (u : XT m) v<=r)).
    by rewrite e.
  rewrite eK.
  exact: (@finite_norm_closed_ball_compact R Z m (@coordinate_basis R m)
    (@coordinate_basisP R m) (NX m) (hNX m) u r).
have [L [hL0 hL]] :=
  @norm_class_one_compact_lipschitz R Z X (NX m) (NX N) (hNX m) (hNX N)
    W K Psi (ex_intro _ J hJ) hR hK.
have hK' : @compact (IT m) K.
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hK.
  have eImage : ((fun v : XT m=>(v:IT m)) @` K)=K.
    by apply/seteqP; split=> v; [move=> [u0 hu0 <-]|move=> hv; exists v].
  by rewrite eImage in h.
have hQ : continuous (fun v : IT m => (q v : IT k)).
  move=> v; exact: (continuous_comp (@euclidean_block_split_continuous R n k v)
    (@second_projection_continuous (IT n) (IT k) (@euclidean_block_split R n k v))).
pose P := q @` K.
have hP : @compact (IT k) P := continuous_compact (continuous_subspaceT hQ) hK'.
have hPM := borel_regular_borel_measurable (hLeb k) (euclidean_lebesgue_borel_regular R k)
  (closed_borel_set (compact_closed (@metric_hausdorff R (IT k)) hP)).
have hPB := @euclidean_compact_finite R k P hP.
have hSpace : S `&` O `<=` Psi @` K.
  move=> a [haS [haV haO]]; have [_ eA] := @hOut a (@hSA a haS) haV.
  exists (Phi a); last exact: eA.
  exact: ltW haO.
have hEq v : K v -> f (Psi v)=@euclidean_first_block R n k v.
  by move=> hv; have [_ _ e _] := @hD v (@hR v hv).
have hQK v : K v -> P (q v) by move=> hv; exists v.
pose a := 2^+m*b.
have h2 : (0<=(2:R)) by rewrite ler0n.
have ha : 0<=a := mulr_ge0 (exprn_ge0 m h2) (ltW hb).
pose c := a*L^+m*fine (Leb k P).
have hc : 0<=c := mulr_ge0 (mulr_ge0 ha (exprn_ge0 m hL.1))
  (fine_ge0 (measure_nonnegative (hLeb k) P)).
have hLI : @is_metric_lipschitz_bound R (IT m) (IT N) K Psi L.
  split; first exact: hL.1.
  move=> v w hv hw.
  have h := hL.2 v w hv hw.
  rewrite !real_norm_metric_distanceE in h.
  rewrite !inner_metric_distanceE.
  exact: h.
exists O,c; split=> //; split=> //; split=> //.
move=> B hB.
have hDom (E : set (IT N)) : E `<=` S `&` O -> (mu E<=a%:E*H E)%E.
  move=> hE.
  apply: (@hausdorff_upper_metric_density_bound R (IT N) m mu E b hm hr hb).
  by move=> y hy; exact: (@hd y (@hE y hy).1).
have h := @slice_transverse_chart_measure_bound R N n k f Psi K P (S `&` O)
  mu a L ha hLI hPB hPM hSpace hEq hQK hDom B hB.
exact: h.
Qed.

(** Source for [slice_transverse_projected_variation]: use the
    finite chart cover of the compact transverse portion in Federer
    4.3.11, p. 449. This includes null target sets and small balls. *)
Theorem slice_transverse_projected_variation :
  exists a : R, 0<=a /\
    forall B : set (IT n), measure_measurable (Leb n) B -> (Leb n B< +oo)%E ->
      (mu ((f @^-1` B) `&` S)<=a%:E*Leb n B)%E.
Proof.
have hLoc (x : set_type S) : exists (O : set (XT N)) (c : R), open O /\ O (val x) /\ 0<=c /\
    forall B : set (IT n), measure_measurable (Leb n) B ->
      (mu ((f @^-1` B) `&` (S `&` O))<=c%:E*Leb n B)%E.
  exact: (@slice_transverse_local_projected_variation (val x) (set_valP x)).
have [O hO] := choice hLoc.
have [c hC] := choice hO.
have hCover : S `<=` \bigcup_(i in setT) O i.
  move=> x hx.
  pose i : set_type S := exist _ x (mem_set hx).
  by exists i; [exact: Logic.I|exact: (hC i).2.1].
have [I _ hI] := @compact_open_finite_cover (XT N) [the choiceType of set_type S]
  setT O S hS (fun i _=> (hC i).1) hCover.
pose a := \sum_(i : I) c (val i).
have ha : 0<=a by apply: sumr_ge0=> i _; exact: (hC (val i)).2.2.1.
exists a; split=> // B hB hBf.
pose G (i : I) := (f @^-1` B) `&` (S `&` O (val i)).
have hSub : (f @^-1` B) `&` S `<=` \bigcup_i G i.
  move=> x [hxB hxS]; have [i hi hix] := @hI x hxS.
  pose j : I := Sub i hi.
  by exists j; [exact: Logic.I|split=> //; split].
apply: le_trans (@measure_mono R (IT N) mu hm _ _ hSub) _.
apply: le_trans (@measure_finite_union_bound R (IT N) [the finType of (I : Type)] mu G hm) _.
have hFin : Leb n B \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative (hLeb n) B)).
rewrite -(fineK hFin) -EFinM /a big_distrl -sumEFin.
apply: lee_sum=> i _.
rewrite EFinM (fineK hFin).
exact: (hC (val i)).2.2.2 B hB.
Qed.

(** Source for [slice_transverse_projected_null]: absolute
    continuity needed in 4.3.10, pp. 447–448, from the transverse
    hypotheses of Federer 4.3.11, pp. 448–449. *)
Corollary slice_transverse_projected_null :
  is_absolutely_continuous_measure (fun B=>mu ((f @^-1` B) `&` S)) (Leb n).
Proof.
have [a [_ hBound]] := slice_transverse_projected_variation.
move=> B hB.
have hM := @measure_null_measurable R (IT n) (Leb n) (hLeb n) B hB.
have hFin : (Leb n B< +oo)%E by rewrite hB ltry.
have h := hBound B hM hFin.
rewrite hB mule0 in h.
by apply/eqP; rewrite eq_le h (measure_nonnegative hm _).
Qed.
End ProjectedVariation.
