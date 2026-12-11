(** Federer (1969), 4.5.9, proof of (1), p. 486: the localised first
    identity of "S = (-1)^n boundary h_#(E^(n+1) restricted {y :
    y_(n+1) <= 0})".  The box A = [-r, r]^n x [-c, 0] of
    SubgraphBoxRegion is bounded and L^(n+1) measurable, and for every
    test form phi in D^(n+1)(R^(n+1)) vanishing off U(0, r),
    (E^(n+1) restricted G)(phi) = [h~_#(E^(n+1) restricted A)](phi),
    where h~ is the shear of f~ = f o pi_r (4.1.26 through
    [subgraph_shear_characteristic_image]).  Supplied proof detail. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing Bilinear CurrentSpaces
  CurrentDensityAction EuclideanCharacteristicCurrent
  EuclideanLebesgueDimensions MeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness RealSubsetIntegralGraph MetricDiameter
  LipschitzUP LipschitzBasic CurrentFlatLipschitzPushforwardSealed
  CharacteristicFunctionUP CharacteristicFunctionSealed
  CurrentBoundedCharacteristicFlat FiniteExteriorPowers NormalTopSlab
  CoveringFamilyUP CoveringFamilyLaws MetricBoundedClosureLaws
  MetricClosedBalls TopologicalBorel EuclideanDistributionMeasureContext
  ClosedCoordinateBoxConvex ClosedCoordinateBoxGeometry
  EuclideanBlockCoordinates SubgraphCurrentHead SubgraphCurrentRegionBorel
  SubgraphGraphMap SubgraphShearLipschitz SubgraphShearImage
  SubgraphLipschitzModification SubgraphBoxRegion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [subgraph_coordinate_norm_bound]: |y| <= (m + 1) b
    whenever |y_k| <= b for every coordinate, used to see that the box
    of Federer 4.5.9, proof of (1), p. 486, is bounded (|y|^2 = sum_k
    y_k^2, 1.7.1).  Supporting lemma. *)
Lemma subgraph_coordinate_norm_bound (R : realType) m (y : R_n R m) b :
  0 <= b -> (forall k, `|y k| <= b) ->
  inner_norm (@euclidean_inner_productP R m) y <= (m%:R + 1) * b.
Proof.
move=> hb hy.
rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative ?mulr_ge0 //;
  last by rewrite addr_ge0.
rewrite inner_norm_sqr /euclidean_inner_product.
apply: (le_trans (y := \sum_(k < m) b ^+ 2)).
  apply: ler_sum => k _; rewrite -expr2 -real_normK ?num_real //.
  by rewrite (@ler_pXn2r _ 2) // nnegrE.
rewrite sumr_const card_ord -[b ^+ 2 *+ m]mulr_natl exprMn.
apply: ler_pM; rewrite ?exprn_ge0 //.
rewrite natr1 -natrX ler_nat; apply: leq_trans (leqnSn m) _.
by rewrite expnS expn1 leq_pmulr.
Qed.

Section SubgraphBoxAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation EX := (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation top :=
  (e_lambda (@coordinate_basis R (n + 1)) (ord_tuple (n + 1))).
Local Notation Leb := (@euclidean_lebesgue_measure R (n + 1)).
Local Notation DT := (@current_test_space R h2 (n + 1) Full hFull (n + 1)).
Local Notation tv := (@current_test_value R h2 (n + 1) Full hFull (n + 1)).
Local Notation action := (@current_value R h2 (n + 1) Full hFull (n + 1)).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
  (real_norm_metric_space hNA) setT f.
Variable r : R.
Hypothesis hr : 0 < r.
Variable c : R.
Hypothesis hc : forall x, NZ x < r -> `|f x| + r <= c.
Local Notation ft := (subgraph_lipschitz_modification f r).
Variable L : R.
Hypothesis hL : 0 <= L.
Hypothesis hf : forall y z, `|ft y - ft z| <= L * NZ (y - z).
Local Notation a := (subgraph_box_lower n r c).
Local Notation b := (subgraph_box_upper n r).
Local Notation A := (closed_coordinate_box a b).

(** Source for [subgraph_box_measurable]: the closed box A is compact,
    hence L^(n+1) measurable (4.1.23, p. 380); Federer 4.5.9, proof of
    (1), p. 486.  Supporting lemma (supplied proof detail). *)
Lemma subgraph_box_measurable : measure_measurable Leb A.
Proof.
exact: (@euclidean_distribution_measure_borel R (n + 1) A
  (closed_borel_set (compact_closed
    (@metric_hausdorff R (real_norm_metric_space hNX))
    (@closed_coordinate_box_norm_compact R (n + 1) a b)))).
Qed.

(** Source for [subgraph_box_bounded]: the box A is bounded, since
    |y_k| <= r + c on A; Federer 4.5.9, proof of (1), p. 486.
    Supporting lemma (supplied proof detail). *)
Lemma subgraph_box_bounded : @metric_set_bounded R EX A.
Proof.
have hc0 : r <= c.
  have := hc (x := 0); rewrite inner_norm0 => /(_ hr).
  by apply: le_trans; rewrite lerDr.
have hrc : 0 <= r + c by rewrite addr_ge0 // ltW // (lt_le_trans hr).
apply: (@metric_bounded_subset R EX A
  (metric_closed_ball (0 : EX) (((n + 1)%:R + 1) * (r + c)))); last first.
  by apply: covering_closed_ball_bounded; rewrite mulr_ge0 // addr_ge0.
move=> y hy; rewrite /metric_closed_ball /= inner_metric_distanceE sub0r.
rewrite inner_normN; apply: subgraph_coordinate_norm_bound => // k.
have /andP [hak hbk] := hy k; rewrite ler_norml.
rewrite /subgraph_box_lower /subgraph_box_upper in hak hbk.
have hc1 : 0 <= c := le_trans (ltW hr) hc0.
case: (split_ordP k) => j hj; rewrite hj in hak hbk *.
  rewrite !euclidean_block_join_left !ffunE in hak hbk.
  apply/andP; split; first by apply: le_trans hak; rewrite lerN2 lerDl.
  by apply: le_trans hbk _; rewrite lerDl.
rewrite !euclidean_block_join_right !ffunE in hak hbk.
apply/andP; split; first by apply: le_trans hak; rewrite lerN2 lerDr ltW.
exact: le_trans hbk hrc.
Qed.

Local Notation hG := (subgraph_current_region_measurable f).1.
Local Notation h := (subgraph_shear ft).
Local Notation hLoc := (@metric_lipschitz_is_local R
  (real_norm_metric_space hNX) (real_norm_metric_space hNX) setT h
  (subgraph_shear_metric_lipschitz hL hf)).

(** Source for [subgraph_box_pushforward]: h~_#(E^(n+1) restricted A),
    the compact flat image (4.1.14, p. 371) of E^(n+1) restricted to
    the box A, Federer 4.5.9, proof of (1), p. 486, localised.
    Definition (supplied proof detail). *)
Definition subgraph_box_pushforward :=
  @CurrentFlatLipschitzPushforward.value R h2 (n + 1) (n + 1) (n + 1)
    Full Full hFull hFull h (fun (x : X) (_ : True) => Logic.I) hLoc
    (@euclidean_characteristic_current R h2 (n + 1) A subgraph_box_measurable)
    (@current_bounded_characteristic_flat R h2 (n + 1) A
      subgraph_box_measurable subgraph_box_bounded).

(** Source for [subgraph_box_region_action]: (E^(n+1) restricted
    G)(phi) = [h~_#(E^(n+1) restricted A)](phi) for phi vanishing off
    U(0, r), Federer 4.5.9, proof of (1), p. 486 ("observe that G =
    h{y : y_(n+1) <= 0}" and 4.1.26), localised by
    [subgraph_box_region].  Supporting lemma (supplied proof detail). *)
Lemma subgraph_box_region_action (phi : DT) :
  (forall y, r <= NX y -> tv phi y = 0) ->
  action (@euclidean_characteristic_current R h2 (n + 1) _ hG) phi =
  action subgraph_box_pushforward phi.
Proof.
move=> hphi.
have hS := euclidean_characteristic_current_action hG phi.
have hP := subgraph_shear_characteristic_image hL hf
  subgraph_box_measurable subgraph_box_bounded phi.
apply: EFin_inj; apply: (measure_integral_unique _ hP).
have hchi := @CharacteristicFunction.laws R X (h @` A).
have hval y : pairing (CharacteristicFunction.value R (h @` A) y *: top)
    (tv phi y) = (if pselect ((h @` A) y) is left _ then 1 else 0) *
    pairing top (tv phi y).
  rewrite (bilZl (pairing_bilinear _ _ _)); case: pselect => hy.
    by rewrite (characteristic_on_set hchi hy).
  by rewrite (characteristic_off_set hchi hy).
have hon y : subgraph_current_region f y ->
    pairing (CharacteristicFunction.value R (h @` A) y *: top) (tv phi y) =
    pairing top (tv phi y).
  move=> hy; rewrite hval; case: (ltP (NX y) r) => hyr; last first.
    by rewrite hphi // (bil0r (pairing_bilinear _ _ _)) mulr0.
  case: pselect => [_ | hn]; first by rewrite mul1r.
  by exfalso; apply: hn; exact: (subgraph_box_region hLip hc hyr).2 hy.
have hoff y : ~ subgraph_current_region f y ->
    pairing (CharacteristicFunction.value R (h @` A) y *: top) (tv phi y) =
    0.
  move=> hy; rewrite hval; case: (ltP (NX y) r) => hyr; last first.
    by rewrite hphi // (bil0r (pairing_bilinear _ _ _)) mulr0.
  case: pselect => hh; last by rewrite mul0r.
  by exfalso; apply: hy; exact: (subgraph_box_region hLip hc hyr).1 hh.
exact: (@real_subset_integral_total R X Leb _ _ _ _ hon hoff).1 hS.
Qed.

End SubgraphBoxAction.
