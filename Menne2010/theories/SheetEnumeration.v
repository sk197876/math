(** Menne (2010), proof of Theorem 2.5(1), p. 375.
    Keep the first closed piece containing a graph point, separate
    by its atom count, and repeat h_(j,nu) exactly nu times. Federer
    2.2.10(2) gives the Borel domains. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MetricProductBackground MetricProductCompleteness
  MetricProductSeparability CompleteMetricUP TopologicalProductMaps
  TopologicalBorel BorelFamilyBasic InjectiveBorelImage
  PartialFunctionUP PartialMetricLipschitz MeasureBasic CountingMeasure
  NonnegativeSumProduct
  FiniteCoverMeasureBounds.
From Menne2010 Require Import MultiplePoints MatchingMetric
  ClosedMultipleGraph.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SheetEnumeration.
Variables (R : realType) (X V : metricType R) (Q : nat).
Local Notation M := (menne_multiple_point_space V Q).
Local Notation P := [the metricType R of metric_product X V].
Local Notation I := (nat * nat * nat)%type.
Variables (D : set X) (f : X -> M) (L : R).
Local Notation E := (menne_qvalued_graph D f : set P).
Local Notation mult v := (menne_multiplicity (f v.1) v.2).

Theorem menne_closed_domain_sheet_enumeration :
  is_complete_metric_space X -> is_complete_metric_space V ->
  (exists DX : set X, countable DX /\ dense DX) ->
  (exists DV : set V, countable DV /\ dense DV) ->
  closed D -> 0 <= L ->
  (forall x y, D x -> D y ->
    menne_matching_distance (f x) (f y) <= L * mdist x y) ->
  exists h : I -> partial_function X V,
    (forall i, is_partial_metric_lipschitz_bound (h i) L /\
      borel_set [set z : P | partial_function_graph (h i) z.1 z.2] /\
      borel_set (partial_function_domain (h i)) /\
      forall x y, partial_function_graph (h i) x y -> E (x, y)) /\
    forall x y, D x ->
      @counting_measure R _ [set i | partial_function_graph (h i) x y] =
        (menne_multiplicity (f x) y)%:R%:E.
Proof.
move=> complete_X complete_V sep_X sep_V closed_D nonnegative_L bound_f.
have [H [H_laws H_cover]] :=
  @menne_closed_domain_sheet_cover R X V Q D f L
    closed_D nonnegative_L bound_f sep_X sep_V.
pose G j := if @choice.unpickle (nat * nat)%type j is Some p
  then H p.1 p.2 else set0.
have G_laws j : closed (G j) /\ G j `<=` E /\
    forall a b, G j a -> G j b -> mdist a.2 b.2 <= L * mdist a.1 b.1.
  rewrite /G; case: (@choice.unpickle (nat * nat)%type j)=> [[i k]|].
  - exact: H_laws.
  - by split; first exact: closed0.
have G_cover : E = \bigcup_j G j.
  apply/seteqP; split=> z.
  - move=> hz; rewrite H_cover in hz.
    have [i _ [k _ h]] := hz.
    by exists (choice.pickle (i,k))=> //; rewrite /G choice.pickleK.
  - move=> [j _ hz]; exact: (G_laws j).2.1 hz.
pose S j := G j `\` \bigcup_(n in [set n | (n < j)%N]) G n.
pose K (i : I) := [set z : P | S i.1.1 z /\ mult z = i.1.2 /\ (i.2 < i.1.2)%N].
have K_sub i : K i `<=` E.
  by move=> z [[hz _] _]; exact: (G_laws i.1.1).2.1 hz.
have K_slope i a b : K i a -> K i b ->
    mdist a.2 b.2 <= L * mdist a.1 b.1.
  by move=> [[ha _] _] [[hb _] _]; exact: (G_laws i.1.1).2.2 a b ha hb.
have K_single i x y z : K i (x,y) -> K i (x,z) -> y = z.
  move=> hy hz; apply: mdist_positivity; apply/eqP.
  have b := @K_slope i (x,y) (x,z) hy hz.
  by rewrite eq_le mdist_ge0 andbT; move: b; rewrite /= mdistxx mulr0.
pose h i := @Build_partial_function X V (fun x y => K i (x,y)) (K_single i).
have complete_P := complete_metric_product complete_X complete_V.
have sep_P := separable_metric_product sep_X sep_V.
have borel_S j : borel_set (S j).
  apply: borel_set_difference; first exact: closed_borel_set (G_laws j).1.
  apply: borel_set_countable_union (countableP _) _=> n _.
  exact: closed_borel_set (G_laws n).1.
have borel_layer j : borel_set [set z : P | D z.1 /\ mult z = j].
  have e : [set z : P | D z.1 /\ mult z = j]
    = ([set z : P | D z.1 /\ (j <= mult z)%N] `\`
      [set z : P | D z.1 /\ (j.+1 <= mult z)%N]).
    apply/seteqP; split=> z /=.
    - move=> [hz ->]; split; first by split.
      by move=> [_ greater]; move: greater; rewrite ltnn.
    - move=> [[hz le_j] hnot]; split=> //.
      apply/eqP; rewrite eqn_leq le_j andbT leqNgt; apply/negP=> hj.
      by apply: hnot; split.
  rewrite e; apply: borel_set_difference; apply: closed_borel_set;
    exact: (@menne_closed_domain_multiplicity_superlevel R X V Q
      D f L closed_D nonnegative_L bound_f).
have borel_K i : borel_set (K i).
  case: (boolP (i.2 < i.1.2)%N)=> hi; last first.
    have e : K i = set0.
      apply/seteqP; split=> z; last by [].
      by move=> [_ [_ hi']]; rewrite hi' in hi.
    by rewrite e; exact: open_borel_set open0.
  have e : K i = S i.1.1 `&` [set z : P | D z.1 /\ mult z = i.1.2].
    apply/seteqP; split=> z.
    - move=> hz; have [hd _] := K_sub i z hz.
      by move: hz=> [hs [hn _]]; split=> //; split.
    - by move=> [hs [_ hn]]; split=> //; split.
  rewrite e; apply: (borel_family_binary_intersection (borel_sets_family P)).
  - exact: borel_S.
  - exact: borel_layer.
exists h; split.
- move=> i; split.
  + by split=> // x y a b; exact: (@K_slope i (x,a) (y,b)).
  have eq_graph : [set z : P | partial_function_graph (h i) z.1 z.2] = K i.
    apply/seteqP; split; by move=> [x y].
  rewrite eq_graph; split; first exact: borel_K.
  have domain_image : partial_function_domain (h i) = fst @` K i.
    apply/seteqP; split=> x.
    + by move=> [y hy]; exists (x,y).
    + by move=> [[u v] huv <-]; exists v.
  split; last by move=> x y; exact: (@K_sub i (x,y)).
  rewrite domain_image.
  apply: (@injective_borel_image_borel R P X fst (K i) complete_P sep_P
    (@metric_hausdorff R X) (@first_projection_continuous X V) (borel_K i)).
  move=> [x y] [u v] ha hb /= eq; subst u.
  by rewrite (@K_single i x y v ha hb).
- move=> x y hx.
  change (@counting_measure R _ [set i | K i (x,y)] = (mult (x,y))%:R%:E).
  case: (posnP (mult (x,y)))=> [zero|positive].
  + have e : [set i | K i (x,y)] = set0.
      apply/seteqP; split=> i; last by [].
      move=> hi; have [_ hs] := K_sub i (x,y) hi.
      by move: hs; rewrite /menne_qpoint_support /= zero.
    by rewrite e (measure_empty (counting_measure_is_measure R I)) zero.
  + have hex : exists j, `[< G j (x,y) >].
      have on_graph : E (x,y) by split.
      rewrite G_cover in on_graph.
      have [j _ hGj] := on_graph.
      by exists j; apply/asboolP.
    have [j /asboolP hj least] := ex_minnP hex.
    have earliest : S j (x,y).
      split=> // [[k hk hGk]].
      have := least k (asboolT hGk).
      by rewrite leqNgt hk.
    pose nu := mult (x,y).
    pose index (ell : 'I_nu) : I := (j,nu,val ell).
    have e : [set i | K i (x,y)] = index @` setT.
      apply/seteqP; split.
      * move=> [[j' nu'] ell] [[hG not_earlier] [e_nu h_ell]] /=.
        have j_le : (j <= j')%N := least _ (asboolT hG).
        have j_ge : (j' <= j)%N.
          rewrite leqNgt; apply/negP=> j_lt; apply: not_earlier.
          by exists j.
        have -> : j' = j by apply/eqP; rewrite eqn_leq j_ge j_le.
        change (nu = nu') in e_nu; subst nu'.
        by exists (Ordinal h_ell).
      * move=> _ [ell _ <-]; split; first exact: earliest.
        by split; [exact: erefl | exact: ltn_ord].
    rewrite e counting_measure_sum.
    rewrite nonnegative_sum_injective_image; last first.
    -- by move=> i _; rewrite lee_fin ler01.
    -- by move=> i k _ _ [he]; exact: val_inj he.
    rewrite finite_type_nonnegative_sum; last by move=> i; rewrite lee_fin ler01.
    by rewrite sumEFin sumr_const card_ord.
Qed.

End SheetEnumeration.
