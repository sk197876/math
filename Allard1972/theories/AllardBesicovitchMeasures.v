(** Allard (1972), 2.7(2), printed p. 426; blueprint labels al:2.7(2) and
    rem:2.7(2). Besicovitch's covering theorem 2.7(1), applied to measures
    mu_i converging to mu in an open set U of R^n, shows that mu almost
    every point of U is a limit of points of the supports of mu_i
    restricted to the sets A(i, p) where nu_i(B(x, r)) <= p mu_i(B(x, r)).
    As in the varifold setting of sections 2 and 3, the measures are
    measures over R^n: mu and mu_i are Radon measures, and the nu_i need
    only be Borel regular measures. The limit lim mu_i = mu in U is tested
    by the continuous functions with compact support in U. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality reals ereal topology sequences lra.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit NonnegativeSum
  NonnegativeSumScale MeasureDisjointSupport RegularMeasureUP
  RegularMeasureContinuity RegularMeasureRadonCriteria ExtendedRealBoundsUP
  BorelRegularMeasureUP TopologicalBorel RadonMeasureUP MeasureSupport
  MeasureRestriction CountableOpenBaseUP ExtendedRealBounds
  MetricSetSeparationInfimum MetricClosedBalls CenteredBallCoverUP
  DisjointDenseBallFamilies MetricSubsetSeparability EuclideanMetricSeparability
  EuclideanLebesgueHaar EuclideanAdditiveGroup EuclideanInnerProduct InnerMetric
  CompactSupportFunctionUP CompactOpenContentUP.
From Allard Require Import AllardMeasuresUP AllardMeasures AllardRadonMeasures
  AllardWeakTopology AllardExtendedLimits AllardBesicovitch.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ExtendedScale.
Variable R : realType.

(** Source for [ereal_lt_scale_le]: supporting arithmetic for blueprint
    al:2.7(2): p a < b with p > 0 and a >= 0 implies a <= p^-1 b. *)
Lemma ereal_lt_scale_le (p : R) (a b : \bar R) : 0 < p -> (0 <= a)%E ->
  (p%:E * a < b)%E -> (a <= p^-1%:E * b)%E.
Proof.
move=> hp ha; case: b=> [b| |] hab.
- case: a ha hab=> [a| |] ha hab //.
  + rewrite -EFinM lte_fin in hab; rewrite -EFinM lee_fin.
    rewrite -(ler_pM2l hp) mulrA mulrV ?unitfE ?gt_eqF // mul1r.
    exact: ltW.
  + by rewrite muleC gt0_mulye ?lte_fin // ltNge leey in hab.
- by rewrite muleC gt0_mulye ?lte_fin ?invr_gt0 //; exact: leey.
- by rewrite ltNge leNye in hab.
Qed.

(** Source for [ereal_sum_const]: supporting arithmetic for blueprint
    al:2.7(2): the sum of N copies of a >= 0 is N a. *)
Lemma ereal_sum_const (N : nat) (a : \bar R) : (0 <= a)%E ->
  (\sum_(l < N) a = N%:R%:E * a)%E.
Proof.
move=> ha; elim: N=> [|N ih]; first by rewrite big_ord0 mul0e.
rewrite big_ord_recr /= ih -natr1 EFinD ge0_muleDl ?lee_fin ?ler0n //.
by rewrite mul1e.
Qed.

(** Source for [ereal_scale_lt]: supporting arithmetic for blueprint
    al:2.7(2): a < q y with q > 0 implies a / q < y. *)
Lemma ereal_scale_lt (q a : R) (y : \bar R) : 0 < q ->
  (a%:E < q%:E * y)%E -> ((a / q)%:E < y)%E.
Proof.
move=> hq; case: y=> [y| |] h.
- rewrite -EFinM lte_fin in h; rewrite lte_fin ltr_pdivrMr //.
  by rewrite mulrC.
- exact: ltey.
- by rewrite muleC gt0_mulNye ?lte_fin // ltNge leNye in h.
Qed.

(** Source for [limn_einf_le_frequently]: supporting consequence of
    Federer 2.3.2 for blueprint al:2.7(2): if u(j) <= c for arbitrarily
    large j, then liminf u <= c. *)
Lemma limn_einf_le_frequently (u : nat -> \bar R) (c : \bar R) :
  (forall N, exists2 j, (N <= j)%N & (u j <= c)%E) -> (limn_einf u <= c)%E.
Proof.
move=> h; rewrite limn_einfE; apply: ge_ereal_sup=> _ [N _ <-].
have [j hj hjc] := h N; apply: le_trans hjc.
by apply: ereal_inf_lbound; exists j.
Qed.

End ExtendedScale.

Section MeasureFiniteUnion.
Variable R : realType.
Variable I : choiceType.

(** Source for [measure_ord_union_le]: supporting finite subadditivity of a
    measure, Federer 2.1.2, for the N disjointed families of the covering
    in blueprint al:2.7(2). *)
Lemma measure_ord_union_le (mu : set I -> \bar R) (N : nat)
  (F : 'I_N -> set I) : is_measure mu ->
  (mu (\bigcup_(l in [set: 'I_N]) F l) <= \sum_(l < N) mu (F l))%E.
Proof.
move=> hm; elim: N F=> [|N ih] F.
  rewrite big_ord0.
  have -> : \bigcup_(l in [set: 'I_0]) F l = set0.
    by apply/seteqP; split=> x // [l]; have := ltn_ord l; rewrite ltn0.
  by rewrite (measure_empty hm).
rewrite big_ord_recr /=.
have hsub : \bigcup_(l in [set: 'I_N.+1]) F l `<=`
    \bigcup_(l in [set: 'I_N]) F (widen_ord (leqnSn N) l) `|` F ord_max.
  move=> x [l _ hx]; case: (ltnP l N)=> hl.
  - left; exists (Ordinal hl)=> //.
    by rewrite (_ : widen_ord _ _ = l) //; apply: val_inj.
  - right; rewrite (_ : ord_max = l) //; apply: val_inj=> /=.
    by apply/eqP; rewrite eqn_leq hl -ltnS ltn_ord.
apply: le_trans (measure_binary_cover hm hsub) _.
exact: leeD (ih _) (lexx _).
Qed.

End MeasureFiniteUnion.

Section BesicovitchMeasures.
Variable R : realType.
Variable n : nat.
Local Notation En :=
  [the metricType R of inner_metric_space (@euclidean_inner_productP R n)].
Local Notation K := (@compactly_supported_continuous_functions R En).
Implicit Types (mu nu : set En -> \bar R) (U : set En).

(** Source for [allard_ratio_set]: Allard 2.7(2), p. 426: for measures
    mu, nu and a positive integer p, A(p) consists of the x in U with
    nu(B(x, r)) <= p mu(B(x, r)) whenever 0 < r < dist(x, R^n ~ U); the
    distance is that of Federer 2.3.2(8), and it is +oo from the empty set.
    Definition. *)
Definition allard_ratio_set U mu nu (p : nat) : set En :=
  U `&` [set x | forall r : R, 0 < r ->
    (r%:E < metric_set_distance_infimum [set x] (~` U))%E ->
    (nu (metric_closed_ball x r) <= p%:R%:E * mu (metric_closed_ball x r))%E].

(** Source for [allard_weak_limit_in]: Allard 2.6(2), p. 425, on the open
    set U: lim mu_i = mu as Radon measures on U, that is mu_i(f) -> mu(f)
    for every continuous f with compact support in U. Definition. *)
Definition allard_weak_limit_in U (mu_ : nat -> set En -> \bar R) mu :=
  forall f, K f -> real_function_support f `<=` U ->
    (fun i => radon_value (mu_ i) f) @ \oo --> radon_value mu f.

(** Source for [allard_borel_regular_facts]: supporting consequences of
    Allard 2.6(1), p. 424, and Federer 2.1.5: a Borel regular measure over
    R^n is a regular measure, and closed sets are measurable. *)
Lemma allard_borel_regular_facts mu : is_allard_borel_regular_measure mu ->
  [/\ is_measure mu, is_regular_measure mu &
    (forall A, closed A -> measure_measurable mu A)].
Proof.
move=> hmu; have [hm hb] := (allard_2_6_1 mu).1 hmu.
split=> //; first exact: borel_regular_is_regular.
move=> A hA; apply: (borel_regular_borel_measurable hm hb).
exact: closed_borel_set.
Qed.

(** Source for [allard_distance_ball]: supporting inclusion for blueprint
    al:2.7(2): B(x, r) is contained in U whenever r < dist(x, R^n ~ U). *)
Lemma allard_distance_ball U (x : En) (r : R) :
  (r%:E < metric_set_distance_infimum [set x] (~` U))%E ->
  metric_closed_ball x r `<=` U.
Proof.
move=> hd y hy; apply: contrapT=> hyU.
have hle : (metric_set_distance_infimum [set x] (~` U) <= (mdist x y)%:E)%E.
  by apply: extended_real_inf_lower; exists x; split=> //; exists y; split.
have := lt_le_trans hd hle; rewrite lte_fin ltNge.
by move: hy; rewrite /metric_closed_ball /= => ->.
Qed.

(** Source for [allard_distance_le]: supporting distance bound for
    blueprint al:2.7(2): dist(x, A) <= |x - y| for y in A. *)
Lemma allard_distance_le (A : set En) (x y : En) : A y ->
  (metric_set_distance_infimum [set x] A <= (mdist x y)%:E)%E.
Proof.
by move=> hy; apply: extended_real_inf_lower; exists x; split=> //; exists y.
Qed.

(** Source for [allard_distance_ge0]: supporting nonnegativity of the
    distances in blueprint al:2.7(2). *)
Lemma allard_distance_ge0 (A : set En) (x : En) :
  (0 <= metric_set_distance_infimum [set x] A)%E.
Proof.
apply: extended_real_inf_greatest=> _ [z [_ [y [_ ->]]]].
by rewrite lee_fin mdist_ge0.
Qed.

(** Source for [allard_2_7_2_estimate]: blueprint al:2.7(2)(1), Allard
    2.7(2), p. 426: mu(U ~ A(p)) <= p^-1 B(n) nu(U) for Borel regular
    measures mu, nu over R^n, where B(n) is the integer of 2.7(1); the
    estimate is one of outer measures, rem:2.7(2). *)
Lemma allard_2_7_2_estimate : exists N : nat, (0 < N)%N /\
  forall U mu nu (p : nat), is_allard_borel_regular_measure mu ->
    is_allard_borel_regular_measure nu -> (0 < p)%N ->
    (mu (U `\` allard_ratio_set U mu nu p) <=
      (N%:R / p%:R)%:E * nu U)%E.
Proof.
have [N [hN hcov]] := allard_2_7_1 R n.
exists N; split=> // U mu nu p hmu hnu hp.
have [hm hreg _] := allard_borel_regular_facts hmu.
have [hn _ hncl] := allard_borel_regular_facts hnu.
have hp0 : 0 < p%:R :> R by rewrite ltr0n.
have hpi : 0 <= p%:R^-1 :> R by rewrite invr_ge0 ltW.
have hNp : ((N%:R / p%:R)%:E * nu U = N%:R%:E * (p%:R^-1%:E * nu U))%E.
  by rewrite EFinM muleA.
set Z := U `\` allard_ratio_set U mu nu p.
have hch (x : En) : exists r : R, Z x -> [/\ 0 < r,
    (r%:E < metric_set_distance_infimum [set x] (~` U))%E &
    (p%:R%:E * mu (metric_closed_ball x r) <
      nu (metric_closed_ball x r))%E].
  case: (pselect (Z x))=> [[hxU hxA]|hx]; last by exists 0=> /hx [].
  apply: contrapT=> hno; apply: hxA; split=> // r hr hd.
  rewrite leNgt; apply/negP=> hlt; apply: hno; exists r=> _.
  by split.
have [rx hrx] := choice hch.
have hball x : Z x ->
    (mu (metric_closed_ball x (rx x)) <= p%:R^-1%:E * nu U)%E.
  move=> hx; have [_ hd hlt] := hrx x hx.
  apply: le_trans (ereal_lt_scale_le hp0 (measure_nonnegative hm _) hlt) _.
  apply: lee_wpmul2l; first by rewrite lee_fin.
  exact: (measure_mono hn (allard_distance_ball hd)).
have hnU : (0 <= p%:R^-1%:E * nu U)%E.
  by rewrite mule_ge0 ?lee_fin // (measure_nonnegative hn).
pose c : En := 0.
pose Zk (k : nat) := Z `&` metric_closed_ball c k%:R.
have hZk i j : (i <= j)%N -> Zk i `<=` Zk j.
  move=> hij x [hx hxk]; split=> //; move: hxk.
  by rewrite /metric_closed_ball /= => /le_trans; apply; rewrite ler_nat.
have hcup : \bigcup_k Zk k = Z.
  apply/seteqP; split=> [x [k _ []] //|x hx].
  exists (Num.bound (mdist c x))=> //; split=> //.
  rewrite /metric_closed_ball /=; apply/ltW/archi_boundP.
  exact: mdist_ge0.
rewrite -hcup.
apply: (extended_increasing_limit_le
  (regular_measure_continuity_below hm hreg hZk))=> k.
case: (pselect (exists2 x, Zk k x & 2 * k%:R <= rx x)).
  move=> [x [hxZ hxk] hr2].
  have hsub : Zk k `<=` metric_closed_ball x (rx x).
    move=> y [_ hyk]; move: hxk hyk; rewrite /metric_closed_ball /=.
    move=> hxk hyk; apply: le_trans (metric_triangle x c y) _.
    by rewrite metric_sym; lra.
  apply: le_trans (measure_mono hm hsub) _.
  apply: le_trans (hball x hxZ) _.
  rewrite hNp; apply: lee_pemull=> //.
  by rewrite lee_fin ler1n.
move=> hsm.
pose rho : R := 2 * k%:R + 1.
have hk0 : 0 <= k%:R :> R by exact: ler0n.
have hrho : 0 < rho by rewrite /rho; lra.
have hrxk x : Zk k x -> 0 < rx x < rho.
  move=> hx; have [h0 _ _] := hrx x hx.1.
  have : ~ (2 * k%:R <= rx x) by move=> h; apply: hsm; exists x.
  by move/negP; rewrite -ltNge=> hlt; rewrite h0 /rho /=; lra.
pose F := [set metric_closed_ball x (rx x) | x in Zk k].
have hF : is_small_closed_ball_family rho F.
  by move=> _ [x hx <-]; exists x, (rx x); split=> //; exact: hrxk.
have hA : has_small_centered_balls rho F (Zk k).
  by move=> x hx; exists (rx x); split; [exact: hrxk | exists x].
have [G hG] := hcov (Zk k) F rho hrho hF hA.
have hGF := finite_ball_cover_members hG.
have hGd := finite_ball_cover_disjoint hG.
have [D0 [hD0c hD0d]] := euclidean_metric_separable R n.
have hsep := metric_subset_separable [set: En] (ex_intro _ D0 (conj hD0c hD0d)).
have hGc l : countable (G l).
  apply: (separable_centered_disjoint_balls_countable hsep _ (hGd l)).
  move=> B hB; have [x hx <-] := hGF l B hB.
  exists x, (rx x); split=> //; split=> //.
  by case/andP: (hrxk x hx).
have hl (l : 'I_N) :
    (mu (\bigcup_(B in G l) B) <= p%:R^-1%:E * nu U)%E.
  apply: le_trans (measure_countable_cover hm (hGc l) (@subset_refl _ _)) _.
  have hmono : (nonnegative_sum (G l) mu <=
      nonnegative_sum (G l) (fun B => p%:R^-1%:E * nu B))%E.
    apply: nonnegative_sum_mono=> B hB; have [x hx <-] := hGF l B hB.
    have [_ _ h3] := hrx x hx.1.
    exact: ereal_lt_scale_le hp0 (measure_nonnegative hm _) h3.
  apply: le_trans hmono _.
  rewrite (nonnegative_sum_scale hpi (fun B _ => measure_nonnegative hn B)).
  apply: lee_wpmul2l; first by rewrite lee_fin.
  apply: (measure_disjoint_sum_bound (F := id) hn).
  - move=> B hB; have [x hx <-] := hGF l B hB.
    have [_ hd _] := hrx x hx.1.
    exact: allard_distance_ball hd.
  - move=> B hB; have [x hx <-] := hGF l B hB.
    exact: hncl _ (@metric_closed_ball_closed R En x (rx x)).
  - exact: hGd l.
apply: le_trans (measure_mono hm (finite_ball_cover_covers hG)) _.
apply: le_trans (measure_ord_union_le _ hm) _.
have hsum : (\sum_(l < N) mu (\bigcup_(B in G l) B) <=
    \sum_(l < N) (p%:R^-1%:E * nu U))%E.
  by apply: lee_sum=> l _; exact: hl.
apply: le_trans hsum _.
by rewrite ereal_sum_const // hNp.
Qed.

(** Source for [allard_weak_limit_in_open]: supporting Allard 2.6(2)(c),
    p. 425, for convergence in U, used in blueprint al:2.7(2): if G is an
    open subset of U and c < mu(G), then c < mu_i(G) for all large i. The
    proof follows that of allard_2_6_2_c. *)
Lemma allard_weak_limit_in_open U (mu_ : nat -> set En -> \bar R) mu
  (G : set En) (c : R) :
  (forall i, is_allard_radon_measure (mu_ i)) -> is_allard_radon_measure mu ->
  allard_weak_limit_in U mu_ mu -> open G -> G `<=` U ->
  (c%:E < mu G)%E -> \forall i \near \oo, (c%:E < mu_ i G)%E.
Proof.
move=> hmu_ hmu hcv hG hGU hc.
have [D [hDc hDd]] := euclidean_metric_separable R n.
have hlc := @euclidean_locally_compact R n.
have hsup := allard_radon_open_supremum hDc hDd hlc hmu hG.
have [_ [u [hut ->]] hcu] : exists2 y, [set c | exists f,
    is_compact_open_test_function G f /\ c = (radon_value mu f)%:E] y &
    (c%:E < y)%E.
  apply: contrapT=> hn.
  have : (mu G <= c%:E)%E.
    apply: (extended_real_supremum_least hsup)=> y hy.
    by rewrite leNgt; apply/negP=> hy'; apply: hn; exists y.
  by rewrite leNgt hc.
have [huK [hu01 huG]] := hut.
rewrite lte_fin in hcu.
have hev : \forall i \near \oo, c < radon_value (mu_ i) u :=
  real_cvg_eventually_gt (hcv u huK (subset_trans huG hGU)) hcu.
apply: filterS hev=> i hi.
have [hmi hri] := allard_2_6_2_allard_to_federer hDc hDd hlc (hmu_ i).
have hu1 x : u x <= 1 by have /andP [] := hu01 x.
have hoff x : ~ G x -> u x <= 0.
  move=> hx; have hz : u x = 0.
    apply: real_function_zero_off_support=> hsx; apply: hx.
    exact: huG x hsx.
  by rewrite hz.
have hle := radon_value_le_measure hmi hri huK (radon_open_measurable hri hG)
  ler01 hu1 hoff.
by rewrite mul1e in hle; apply: (lt_le_trans _ hle); rewrite lte_fin.
Qed.

(** Source for [allard_support_complement_null]: supporting blueprint
    al:2.7(2): R^n ~ spt m has m measure zero for a measure m over R^n,
    because R^n has a countable base, Federer 2.2.1. *)
Lemma allard_support_complement_null (m : set En -> \bar R) :
  is_measure m -> m (~` measure_support m) = 0.
Proof.
move=> hm; have [B hB] := euclidean_countable_open_base R n.
pose F := [set B j | j in [set j | m (B j) = 0]].
have hFc : countable F := card_le_trans (card_image_le _ _) (countableP _).
have hcov : ~` measure_support m `<=` \bigcup_(V in F) V.
  rewrite measure_support_formula setCK=> x [V [hV hV0] hx].
  have [j [hj hjV]] := countable_base_refines hB hV hx.
  exists (B j)=> //; exists j=> //=.
  apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT -hV0.
  exact: (measure_mono hm hjV).
apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
apply: le_trans (measure_countable_cover hm hFc hcov) _.
have h0 : nonnegative_sum F m = 0.
  by apply: nonnegative_sum_zero=> _ [j hj <-].
by rewrite h0.
Qed.

(** Source for [allard_2_7_2_of_open_bounds]: the proof of Allard 2.7(2),
    p. 426, uses weak convergence only through the lower bounds on open
    sets from 2.6(2)(c). This form also applies to the restricted weights
    in the proof of 5.4. *)
Theorem allard_2_7_2_of_open_bounds U mu (mu_ nu_ : nat -> set En -> \bar R) :
  open U -> is_allard_radon_measure mu ->
  (forall i, is_allard_radon_measure (mu_ i)) ->
  (forall i, is_allard_borel_regular_measure (nu_ i)) ->
  (forall G : set En, open G -> G `<=` U -> forall c : R,
    (c%:E < mu G)%E -> \forall i \near \oo, (c%:E < mu_ i G)%E) ->
  (limn_einf (fun i => nu_ i U) < +oo)%E ->
  mu (U `&` [set x | ~ exists2 p : nat, (0 < p)%N &
    limn_einf (fun i => metric_set_distance_infimum [set x]
      (measure_support (measure_restrict (mu_ i)
        (allard_ratio_set U (mu_ i) (nu_ i) p)))) = 0]) = 0.
Proof.
move=> hU hmu hmu_ hnu_ hopen hL.
have [N [hN hest]] := allard_2_7_2_estimate.
have [hm hreg _] :=
  allard_borel_regular_facts (allard_radon_borel_regular hmu).
pose S i p := measure_support
  (measure_restrict (mu_ i) (allard_ratio_set U (mu_ i) (nu_ i) p)).
pose B i p := interior (\bigcap_(j in [set j | (i <= j)%N]) (U `\` S j p)).
pose L := limn_einf (fun i => nu_ i U).
have hL0 : (0 <= L)%E.
  apply: limn_einf_ge=> c hc; apply: nearW=> i.
  have [hni _ _] := allard_borel_regular_facts (hnu_ i).
  exact: le_trans (ltW hc) (measure_nonnegative hni _).
have hLf : L \is a fin_num by rewrite ge0_fin_numE.
have hBU i p : B i p `<=` U.
  by move=> x /interior_subset /(_ i (leqnn i)) [].
have hBo i p : open (B i p) := open_interior _.
have hBmono p i j : (i <= j)%N -> B i p `<=` B j p.
  move=> hij; apply: interiorS=> x hx k hk; apply: hx.
  exact: leq_trans hij hk.
have hBA i p : (mu_ i (B i p) <=
    mu_ i (U `\` allard_ratio_set U (mu_ i) (nu_ i) p))%E.
  set A := allard_ratio_set _ _ _ _.
  have [hmi _ _] :=
    allard_borel_regular_facts (allard_radon_borel_regular (hmu_ i)).
  have hnull : mu_ i (A `&` ~` S i p) = 0 :=
    allard_support_complement_null (measure_restrict_is_measure hmi A).
  have hsub : B i p `<=` (A `&` ~` S i p) `|` (U `\` A).
    move=> x hx; have [hxU hxS] := interior_subset hx i (leqnn i).
    by case: (pselect (A x))=> hxA; [left | right].
  apply: le_trans (measure_binary_cover hmi hsub) _.
  by rewrite hnull add0e.
have hNp p : (0 < p)%N -> forall i,
    (mu (B i p) <= (N%:R / p%:R)%:E * L)%E.
  move=> hp i; set q := N%:R / p%:R.
  have hq : 0 < q by rewrite divr_gt0 // ltr0n.
  apply: ereal_le_real_approx=> c hc.
  have [J _ hJ] := hopen (B i p) (hBo i p) (hBU i p) c hc.
  have hle : ((c / q)%:E <= L)%E.
    apply: limn_einf_ge=> c' hc'.
    exists (maxn i J)=> // j /=; rewrite geq_max=> /andP [hij hJj].
    have [hmj _ _] :=
      allard_borel_regular_facts (allard_radon_borel_regular (hmu_ j)).
    have h2 : (mu_ j (B i p) <= q%:E * nu_ j U)%E.
      apply: le_trans (measure_mono hmj (hBmono p i j hij)) _.
      apply: le_trans (hBA j p) _.
      exact: hest U (mu_ j) (nu_ j) p
        (allard_radon_borel_regular (hmu_ j)) (hnu_ j) hp.
    have h3 := ereal_scale_lt hq (lt_le_trans (hJ j hJj) h2).
    exact: le_trans (ltW hc') (ltW h3).
  rewrite (_ : c = q * (c / q)); last by rewrite mulrC divfK // gt_eqF.
  rewrite EFinM; apply: lee_wpmul2l=> //.
  by rewrite lee_fin; exact: ltW.
have hUnion p : (0 < p)%N ->
    (mu (\bigcup_i B i p) <= (N%:R / p%:R)%:E * L)%E.
  move=> hp.
  apply: (extended_increasing_limit_le
    (regular_measure_continuity_below hm hreg (hBmono p))).
  exact: hNp p hp.
pose E := \bigcap_(p in [set p : nat | (0 < p)%N]) \bigcup_i B i p.
have hE : mu E = 0.
  apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
  apply/lee_addgt0Pr=> e he; rewrite add0e.
  set l := fine L.
  have hl0 : 0 <= l by exact: fine_ge0.
  pose p := (Num.bound (N%:R * l / e)).+1.
  have hp : (0 < p)%N by [].
  have hEp : E `<=` \bigcup_i B i p by move=> x hx; exact: hx p hp.
  apply: le_trans (measure_mono hm hEp) _.
  apply: le_trans (hUnion p hp) _.
  rewrite -(fineK hLf) -EFinM lee_fin -/l.
  have hp0 : 0 < p%:R :> R by rewrite ltr0n.
  have hx0 : 0 <= N%:R * l / e by rewrite divr_ge0 ?mulr_ge0 ?ler0n // ltW.
  have hb : N%:R * l / e < p%:R.
    by apply: lt_le_trans (archi_boundP hx0) _; rewrite ler_nat leqnSn.
  rewrite ltr_pdivrMr // in hb.
  rewrite mulrAC ler_pdivrMr // [e * _]mulrC.
  exact: ltW.
apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
rewrite -[X in (_ <= X)%E]hE.
apply: (measure_mono hm)=> x [hxU hx] p hp.
apply: contrapT=> hxB; apply: hx; exists p=> //.
apply/eqP; rewrite eq_le; apply/andP; split; last first.
  apply: limn_einf_ge=> c hc; apply: nearW=> i.
  exact: le_trans (ltW hc) (allard_distance_ge0 _ _).
apply/lee_addgt0Pr=> e he; rewrite add0e.
apply: limn_einf_le_frequently=> i.
have /nbhs_ballP [e0 he0 hball] := hU x hxU.
have he1 : 0 < Order.min e e0 by rewrite lt_min he he0.
have [y hy hyn] : exists2 y, ball x (Order.min e e0) y &
    ~ (\bigcap_(j in [set j | (i <= j)%N]) (U `\` S j p)) y.
  apply: contrapT=> hno; apply: hxB; exists i=> //.
  apply/nbhs_ballP; exists (Order.min e e0)=> // y hy.
  by apply: contrapT=> hn; apply: hno; exists y.
have [j hij hjy] : exists2 j, (i <= j)%N & S j p y.
  apply: contrapT=> hno; apply: hyn=> j hj; split.
  - have hle0 : Order.min e e0 <= e0 by rewrite ge_min lexx orbT.
    by apply: hball; exact: (le_ball hle0) hy.
  - by move=> hS; apply: hno; exists j.
exists j=> //; apply: le_trans (allard_distance_le _ hjy) _.
move: hy; rewrite ballEmdist /= lee_fin=> hy; apply: ltW.
by apply: lt_le_trans hy _; rewrite ge_min lexx.
Qed.

(** Source for [allard_2_7_2]: Allard 2.7(2), p. 426, blueprint al:2.7(2):
    if U is open, mu and mu_i are Radon measures and nu_i are Borel
    regular measures over R^n, lim mu_i = mu in U and liminf nu_i(U) < oo,
    then for mu almost all x in U there is a positive integer p with
    liminf dist(x, spt(mu_i restricted to A(i, p))) = 0, where A(i, p) is
    the set [allard_ratio_set] for mu_i and nu_i. *)
Theorem allard_2_7_2 U mu (mu_ nu_ : nat -> set En -> \bar R) :
  open U -> is_allard_radon_measure mu ->
  (forall i, is_allard_radon_measure (mu_ i)) ->
  (forall i, is_allard_borel_regular_measure (nu_ i)) ->
  allard_weak_limit_in U mu_ mu ->
  (limn_einf (fun i => nu_ i U) < +oo)%E ->
  mu (U `&` [set x | ~ exists2 p : nat, (0 < p)%N &
    limn_einf (fun i => metric_set_distance_infimum [set x]
      (measure_support (measure_restrict (mu_ i)
        (allard_ratio_set U (mu_ i) (nu_ i) p)))) = 0]) = 0.
Proof.
move=> hU hmu hmu_ hnu_ hcv hL.
exact: (allard_2_7_2_of_open_bounds hU hmu hmu_ hnu_
  (fun G hG hGU c hc => allard_weak_limit_in_open hmu_ hmu hcv hG hGU hc) hL).
Qed.

End BesicovitchMeasures.
