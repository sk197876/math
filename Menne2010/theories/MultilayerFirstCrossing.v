(** Menne (2010), proof of Lemma 3.6, pp. 381–382. Apply
    Lemma 3.5 to the mass of the union of open balls and the
    lower comparison coefficient. Monotone convergence on
    increasing radii gives the required left continuity. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology normedtype lra.
From Federer Require Import MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic
  MeasureContinuityBelow ExtendedRealOrderLimit RadonMeasureUP EuclideanBallVolume RealMetricBackground
  RealDilationSlack.
From Menne2010 Require Import FirstStrictCrossing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerFirstCrossing.
Variables (R : realType) (X : metricType R).
Variable S : set X.
Variable mu : set X -> \bar R.
Local Notation U r := (\bigcup_(x in S) @metric_open_ball R X x r).

Lemma menne_3_6_ball_union_increasing p q : p <= q -> U p `<=` U q.
Proof. by move=> pq x [y Sy near]; exists y=> //; exact: lt_le_trans near pq. Qed.

Lemma menne_3_6_measurable_ball_union_left_order_limit (t : R) :
  is_measure mu -> (forall p, measure_measurable mu (U p)) -> 0 < t ->
  forall b, (b < mu (U t))%E -> exists p, 0 < p < t /\ (b < mu (U p))%E.
Proof.
move=> measure_mu measurable_mu t0 b lower.
pose nval (i : nat) : R := i.+2%:R.
pose radius i := t-t/nval i.
have npos i : 0 < nval i by rewrite /nval ltr0n.
have n1 i : 1 < nval i by rewrite /nval ltr1n.
have rbound i : 0 < radius i < t.
  have qpos : 0 < t/nval i by rewrite divr_gt0.
  have qlt : t/nval i < t.
    by rewrite ltr_pdivrMr ?npos // -{1}(mulr1 t) ltr_pM2l.
  apply/andP; split.
  - by rewrite /radius subr_gt0.
  - by rewrite /radius ltrBlDr ltrDl.
have increasing i j : (i <= j)%N -> U (radius i) `<=` U (radius j).
  move=> ij; apply: menne_3_6_ball_union_increasing.
  have inv : (nval j)^-1 <= (nval i)^-1 by rewrite (@lef_pV2 R _ _ (npos j) (npos i)) /nval ler_nat.
  by rewrite /radius lerD2l lerN2; exact: (@ler_wpM2l R _ (ltW t0) _ _ inv).
have cover : \bigcup_i U (radius i) = U t.
  apply/seteqP; split=> x.
  - move=> [i _ [y Sy near]]; exists y=> //.
    exact: lt_trans near (andP (rbound i)).2.
  move=> [y Sy near].
  have delta0 : 0 < t-mdist y x by rewrite subr_gt0.
  have div0 : 0 < t/(t-mdist y x) by rewrite divr_gt0.
  pose i := Num.bound (t/(t-mdist y x)).
  have enough : t/(t-mdist y x) < nval i.
    apply: lt_le_trans (archi_boundP (ltW div0)) _.
    by rewrite /nval ler_nat; exact: leq_trans (leqnSn _) (leqnSn _).
  have small : t/nval i < t-mdist y x.
    rewrite ltr_pdivrMr ?npos //.
    by move: enough; rewrite ltr_pdivrMr // mulrC.
  exists i=> //; exists y=> //.
  by change (is_true (mdist y x < radius i)); rewrite /radius ltrBrDl -ltrBrDr.
have converges := (@measure_continuity_below R X mu measure_mu _ (fun i => measurable_mu (radius i)) increasing).2.
rewrite cover in converges.
have [i eventually] := converges.1 b lower.
by exists (radius i); split; [exact: rbound i|exact: eventually i (leqnn i)].
Qed.

Lemma menne_3_6_ball_union_left_order_limit (t : R) :
  is_measure mu -> is_radon_measure mu -> 0 < t ->
  forall b, (b < mu (U t))%E -> exists p, 0 < p < t /\ (b < mu (U p))%E.
Proof.
move=> measure_mu radon_mu.
have measured p : measure_measurable mu (U p).
  apply: (@radon_open_measurable R X mu radon_mu).
  by apply: bigcup_open=> x _; exact: metric_open_ball_open.
exact: menne_3_6_measurable_ball_union_left_order_limit measure_mu measured.
Qed.

Theorem menne_3_6_first_crossing (n : nat) (c a r : R) :
  is_measure mu -> is_radon_measure mu -> 0 < a < r ->
  (forall p, 0 < p <= a -> ((c * euclidean_unit_ball_volume R n * p^+n)%:E <= mu (U p))%E) ->
  (mu (U r) < (c * euclidean_unit_ball_volume R n * r^+n)%:E)%E ->
  exists t, 0 < t < r /\ mu (U t) = (c * euclidean_unit_ball_volume R n * t^+n)%:E /\
    forall p, 0 < p <= t -> ((c * euclidean_unit_ball_volume R n * p^+n)%:E <= mu (U p))%E.
Proof.
move=> measure_mu radon_mu /andP[a0 ar] initial fails.
pose f p := fine (mu (U p)).
pose g p := c * euclidean_unit_ball_volume R n * p^+n.
pose seg := [set p : R | a <= p <= r].
have finite p : p <= r -> mu (U p) = (f p)%:E.
  move=> pr; symmetry; apply: fineK.
  rewrite (@ge0_fin_numE R _ (measure_nonnegative measure_mu (U p))).
  apply: le_lt_trans (@measure_mono R X mu measure_mu _ _ (menne_3_6_ball_union_increasing pr)) _.
  exact: lt_trans fails (ltry _).
have increasing p q : seg p -> seg q -> p <= q -> f p <= f q.
  move=> /andP[_ pr] /andP[_ qr] pq.
  have comparison := @measure_mono R X mu measure_mu _ _ (menne_3_6_ball_union_increasing pq).
  by rewrite (finite _ pr) (finite _ qr) lee_fin in comparison.
have left_continuous p : seg p -> forall e, 0 < e -> exists d, 0 < d /\
    forall q, seg q -> q < p -> p-q < d -> `|f q-f p| < e.
  move=> inside e e0.
  have [ap pr] := andP inside.
  have p0 := lt_le_trans a0 ap.
  have below : ((f p-e)%:E < mu (U p))%E by rewrite finite // lte_fin ltrBlDr ltrDl.
  have [b [/andP[b0 bp] next]] := menne_3_6_ball_union_left_order_limit measure_mu radon_mu p0 below.
  have qb : b <= r := le_trans (ltW bp) pr.
  exists (p-b); split; first by rewrite subr_gt0.
  move=> q q_inside qp close.
  have bq : b < q by lra.
  have compare := @measure_mono R X mu measure_mu _ _ (menne_3_6_ball_union_increasing (ltW bq)).
  have low := lt_le_trans next compare.
  rewrite finite ?lte_fin in low; last exact: (andP q_inside).2.
  have up := increasing q p q_inside inside (ltW qp).
  rewrite distrC ger0_norm ?subr_ge0 //; lra.
have power_continuous j : continuous (fun t : R^o => (t^+j : R^o)).
  elim: j=> [|j ih].
  - under eq_fun do rewrite expr0; exact: cst_continuous.
  - have -> : (fun t : R^o => (t^+j.+1 : R^o)) = (fun t : R^o => t*t^+j)
      by apply: funext=> t; rewrite exprS.
    move=> t; have identity : {for t, continuous (@id R^o)} by [].
    exact: (@continuousM R R^o _ _ t identity (ih t)).
have cvg_g : continuous (fun p : R^o => (g p : R^o)).
  move=> p; exact: cvgM (cvg_cst _) (power_continuous n p).
have continuous_g p : seg p -> forall e, 0 < e -> exists d, 0 < d /\
    forall q, seg q -> `|q-p| < d -> `|g q-g p| < e.
  move=> _ e e0.
  have near : nbhs (p:R^o) [set q | ball (g p) e (g q)] :=
    (@cvg_ballP R R^o R^o (nbhs p) (@nbhs_filter R^o p) g (g p)).1 (cvg_g p) _ e0.
  have [d d0 near_ball] := (nbhs_ballP _ _).1 near.
  exists d; split=> // q _ dist.
  have in_ball : ball (p:real_line_metric R) d q by rewrite real_line_ball_distance /mkset distrC.
  have value_ball : ball (g p:real_line_metric R) e (g q) := near_ball _ in_ball.
  by move: value_ball; rewrite real_line_ball_distance /mkset distrC.
have initial_a : g a <= f a.
  by move: (initial a (andb_true_intro (conj a0 (lexx a)))); rewrite (finite a (ltW ar)) lee_fin.
have fails_r : f r < g r by move: fails; rewrite (finite r (lexx r)) lte_fin.
have [t [/andP[a_t t_r] [equal earlier]]] := @menne_3_5 R a r f g ar increasing
  left_continuous continuous_g initial_a fails_r.
exists t; split; first by rewrite (lt_le_trans a0 a_t) t_r.
split; first by rewrite finite ?ltW // equal.
move=> p /andP[p0 pt]; case: (leP p a)=> pa; first exact: initial p (andb_true_intro (conj p0 pa)).
have inside : seg p by rewrite /seg /mkset (ltW pa) (le_trans pt (ltW t_r)).
by rewrite finite ?(andP inside).2 // lee_fin; exact: earlier p inside pt.
Qed.

End MultilayerFirstCrossing.

Section MultilayerComparisonRadius.
Variables (R : realType) (X : metricType R) (n : nat).
Variables (S : set X) (mu : set X -> \bar R).
Local Notation U r := (\bigcup_(x in S) @metric_open_ball R X x r).
Local Notation omega := (euclidean_unit_ball_volume R n).

(** If the lower comparison first fails before the outer radius,
    apply 3.5 at that crossing. Otherwise retain a radius strictly
    below the outer radius where the upper comparison already fails. *)
Theorem menne_3_6_comparison_radius (c d a r : R) :
  is_measure mu -> is_radon_measure mu -> c <= d -> 0 < a -> 0 < r ->
  (forall p, 0 < p < a -> ((c * omega * p^+n)%:E <= mu (U p))%E) ->
  (mu (U r) < (d * omega * r^+n)%:E)%E ->
  exists t, 0 < t < r /\ (mu (U t) <= (d * omega * t^+n)%:E)%E /\
    forall p, 0 < p <= t -> ((c * omega * p^+n)%:E <= mu (U p))%E.
Proof.
move=> measure_mu radon_mu cd a0 r0 initial high_failure.
have finite : mu (U r) \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative measure_mu _.
  exact: lt_trans high_failure (ltry _).
pose value := fine (mu (U r)).
pose high (p : R^o) : R^o := d * omega * p^+n.
have continuous_high : continuous high.
  by move=> p; exact: cvgM (cvg_cst (d * omega)) (@real_integral_power_continuous R n p).
have upper_near : nbhs (r:R^o) (high @^-1` [set p : R^o | value < p]).
  have open_above : open (high @^-1` [set p : R^o | value < p]).
    exact: (@continuousP R^o R^o high).1 continuous_high _ (@open_gt R value).
  apply: open_nbhs_nbhs; split; first exact: open_above.
  by move: high_failure; rewrite -(fineK finite) lte_fin.
have [e e0 close] := (metricType_numDomainType.nbhs_mdistP (r:real_line_metric R) _).1 upper_near.
pose u := Num.min e r/2.
have min_pos : 0 < Num.min e r by rewrite lt_min e0 r0.
have u0 : 0 < u := divr_gt0 min_pos (ltr0n R 2).
have smaller : u < Num.min e r by rewrite /u ltr_pdivrMr ?ltr0n //; lra.
move: smaller; rewrite lt_min=> /andP[ue ur].
pose b := r-u.
have b0 : 0 < b by rewrite /b subr_gt0.
have br : b < r by rewrite /b ltrBlDr ltrDl.
have close_b : mdist (r:real_line_metric R) b < e.
  by rewrite real_line_metric_distanceE /b opprB addrCA subrr addr0 ger0_norm ?ltW.
have value_b : value < high b := close _ close_b.
have high_b : (mu (U b) <= (high b)%:E)%E.
  apply: le_trans (@measure_mono R X mu measure_mu _ _
    (@menne_3_6_ball_union_increasing R X S _ _ (ltW br))) _.
  by rewrite -(fineK finite) lee_fin ltW.
have upper t : 0 <= t -> c * omega * t^+n <= d * omega * t^+n.
  move=> t0; rewrite -!mulrA.
  exact: (@ler_wpM2r R _ (mulr_ge0 (ltW (euclidean_unit_ball_volumeE R n).2) (exprn_ge0 _ t0)) _ _ cd).
case: (pselect (exists p : R, 0 < p <= b /\ (mu (U p) < (c * omega * p^+n)%:E)%E))=> [[p [/andP[p0 pb] low_failure]]|no_failure].
- pose v := Num.min a p/2.
  have min0 : 0 < Num.min a p by rewrite lt_min a0 p0.
  have v0 : 0 < v by rewrite /v divr_gt0 ?ltr0n.
  have v_min : v < Num.min a p by rewrite /v ltr_pdivrMr ?ltr0n //; lra.
  move: v_min; rewrite lt_min=> /andP[va vp].
  have initial_v q : 0 < q <= v -> ((c * omega * q^+n)%:E <= mu (U q))%E.
    by move=> /andP[q0 qv]; apply: initial; rewrite q0 (le_lt_trans qv va).
  have [t [/andP[t0 tp] [eq_t low_t]]] := @menne_3_6_first_crossing R X S mu n c v p measure_mu radon_mu
    (andb_true_intro (conj v0 vp)) initial_v low_failure.
  exists t; split; first by rewrite t0 (lt_le_trans tp (le_trans pb (ltW br))).
  by split=> //; rewrite eq_t lee_fin; exact: upper (ltW t0).
- exists b; split; first by rewrite b0 br.
  split; first exact: high_b.
  move=> p range; rewrite leNgt; apply/negP=> failure.
  by apply: no_failure; exists p.
Qed.

End MultilayerComparisonRadius.
