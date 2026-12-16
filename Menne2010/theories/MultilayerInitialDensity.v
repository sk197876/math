(** Menne (2010), proof of Lemma 3.6, pp. 381–382. The finite
    collection of lower densities gives the initial lower bound
    on the mass of the union of balls. Use a smaller common closed
    radius inside the disjoint open balls. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology normedtype lra ring.
From Federer Require Import MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic
  MeasureFiniteAdditivity EuclideanBallVolume MetricDensities PositiveRadiusFiniteApproximation
  FinitePositiveRadiusCutoff RealMetricBackground.
From Menne2010 Require Import MultilayerSmallBallSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerInitialDensity.
Variables (R : realType) (X : metricType R) (n : nat).
Variable F : {fset X}.
Variable mu : set X -> \bar R.
Local Notation B x r := (@metric_open_ball R X x r).
Local Notation K x r := (@metric_closed_ball R X x r).
Local Notation omega := (euclidean_unit_ball_volume R n).

Theorem menne_3_6_initial_ball_union_bound (b : F -> R) (c : R) :
  is_measure mu ->
  (forall x rho, x \in F -> 0 < rho -> measure_measurable mu (K x rho)) ->
  (forall i : F, ((b i)%:E <= lower_metric_density n mu (val i))%E) ->
  0 <= c -> c < \sum_(i : F) b i ->
  exists d, 0 < d /\ forall r, 0 < r < d ->
    ((c*omega*r^+n)%:E <= mu (\bigcup_(x in [set` F]) B x r))%E.
Proof.
move=> measure_mu measurable density c0 sum_gt.
pose S := \sum_(i : F) b i.
pose size_F := \sum_(i : F) (1:R).
have size_nonnegative : 0 <= size_F by apply: sumr_ge0=> i _; exact: ler01.
pose e := (S-c)/(2*(size_F+1)).
have den_positive : 0 < 2*(size_F+1) by rewrite mulr_gt0 ?ltr0n //; lra.
have e0 : 0 < e by rewrite /e divr_gt0 ?subr_gt0.
pose C := \sum_(i : F) (b i-e).
have const_sum : \sum_(i : F) e = size_F*e.
  rewrite /size_F big_distrl.
  by apply: eq_bigr=> i _; exact: esym (mul1r e).
have sumE : C = S-size_F*e.
  by rewrite /C sumrB /S const_sum.
have C_gt : c < C.
  have less : size_F < 2*(size_F+1) by lra.
  have ee : e*(2*(size_F+1)) = S-c by rewrite /e divfK ?gt_eqF.
  have bound : size_F*e < e*(2*(size_F+1)) by rewrite mulrC ltr_pM2l.
  rewrite ee in bound; rewrite sumE; lra.
have choose_scale : exists t, 0 < t < 1 /\ c < C*t^+n.
  pose p (t : R^o) : R^o := C*t^+n.
  have power_continuous j : continuous (fun t : R^o => (t^+j : R^o)).
    elim: j=> [|j ih].
    - under eq_fun do rewrite expr0; exact: cst_continuous.
    - have -> : (fun t : R^o => (t^+j.+1 : R^o)) = (fun t : R^o => t*t^+j)
        by apply: funext=> t; rewrite exprS.
      move=> t; have identity : {for t, continuous (@id R^o)} by [].
      exact: (@continuousM R R^o _ _ t identity (ih t)).
  have pC : continuous p.
    move=> t; exact: cvgM (cvg_cst C) (power_continuous n t).
  have open_set : open (p @^-1` [set s : R^o | c < s]).
    exact: (@continuousP R^o R^o p).1 pC _ (@open_gt R c).
  have at_one : (p @^-1` [set s : R^o | c < s]) 1.
    by rewrite /preimage /mkset /p expr1n mulr1.
  have near_one : nbhs (1:R^o) (p @^-1` [set s : R^o | c < s]).
    by move: open_set; rewrite openE=> h; exact: h 1 at_one.
  have [d d0 within_ball] := (metricType_numDomainType.nbhs_mdistP (1:real_line_metric R) _).1 near_one.
  pose s := Num.min d 1 / 2.
  have min0 : 0 < Num.min d 1 by rewrite lt_min d0 ltr01.
  have s0 : 0 < s by rewrite /s divr_gt0 ?ltr0n.
  have small : s < Num.min d 1 by rewrite /s ltr_pdivrMr ?ltr0n //; lra.
  move: small; rewrite lt_min=> /andP[sd s1].
  exists (1-s); split; first by rewrite subr_gt0 s1 ltrBlDr ltrDl.
  have near_point : mdist (1 : real_line_metric R) (1-s) < d.
    rewrite real_line_metric_distanceE.
    have -> : 1-(1-s) = s by ring.
    by rewrite ger0_norm ?ltW.
  exact: within_ball _ near_point.
have [t [/andP[t0 t1] scaled_gt]] := choose_scale.
have [d [d0 good]] := @finite_common_positive_radius_bound R F
  (fun i r => ((b i-e)%:E <= metric_ball_density n mu (val i) r)%E)
  (fun i => @positive_radius_lower_finite_approximation R (metric_ball_density n mu (val i)) (b i) e (density i) e0).
have [a [a0 disjoint]] := @menne_3_6_small_balls_disjoint R X F.
exists (Num.min a d); split; first by rewrite lt_min a0 d0.
move=> r /andP[r0]; rewrite lt_min=> /andP[ra rd].
have tr0 : 0 < t*r := mulr_gt0 t0 r0.
have trr : t*r < r by rewrite -{2}(mul1r r) ltr_pM2r.
have closed_in_open x : K x (t*r) `<=` B x r by move=> y near; exact: le_lt_trans near trr.
have closed_disjoint x y : x \in F -> y \in F -> x != y ->
    forall z, K x (t*r) z -> K y (t*r) z -> False.
  move=> Fx Fy different z near_x near_y.
  exact: (disjoint r x y ra Fx Fy different z (closed_in_open _ _ near_x) (closed_in_open _ _ near_y)).
have mass_at i : (((b i-e)*(omega*(t*r)^+n))%:E <= mu (K (val i) (t*r)))%E.
  have bound := good _ (andb_true_intro (conj tr0 (lt_trans trr rd))) i.
  have den0 := @metric_ball_density_denominator_positive R n _ tr0.
  by move: bound; rewrite /metric_ball_density inver (gt_eqF den0)
    (@lee_pdivlMr R _ _ _ den0) -EFinM.
have sum_bound : (\sum_(i : F) (((b i-e)*(omega*(t*r)^+n))%:E) <=
    \sum_(i : F) mu (K (val i) (t*r)))%E.
  by apply: lee_sum=> i _; exact: mass_at.
have subset : (\bigcup_(x in [set` F]) K x (t*r)) `<=` \bigcup_(x in [set` F]) B x r.
  by move=> y [x Fx near]; exists x=> //; exact: closed_in_open x y near.
have compare := @measure_mono R X mu measure_mu _ _ subset.
rewrite (@measure_finite_disjoint_additivity R X X mu measure_mu (fun x => K x (t*r)) F
  (fun x Fx => measurable x _ Fx tr0) closed_disjoint) big_seq_fsetE in compare.
apply: le_trans _ (le_trans sum_bound compare).
have spread : \sum_(i : F) ((b i-e)*(omega*(t*r)^+n)) = (C*t^+n)*(omega*r^+n).
  by rewrite -big_distrl -/C exprMn -!mulrA (mulrCA omega (t^+n)).
rewrite sumEFin spread lee_fin -[in leLHS]mulrA.
exact: (@ler_wpM2r R _ (ltW (@metric_ball_density_denominator_positive R n r r0)) _ _ (ltW scaled_gt)).
Qed.

End MultilayerInitialDensity.
