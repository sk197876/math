(** Santilli (2019), Remark 3.10, p. 1024. The lower tangent
    condition in each direction of a plane gives one lower
    mass bound for the balls centred across the plane.
    Cover its unit sphere by finitely many of the open balls
    used in the definition of the lower tangent cone. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness MetricClosedBalls CoveringFamilyUP CompactFiniteCover FiniteOffTargetBallCover UnitSphereSpace
  MeasureUP MeasureBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateLowerTangentBalls.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Variables (P : set X) (mu : set X -> \bar R).
Local Notation B := (@metric_open_ball R X).
Local Notation sphere := (@euclidean_unit_sphere_set R n).

Theorem santilli_3_10_uniform_lower_tangent_balls :
  P 0 -> closed P -> (forall a x, P x -> P (a*:x)) -> is_measure mu ->
  (forall v, P v -> forall e, 0 < e -> exists delta c : R, 0 < delta /\ 0 < c /\
    forall r, 0 < r <= delta -> ((c*r^+m)%:E <= mu (B (r*:v) (e*r)))%E) ->
  forall e, 0 < e -> exists delta eta : R, 0 < delta /\ 0 < eta /\
    forall r z, 0 < r <= delta -> P z -> N z <= r -> ((eta*r^+m)%:E <= mu (B z (e*r)))%E.
Proof.
move=> P0 closed_P scale_P measure_mu lower e e0.
pose a := Num.min (e/4) (1/2).
have two0 : 0 < (2:R) by rewrite ltr0n.
have four0 : 0 < (4:R) by rewrite ltr0n.
have a0 : 0 < a by rewrite /a lt_min !divr_gt0 // ltr01.
have a1 : a <= 1.
  have half : (1/2:R) <= 1 by rewrite ler_pdivrMr // mul1r ler1n.
  apply: le_trans _ half; by rewrite /a ge_min lexx orbT.
have a_small : 2*a <= e.
  have ae : a <= e/4 by rewrite /a ge_min lexx.
  have scaled := @ler_wpM2l R 2 (ltW two0) _ _ ae.
  apply: le_trans scaled _.
  rewrite mulrA ler_pdivrMr //.
  by rewrite (mulrC e) ler_pM2r // ler_nat.
pose K := (P `&` sphere).
have K_compact : compact K.
  apply: (@subclosed_compact X _ sphere).
  - apply: closedI=> //.
    exact: (compact_closed (@metric_hausdorff R X) (@euclidean_unit_sphere_compact R n)).
  - exact: euclidean_unit_sphere_compact.
  exact: subIsetr.
have cover : K `<=` \bigcup_(v in K) B v a.
  move=> v Kv; exists v=> //; by rewrite /metric_open_ball /mkset mdistxx.
have [F in_K covers] := @compact_open_finite_cover X X K (fun v => B v a) K K_compact
  (fun v _ => @metric_open_ball_open R X v a) cover.
pose J := (0 |` F)%fset.
have in_P v : v \in J -> P v.
  move/fset1UP=> [->|v_F]; first exact P0.
  by have /asboolP[Pv _] := in_K v v_F.
have bounds v : exists delta c : R, 0 < delta /\ 0 < c /\
    (v \in J -> forall r, 0 < r <= delta -> ((c*r^+m)%:E <= mu (B (r*:v) (a*r)))%E).
  case: (boolP (v \in J))=> v_J.
  - have [d [c [d0 [c0 bound]]]] := lower v (in_P _ v_J) a a0.
    by exists d,c; split=> //; split.
  by exists 1,1; rewrite ltr01; split=> //; split=> //; move=> false_v; rewrite (negbTE v_J) in false_v.
have [d bounds_d] := choice bounds.
have [c bounds_c] := choice bounds_d.
have [delta [delta0 delta_le]] := @finite_positive_values_lower_bound R X [set` J] d (finite_fset J)
  (fun v _ => (bounds_c v).1).
have [eta [eta0 eta_le]] := @finite_positive_values_lower_bound R X [set` J] c (finite_fset J)
  (fun v _ => (bounds_c v).2.1).
pose C := eta*a^+m.
have C0 : 0 < C := mulr_gt0 eta0 (exprn_gt0 m a0).
have local_lower v t : v \in J -> 0 < t <= delta -> ((eta*t^+m)%:E <= mu (B (t*:v) (a*t)))%E.
  move=> v_J /andP[t0 t_delta].
  have dt : 0 < t <= d v by apply/andP; split=> //; exact: le_trans t_delta (delta_le v v_J).
  apply: le_trans _ ((bounds_c v).2.2 v_J t dt).
  rewrite lee_fin; exact: (@ler_wpM2r R (t^+m) (exprn_ge0 _ (ltW t0)) _ _ (eta_le v v_J)).
exists delta,C; split=> //; split=> //.
move=> r z /[dup] near /andP[r0 r_le] Pz z_le.
have ar0 : 0 < a*r := mulr_gt0 a0 r0.
have rpow0 := exprn_ge0 m (ltW r0).
have double : 2*(a*r) <= e*r.
  rewrite mulrA; exact: (@ler_wpM2r R r (ltW r0) _ _ a_small).
case: (ltP (N z) (a*r))=> small_z.
- have zero_J : (0:X) \in J by exact: fset1U1.
  have mass := local_lower _ _ zero_J near.
  rewrite scaler0 in mass.
  have inclusion : B (0:X) (a*r) `<=` B z (e*r).
    move=> y Hy; apply: le_lt_trans (metric_triangle z (0:X) y) _.
    rewrite inner_metric_distanceE subr0.
    apply: lt_le_trans (ltrD small_z Hy) _.
    have same : a*r+a*r = 2*(a*r) by ring.
    by rewrite same.
  have C_le : C <= eta.
    rewrite /C -[leRHS]mulr1.
    apply: (@ler_wpM2l R eta (ltW eta0)).
    exact: (@exprn_ile1 R m a (ltW a0) a1).
  apply: le_trans _ (le_trans mass (measure_mono measure_mu inclusion)).
  by rewrite lee_fin; apply: (@ler_wpM2r R _ rpow0).
pose t := N z.
have t0 : 0 < t := lt_le_trans ar0 small_z.
pose direction := t^-1 *: z.
have restored : t*:direction = z by rewrite /direction scalerA mulfV ?gt_eqF // scale1r.
have direction_K : K direction.
  split; first exact: scale_P _ _ Pz.
  change (N direction = 1).
  by rewrite /direction inner_normZ ger0_norm ?invr_ge0 ?ltW // mulVf ?gt_eqF.
have [v v_F v_close] := covers direction direction_K.
have v_J : v \in J by rewrite /J in_fsetU; apply/orP; right.
have t_near : 0 < t <= delta by apply/andP; split=> //; exact: le_trans z_le r_le.
have inclusion : B (t*:v) (a*t) `<=` B z (e*r).
  move=> y Hy.
  have centre : mdist z (t*:v) < t*a.
    rewrite -{1}restored !inner_metric_distanceE -scalerBr inner_normZ (gtr0_norm t0) ltr_pM2l //.
    by move: v_close; rewrite /metric_open_ball /mkset inner_metric_distanceE -opprB inner_normN.
  apply: le_lt_trans (metric_triangle z (t*:v) y) _.
  apply: lt_le_trans (ltrD centre Hy) _.
  have eq : t*a+a*t = 2*a*t by ring.
  rewrite eq; apply: le_trans _ double.
  rewrite mulrA; exact: (@ler_wpM2l R (2*a) (mulr_ge0 (ltW two0) (ltW a0)) _ _ z_le).
apply: le_trans _ (le_trans (local_lower _ _ v_J t_near) (measure_mono measure_mu inclusion)).
rewrite lee_fin /C -mulrA -exprMn.
apply: (@ler_wpM2l R eta (ltW eta0)).
exact: (@lerXn2r R m _ _ (ltW ar0) (ltW t0) small_z).
Qed.

End ApproximateLowerTangentBalls.
