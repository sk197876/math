(** Allard and Almgren (1976), proof of 3(2)–(4), pp. 89–90.
    The balls about a finite collection of distinct points of one
    sphere are disjoint for small radii. Their mass gives the lower
    bound on the centred annular derivative in the proof of (6). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology lra ring.
From Federer Require Import CoveringFamilyUP FiniteMetricSeparation FinitePositiveRadiusCutoff
  MeasureUP MeasureBasic MeasureFiniteAdditivity NonnegativeSum PositiveRadiusLimits PositiveRadiusFiniteApproximation
  PositiveRadiusLowerApproximation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphereAnnulusCount.
Variables (R : realType) (X : metricType R) (mu : set X -> \bar R).
Hypothesis measure_mu : is_measure mu.
Local Notation B y h := (@metric_open_ball R X y h).
Hypothesis measurable_balls : forall y h, measure_measurable mu (B y h).
Variables (a : X) (r : R).
Local Notation annulus h := ([set y : X | r-h < mdist a y < r+h]).
Local Notation scaled A h := ((mu A * (2*h)^-1%:E)%E).
Local Notation count F := (#|`F|%:R : R).

Theorem allard_almgren_3_6_finite_annular_count_lower (F : {fset X}) :
  (forall x, x \in F -> mdist a x = r) ->
  (forall x, x \in F -> (1 <= positive_radius_lower_limit (fun h => scaled (B x h) h))%E) ->
  ((count F)%:E <= positive_radius_lower_limit (fun h => scaled (annulus h) h))%E.
Proof.
move=> on_sphere density.
have [eta [eta0 separate]] := @finite_metric_points_separated R X F.
apply: positive_radius_lower_approximate_bound=> epsilon epsilon0.
pose error := epsilon/(count F+1).
have count0 : 0 <= count F := ler0n R _.
have denominator0 : 0 < count F+1 := ltr_wpDl count0 ltr01.
have error0 : 0 < error := divr_gt0 epsilon0 denominator0.
have [d [d0 near]] := @finite_common_positive_radius_bound R F
  (fun x h => ((1-error)%:E <= scaled (B (val x) h) h)%E)
  (fun x => @positive_radius_lower_finite_approximation R (fun h => scaled (B (val x) h) h)
    1 error (density _ (valP x)) error0).
pose radius := Num.min d (eta/2).
have radius0 : 0 < radius by rewrite /radius lt_min d0 divr_gt0 ?ltr0n.
exists radius; split=> // h /andP[h0 hr].
have /andP[hd heta] : (h < d) && (h < eta/2) by move: hr; rewrite /radius lt_min.
have h2 : 0 < 2*h := mulr_gt0 (ltr0n R 2) h0.
have sep_h : h+h < eta.
  by move: heta; rewrite ltr_pdivlMr ?ltr0n // mulr_natr mulr2n.
have disjoint x y : x \in F -> y \in F -> x != y -> forall z, B x h z -> B y h z -> False.
  move=> Fx Fy different z xz yz.
  have smaller := ltrD xz yz.
  rewrite (metric_sym y z) in smaller.
  have xy_bound := le_lt_trans (metric_triangle x z y) (lt_trans smaller sep_h).
  by move: (lt_le_trans xy_bound (separate x y Fx Fy different)); rewrite ltxx.
have contained : (\bigcup_(x in [set` F]) B x h) `<=` annulus h.
  move=> y [x Fx xy]; apply/andP; split.
  - have lower := metric_triangle a y x.
    rewrite (on_sphere x Fx) (metric_sym y x) in lower.
    have strict := le_lt_trans lower (ler_ltD (lexx (mdist a y)) xy).
    by rewrite ltrBlDr.
  - rewrite -(on_sphere x Fx).
    exact: le_lt_trans (metric_triangle a x y) (ler_ltD (lexx (mdist a x)) xy).
have sum_bound : (\sum_(x <- F) (((1-error)*(2*h))%:E) <= \sum_(x <- F) mu (B x h))%E.
  rewrite !big_seq_fsetE.
  apply: lee_sum=> x Fx.
  have estimate := near h (andb_true_intro (conj h0 hd)) x.
  by move: estimate; rewrite /= (lee_pdivlMr _ _ h2) -EFinM.
have sum_mass := @measure_finite_disjoint_additivity R X X mu measure_mu (fun x => B x h) F
  (fun x _ => measurable_balls x h) disjoint.
have compare_sum : (\sum_(x <- F) mu (B x h) <= mu (annulus h))%E.
  by rewrite -sum_mass; exact: (@measure_mono R X mu measure_mu _ _ contained).
have bound := le_trans sum_bound compare_sum.
have sum_value : (\sum_(x <- F) (((1-error)*(2*h))%:E))%E = ((count F*(1-error)*(2*h))%:E).
  rewrite sumEFin big_seq_fsetE sumr_const cardT ?cardfE ?cardE -mulr_natl.
  congr (_%:E); ring.
rewrite sum_value in bound.
have scaled_bound : ((count F*(1-error))%:E <= scaled (annulus h) h)%E.
  rewrite (lee_pdivlMr _ _ h2) -EFinM.
  exact bound.
apply: le_trans _ scaled_bound.
rewrite lee_fin.
have product : error*(count F+1) = epsilon by rewrite /error divfK ?gt_eqF.
rewrite mulrDr mulr1 in product.
have loss : count F*error <= epsilon by rewrite -product [count F*error]mulrC lerDl (ltW error0).
rewrite mulrBr mulr1.
lra.
Qed.

Theorem allard_almgren_3_6_annular_count_lower (S : set X) :
  (forall x, S x -> mdist a x = r) ->
  (forall x, S x -> (1 <= positive_radius_lower_limit (fun h => scaled (B x h) h))%E) ->
  (nonnegative_sum S (fun _ => 1%E) <= positive_radius_lower_limit (fun h => scaled (annulus h) h))%E.
Proof.
move=> on_sphere density; apply: nonnegative_sum_least=> F sub.
change ((\sum_(x <- F) (1:R)%:E) <= positive_radius_lower_limit (fun h => scaled (annulus h) h))%E.
rewrite sumEFin big_seq_fsetE sumr_const cardT -cardE -cardfE -mulr_natl mulr1.
exact (@allard_almgren_3_6_finite_annular_count_lower F
  (fun x Fx => on_sphere x (sub x Fx)) (fun x Fx => density x (sub x Fx))).
Qed.

End SphereAnnulusCount.
