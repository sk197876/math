(** Allard (1972), 5.3, pp. 449–450.
    The almost-everywhere density hypothesis gives the
    same lower bound at the origin by upper semicontinuity.
    Apply 5.2(2)(b) and the stationary-plane argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness Hom MetricDensities MetricClosedBalls CoveringFamilyUP
  MetricSubsetBackground EuclideanBallVolume PartialFunctionUP MeasureUP
  MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureSupportUP MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalWeightRegularity AllardMonotonicityLemma
  AllardMonotonicityDensity AllardLocalVarifoldSimilarity AllardSetVarifold AllardStationaryHomothety
  AllardStationaryPlane.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryPlaneTheorem.
Variables (R : realType) (n k : nat) (r : R).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation GA := (projection_grassmann R n k).
Local Notation C := (@metric_closed_ball R X).
Local Notation U := (@metric_open_ball R X (0 : X) r).
Local Notation F T := [set x : X | (set_val (T : GA) : Hom E E) x = x].
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (varifold_weight (@allard_local_to_ambient R n k U V)).
Local Notation eta := (@allard_local_total_first_variation R n k U V).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation good := [set x : X | exists c : R,
  partial_function_graph (metric_density k mu) x c%:E /\
  (mu U <= (c*alpha*r^+k)%:E)%E].

Theorem allard_5_3 :
  (0 < k)%N -> 0 < r -> allard_local_varifold V -> eta U = 0%E ->
  measure_support mu (0:X) -> measure_almost_everywhere_on mu U good ->
  exists (T : GA) (d : R), [ /\ 0 < d,
    partial_function_graph (metric_density k mu) 0 d%:E &
    forall A : set L, V A = (d%:E * @set_varifold R n k (F T `&` U) (inc @` A))%E].
Proof.
move=> k0 r0 is_V stationary support_0 good_ae.
have open_U := @metric_open_ball_open R X 0 r.
have origin_U : U (0:X) by change (mdist (0:X) (0:X) < r); rewrite mdistxx.
have measure_mu := allard_local_weight_is_measure is_V.
have positive_U := (measure_support_neighborhood_law (measure_support_specification mu) (0:X)).1
  support_0 U open_U origin_U.
have finite : (mu U < +oo)%E.
  have nonempty : exists a, U a /\ good a.
    apply: contrapT=> empty.
    have null : mu U = 0%E.
      apply: (measure_null_subset measure_mu _ good_ae)=> x Ux; split=> //.
      by move=> good_x; apply: empty; exists x.
    by move: positive_U; rewrite null.
  have [a [_ [c [_ bound]]]] := nonempty.
  exact: le_lt_trans bound (ltry _).
have finite_num : mu U \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
pose b := fine (mu U) / (alpha*r^+k).
have denominator0 : 0 < alpha*r^+k.
  by rewrite mulr_gt0 ?exprn_gt0 //; exact: (euclidean_unit_ball_volumeE R k).2.
have bound_at_good a : good a -> exists c, partial_function_graph (metric_density k mu) a c%:E /\ b <= c.
  move=> [c [density bound]]; exists c; split=> //.
  rewrite /b ler_pdivrMr //.
  by move: bound; rewrite -(fineK finite_num) lee_fin mulrA.
have hr : 0 < r / 2 by rewrite divr_gt0.
have inside : C (0:X) (r / 2) `<=` U.
  move=> x; change (mdist (0:X) x <= r / 2 -> mdist (0:X) x < r).
  move=> hx; apply: le_lt_trans hx _.
  rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n.
  lra.
have [_ [c [density _]]] := @allard_5_1_2_monotonicity R n k U V (0:X) (r / 2)
  open_U is_V stationary hr inside.
have origin_bound : b <= c.
  rewrite leNgt; apply/negP=> cb.
  have [s s0 close] := @allard_5_1_2_upper_semicontinuous R n k U V (0:X) c b
    open_U is_V stationary origin_U density cb.
  pose O := @metric_open_ball R X (0:X) s.
  have sub : O `<=` U `\` good.
    move=> x near_x; have [Ux [d density_d db]] := close x near_x.
    split=> //; move=> good_x.
    have [e [density_e be]] := bound_at_good x good_x.
    have same := EFin_inj (partial_function_single_valued density_e density_d).
    by move: (lt_le_trans db be); rewrite same ltxx.
  have null : mu O = 0%E := measure_null_subset measure_mu sub good_ae.
  have O0 : O (0:X) by change (mdist (0:X) (0:X) < s); rewrite mdistxx.
  have positive_O := (measure_support_neighborhood_law (measure_support_specification mu) (0:X)).1
    support_0 O (@metric_open_ball_open R X 0 s) O0.
  by move: positive_O; rewrite null.
have upper : (mu U <= (c*alpha*r^+k)%:E)%E.
  by rewrite -(fineK finite_num) lee_fin -mulrA -ler_pdivrMr.
have conical (x : X) t lambda : C x t `<=` U -> 0 < lambda < 1 ->
    mu (C (lambda *: x) (lambda*t)) = ((lambda^+k)%:E * mu (C x t))%E.
  move=> sub range.
  have [lambda0 _] := andP range.
  have image : (fun y : X => (lambda *: y : X)) @` C x t =
      C (lambda *: x) (lambda*t).
    pose f := @allard_similarity R n lambda 0.
    pose g := @allard_similarity_inverse R n lambda 0.
    have fE y : f y = lambda *: y by rewrite /f /allard_similarity subr0.
    change ((fun y : X => (lambda *: y : X)) @` C x t =
      C (lambda *: x) (lambda*t)).
    apply/seteqP; split.
    - move=> y [z Cz <-].
      change (mdist (lambda *: x : X) (lambda *: z : X) <= lambda*t).
      by rewrite -!fE (@allard_similarity_distance R n lambda 0 lambda0) ler_pM2l.
    - move=> y Cy; exists (g y).
      + change (mdist x (g y) <= t).
        have same := @allard_similarity_inverseK R n lambda 0 lambda0 y.
        have dist := @allard_similarity_distance R n lambda 0 lambda0 x (g y).
        change (is_true (mdist (lambda *: x : X) y <= lambda*t)) in Cy.
        by rewrite -fE -same dist ler_pM2l in Cy.
      + by rewrite -fE /g /f allard_similarity_inverseK.
  by rewrite -image; exact: (@allard_5_2_2_homothety R n k r V c lambda
    k0 r0 is_V stationary density upper range (C x t) sub).
apply: (@allard_5_3_of_homothety R n k r V k0 r0 is_V stationary finite support_0 conical).
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono measure_mu _
  ((measure_almost_everywhere_on_implication _ _ _).1 good_ae))=> a good_on Ua.
have [e [at_e lower]] := good_on Ua.
exists e; split=> //.
by move: lower; rewrite -(fineK finite_num) lee_fin.
Qed.

End StationaryPlaneTheorem.
