(** Menne (2010), proofs of Lemmas 3.6 and 3.11, pp. 382 and 385.
    A strict radius margin gives inclusion of the unions of balls
    under directed Hausdorff approximation. The analogous margin
    for the strict cone accounts for movement of its vertex. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormedTopology
  FiniteCoordinates DualMapHaarMeasure Hom RealNormUP HilbertFormCompactness NormMetricContinuity
  MetricClosedBalls CoveringFamilyUP RealMetricBackground MetricPairDistance NormMetricScaleContinuity
  TopologicalProductMaps CompactFiniteCover FinitePositiveRadiusCutoff.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardProjectionGapDecomposition.
From Menne2010 Require Import MultilayerStatements.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem menne_3_6_moving_ball_union_inclusion (R : realType) (X : metricType R)
    (A B : set X) (r s e : R) :
  r+e <= s -> (forall x, A x -> exists y, B y /\ mdist x y <= e) ->
  (\bigcup_(x in A) @metric_open_ball R X x r) `<=` \bigcup_(y in B) @metric_open_ball R X y s.
Proof.
move=> radius approximate z [x Ax near].
have [y [By distance]] := approximate x Ax.
exists y=> //.
have triangle := metric_triangle y x z.
rewrite (metric_sym y x) in triangle.
change (is_true (mdist x z < r)) in near.
change (is_true (mdist y z < s)).
lra.
Qed.

Section MenneMovingCone.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).

Theorem menne_3_11_moving_cone_margin (s t t' e : R) (x x' c c' z : X) :
  0 <= s -> mdist x x' <= e -> mdist c c' <= e -> t <= t'+e ->
  mdist c z+2*e < t -> s*N (z-x)+(1+s)*e < N (P (z-x)) ->
  @menne_cone_part R k l T s x' c' t' z.
Proof.
move=> s0 vertex move_centre move_radius ball_margin cone_margin.
split.
- have triangle := metric_triangle c' c z.
  rewrite (metric_sym c' c) in triangle.
  change (is_true (mdist c' z < t'));
  lra.
- change (is_true (s*N (z-x') < N (P (z-x')))).
  have identity : (z-x')-(z-x) = x-x'.
    by rewrite opprB [z-x']addrC addrACA addrN addr0 addrC.
  have vertex_norm : N (x-x') <= e by move: vertex; rewrite inner_metric_distanceE.
  have change_norm := real_norm_difference_bound (inner_norm_real_norm IP) (z-x') (z-x).
  rewrite identity in change_norm.
  have change_proj := real_norm_difference_bound (inner_norm_real_norm IP) (P (z-x)) (P (z-x')).
  have delta_proj : P (z-x)-P (z-x') = P (-(x-x')).
    by rewrite -(hom_as_linearE P) -linearB hom_as_linearE -opprB identity.
  rewrite delta_proj -(hom_as_linearE P) linearN hom_as_linearE inner_normN in change_proj.
  have laws := projection_grassmannP T.
  have nonexpand := (@allard_projector_nonexpansion R n P (orthogonal_projector_idempotent laws)
    (orthogonal_projector_symmetric laws) (x-x')).1.
  have small : N (z-x') <= N (z-x)+e by lra.
  have scaled := @ler_wpM2l R _ s0 _ _ small.
  rewrite mulrDr in scaled.
  rewrite mulrDl mul1r in cone_margin.
  lra.
Qed.

Theorem menne_3_11_compact_moving_cone_containment (s t : R) (F K : set X) (f : X -> X) :
  0 <= s -> compact K -> K `<=` \bigcup_(x in F) (@menne_cone_part R k l T s x (f x) t) ->
  exists e : R, 0 < e /\ forall (F' : set X) (f' : X -> X) (t' : R),
    t <= t'+e ->
    (forall x, F x -> exists y, F' y /\ mdist x y <= e /\ mdist (f x) (f' y) <= e) ->
    K `<=` \bigcup_(y in F') (@menne_cone_part R k l T s y (f' y) t').
Proof.
move=> s0 compact_K inside.
pose I := [the choiceType of (R * X)%type].
pose valid := [set i : I | 0 < i.1 /\ F i.2].
pose margin (i : I) := [set z : X | mdist (f i.2) z+2*i.1 < t /\
  s*N (z-i.2)+(1+s)*i.1 < N (P (z-i.2))].
have margin_open i : open (margin i).
  pose dist (z : X) : R^o := mdist (f i.2) z.
  have dist_cont : continuous dist.
    apply: (@metric_fixed_lipschitz_continuous R X (real_line_metric R) _ 1 ler01)=> u v.
    rewrite real_line_metric_distanceE mul1r.
    by have h := metric_pair_distance_change_bound (f i.2) u (f i.2) v; rewrite mdistxx add0r in h.
  pose shift (z : X) : X := z-i.2.
  have shift_cont : continuous shift.
    apply: (@metric_fixed_lipschitz_continuous R X X _ 1 ler01)=> u v.
    by rewrite !inner_metric_distanceE /shift opprB addrA subrK mul1r.
  have proj_cont : continuous (P : X -> X) := finite_linear_continuous IP IP (@coordinate_basisP R n) (hom_as_linear P).
  have norm_cont : continuous (fun z : X => (N z : R^o)) := @norm_continuous R X.
  have a_cont : continuous (fun z : X => (N (shift z) : R^o)).
    by move=> z; exact: continuous_comp (shift_cont z) (norm_cont (shift z)).
  have b_cont : continuous (fun z : X => (N (P (shift z)) : R^o)).
    by move=> z; exact: continuous_comp (shift_cont z) (continuous_comp (proj_cont _) (norm_cont _)).
  pose gap (z : X) : R^o := N (P (shift z))-s*N (shift z).
  have gap_cont : continuous gap.
    by move=> z; apply: cvgB (b_cont z) _; exact: cvgM (cvg_cst s) (a_cont z).
  have -> : margin i = (dist @^-1` [set u : R^o | u < t-2*i.1]) `&`
    (gap @^-1` [set u : R^o | (1+s)*i.1 < u]).
    apply/seteqP; split=> z; rewrite /margin /dist /gap /shift /preimage /mkset /=.
    - move=> [a b]; split; [by rewrite ltrBrDr|by rewrite ltrBrDl].
    - move=> [a b]; split; [by move: a; rewrite ltrBrDr|by move: b; rewrite ltrBrDl].
  apply: openI.
  - exact: (@continuousP X R^o dist).1 dist_cont _ (@open_lt R _).
  - exact: (@continuousP X R^o gap).1 gap_cont _ (@open_gt R _).
have covered : K `<=` \bigcup_(i in valid) margin i.
  move=> z Kz; have [x Fx [ball cone]] := inside z Kz.
  pose a := t-mdist (f x) z.
  pose b := N (P (z-x))-s*N (z-x).
  have a0 : 0 < a by rewrite /a subr_gt0.
  have b0 : 0 < b by rewrite /b subr_gt0.
  have s1 : 0 < 1+s by apply: lt_le_trans ltr01 _; rewrite lerDl.
  pose d := Num.min (a/4) (b/(2*(1+s))).
  have d0 : 0 < d by rewrite /d lt_min !divr_gt0 ?mulr_gt0 ?ltr0n.
  have da : d <= a/4 by rewrite /d ge_min lexx.
  have db : d <= b/(2*(1+s)) by rewrite /d ge_min lexx orbT.
  have db' : d*(2*(1+s)) <= b by move: db; rewrite ler_pdivlMr ?mulr_gt0 ?ltr0n.
  exists (d,x); first by split.
  change ((mdist (f x) z+2*d < t) /\ (s*N (z-x)+(1+s)*d < N (P (z-x)))).
  have four_d : d*4 <= a by move: da; rewrite ler_pdivlMr ?ltr0n.
  have scaled0 : 0 < (1+s)*d := mulr_gt0 s1 d0.
  have twice : d*(2*(1+s)) = (1+s)*d+(1+s)*d by ring.
  rewrite twice /b in db'; rewrite /a in four_d.
  split; lra.
have [J allowed finite_cover] := @compact_open_finite_cover X I valid margin K compact_K
  (fun i _ => margin_open i) covered.
have individual (i : J) : exists d : R, 0 < d /\ forall e, 0 < e < d -> e <= (val i).1.
  have /set_mem [positive_i _] := allowed _ (valP i).
  exists (val i).1; split; first exact: positive_i.
  by move=> e /andP[_ smaller]; exact: ltW smaller.
have [d [d0 all_small]] := @finite_common_positive_radius_bound R J (fun i e => e <= (val i).1) individual.
pose e := d/2.
have e0 : 0 < e by rewrite /e divr_gt0 ?ltr0n.
have ed : 0 < e < d by rewrite e0 /e ltr_pdivrMr ?ltr0n //; lra.
exists e; split=> // F' f' t' radius distances z Kz.
have [i in_J [ball cone]] := finite_cover z Kz.
have /set_mem [i0 Fx] := allowed i in_J.
have small := all_small e ed (Sub i in_J : J).
have [y [F'y [vertex centre]]] := distances _ Fx.
exists y=> //.
apply: (@menne_3_11_moving_cone_margin s t t' e i.2 y (f i.2) (f' y) z s0 vertex centre radius).
- change (is_true (mdist (f i.2) z+2*i.1 < t)) in ball.
  lra.
- change (is_true (s*N (z-i.2)+(1+s)*i.1 < N (P (z-i.2)))) in cone.
  have compare := @ler_wpM2l R _ (addr_ge0 ler01 s0) _ _ small.
  lra.
Qed.

End MenneMovingCone.
