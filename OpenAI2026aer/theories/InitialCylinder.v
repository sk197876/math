(** OpenAI (2026), section 7, blueprint ce:new-typical.
    At a typical point the normal height is small compared with the
    horizontal distance. A fixed cylinder then has a gap at the vertical
    boundary. The projected multiplicity defect has zero density. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness MetricClosedBalls
  MetricSubsetBackground MetricDensities MeasureSupport MeasureUP MeasureBasic
  MeasureRestriction MeasurePushforward MeasureApproximateTangentUP
  RadonCarriedProperPushforward PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardVarifolds
  AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement
  AllardLocalIntegralDensity AllardRectifiableVarifolds AllardBesicovitchMeasures.
From Menne2010 Require Import ApproximationStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import DecayTangentConeHeight Section8LemmaSetting ComparisonAdaptedProjections.
From OpenAI2026aer Require Import TypicalPoints.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InitialCylinder.
Variables (R : realType) (k l : nat).
Local Notation n := (k + l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation G := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation B d := (@metric_closed_ball R (X d)).
Variable U : set (X n).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Variable a : X n.
Variables (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation base := (fun z : X n => (p (z-a) : X k)).
Local Notation height z := (N l (q (z-a))).

(** Source for [aer_cylinder]: blueprint ce:new-typical.
    Both radii equal r before the dilation. *)
Definition aer_cylinder (r : R) : set (X n) :=
  [set z | N k (base z) <= r /\ height z <= r].

(** Source for [aer_projected_defect]: blueprint ce:new-typical,
    eq:ce:defectmeasure. *)
Definition aer_projected_defect (Q : nat) (r : R) : set (X k) -> \bar R :=
  measure_pushforward base (measure_restrict mu
    (aer_cylinder r `\` @aer_density_stratum R n k U V Q)).

Variable T : G.
Hypothesis projections : menne_3_14_projections T p q.

(** Source for [aer_horizontal_distance]: blueprint ce:new-typical,
    eq:ce:cone. Use the orthogonal decomposition of the displacement. *)
Lemma aer_horizontal_distance z :
  N n (z-a) <= N k (base z) + height z.
Proof.
pose v := z-a.
pose w := (set_val T : Hom (E n) (E n)) v.
have [first second _] := menne_projection_norms projections v.
have triangle := inner_norm_triangle (IP n) w (v-w).
by rewrite /w addrC subrK first second in triangle.
Qed.

Hypotheses (open_U : open U) (integral_V : is_local_integral_varifold V)
  (stationary : variation U = 0%E) (Ua : U a)
  (tangent : partial_function_graph (@approximate_tangent_plane R n k mu) a T).

(** Source for [aer_support_cone]: blueprint ce:new-typical,
    eq:ce:cone. Apply Kolasiński, Lemma 9.6, (11)–(12), at radius
    equal to the distance from the given point. *)
Theorem aer_support_cone (e : R) :
  0 < e -> exists d, 0 < d /\ B n a d `<=` U /\
    forall z, measure_support mu z -> B n a d z ->
      N n (z-a) <= 2 * N k (base z) /\ height z <= e * N k (base z).
Proof.
move=> e0.
have [r r0 small] := (metricType_numDomainType.nbhs_mdistP a U).1
  (open_nbhs_nbhs (conj open_U Ua)).
have r20 : 0 < r/2 by rewrite divr_gt0.
have r2r : r/2 < r by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
have inside : B n a (r/2) `<=` U by move=> z hz; exact: small z (le_lt_trans hz r2r).
have tangent_sub v : measure_approximate_tangent_cone (inner_norm_real_norm (IP n)) mu k a v ->
    (set_val T : Hom (E n) (E n)) v = v.
  rewrite ((approximate_tangent_planeE _ _ _).1 tangent) => [[w <-]].
  exact: orthogonal_projector_idempotent (projection_grassmannP T) w.
pose theta := Num.min (1/2) (e/2).
have t0 : 0 < theta by rewrite /theta lt_min !divr_gt0.
have th : theta <= 1/2 by rewrite /theta ge_min lexx.
have te : theta <= e/2 by rewrite /theta ge_min lexx orbT.
have t1 : theta <= 1 by lra.
have [d [d0 thin]] := @mk2_9_6_stationary_support_height R k l U V T p q a (r/2) theta
  open_U integral_V stationary projections r20 inside (andb_true_intro (conj t0 t1)) tangent_sub.
exists (Num.min d (r/2)); split; first by rewrite lt_min d0 r20.
split.
- move=> z hz; apply: inside; apply: le_trans hz _; by rewrite ge_min lexx orbT.
move=> z supported near.
have zd : N n (z-a) <= d.
  move: near; rewrite /metric_closed_ball /mkset metric_sym inner_metric_distanceE.
  by move=> near; apply: le_trans near _; rewrite ge_min lexx.
case: (eqVneq z a)=> [->|ne].
  by rewrite subrr -!hom_as_linearE !linear0 !inner_norm0 !mulr0; split.
have dist0 : 0 < N n (z-a) by rewrite inner_norm_gt0 subr_eq0.
have centre : B n a (N n (z-a)) z.
  by rewrite /metric_closed_ball /mkset metric_sym inner_metric_distanceE.
have vertical := ltW (thin _ _ (andb_true_intro (conj dist0 zd)) supported centre).
have half := le_trans vertical (ler_wpM2r (ltW dist0) th).
have distance : N n (z-a) <= 2*N k (base z) by have := aer_horizontal_distance z; lra.
split=> //.
have scaled := le_trans vertical (ler_wpM2r (ltW dist0) te).
have scaled' := ler_wpM2l (ltW e0) distance.
by lra.
Qed.

(** Source for [aer_separated_cylinder]: blueprint ce:new-typical.
    For every smaller cylinder the support over the base ball of
    radius s lies inside the ambient ball of radius 2s. *)
Lemma aer_separated_cylinder :
  exists d, 0 < d /\ forall r, 0 < r <= d ->
    aer_cylinder r `<=` U /\
    forall z, measure_support mu z -> aer_cylinder r z ->
      height z <= r/2 /\
      forall s, N k (base z) <= s -> B n a (2*s) z.
Proof.
have half0 : 0 < (1/2 : R) by rewrite divr_gt0.
have [d [d0 [inside cone]]] := aer_support_cone half0.
exists (d/2); split; first by rewrite divr_gt0.
move=> r /andP[_ rd].
have sub : aer_cylinder r `<=` B n a d.
  move=> z [hz vz]; rewrite /metric_closed_ball /mkset metric_sym inner_metric_distanceE.
  have := aer_horizontal_distance z; lra.
split; first exact: subset_trans sub inside.
move=> z supported cylinder.
have [distance height_bound] := cone z supported (sub z cylinder).
have hz := cylinder.1.
split; first by lra.
move=> s hs; rewrite /metric_closed_ball /mkset metric_sym inner_metric_distanceE.
by lra.
Qed.

(** Source for [aer_initial_defect]: blueprint ce:new-typical,
    eq:ce:initialdefect. The bound on the base radius depends on
    the prescribed error and the defect at the given point. *)
Theorem aer_initial_defect (Q : nat) :
  (forall e : R, 0 < e -> exists d, 0 < d /\ forall s, 0 < s <= d ->
    (mu (B n a s `\` @aer_density_stratum R n k U V Q) <= (e*s^+k)%:E)%E) ->
  forall eta : R, 0 < eta -> exists d, 0 < d /\ forall r, 0 < r <= d ->
    aer_cylinder r `<=` U /\
    (forall z, measure_support mu z -> aer_cylinder r z -> height z <= r/2) /\
    (forall s, 0 < s <= r ->
      (aer_projected_defect Q r (B k 0%R s) <= (eta*s^+k)%:E)%E) /\
    forall e : R, 0 < e -> exists b, 0 < b /\ forall s, 0 < s <= b ->
      (aer_projected_defect Q r (B k 0%R s) <= (e*s^+k)%:E)%E.
Proof.
move=> small eta eta0.
have [d [d0 separated]] := aer_separated_cylinder.
have two : 0 < (2:R)^+k by rewrite exprn_gt0.
have estimate (e : R) : 0 < e -> exists b, 0 < b /\ forall r, 0 < r <= d ->
    forall s, 0 < s <= b ->
      (aer_projected_defect Q r (B k 0%R s) <= (e*s^+k)%:E)%E.
  move=> e0; have [b [b0 bound]] := small _ (divr_gt0 e0 two).
  exists (b/2); split; first by rewrite divr_gt0.
  move=> r hr s /andP[s0 sb].
  have [_ thin] := separated r hr.
  have range : 0 < 2*s <= b by apply/andP; split; [rewrite mulr_gt0 | lra].
  have mass := bound (2*s) range.
  rewrite exprMn mulrA divfK ?gt_eqF // in mass.
  have is_mu := local_varifold_weight_is_measure integral_V.1.
  have carried := @allard_support_complement_null R n mu is_mu.
  rewrite /aer_projected_defect /measure_pushforward /measure_restrict
    (carried_measure_intersection_value is_mu carried).
  apply: le_trans _ mass; apply: (@measure_mono R (X n) mu is_mu).
  move=> z [sz [[cz off] pz]]; split=> //.
  apply: (thin z sz cz).2.
  by move: pz; rewrite /preimage /metric_closed_ball /mkset metric_sym inner_metric_distanceE subr0.
have [b [b0 uniform]] := estimate eta eta0.
exists (Num.min d b); split; first by rewrite lt_min d0 b0.
move=> r /andP[r0 small_r].
move: small_r; rewrite le_min=> /andP[rd rb].
have hr : 0 < r <= d by rewrite r0 rd.
have [inside thin] := separated r hr.
split=> //; split; first by move=> z sz cz; exact: (thin z sz cz).1.
split.
- move=> s /andP[s0 sr]; apply: (uniform r hr s).
  by rewrite s0 (le_trans sr rb).
move=> e e0.
have [c [c0 less]] := estimate e e0.
by exists c; split=> //; exact: (less r hr).
Qed.
End InitialCylinder.
