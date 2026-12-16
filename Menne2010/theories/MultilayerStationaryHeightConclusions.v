(** Menne (2010), final paragraphs of the proof of 3.12(1)
    and (2), pp. 388–389. The additional-layer height gap
    gives the exact closed-ball mass and forces a supported
    point sufficiently close to the centres to lie on a
    central layer. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions reals ereal
  topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom EuclideanBallVolume MetricClosedBalls CoveringFamilyUP MeasureSupport MeasureAlmostUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardOrthogonalComplement AllardOrthogonalProjectors AllardProjectionGapDecomposition AllardFirstVariationFunctional.
From Menne2010 Require Import MultilayerStatements MultilayerStationaryHeightGap MultilayerStationaryUnionBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerStationaryHeightConclusions.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variables (T : projection_grassmann R n k) (V : set GB -> \bar R).
Local Notation P := (set_val T : Hom E E).
Local Notation Pperp := (orthogonal_projector_perp P).
Local Notation B x t := (@metric_open_ball R X x t).
Local Notation K x t := (@metric_closed_ball R X x t).
Local Notation L x := [set y : X | P (y-x) = y-x].
Local Notation C s x z t := (@menne_cone_part R k l T s x z t).
Local Notation mu := (varifold_weight V).
Local Notation S := (measure_support mu).
Variable (F : {fset X}) (f : X -> X).
Local Notation U r := (\bigcup_(x in [set` F]) B x r).

Theorem menne_3_12_stationary_height_conclusions (Q : nat) (delta1 delta2 s d t lambda : R) :
  (0 < k)%N -> 0 < delta1 < 1 -> 0 < delta2 <= 1 -> 0 <= s < 1 ->
  @menne_3_12_lambda R k delta2 s lambda -> 0 < t <= 1 -> d+t <= 1 -> is_integral_varifold V ->
  (forall x y, x \in F -> y \in F -> P (y-x) = 0) ->
  (forall x, x \in F -> N (f x-x) <= d /\ P (f x-x) = f x-x) ->
  (forall x, x \in F -> is_stationary_in V (B x 1) /\
    measure_almost_everywhere_on V (pi @^-1` B x 1) [set z : GB | z.2 = T]) ->
  (forall r, 0 < r <= 1 -> (((Q%:R-delta1)*omega*r^+k)%:E <= mu (U r))%E) ->
  (mu (\bigcup_(x in [set` F]) C s x (f x) t) <= ((Q%:R+1-delta2)*omega*t^+k)%:E)%E ->
  (forall tau, 0 < tau <= lambda*t ->
    mu (\bigcup_(x in [set` F]) K x tau) = (Q%:R*(omega*tau^+k))%:E) /\
  (forall y, U (lambda*t) y -> S y -> exists z, z \in F /\ L z y).
Proof.
move=> k0 delt1 delt2 s_range lambda_condition /andP[t0 t1] dt1 integral_V flat shifts stationary lower upper.
have [theta [total [weights gap]]] := @menne_3_12_stationary_height_gap R k l T V F f Q delta1 delta2 s d t lambda
  k0 delt1 delt2 s_range lambda_condition t0 dt1 integral_V flat shifts stationary lower upper.
have [/andP[lambda0 lambda1] _] := lambda_condition.
have cap_t : lambda*t < t by rewrite -{2}(mul1r t) ltr_pM2r.
have cap_1 : lambda*t < 1 := lt_le_trans cap_t t1.
have confines x y : x \in F -> B x (lambda*t) y -> S y -> exists z, z \in F /\ L z y.
  move=> Fx near support_y; apply: contrapT=> outside.
  have rules := projection_grassmannP T.
  have projection_bound := (@allard_projector_nonexpansion R n P (orthogonal_projector_idempotent rules)
    (orthogonal_projector_symmetric rules) (y-x)).2.
  have dist : mdist x y = N (y-x) by rewrite metric_sym inner_metric_distanceE.
  have short : N (Pperp (y-x)) < lambda*t by apply: le_lt_trans projection_bound _; rewrite -dist.
  have near1 : B x 1 y := lt_trans near cap_1.
  have above := gap x y Fx near1 support_y (fun z Fz Nz => outside (ex_intro _ z (conj Fz Nz)))
    (lt_trans short cap_t).
  by move: short; rewrite ltNge above.
split; last by move=> y [x Fx near]; exact: confines x y Fx near.
move=> tau /andP[tau0 tau_le].
have tau1 : tau < 1 := le_lt_trans tau_le cap_1.
have all_carriers x y : x \in F -> B x tau y -> S y -> exists z, z \in F /\ L z y.
  by move=> Fx near; apply: confines Fx _; exact: lt_le_trans near tau_le.
rewrite (@menne_3_12_stationary_union_balls R k l T V F theta tau k0
  (andb_true_intro (conj tau0 tau1)) integral_V flat stationary weights all_carriers) total.
by [].
Qed.

Lemma menne_3_12_stationary_supported_point (s radius : R) (y : X) :
  s < 1 -> U radius y -> S y -> (forall z, z \in F -> y != z) ->
  (forall w, U radius w -> S w -> exists z, z \in F /\ L z w) ->
  exists z, z \in F /\ s*N (y-z) < N (P (y-z)).
Proof.
move=> s1 near support_y different confines.
have [z [Fz plane]] := confines y near support_y.
exists z; split=> //.
change (P (y-z) = y-z) in plane.
have positive : 0 < N (y-z).
  by rewrite inner_norm_gt0 subr_eq0; exact: different z Fz.
have strict : s*N (y-z) < 1*N (y-z) by rewrite (ltr_pM2r positive).
by rewrite plane; move: strict; rewrite mul1r.
Qed.

End MultilayerStationaryHeightConclusions.
