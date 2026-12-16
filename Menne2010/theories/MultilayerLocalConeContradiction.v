(** Menne (2010), final argument of Lemma 3.11, pp. 385–386.
    Apply the stationary cone contradiction to the finite ambient
    extension of the locally integral limit. The limit weights on
    the ball and cone unions agree with those of that extension. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP EuclideanBallVolume MetricSubsetBackground
  MeasureUP MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifolds AllardLocalFiniteAmbientIntegral AllardAmbientOpenRestriction
  AllardFirstVariationFunctional AllardFirstVariationLocality AllardCompactnessStatement.
From Menne2010 Require Import MultilayerStatements MultilayerConeLimitContradiction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerLocalConeContradiction.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Local Notation B x r := (@metric_open_ball R X x r).
Variables (F : {fset X}) (offset : X -> X) (T : projection_grassmann R n k).
Local Notation P := (set_val T : Hom E E).
Local Notation U r := (\bigcup_(x in [set` F]) B x r).
Local Notation Vc s t := (\bigcup_(x in [set` F]) @menne_cone_part R k l T s x (offset x) t).
Local Notation restrict := (@allard_ambient_open_restrict R n k (U 1)).

Theorem menne_3_11_local_cone_limit_contradiction (V : set GB -> \bar R)
    (Q : nat) (delta s d t : R) :
  (0 < k)%N -> 0 < delta < 1 -> s < 1 -> 0 < t -> d+t <= 1 -> is_varifold V ->
  is_local_integral_varifold (restrict V) -> (V setT < +oo)%E ->
  (forall x y, x \in F -> y \in F -> N (P (y-x)) <= s*N (y-x)) ->
  (forall x, x \in F -> N (offset x-x) <= d /\ P (offset x-x) = offset x-x) ->
  is_stationary_in V (U 1) ->
  measure_almost_everywhere_on V (pi @^-1` U 1) [set z : GB | z.2 = T] ->
  (forall r, 0 < r <= 1 -> (((Q%:R-delta)*omega*r^+k)%:E <= varifold_weight V (U r))%E) ->
  (varifold_weight V (Vc s t) <= ((Q%:R-delta)*omega*t^+k)%:E)%E -> False.
Proof.
move=> k0 delta_bounds s1 t0 dt is_V integral_V finite_V slope shifts stationary flat lower upper.
have open_U : open (U 1) by apply: bigcup_open=> x _; exact: metric_open_ball_open.
pose W := allard_local_to_ambient (restrict V).
have W_measure A : W A = V (A `&` pi @^-1` U 1) := @allard_ambient_open_restrict_ambient R n k (U 1) V A.
have total : (restrict V setT < +oo)%E.
  have equality : restrict V setT = W setT.
    by rewrite /W /allard_local_to_ambient /measure_pushforward preimage_setT.
  rewrite equality W_measure.
  have bound : (V (setT `&` pi @^-1` U 1) <= V setT)%E.
    exact: (@measure_mono R GB V (varifold_measure is_V) _ _ (subsetT _)).
  exact: le_lt_trans bound finite_V.
have integral_W := @allard_finite_local_to_ambient_integral R n k (U 1) (restrict V) open_U integral_V total.
have agrees A : A `<=` pi @^-1` U 1 -> W A = V A.
  by move=> subset; rewrite W_measure (setIidl subset).
have weight_agrees A : A `<=` U 1 -> varifold_weight W A = varifold_weight V A.
  by move=> A_U; rewrite !varifold_weightE agrees //; move=> z near; exact: A_U (pi z) near.
have nested r : r <= 1 -> U r `<=` U 1.
  by move=> r1 z [x Fx close]; exists x=> //; exact: lt_le_trans close r1.
have centre_ball x : x \in F -> B x 1 `<=` U 1 by move=> Fx z close; exists x.
have cones_inside : Vc s t `<=` U 1.
  move=> z [x Fx [close _]]; exists x=> //.
  have shift : mdist x (offset x) <= d by rewrite metric_sym inner_metric_distanceE; exact: (shifts x Fx).1.
  have triangle := metric_triangle x (offset x) z.
  change (is_true (mdist x z < 1)); lra.
apply: (@menne_3_11_cone_stationary_limit_contradiction R k l T F offset W Q delta s d t
  k0 delta_bounds s1 t0 dt integral_W slope shifts).
- move=> x Fx; split.
  + rewrite /is_stationary_in (@allard_first_variation_locality R n k W V (U 1) integral_W.1 is_V open_U
      agrees (B x 1) (centre_ball x Fx)).
    apply/eqP; rewrite eq_le (measure_nonnegative (total_first_variation_is_measure is_V)) andbT.
    by apply: le_trans (total_first_variation_mono V (centre_ball x Fx)) _; rewrite stationary.
  + rewrite /measure_almost_everywhere_on agrees.
    * apply: (@measure_null_subset R GB V (varifold_measure is_V) _ _ _ flat).
      by move=> z [near bad]; split=> //; exact: centre_ball x Fx _ near.
    * by move=> z [near _]; exact: centre_ball x Fx _ near.
- move=> r bounds; rewrite (@weight_agrees (U r) (@nested r (andP bounds).2)).
  exact: lower.
- by rewrite (@weight_agrees (Vc s t) cones_inside).
Qed.

End MultilayerLocalConeContradiction.
