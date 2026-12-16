(** Kolasiński, Lemma 9.10. Apply the centred Lipschitz
    approximation to the restriction to the open ball of
    radius 4r. Its constants depend on the dimension, sheet
    count and tolerances fixed before the choice of varifold. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom InnerMetric InnerNorm
  LipschitzUP MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureUP MeasureSupport MetricDensities
  PartialFunctionUP EuclideanLebesgueDimensions EuclideanBallVolume RealPower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalIntegralDensity AllardLocalVarifoldOpenRestriction AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Lemma57Statement Lemma57Gamma Approximation315Function.
From MK2 Require Import Section8LemmaSetting Section8HoleEstimate Section8GradientL2 Section8Lemma
  Section8TiltMeasures DecaySetupScalars DecayApproximationSetup DecayApproximationAssembly.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayStationaryApproximation.
Variables (R : realType) (k l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation n := (k+l)%N.
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Loc U := (@metric_subset R GB (pi @^-1` U)).
Local Notation QQ := (menne_multiple_point_space (X l) Q).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation omega := (@euclidean_unit_ball_volume R k).
Local Notation M := ((2*Q%:R*(4:R)^+k)%R).
Local Notation B t := (@metric_closed_ball R (X n) (0%R:X n) t).
Local Notation O t := (@metric_open_ball R (X n) (0%R:X n) t).
Local Notation Delta3 := (@mk2_9_2_small_scale_tilt_constant R k).
Variables (Lambda delta : R).

(** The smallness choices in 9.2 that are used for the centred
    tilt estimate and for the thin-cylinder mass in 9.10. *)
Lemma mk2_9_10_setup_error_bounds (gamma Delta1 Delta2 epsilon : R) :
  (0 < k)%N -> 0 < gamma <= 1 -> 0 < Delta1 -> 0 < Delta2 -> 0 < epsilon ->
  epsilon <= @mk2_9_2_maximum_error R k gamma Lambda Delta1 Delta2 Delta3 ->
  [ /\ Delta2*epsilon <= gamma^+2, Delta3*epsilon <= ((4:R)^+k.+1)^-1*gamma &
    epsilon/4 <= ((2:R)^+4)^-1 ].
Proof.
move=> k0 /andP[gamma0 gamma1] D10 D20 epsilon0 upper.
have [bad_count _ _ gamma_delta] := @mk2_9_2_maximum_error_bounds R k gamma Lambda Delta1 Delta2 Delta3 epsilon
  k0 D10 D20 upper.
have /andP[_ /andP[_ /andP[_ /andP[threshold _]]]] :
    (epsilon <= gamma^+2/Delta2) && ((epsilon <= Lambda/Delta1) &&
    ((epsilon <= gamma/(Num.sqrt (8*k%:R)*Delta1)) &&
    ((epsilon <= (((4:R)^+k.+1*Delta3)^-1*gamma)) && (epsilon <= ((2:R)^+4)^-1*gamma)))).
  by move: upper; rewrite /mk2_9_2_maximum_error !le_min.
have power0 : 0 < real_power (2:R) (k%:R/2).
  exact: (@real_power_strictly_positive R 2 (k%:R/2) (ltac:(by rewrite ltr0n))).
have Delta30 : 0 < Delta3 by rewrite /mk2_9_2_small_scale_tilt_constant lt_max power0 orbT.
have power40 : 0 < (4:R)^+k.+1 by rewrite exprn_gt0 ?ltr0n.
split; first exact: bad_count.
- have cmp := @ler_wpM2l R Delta3 (ltW Delta30) _ _ threshold.
  rewrite invfM in cmp.
  have arrange : Delta3*(((4:R)^+k.+1)^-1*Delta3^-1*gamma) = ((4:R)^+k.+1)^-1*gamma.
    by rewrite [(((4:R)^+k.+1)^-1*Delta3^-1)]mulrC !mulrA mulfV ?gt_eqF // mul1r.
  by rewrite arrange in cmp.
have delta0 : 0 <= ((2:R)^+4)^-1 by rewrite invr_ge0 exprn_ge0 ?ler0n.
have small := le_trans gamma_delta (ler_wpM2l delta0 gamma1).
rewrite mulr1 in small.
have epsilon_div : epsilon/4 <= epsilon.
  rewrite ler_pdivrMr ?ltr0n //; lra.
exact: le_trans epsilon_div small.
Qed.

Theorem mk2_9_10_stationary_approximation :
  (2 <= k)%N -> (0 < l)%N -> (0 < Q)%N -> 0 < Lambda ->
  0 < delta < 1/2 -> Lambda <= delta/2 ->
  exists (Nb : nat) (Gamma : R -> R) (eta_Menne eta : R),
    (0 < Nb)%N /\ 0 < eta <= 1 /\
  forall (gamma r epsilon : R) (T : projection_grassmann R n k)
      (p : Hom (E n) (E k)) (q : Hom (E n) (E l)) (U : set (X n)) (V : set (Loc U) -> \bar R),
    0 < gamma <= eta -> 0 < r -> 0 < epsilon -> epsilon/4 <= delta ->
    @mk2_9_2_bad_set_measure_constant R k (menne2012_gamma7 R k Q) Nb%:R*epsilon <= gamma^+2 ->
    Delta3*epsilon <= ((4:R)^+k.+1)^-1*gamma ->
    mk2_8_2_projections T p q -> B (4*r) `<=` U -> is_local_integral_varifold V ->
    @allard_local_total_first_variation R n k U V U = 0%E ->
    let mu := local_varifold_weight V in
    let tilt := mk2_squared_tilt T (allard_local_to_ambient V) in
    let C := menne_cylinder T (0%R:X n) r r%:E in
    partial_function_graph (metric_density k mu) (0:X n) (Q%:R)%:E ->
    (forall rho, 0 < rho <= 4*r -> (mu (B rho) <= ((Q%:R+1/2)*omega*rho^+k)%:E)%E) ->
    (mu C <= ((Q%:R+1-delta)*omega*r^+k)%:E)%E ->
    (forall z, B (4*r) z -> measure_support mu z ->
      N l (q z) <= (Num.min epsilon (1-2*delta)/4)*N n z) ->
    (tilt (B (4*r)) <= ((epsilon^+2/(8*k%:R))*omega*(2*r)^+k)%:E)%E ->
    (forall rho, 0 < rho <= 4*r -> (tilt (B rho) <= ((((2:R)^+k*2)^-1*epsilon^+2)*rho^+k)%:E)%E) ->
    let U' := O (4*r) in
    let W := @allard_local_open_restrict R n k U U' V in
    let nu := local_varifold_weight W in
    let bad := menne_3_15_bad_set nu (@allard_local_total_first_variation R n k U' W)
      (menne_local_tilt T W) C r gamma in
    let A := C `\` bad in
    let X0 := mk2_8_2_X nu p A Q in
    let V0 := @allard_local_open_restrict R n k U (mk2_8_2_U0 T r r%:E) V in
    mk2_8_2_data Q M delta r r%:E T p q W /\ mk2_8_2_centred gamma r T W /\ mk2_8_2_height T W /\
    exists (f : E k -> QQ) (g : E k -> E l),
      f = @menne_3_15_f R k l nu p q A Q /\
      mk2_8_2_f_requirement nu p q A f /\ mk2_8_2_g_requirement X0 f g /\
      X0 0 /\ f 0 = menne_repeated_point Q (0:X l) /\ g 0 = 0 /\
      is_metric_lipschitz_bound X0 f Lambda /\
      is_metric_lipschitz_bound setT (g : X k -> X l) ((Num.sqrt (Q%:R : R))^-1*Lambda) /\
      @menne2012_5_7_hypotheses R n Q k l M delta delta delta delta eta_Menne r r%:E T p q V0 gamma /\
      @menne2012_5_7_conclusion R Q k l Lambda delta r r%:E T p q V0 gamma f /\
      measure_measurable Leb X0 /\
      mk2_8_2_s_hypotheses Lambda delta r T nu X0 f /\
      mk2_8_2_s_conclusion Nb Lambda delta gamma r r%:E T p W f /\
      (forall g', mk2_8_2_g_requirement X0 f g' ->
        mk2_8_2_t_conclusion (Gamma gamma) Lambda delta gamma r r%:E T p W f g') /\
      forall rho, 0 < rho <= r/8 ->
        (Leb (metric_closed_ball (0%R:X k) rho `\` X0) <= ((6:R)^+k*epsilon*rho^+k)%:E)%E.
Proof.
move=> dim codim Q0 Lambda0 delta_range Lambda_small.
have k0 : (0 < k)%N := leq_trans (ltn0Sn 1) dim.
have n0 : (0 < n)%N := leq_trans k0 (leq_addr l k).
have Q1 : (1:R) <= Q%:R by rewrite ler1n.
have power1 : (1:R) <= (4:R)^+k by rewrite -natrX ler1n expn_gt0.
have M1 : 1 <= M.
  have first := ler_wpM2l (ler0n R 2) Q1.
  have second := ler_wpM2l (ler0n R 2) power1.
  rewrite mulr1 in first second.
  have one_le_two : (1:R) <= 2 by rewrite ler1n.
  apply: le_trans one_le_two (le_trans second _).
  exact (@ler_wpM2r R ((4:R)^+k) (exprn_ge0 k (ler0n R 4)) _ _ first).
have [Nb [Gamma [eta_Menne [eta [Nb0 [eta_range approximation]]]]]] :=
  @mk2_9_10_approximation_with_holes R k l Q Lambda M delta n0 Q0 Lambda0 M1 delta_range Lambda_small.
exists Nb, Gamma, eta_Menne, eta; split=> //; split=> //.
move=> gamma r epsilon T p q U V /[dup] gamma_range /andP[gamma0 _] r0 epsilon0 epsilon_delta
  epsilon_Nb epsilon_Delta3 frame enclosed integral_V stationary_V mu tilt C density_V upper_ball
  upper_cylinder height_V outer_tilt inner_tilt U' W nu bad A X0 V0.
have [data [centred [height [density_W [height_W thin]]]]] :=
  @mk2_9_10_restricted_approximation_setup R k l Q r delta gamma epsilon T p q U V
    dim codim Q0 r0 delta_range gamma0 epsilon0 epsilon_delta epsilon_Delta3 frame enclosed integral_V
    stationary_V density_V upper_ball upper_cylinder height_V outer_tilt inner_tilt.
split=> //; split=> //; split=> //.
have Xi_bound rho : 0 < rho <= r/8 -> (mk2_8_2_Xi T W (2*rho) <= (epsilon^+2*(6*rho)^+k)%:E)%E.
  move=> rho_range; exact: (@mk2_9_10_restricted_Xi_bound R k l r epsilon T U V rho
    dim r0 epsilon0 rho_range enclosed integral_V stationary_V inner_tilt).
pose U0 := mk2_8_2_U0 T r r%:E.
have U0_U' : U0 `<=` U' by have [_ _ [_ incl _ _ _] _ _] := data.
have restrict_eq : @allard_local_open_restrict R n k U' U0 W = V0.
  apply: funext=> B0.
  change (allard_local_to_ambient W (set_val @` B0) = allard_local_to_ambient V (set_val @` B0)).
  rewrite /W allard_local_open_restrict_ambient setIidl //.
  by move=> z [w _ <-]; exact: U0_U' _ (set_valP w).
rewrite -restrict_eq.
exact: (approximation gamma r epsilon T p q U' W gamma_range epsilon0 data centred height
  epsilon_Nb Xi_bound density_W (fun z _ hz => height_W z hz) thin).
Qed.

End DecayStationaryApproximation.
