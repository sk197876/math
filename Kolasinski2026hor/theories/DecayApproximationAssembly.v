(** Kolasiński, Lemma 9.10. Assemble the common fibre map,
    the centred Lipschitz extension, the Menne approximation on
    U0, and the hole estimate on the smaller balls. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom InnerMetric InnerNorm
  LipschitzUP MetricSubsetBackground MetricClosedBalls MeasureUP MeasureBasic MeasureSupport
  MetricDensities PartialFunctionUP EuclideanLebesgueDimensions EuclideanBallVolume.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalIntegralDensity AllardLocalVarifoldOpenRestriction AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Lemma57Statement Lemma57Gamma Approximation315Function.
From MK2 Require Import Section8LemmaSetting Section8HoleEstimate Section8GradientL2 Section8Lemma
  DecayLipschitzApproximation DecaySetupScalars.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayApproximationAssembly.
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
Variables (Lambda M delta : R).

Theorem mk2_9_10_approximation_with_holes :
  (0 < n)%N -> (0 < Q)%N -> 0 < Lambda -> 1 <= M ->
  0 < delta < 1/2 -> Lambda <= delta/2 ->
  exists (Nb : nat) (Gamma : R -> R) (eta_Menne eta : R),
    (0 < Nb)%N /\ 0 < eta <= 1 /\
  forall (gamma r epsilon : R) (T : projection_grassmann R n k)
      (p : Hom (E n) (E k)) (q : Hom (E n) (E l)) (U : set (X n)) (V : set (Loc U) -> \bar R),
    0 < gamma <= eta -> 0 < epsilon -> mk2_8_2_data Q M delta r r%:E T p q V ->
    mk2_8_2_centred gamma r T V -> mk2_8_2_height T V ->
    @mk2_9_2_bad_set_measure_constant R k (menne2012_gamma7 R k Q) Nb%:R*epsilon <= gamma^+2 ->
    (forall rho, 0 < rho <= r/8 -> (mk2_8_2_Xi T V (2*rho) <= (epsilon^+2*(6*rho)^+k)%:E)%E) ->
    let C := menne_cylinder T (0%R:X n) r r%:E in
    let mu := local_varifold_weight V in
    let bad := menne_3_15_bad_set mu (@allard_local_total_first_variation R n k U V)
      (menne_local_tilt T V) C r gamma in
    let A := C `\` bad in
    let X0 := mk2_8_2_X mu p A Q in
    let V0 := @allard_local_open_restrict R n k U (mk2_8_2_U0 T r r%:E) V in
    partial_function_graph (metric_density k mu) (0:X n) (Q%:R)%:E ->
    (forall z, A z -> measure_support mu z -> N l (q z) <= (1/4)*N n z) ->
    (forall s, 0 < s <= r/2 ->
      ((Q%:R*omega*s^+k)%:E <= mu (menne_cylinder T (0%R:X n) s (delta*s)%:E))%E) ->
    exists (f : E k -> QQ) (g : E k -> E l),
      f = @menne_3_15_f R k l mu p q A Q /\
      mk2_8_2_f_requirement mu p q A f /\ mk2_8_2_g_requirement X0 f g /\
      X0 0 /\ f 0 = menne_repeated_point Q (0:X l) /\ g 0 = 0 /\
      is_metric_lipschitz_bound X0 f Lambda /\
      is_metric_lipschitz_bound setT (g : X k -> X l) ((Num.sqrt (Q%:R : R))^-1*Lambda) /\
      @menne2012_5_7_hypotheses R n Q k l M delta delta delta delta eta_Menne r r%:E T p q V0 gamma /\
      @menne2012_5_7_conclusion R Q k l Lambda delta r r%:E T p q V0 gamma f /\
      measure_measurable Leb X0 /\
      mk2_8_2_s_hypotheses Lambda delta r T mu X0 f /\
      mk2_8_2_s_conclusion Nb Lambda delta gamma r r%:E T p V f /\
      (forall g', mk2_8_2_g_requirement X0 f g' ->
        mk2_8_2_t_conclusion (Gamma gamma) Lambda delta gamma r r%:E T p V f g') /\
      forall rho, 0 < rho <= r/8 ->
        (Leb (metric_closed_ball (0%R:X k) rho `\` X0) <= ((6:R)^+k*epsilon*rho^+k)%:E)%E.
Proof.
move=> n0 Q0 Lambda0 M1 /[dup] delta_range /andP[d0 d_half] Lambda_small.
have delta1 : 0 < delta <= 1.
  rewrite d0; apply: le_trans (ltW d_half) _.
  by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
have [Nb [Gamma [eta1 [Nb0 [eta1_range approx]]]]] :=
  @mk2_9_10_approximation_from_8_2 R k l Q Lambda M delta Q0 Lambda0 M1 delta_range.
have [eta_M [eta_M_range menne]] :=
  @mk2_9_10_menne_approximation_on_U0 R k l Q Lambda M delta n0 Q0 Lambda0 M1 delta1.
pose eta := Num.min eta1 eta_M.
have eta_range : 0 < eta <= 1.
  by rewrite /eta lt_min (andP eta1_range).1 (andP eta_M_range).1 ge_min (andP eta1_range).2.
exists Nb, Gamma, eta_M, eta; split=> //; split=> //.
move=> gamma r epsilon T p q U V /andP[gamma0 gamma_eta] epsilon0 data centred height small_counts Xi_bound
  C mu bad A X0 V0 density height_quarter lower_mass.
have gamma_eta1 : 0 < gamma <= eta1.
  have smaller : eta <= eta1 by rewrite /eta ge_min lexx.
  by rewrite gamma0 (le_trans gamma_eta smaller).
have gamma_eta_M : 0 < gamma <= eta_M.
  have smaller : eta <= eta_M by rewrite /eta ge_min lexx orbT.
  by rewrite gamma0 (le_trans gamma_eta smaller).
have [f [g [canonical [f_req [g_req [origin [f0 [g0 [lip_f [lip_g [hole gradient]]]]]]]]]]] :=
  approx gamma r r%:E T p q U V gamma_eta1 data centred height density height_quarter.
have [menne_data [menne_result X0_measured]] := menne gamma r r%:E T p q U V gamma_eta_M data.
rewrite -canonical in menne_result.
have extra := @mk2_9_10_thin_mass_hole_hypotheses R k l Q Lambda delta T mu r X0 f
  origin f0 Lambda_small lower_mass.
have [[_ _ r0 _ _] _ [_ _ _ integral_V _] _ _] := data.
have rate rho rho_range := @mk2_9_10_hole_bound_from_tilt R k l Q Lambda delta Nb gamma r epsilon r%:E T p U V f
  (local_varifold_weight_is_measure integral_V.1) gamma0 r0 epsilon0 hole extra small_counts rho rho_range
  (Xi_bound rho rho_range).
by exists f, g; repeat split=> //.
Qed.

End DecayApproximationAssembly.
