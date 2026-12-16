(** Kolasiński, Lemma 9.10 and Remark 9.11. Once the cylinder
    and centred estimates for 8.2 hold, use Menne's fibre map
    and extend its mean with the least Lipschitz bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom InnerMetric InnerNorm
  LipschitzUP MetricSubsetBackground MetricClosedBalls MeasureUP MeasureBasic MeasureSupport
  MetricDensities PartialFunctionUP ExtendedPositivePower EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  EuclideanBallVolume TopologicalBorel.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalIntegralDensity AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Lemma57Statement Lemma57Gamma Approximation315Function MultiplePointAverage
  UniversalMeasurability.
From MK2 Require Import Section8LemmaSetting Section8LipschitzBound Section8HoleEstimate Section8GradientL2 Section8Lemma
  DecayOriginFibre DecayBarycentreExtension DecaySetupScalars.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayLipschitzApproximation.
Variables (R : realType) (k l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation n := (k+l)%N.
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation B := (@metric_closed_ball R (X n)).
Local Notation QQ := (menne_multiple_point_space (X l) Q).
Variables (Lambda M delta : R).

Theorem mk2_9_10_approximation_from_8_2 :
  (0 < Q)%N -> 0 < Lambda -> 1 <= M -> 0 < delta < 1/2 ->
  exists (Nb : nat) (Gamma : R -> R) (epsilon : R), (0 < Nb)%N /\ 0 < epsilon <= 1 /\
  forall (gamma r : R) (h : \bar R) (T : projection_grassmann R n k)
      (p : Hom (E n) (E k)) (q : Hom (E n) (E l)) (U : set (X n)) (V : set (Loc U) -> \bar R),
    0 < gamma <= epsilon -> mk2_8_2_data Q M delta r h T p q V ->
    mk2_8_2_centred gamma r T V -> mk2_8_2_height T V ->
    let C := menne_cylinder T 0 r h in
    let mu := local_varifold_weight V in
    let bad := menne_3_15_bad_set mu (@allard_local_total_first_variation R n k U V)
      (menne_local_tilt T V) C r gamma in
    let A := C `\` bad in
    let X0 := mk2_8_2_X mu p A Q in
    partial_function_graph (metric_density k mu) (0:X n) (Q%:R)%:E ->
    (forall z, A z -> measure_support mu z -> N l (q z) <= (1/4)*N n z) ->
    exists (f : E k -> QQ) (g : E k -> E l),
      f = @menne_3_15_f R k l mu p q A Q /\
      mk2_8_2_f_requirement mu p q A f /\ mk2_8_2_g_requirement X0 f g /\
      X0 0 /\ f 0 = menne_repeated_point Q (0:X l) /\ g 0 = 0 /\
      is_metric_lipschitz_bound X0 f Lambda /\
      is_metric_lipschitz_bound setT (g : X k -> X l) ((Num.sqrt (Q%:R : R))^-1 * Lambda) /\
      mk2_8_2_s_conclusion Nb Lambda delta gamma r h T p V f /\
      (forall g', mk2_8_2_g_requirement X0 f g' ->
        mk2_8_2_t_conclusion (Gamma gamma) Lambda delta gamma r h T p V f g').
Proof.
move=> Q0 Lambda0 M1 delta_range.
have [Nb [Gamma_t [Gamma_u [Nb0 lemma_8_2]]]] := @mk2_8_2 R k l.
have [eps [eps_range bounds]] := lemma_8_2 Q Lambda M delta Q0 Lambda0 M1 delta_range.
have [eps_lip [lip_range lip_f]] := @mk2_8_2_lipschitz_of R k l (@menne2012_5_7 R)
  Q Lambda M delta Q0 Lambda0 M1 delta_range.
have [e0 e1] := andP eps_range.
have [el0 el1] := andP lip_range.
pose epsilon := Num.min eps eps_lip.
have small : 0 < epsilon <= 1 by rewrite /epsilon lt_min e0 el0 ge_min e1.
exists Nb, (Gamma_t Q Lambda), epsilon; split=> //; split=> //.
move=> gamma r h T p q U V /andP[gamma0 gamma_epsilon] data centred height_domain
  C mu bad A X0 density height.
have gamma_eps : 0 < gamma <= eps.
  have eps_bound : epsilon <= eps by rewrite /epsilon ge_min lexx.
  by rewrite gamma0 (le_trans gamma_epsilon eps_bound).
have gamma_lip : 0 < gamma <= eps_lip.
  have eps_bound : epsilon <= eps_lip by rewrite /epsilon ge_min lexx orbT.
  by rewrite gamma0 (le_trans gamma_epsilon eps_bound).
have [[_ _ r0 h0 _] projection [_ _ _ integral_V _] _ _] := data.
have menne_projections := mk2_8_2_projections_menne projection.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have sub_A : A `<=` C by move=> z [].
have X0_eq : X0 = menne2012_X1 mu p A r Q :=
  @mk2_8_2_X_menne R k l mu T p q r h A Q projection sub_A Q0.
pose f := @menne_3_15_f R k l mu p q A Q.
have requirement := @menne_3_15_f_requirement R k l mu p q A Q T menne_projections r.
have f_requirement : mk2_8_2_f_requirement mu p q A f.
  by move=> y z; rewrite -/X0 X0_eq; exact: requirement.
have lip : is_metric_lipschitz_bound X0 f Lambda.
  by split; [exact: ltW Lambda0 | exact: (lip_f gamma r h T p q U V f gamma_lip data f_requirement)].
have origin_A : A (0:X n).
  split.
  - have T0 : (set_val T : Hom (E n) (E n)) 0 = 0 by rewrite -hom_as_linearE linear0.
    by rewrite /C /menne_cylinder /mkset /= subrr T0 subrr !inner_norm0 (ltW r0) (ltW h0).
  have [small_var small_tilt _] := centred.
  have smaller : ((4:R)^+k.+1)^-1 * gamma <= gamma.
    rewrite -[leRHS]mul1r.
    apply: (@ler_wpM2r R _ (ltW gamma0)).
    have power0 : 0 < (4:R)^+k.+1 := exprn_gt0 k.+1 (ltr0n R 4).
    rewrite invf_le1 // -natrX ler1n.
    by rewrite expn_gt0.
  have smaller_E : ((((4:R)^+k.+1)^-1 * gamma)%:E <= gamma%:E)%E by rewrite lee_fin.
  have radius rho : 0 < rho < 2*r -> 0 < rho < 4*r.
    move=> /andP[rho0 rho2]; apply/andP; split=> //; apply: lt_le_trans rho2 _.
    have two_four : (2:R) <= 4 by rewrite ler_nat.
    exact: (@ler_wpM2r R r (ltW r0) _ _ two_four).
  move=> [_ [_ [[rho [range violated]] | [rho [range violated]]]]].
  - have eps_var := lee_wpmul2r (extended_positive_power_nonnegative (mu (B 0 rho)) (1-k%:R^-1)) smaller_E.
    by move: (lt_le_trans (small_var rho (radius _ range)) eps_var); rewrite ltNge (ltW violated).
  have eps_tilt := lee_wpmul2r (measure_nonnegative measure_mu (B 0 rho)) smaller_E.
  by move: (lt_le_trans (small_tilt rho (radius _ range)) eps_tilt); rewrite ltNge (ltW violated).
have height_lt1 : (1/4:R) < 1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have [origin_X1 origin_f] := @mk2_9_10_origin_fibre R k l Q mu A r (1/4) T p q f
  measure_mu menne_projections r0 height_lt1 origin_A density height requirement.
have origin_X : X0 0 by rewrite X0_eq.
have [g [origin_g [agrees [sharp [_ preserves]]]]] :=
  @mk2_9_11_barycentre_extension_exact R k l Q X0 f Lambda Q0 origin_X origin_f lip.
have g_requirement : mk2_8_2_g_requirement X0 f (g : E k -> E l).
  split; first exact: agrees.
  move=> b b0 mean_bound.
  have lip_mean : is_metric_lipschitz_bound X0 (fun x => menne_multiple_point_average (f x)) b.
    by split=> // x y Xx Xy; rewrite !inner_metric_distanceE; exact: mean_bound.
  by move=> x y; move: ((preserves b lip_mean).2 x y I I); rewrite !inner_metric_distanceE.
have estimates g' require_g := bounds gamma r h T p q U V f g' gamma_eps data centred
  height_domain f_requirement require_g.
have [_ [_ _ hole _ _]] := estimates _ g_requirement.
have gradient g' (require_g : mk2_8_2_g_requirement X0 f g') :
    mk2_8_2_t_conclusion (Gamma_t Q Lambda gamma) Lambda delta gamma r h T p V f g'.
  by have [_ [_ _ _ result _]] := estimates g' require_g; exact: result.
by exists f, g; repeat split=> //.
Qed.

(** Hor 9.10 also retains the Menne approximation on U0. The
    restriction keeps the good and bad sets in the cylinder and
    the fibre values. In particular its measurable base is X. *)
Theorem mk2_9_10_menne_approximation_on_U0 :
  (0 < n)%N -> (0 < Q)%N -> 0 < Lambda -> 1 <= M -> 0 < delta <= 1 ->
  exists epsilon : R, 0 < epsilon <= 1 /\
  forall (gamma r : R) (h : \bar R) (T : projection_grassmann R n k)
      (p : Hom (E n) (E k)) (q : Hom (E n) (E l)) (U : set (X n)) (V : set (Loc U) -> \bar R),
    0 < gamma <= epsilon -> mk2_8_2_data Q M delta r h T p q V ->
    let C := menne_cylinder T 0 r h in
    let mu := local_varifold_weight V in
    let B0 := menne_3_15_bad_set mu (@allard_local_total_first_variation R n k U V)
      (menne_local_tilt T V) C r gamma in
    let A := C `\` B0 in
    let X0 := mk2_8_2_X mu p A Q in
    let U0 := mk2_8_2_U0 T r h in
    let V0 := @allard_local_open_restrict R n k U U0 V in
    let f := @menne_3_15_f R k l mu p q A Q in
    @menne2012_5_7_hypotheses R n Q k l M delta delta delta delta epsilon r h T p q V0 gamma /\
    @menne2012_5_7_conclusion R Q k l Lambda delta r h T p q V0 gamma f /\
    measure_measurable (@euclidean_lebesgue_measure R k) X0.
Proof.
move=> n0 Q0 Lambda0 M1 delta_range.
have [eps eps1 eps_choice] := @mk2_8_2_epsilon_choice R k l Q Lambda M delta (@menne2012_5_7 R)
  n0 Q0 Lambda0 M1 delta_range.
exists eps; split; first by rewrite eps_choice.1 eps1.
move=> gamma r h T p q U V gamma_range data C mu B0 A X0 U0 V0 f.
have menne_data := @mk2_8_2_restricted_hypotheses R k l Q M delta eps gamma r h T p q U V data gamma_range.
have [_ frame _ _ _] := data.
have menne_frame := mk2_8_2_projections_menne frame.
have sub_A : A `<=` C by move=> z [].
have X0_eq : X0 = menne2012_X1 mu p A r Q :=
  @mk2_8_2_X_menne R k l mu T p q r h A Q frame sub_A Q0.
have requirement : mk2_8_2_f_requirement mu p q A f.
  have canonical := @menne_3_15_f_requirement R k l mu p q A Q T menne_frame r.
  by move=> x z; rewrite -/X0 X0_eq; exact: canonical.
have [menne_result bad_eq base_eq _ _] := @mk2_8_2_menne_conclusion R k l Q Lambda M delta eps Q0 eps_choice
  gamma r h T p q U V f data gamma_range requirement.
split; first exact: menne_data.
split; first exact: menne_result.
have [meas _ _] := menne_result.1.
rewrite /menne_universally_measurable bad_eq base_eq in meas.
apply: (meas (@euclidean_lebesgue_measure R k) (@euclidean_lebesgue_is_measure R k))=> S closed_S.
exact: (euclidean_borel_measurable (closed_borel_set closed_S)).
Qed.

(** The last estimate of the proof of 9.10. Apply 8.2(s) at
    the chosen radius and the squared tilt estimate on the
    cylinder at six times that radius. *)
Theorem mk2_9_10_hole_bound_from_tilt (Nb : nat) (gamma r epsilon : R) (h : \bar R)
    (T : projection_grassmann R n k) (p : Hom (E n) (E k))
    (U : set (X n)) (V : set (Loc U) -> \bar R) (f : E k -> QQ) :
  is_measure (local_varifold_weight V) -> 0 < gamma -> 0 < r -> 0 < epsilon ->
  mk2_8_2_s_conclusion Nb Lambda delta gamma r h T p V f ->
  let mu := local_varifold_weight V in
  let C := menne_cylinder T 0 r h in
  let bad := menne_3_15_bad_set mu (@allard_local_total_first_variation R n k U V)
    (menne_local_tilt T V) C r gamma in
  let X0 := mk2_8_2_X mu p (C `\` bad) Q in
  mk2_8_2_s_hypotheses Lambda delta r T mu X0 f ->
  let Delta2 := @mk2_9_2_bad_set_measure_constant R k (menne2012_gamma7 R k Q) Nb%:R in
  Delta2*epsilon <= gamma^+2 ->
  forall rho, 0 < rho <= r/8 ->
    (mk2_8_2_Xi T V (2*rho) <= (epsilon^+2*(6*rho)^+k)%:E)%E ->
    (@euclidean_lebesgue_measure R k (metric_closed_ball (0%R:X k) rho `\` X0)
       <= ((6:R)^+k * epsilon * rho^+k)%:E)%E.
Proof.
move=> measure_mu gamma0 r0 epsilon0 hole mu C bad X0 extra Delta2 small rho /andP[rho0 rho_r] tilt_bound.
have rho_half : 0 < rho <= r/2.
  rewrite rho0; apply: le_trans rho_r _.
  have inv_bound : (8:R)^-1 <= (2:R)^-1 by lra.
  exact: (@ler_wpM2l R r (ltW r0) _ _ inv_bound).
have [le_mass le_tilt] := hole extra rho rho_half.
have hole_only := le_trans le_mass le_tilt.
apply: le_trans (le_trans _ hole_only) _.
  by rewrite -{1}(adde0 (@euclidean_lebesgue_measure R k _)); apply: leeD (lexx _) (measure_nonnegative measure_mu _).
have delta2_nonneg : 0 <= Delta2.
  by rewrite /Delta2 /mk2_9_2_bad_set_measure_constant /menne2012_gamma7
    !mulr_ge0 ?addr_ge0 ?exprn_ge0 ?ler0n.
have gamma2_0 : 0 < gamma^+2 := exprn_gt0 2 gamma0.
have coeff_eq : 4*k%:R*Nb%:R/gamma^+2*menne2012_gamma7 R k Q = Delta2/gamma^+2.
  by rewrite /Delta2 /mk2_9_2_bad_set_measure_constant; ring.
have ratio_le : Delta2*epsilon/gamma^+2 <= 1 by rewrite ler_pdivrMr // mul1r.
have ratio_eq : (Delta2/gamma^+2)*epsilon^+2 = (Delta2*epsilon/gamma^+2)*epsilon.
  by rewrite expr2; ring.
have ratio_bound : (Delta2/gamma^+2)*epsilon^+2 <= epsilon.
  rewrite ratio_eq -[leRHS]mul1r.
  exact: (@ler_wpM2r R epsilon (ltW epsilon0) _ _ ratio_le).
rewrite coeff_eq.
have coeff_nonneg : (0 <= (Delta2/gamma^+2)%:E)%E.
  rewrite lee_fin; exact: divr_ge0 delta2_nonneg (ltW gamma2_0).
apply: le_trans (lee_wpmul2l coeff_nonneg tilt_bound) _.
rewrite -EFinM lee_fin mulrA.
have final_scale : epsilon*(6*rho)^+k = (6:R)^+k*epsilon*rho^+k.
  by rewrite exprMn; ring.
rewrite -final_scale.
exact: (@ler_wpM2r R _ (exprn_ge0 _ (mulr_ge0 (ler0n R 6) (ltW rho0))) _ _ ratio_bound).
Qed.

Theorem mk2_9_10_thin_mass_hole_hypotheses (T : projection_grassmann R n k)
    (mu : set (X n) -> \bar R) (r : R) (X0 : set (X k)) (f : E k -> QQ) :
  X0 0 -> f 0 = menne_repeated_point Q (0:X l) -> Lambda <= delta/2 ->
  (forall s, 0 < s <= r/2 ->
    ((Q%:R*euclidean_unit_ball_volume R k*s^+k)%:E <= mu (menne_cylinder T (0%R:X n) s (delta*s)%:E))%E) ->
  mk2_8_2_s_hypotheses Lambda delta r T mu X0 f.
Proof.
move=> origin values small lower.
split=> // s /[dup] range /andP[s0 _].
apply: le_trans _ (lower s range); rewrite lee_fin.
apply: (@ler_wpM2r R _ (exprn_ge0 k (ltW s0))).
apply: (@ler_wpM2r R _ (ltW (euclidean_unit_ball_volumeE R k).2)).
lra.
Qed.

End DecayLipschitzApproximation.
