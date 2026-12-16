(** Kolasiński, Lemma 9.16. Use 8.2(u)(c) and 8.2(s) at
    radius 2^6 s, with the comparison graph at radius 2^10 s. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  AdjointUP NormClassOneUP TangentConeUP EuclideanLebesgueDimensions MetricClosedBalls CoveringFamilyUP MetricSubsetBackground
  MeasureUP MeasureBasic MeasureAlmostUP MeasurePushforward MeasureDensity MeasureRestriction
  ContinuousRadonDensity SummableRealFunctionUP ExtendedPositivePower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement AllardLocalIntegralDensity AllardLocalWeightRegularity AllardMonotonicityDensity.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement MultilayerStatements.
From Menne2012 Require Import Lemma57Statement.
From MK2 Require Import Section8LemmaSetting Section8Lemma Section8HoleEstimate Section8GraphTangentAngle
  Section8FieldTiltMeasures HeightCylinderGeometry DecayExcess DecayOmittedMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayOmittedMassGeometry.
Variables (R : realType) (k l Nb Q : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (U : set (X n)) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (j : Hom (E k) (E n)) (i : Hom (E l) (E n)).
Variables (f : X k -> menne_multiple_point_space (X l) Q) (A0 : set (E k)) (v : E k -> E l).
Variables (s r Lambda delta gamma Gamma xi : R).
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation C := (menne_cylinder T (0:X n) r r%:E).
Local Notation B := (menne_3_15_bad_set mu variation (menne_local_tilt T V) C r gamma).
Local Notation A := (C `\` B).
Local Notation X0 := (@mk2_8_2_X R k l mu p A Q).
Local Notation rho := (((2:R)^+6)*s).
Local Notation thin := (menne_cylinder T (0:X n) rho (delta*rho)%:E).
Local Notation wide := (@mk2_closed_cylinder R n k T (0:X n) rho rho).
Local Notation comparison := (@mk2_closed_cylinder R n k T (0:X n) (8*rho) (8*rho)).
Local Notation Eclosed := (@metric_closed_ball R (X k) (0:X k) rho).
Local Notation Eopen := (@metric_open_ball R (X k) (0:X k) rho).
Local Notation projection := (fun z : X n => (p z : X k)).
Local Notation w := (fun x : E k => j x+i (v x)).
Local Notation Sigma := (w @` A0).
Local Notation tau := (fun z : X n => @mk2_plane_projection R n k (norm_tangent_cone (N n) Sigma (w (p z)))).
Local Notation tilt := (mk2_field_squared_tilt tau ambient comparison).
Local Notation psi := (fine (@mk2_9_8_normalised_excess R (8*rho) k tilt)).
Local Notation GammaM := (menne2012_gamma7 R k Q).
Local Notation Delta := (((2:R)^+9)^+k*Num.max 1 GammaM*Gamma).

Theorem mk2_9_16_holes_and_omitted_mass_from_comparison_graph (remainder : set (X n) -> \bar R) :
  (2 <= k)%N -> 0 < s -> (2:R)^+18*s < r -> delta <= 1 -> allard_local_varifold V ->
  variation U = 0%E -> comparison `<=` U ->
  @mk2_8_2_s_conclusion R k l Nb Q Lambda delta gamma r r%:E T p U V f ->
  @mk2_8_2_s_hypotheses R k l Q Lambda delta r T mu X0 f ->
  @mk2_8_2_u_conclusion R k l Gamma gamma r r%:E T p q U V ->
  (forall y, N k y <= 8*rho -> A0 y) -> norm_class_one (N k) (N l) A0 v ->
  (forall x y, A0 x -> A0 y -> N l (v x-v y) <= (Num.sqrt (8*k%:R))^-1*gamma*N k (x-y)) ->
  is_adjoint (@euclidean_inner_product R k) (@euclidean_inner_product R n) (hom_as_linear j) (hom_as_linear p) ->
  is_adjoint (@euclidean_inner_product R l) (@euclidean_inner_product R n) (hom_as_linear i) (hom_as_linear q) ->
  (tilt < +oo)%E -> psi <= xi ->
  is_measure remainder -> (forall D, (remainder D <= mu D)%E) -> remainder (A `&` (projection @^-1` X0)) = 0%E ->
  (Leb (Eopen `\` X0)+remainder (thin `&` (projection @^-1` Eopen)) <= (3*Delta*s^+k*xi^+2)%:E)%E.
Proof.
move=> dim s0 scale delta1 is_V stationary inside hole_est extra geometric in_base class_v lip adj_j adj_i
  tilt_finite psi_bound measure_remainder ordered vanishes.
have measure_mu := local_varifold_weight_is_measure is_V.
have measure_Leb := euclidean_lebesgue_is_measure R k.
have rho0 : 0 < rho by rewrite mulr_gt0 ?exprn_gt0 ?ltr0n.
have rho_bound : 0 < rho < r/2.
  rewrite rho0; by move: scale; rewrite !exprS; lra.
have s_range : 0 < rho <= r/2 by rewrite rho0; exact: ltW (andP rho_bound).2.
have r_bound : rho <= r.
  have hr := (andP rho_bound).2.
  lra.
have gamma0 : 0 <= GammaM.
  rewrite /menne2012_gamma7; apply: addr_ge0.
  - exact: addr_ge0 (ler0n R 3) (mulr_ge0 (ler0n R 2) (ler0n R Q)).
  apply: mulr_ge0; last exact: exprn_ge0 _ (ler0n R 5).
  exact: addr_ge0 (mulr_ge0 (ler0n R 12) (ler0n R Q)) (ler0n R 6).
have Gamma0 : 0 <= Gamma := le_trans ler01 geometric.1.
have [_ _ measure_bound] := geometric.2 rho A0 v j i rho_bound in_base class_v lip adj_j adj_i.
have variation_zero := allard_stationary_local_zero is_V stationary inside.
have dim1 : (1:R) < k%:R by rewrite ltr1n.
have dim0 : (0:R) < k%:R := lt_trans ltr01 dim1.
have exponent0 : (0:R) < (1-k%:R^-1)^-1.
  by rewrite invr_gt0 subr_gt0 invf_lt1.
rewrite variation_zero (extended_positive_power_zero exponent0) add0e in measure_bound.
have thin_wide : thin `<=` wide.
  move=> z [base normal]; split; first exact base.
  have smaller := ler_wpM2r (ltW rho0) delta1.
  rewrite mul1r in smaller.
  apply: le_trans _ smaller.
  by move: normal; rewrite lee_fin.
have thin_partition : thin `<=` A `|` B.
  move=> z [base normal]; case: (pselect (B z))=> Bz; first by right.
  left; split=> //; split; first exact: le_trans base r_bound.
  apply: le_trans normal _; rewrite lee_fin.
  by apply: le_trans (ler_wpM2r (ltW rho0) delta1) _; rewrite mul1r.
have [hole_bound _] := hole_est extra rho s_range.
have tilt0 : (0 <= tilt)%E.
  have measure_V := measure_pushforward_is_measure set_val is_V.1.
  apply: measure_nonnegative; apply: (@measure_pushforward_is_measure R GB (X n) pi).
  exact: (@measure_with_density_is_measure R GB _ measure_V _
    (@continuous_radon_density_nonnegative R GB _ measure_V (mk2_field_squared_tilt_weight tau) (fun z => sqr_ge0 _))).
have finite : tilt \is a fin_num by rewrite (ge0_fin_numE tilt0).
have scale8 : 8*rho = ((2:R)^+9)*s by ring.
have bound := @mk2_9_16_holes_and_omitted_mass_at_scale R (X n) (X k) projection k mu remainder Leb
  A B thin wide Eclosed X0 s GammaM Gamma (fine tilt) xi s0 gamma0 Gamma0 (fine_ge0 tilt0)
  (ltac:(by rewrite fineK // -scale8)) measure_mu measure_remainder measure_Leb ordered vanishes
  thin_wide thin_partition (ltac:(by rewrite EFinM fineK)) hole_bound.
apply: le_trans _ bound; apply: leeD.
- apply: (@measure_mono R (X k) Leb measure_Leb)=> x [inside_open not_good]; split=> //.
  exact: ltW inside_open.
- apply: (@measure_mono R (X n) remainder measure_remainder)=> z [thin_z inside_open]; split=> //.
  exact: ltW inside_open.
Qed.

Local Notation good := (A `&` (projection @^-1` X0)).
Local Notation omitted := (measure_restrict mu (~` good)).
Local Notation cut := (@mk2_closed_cylinder R n k T (0:X n) rho (delta*rho) `&`
  [set z : X n | N k (p z) < rho]).

Theorem mk2_9_16_canonical_omitted_mass :
  (2 <= k)%N -> 0 < s -> (2:R)^+18*s < r -> delta <= 1 -> allard_local_varifold V ->
  variation U = 0%E -> comparison `<=` U ->
  @mk2_8_2_s_conclusion R k l Nb Q Lambda delta gamma r r%:E T p U V f ->
  @mk2_8_2_s_hypotheses R k l Q Lambda delta r T mu X0 f ->
  @mk2_8_2_u_conclusion R k l Gamma gamma r r%:E T p q U V ->
  (forall y, N k y <= 8*rho -> A0 y) -> norm_class_one (N k) (N l) A0 v ->
  (forall x y, A0 x -> A0 y -> N l (v x-v y) <= (Num.sqrt (8*k%:R))^-1*gamma*N k (x-y)) ->
  is_adjoint (@euclidean_inner_product R k) (@euclidean_inner_product R n) (hom_as_linear j) (hom_as_linear p) ->
  is_adjoint (@euclidean_inner_product R l) (@euclidean_inner_product R n) (hom_as_linear i) (hom_as_linear q) ->
  (tilt < +oo)%E -> psi <= xi ->
  (Leb (Eopen `\` X0)+omitted cut <= (3*Delta*s^+k*xi^+2)%:E)%E.
Proof.
move=> dim s0 scale delta1 is_V stationary inside hole_est extra geometric in_base class_v lip adj_j adj_i
  tilt_finite psi_bound.
have measure_mu := local_varifold_weight_is_measure is_V.
have measure_omitted := measure_restrict_is_measure measure_mu (~` good).
have ordered D : (omitted D <= mu D)%E.
  by rewrite /measure_restrict; apply: (@measure_mono R (X n) mu measure_mu)=> z [_ inside_D].
have vanishes : omitted good=0%E.
  have empty : (~` good) `&` good=set0.
    by apply/seteqP; split=> z //; move=> [off on]; exact: off on.
  by rewrite /measure_restrict empty (measure_empty measure_mu).
have thin_cut : thin= @mk2_closed_cylinder R n k T (0:X n) rho (delta*rho).
  apply/seteqP; split=> z;
    rewrite /menne_cylinder /mk2_closed_cylinder /mkset lee_fin (linB (hom_eval_linear _)) hom_of_linearE; by [].
have base_cut : projection @^-1` Eopen=[set z : X n | N k (p z) < rho].
  apply/seteqP; split=> z.
  - change (is_true (mdist (0:X k) (p z:X k) < rho) -> is_true (N k (p z) < rho)).
    by rewrite inner_metric_distanceE sub0r inner_normN.
  change (is_true (N k (p z) < rho) -> is_true (mdist (0:X k) (p z:X k) < rho)).
  by rewrite inner_metric_distanceE sub0r inner_normN.
rewrite -thin_cut -base_cut.
exact: (@mk2_9_16_holes_and_omitted_mass_from_comparison_graph omitted dim s0 scale delta1 is_V stationary inside
  hole_est extra geometric in_base class_v lip adj_j adj_i tilt_finite psi_bound measure_omitted ordered vanishes).
Qed.

Lemma mk2_9_16_canonical_omitted_mass_compact_cut (K : set (X n)) :
  cut `<=` K ->
  measure_restrict (varifold_weight (@allard_local_base_cut R n k U V K)) (~` good) cut=omitted cut.
Proof.
move=> cut_K; rewrite /measure_restrict allard_local_base_cut_weight.
congr (mu _); apply/seteqP; split=> z.
- by move=> [inside _].
by move=> inside; split; last exact: cut_K z inside.2.
Qed.

End DecayOmittedMassGeometry.
