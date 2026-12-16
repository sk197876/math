(** Kolasiński, Lemmas 9.16 and 9.19.
    Transport the hole and omitted-mass estimate to the finite
    ambient representation used by the first-variation calculation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanLebesgueDimensions MeasureUP MeasureBasic
  MeasureRestriction.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalVarifoldOpenRestriction AllardLocalFirstVariation AllardFirstVariationFunctional AllardRectifiableVarifolds.
From Menne2010 Require Import ApproximationStatement.
From Menne2012 Require Import Approximation315Function.
From MK2 Require Import Section8LemmaSetting Section8HoleRegions HeightCylinderGeometry DecayDefectLocalCut.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayDefectTransportInputs.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Variable U : set (X n).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (A : set (X n)) (r s delta : R).
Local Notation rho := (64*s).
Local Notation O t := (@metric_open_ball R (X n) (0:X n) t).
Local Notation K := (@metric_closed_ball R (X n) (0:X n) (4*r)).
Local Notation C t d := (@mk2_closed_cylinder R n k T (0:X n) t (d*t)).
Local Notation W := (@allard_local_open_restrict R n k U (O (4*r)) V).
Local Notation Wa := (@allard_local_to_ambient R n k (O (4*r)) W).
Local Notation mu := (local_varifold_weight V).
Local Notation nu := (varifold_weight Wa).
Local Notation X0 m := (mk2_8_2_X m p A Q).
Local Notation f m := (@menne_3_15_f R k l m p q A Q).
Local Notation good m := (A `&` (fun z : X n => (p z : X k)) @^-1` (X0 m)).
Local Notation cut := (C rho delta `&` [set z : X n | N k (p z) < rho]).
Local Notation B := (@metric_open_ball R (X k) (0:X k) rho).
Local Notation omitted m := (measure_restrict m (~` good m) cut).

Theorem mk2_9_19_transport_omitted_mass (e : \bar R) :
  open U -> is_local_integral_varifold V -> K `<=` U ->
  @allard_local_total_first_variation R n k U V U = 0%E ->
  0 < (2:R)^+18*s < r -> delta <= 1 -> A `<=` menne_cylinder T (0:X n) r r%:E ->
  (Leb (B `\` X0 mu)+omitted mu <= e)%E ->
  [ /\ is_rectifiable_varifold Wa, (Wa setT < +oo)%E, is_stationary_in Wa (O r),
    (Leb (B `\` X0 nu)+omitted nu <= e)%E &
    X0 nu=X0 mu /\ f nu=f mu ].
Proof.
move=> open_U integral_V K_U stationary /andP[positive scale] delta1 carrier source.
have power0 : 0 < (2:R)^+18 by rewrite exprn_gt0 ?ltr0n.
have s0 : 0 < s by move: positive; rewrite -{1}(mulr0 ((2:R)^+18)) ltr_pM2l.
have r0 := lt_trans positive scale.
have rho0 : 0 <= rho by rewrite mulr_ge0 ?ler0n ?ltW.
have rho_r : rho < r.
  have compare : (64:R) <= (2:R)^+18 by rewrite -natrX ler_nat.
  exact: le_lt_trans (ler_wpM2r (ltW s0) compare) scale.
have cylinder_O (t d : R) : 0 <= t -> t <= r -> d <= 1 -> C t d `<=` O (4*r).
  move=> t0 tr d1 z inside.
  have h := @mk2_8_2_s_cylinder_in_ball R n k T d t d1 t0 z inside.
  apply: le_lt_trans h _; lra.
have A_O : A `<=` O (4*r).
  have agree : menne_cylinder T (0:X n) r r%:E = C r 1.
    apply/seteqP; split=> z; rewrite /menne_cylinder /mk2_closed_cylinder /mkset lee_fin mul1r
      (linB (hom_eval_linear _)) hom_of_linearE; by [].
  exact: subset_trans (ltac:(by rewrite -agree) : A `<=` C r 1) (cylinder_O r 1 (ltW r0) (lexx _) (lexx _)).
have cut_O : cut `<=` O (4*r).
  move=> z [inside _]; exact: cylinder_O rho delta rho0 (ltW rho_r) delta1 z inside.
have [rectifiable finite stationary_O support [weight_same omitted_same]] :=
  @mk2_9_19_local_defect_cut R n k U V r cut (good mu) open_U integral_V K_U cut_O stationary.
have open_O := @metric_open_ball_open R (X n) 0 (4*r).
have [base_same _] := @mk2_9_19_good_base_weight_agreement R k l Q (O (4*r)) A nu mu p q (f mu)
  open_O A_O weight_same.
have f_same := @mk2_9_19_canonical_fibre_weight_agreement R k l Q (O (4*r)) A nu mu p q open_O A_O weight_same.
have smaller : O r `<=` O (4*r).
  move=> z here; apply: lt_le_trans here _; lra.
have small_stationary : is_stationary_in Wa (O r).
  rewrite /is_stationary_in in stationary_O *.
  have measure_var := total_first_variation_is_measure rectifiable.1.
  apply/eqP; rewrite eq_le (measure_nonnegative measure_var) andbT.
  by have bound := measure_mono measure_var smaller; rewrite stationary_O in bound.
split=> //; first by rewrite base_same omitted_same.
Qed.

End DecayDefectTransportInputs.
