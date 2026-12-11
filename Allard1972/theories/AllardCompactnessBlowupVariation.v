(** Allard (1972), end of the proof of 6.4, pp. 458–459.
    At a selected centre satisfying the ratio bound
    with constant p, the variation on a rescaled unit
    ball is at most 2^k p exp(p D) times the mass
    at radius D divided by D^k and the dilation factor.
    Allard takes D = 1 on the whole space. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic
  ExtendedRealBounds RealExponentialUP RealExponentialSealed RealExponentialLaws.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalWeightRegularity AllardLocalVarifoldSimilarity
  AllardMonotonicityLemma.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessBlowupVariation.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).
Local Notation C := (@metric_closed_ball R X).
Local Notation B := (@metric_open_ball R X).
Local Notation unit_ball := (B (0%R : X) 1).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Variables (U : set X) (V : set (L U) -> \bar R) (a : X) (p c D M : R).
Local Notation mu := (varifold_weight (@allard_local_to_ambient R n k U V)).
Local Notation nu := (@allard_local_total_first_variation R n k U V).
Local Notation f := (allard_similarity c a).
Local Notation s := (2/c).

Lemma allard_6_4_rescaled_mass_bound :
  open U -> allard_local_varifold V ->
  (forall K : set X, compact K -> K `<=` U -> (nu K < +oo)%E) ->
  C a D `<=` U -> 0 <= p -> 0 < c -> 2/c < D -> (mu (C a D) <= (D^+k*M)%:E)%E ->
  (forall r, 0 < r -> r < D -> (nu (C a r) <= p%:E*mu (C a r))%E) ->
  (mu (C a s) <= (s^+k*M*exp (p*D))%:E)%E.
Proof.
move=> open_U is_V finite_variation inside p0 c0 sD mass_D ratio.
have measure_mu := allard_local_weight_is_measure is_V.
have s0 : 0 < s by rewrite divr_gt0 ?ltr0n.
have D0 : 0 < D := lt_trans s0 sD.
have Dk0 : 0 < D^+k := exprn_gt0 k D0.
have [monotone [d [density bounds]]] :=
  @allard_monotonicity_density R n k U V a D p open_U is_V finite_variation D0 inside p0 ratio.
have [_ from_D] := bounds s s0 (ltW sD).
have fine_D : fine (mu (C a D)) <= D^+k*M.
  have fmass : mu (C a D) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)); exact: le_lt_trans mass_D (ltry _).
  by move: mass_D; rewrite -(fineK fmass) lee_fin.
have exp_ge : 1 <= exp (p*s).
  rewrite -[1 in leLHS](real_exponential_zero laws) real_exponential_order.
  by apply: mulr_ge0; [exact: p0 | exact: ltW s0].
have inner_mass : mu (C a s) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
  apply: le_lt_trans _ (le_lt_trans mass_D (ltry _)).
  apply: (@measure_mono R X mu measure_mu (C a s) (C a D))=> x sx.
  exact: le_trans sx (ltW sD).
rewrite -(fineK inner_mass) lee_fin.
have q0 : 0 <= (s^+k)^-1 * fine (mu (C a s)).
  by rewrite mulr_ge0 ?invr_ge0 ?exprn_ge0 ?fine_ge0 ?measure_nonnegative ?ltW.
have q_le : (s^+k)^-1 * fine (mu (C a s)) <= (s^+k)^-1 * fine (mu (C a s)) * exp (p*s).
  have h := ler_wpM2l q0 exp_ge.
  by rewrite mulr1 in h.
have bound := le_trans q_le from_D.
have exp0 : 0 <= exp (p*D) := ltW (real_exponential_positive laws (p*D)).
have normalised : (D^+k)^-1 * fine (mu (C a D)) <= M.
  have Dinv0 : 0 <= (D^+k)^-1 by rewrite invr_ge0 ltW.
  have h := ler_wpM2l Dinv0 fine_D.
  by rewrite mulrA mulVf ?gt_eqF // mul1r in h.
have value := le_trans bound (ler_wpM2r exp0 normalised).
have hk := exprn_gt0 k s0.
move: value; rewrite (mulrC (s^+k)^-1) ler_pdivrMr ?hk //.
by rewrite (mulrC (M*exp (p*D))) mulrA.
Qed.

Lemma allard_6_4_unit_ball_preimage : 0 < c -> f @^-1` unit_ball `<=` C a s.
Proof.
move=> c0 x near; move: near; change (mdist (0:X) (f x) < 1 -> mdist a x <= s).
rewrite !inner_metric_distanceE sub0r inner_normN /allard_similarity inner_normZ (gtr0_norm c0).
rewrite -[N (a-x)]inner_normN opprB=> near.
have one_two : (1:R) < 2 by rewrite ltr1n.
apply: ltW; rewrite ltr_pdivlMr // mulrC; exact: lt_trans near one_two.
Qed.

Theorem allard_6_4_blowup_variation_rate (Z : \bar R) :
  open U -> allard_local_varifold V ->
  (forall K : set X, compact K -> K `<=` U -> (nu K < +oo)%E) ->
  C a D `<=` U -> 0 <= p -> 0 < c -> 2/c < D -> (mu (C a D) <= (D^+k*M)%:E)%E ->
  (forall r, 0 < r -> r < D -> (nu (C a r) <= p%:E*mu (C a r))%E) ->
  (Z <= (c^+k/c)%:E * nu (f @^-1` unit_ball))%E ->
  (Z <= ((2^+k * p * M * exp (p*D))/c)%:E)%E.
Proof.
move=> open_U is_V finite_variation inside p0 c0 sD mass_D ratio scaled.
have mass_s := allard_6_4_rescaled_mass_bound open_U is_V finite_variation inside p0 c0 sD mass_D ratio.
have s0 : 0 < s by rewrite divr_gt0 ?ltr0n.
have measure_nu := allard_local_total_first_variation_is_measure is_V.
have pre := allard_6_4_unit_ball_preimage c0.
have monotone := @measure_mono R X nu measure_nu (f @^-1` unit_ball) (C a s) pre.
apply: le_trans scaled _.
have bound_nu := le_trans monotone (ratio s s0 sD).
have scale0 : (0 <= (c^+k/c)%:E)%E by rewrite lee_fin divr_ge0 ?exprn_ge0 ?ltW.
have pE0 : (0 <= p%:E)%E by rewrite lee_fin.
apply: le_trans (lee_wpmul2l scale0 (le_trans bound_nu (lee_wpmul2l pE0 mass_s))) _.
rewrite -!EFinM lee_fin /s exprMn exprVn.
have cne := gt_eqF c0.
have pk : c^+k != 0 by rewrite gt_eqF // exprn_gt0.
have algebra : c^+k/c * (p * (2^+k/(c^+k) * M * exp (p*D))) =
    (c^+k * (c^+k)^-1) * ((2^+k * p * M * exp (p*D))/c) by ring.
by rewrite algebra mulfV // mul1r.
Qed.

End CompactnessBlowupVariation.
