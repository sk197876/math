(** Menne (2010), 3.15, pp. 389–398: preliminaries of the proof.
    (1) The number λ of Lemma 3.12, p. 386, exists whenever 0 < δ_2 ≤ 1 and
    0 < s_0 < 1: the function λ ↦ (1 − λ^2)^{n/2} − ((s_0)^2/(1 − (s_0)^2))^{n/2} λ^n
    is continuous on [0, 1], takes the value 1 at 0 and a negative value
    at 1, so it takes the value 1 − δ_2 at some 0 < λ < 1 by the
    intermediate value theorem. Menne's proof of 3.15 applies 3.12 with
    s_0 = (1 + δ_4^2/4)^{-1/2} > 0. For s_0 = 0 and δ_2 = 1 no such λ
    exists, so the positivity of s_0 is used.
    (2) The restriction of a varifold in W to an open subset W' of W
    (allard1972, AllardLocalVarifoldOpenRestriction.v) has, on the subsets
    of W', the same tilt measure, and it has locally bounded first
    variation in W' if V has locally bounded first variation in W; at the
    points of W' its weight has the same support. These facts are used in
    Menne's proof of 3.15 to apply 3.2, 3.4 and Menne (2009), 2.5, on open
    balls contained in the domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology normedtype realfun.
From mathcomp Require Import lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MeasureUP MeasureBasic MeasurePushforward MeasureDensity MeasureSupport
  MeasureSupportUP RealPower RealPowerHalfNatural.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Menne2010 Require Import MultilayerStatements.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximationConstants.
Variable R : realType.

(** Source for [menne_3_12_lambda_exists]: Menne (2010), Lemma 3.12,
    p. 386, "0 < λ < 1 is uniquely defined by ...", for s_0 > 0: existence
    of λ by the intermediate value theorem. *)
Lemma menne_3_12_lambda_exists (n : nat) (delta2 s0 : R) :
  (0 < n)%N -> 0 < delta2 <= 1 -> 0 < s0 < 1 ->
  exists lambda, @menne_3_12_lambda R n delta2 s0 lambda.
Proof.
move=> n0 /andP [d0 d1] /andP [s0_pos s0_lt1].
pose c := real_power (s0 ^+ 2 / (1 - s0 ^+ 2)) (n%:R / 2).
have s2_lt1 : s0 ^+ 2 < 1 by rewrite expr_lt1 // ltW.
have c_pos : 0 < c.
  apply: real_power_strictly_positive; apply: divr_gt0; first exact: exprn_gt0.
  by rewrite subr_gt0.
pose F : R -> R := ((@GRing.exp R ^~ n) \o (Num.sqrt \o (cst 1 - @GRing.exp R ^~ 2))) -
  (cst c \* @GRing.exp R ^~ n).
have FE l : F l = Num.sqrt (1 - l ^+ 2) ^+ n - c * l ^+ n by [].
have F_cont (x : R) : {for x, continuous F}.
  apply: continuousB; last first.
    by apply: continuousM; [exact: cst_continuous | exact: exprn_continuous].
  apply: continuous_comp; last exact: exprn_continuous.
  apply: continuous_comp; last exact: sqrt_continuous.
  by apply: continuousB; [exact: cst_continuous | exact: exprn_continuous].
have F0 : F 0 = 1.
  by rewrite FE expr0n /= subr0 sqrtr1 expr1n expr0n (gtn_eqF n0) mulr0 subr0.
have F1 : F 1 = - c by rewrite FE !expr1n subrr sqrtr0 expr0n (gtn_eqF n0) mulr1 sub0r.
have [l l01 Fl] : exists2 l, l \in `[0, 1] & F l = 1 - delta2.
  apply: IVT; first exact: ler01.
    by apply: continuous_subspaceT=> x; exact: F_cont.
  rewrite F0 F1 ge_min le_max; apply/andP; split; apply/orP.
    by right; lra.
  by left; lra.
move: l01; rewrite in_itv /= => /andP [l0 l1].
have l_ne1 : l != 1.
  by apply/eqP=> l_eq; move: Fl; rewrite l_eq F1 => Fl; lra.
have l_ne0 : l != 0.
  by apply/eqP=> l_eq; move: Fl; rewrite l_eq F0 => Fl; lra.
have l_pos : 0 < l by rewrite lt_neqAle eq_sym l_ne0 l0.
have l_lt1 : l < 1 by rewrite lt_neqAle l_ne1 l1.
have base_pos : 0 < 1 - l ^+ 2 by rewrite subr_gt0 expr_lt1 // ltW.
exists l; split; first by rewrite l_pos l_lt1.
rewrite real_power_half_natural // -/c.
by move: Fl; rewrite FE => Fl; lra.
Qed.

End ApproximationConstants.

Section OpenRestriction.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n + m))).
Local Notation GB := (grassmann_bundle R (n + m) n).
Local Notation pi := (@grassmann_bundle_point R (n + m) n).
Local Notation G := (projection_grassmann R (n + m) n).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Variables W W' : set X.
Hypotheses (sub_W : W' `<=` W) (open_W' : open W').
Local Notation restrict V := (@allard_local_open_restrict R (n + m) n W W' V).
Local Notation weight V := (@local_varifold_weight R (n + m) n _ V).

(** Source for [menne_open_restrict_tilt]: Menne (2010), 3.2–3.15: the
    tilt measures ∫_A |T_ξ μ − T| dμ(ξ) of V and of its restriction to
    G_n(W') agree on the subsets A of W'. *)
Lemma menne_open_restrict_tilt (T : G) (V : set (L W) -> \bar R) (B : set X) :
  @allard_local_varifold R (n + m) n W V -> B `<=` W' ->
  menne_local_tilt T (restrict V) B = menne_local_tilt T V B.
Proof.
move=> is_V sub_B; rewrite /menne_local_tilt /menne_tilt_measure /measure_pushforward.
by apply: (allard_local_open_restrict_with_density open_W' _ is_V)=> z hz; exact: sub_B.
Qed.

(** Source for [menne_open_restrict_bounded_variation]: Menne (2010),
    p. 370: if V has locally bounded first variation in W, then its
    restriction to G_n(W') has locally bounded first variation in W'. *)
Lemma menne_open_restrict_bounded_variation (V : set (L W) -> \bar R) :
  @allard_local_varifold R (n + m) n W V -> menne_locally_bounded_variation V ->
  menne_locally_bounded_variation (restrict V).
Proof.
move=> is_V bounded K compact_K sub_K.
rewrite (allard_local_open_restrict_variation sub_W open_W' is_V sub_K).
exact: bounded K compact_K (subset_trans sub_K sub_W).
Qed.

(** Source for [menne_open_restrict_support]: Federer 2.2.1, p. 60: at
    the points of W' the supports of ‖V‖ and of the weight of the
    restriction of V to G_n(W') agree. *)
Lemma menne_open_restrict_support (V : set (L W) -> \bar R) (x : X) :
  @allard_local_varifold R (n + m) n W V -> W' x ->
  measure_support (weight (restrict V)) x <-> measure_support (weight V) x.
Proof.
move=> [measure_V _] hx.
have measure_mu : is_measure (weight V).
  exact: measure_pushforward_is_measure (measure_pushforward_is_measure _ measure_V).
have [_ support_V'] := measure_support_specification (weight (restrict V)).
have [_ support_V] := measure_support_specification (weight V).
rewrite support_V' support_V; split=> positive U open_U hU.
  move=> null; apply: (positive U open_U hU).
  rewrite allard_local_open_restrict_weight; apply/eqP; rewrite eq_le.
  rewrite (measure_nonnegative (measure_mu) _) andbT -null.
  by apply: (measure_mono measure_mu)=> y [].
rewrite allard_local_open_restrict_weight.
exact: positive (U `&` W') (openI open_U open_W') (conj hU hx).
Qed.

End OpenRestriction.
