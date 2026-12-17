(** Federer (1969), 4.5.15, p. 510. The power |f|^(eta/beta)
    has the chain-rule derivative, including derivative zero
    on the zero set when eta/beta > 1. Use the actual differential
    of 3.1.1, pp. 209–210, and the real power from 2.4.12, p. 86. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals lra ring.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormDifferentialLocal
  NormOpenDomainLaws NormClassOneUP NormHigherCurveDerivativeUP
  RealPower RealPowerSuccessor RealPowerContinuity RealPowerDifferential SignedRealPower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphAbsolutePowerDerivative.
Variable R : realType.
Variable t : R.
Hypothesis ht : 1 < t.
Local Notation N := (fun x : R^o => `|x|).
Local Notation hN := (@scalar_absolute_value_norm R).
Local Notation F a := (real_power `|a| t).
Local Notation c a := (t * signed_real_power (t-1) a).
Local Notation D a := (@scalar_coefficient_linear_map R R^o (c a)).
Local Notation hT := (@norm_full_domain_interior R R^o N).

Local Lemma subgraph_power_slope_positive : 0 < t-1.
Proof. by rewrite subr_gt0. Qed.

Local Lemma subgraph_power_bound e : 0 < e ->
  exists d, 0 < d /\ forall x : R, 0<=x -> x<d -> real_power x (t-1) < e.
Proof.
move=> he.
have hp := subgraph_power_slope_positive.
have [d hd hD] := @real_power_local_bound R 0 (t-1) e (lexx 0) hp he.
exists d; split=> // x hx hSmall.
have h := hD x hx.
rewrite sub0r normrN (ger0_norm hx) in h.
have h' := h hSmall.
by rewrite real_power_zero_base ?gt_eqF // sub0r normrN
  (ger0_norm (real_power_nonnegative _ _)) in h'.
Qed.

(** Source for [subgraph_absolute_power_differential]: the
    one-variable substitution used in Federer 4.5.15, p. 510. *)
Lemma subgraph_absolute_power_differential a :
  has_norm_differential N N setT (fun x : R^o => (F x : R^o)) a (D a).
Proof.
constructor; first exact: hT a.
- exists `|c a|; split; first exact: normr_ge0.
  move=> x; change (is_true (`|x * c a| <= `|c a| * `|x|)).
  by rewrite normrM mulrC.
- move=> e he.
  have ht0 : 0<t := lt_trans ltr01 ht.
  case: (ltgtP a 0)=> [ha|ha|->].
  + have ha' : 0 < -a by rewrite oppr_gt0.
    have hD := @real_power_differential R t (-a) ha'.
    have [d [hd hB]] := norm_differential_remainder hD he.
    exists (Num.min d (-a)); split; first by rewrite lt_min hd ha'.
    move=> x _; rewrite lt_min=> /andP [hx hdA].
    have hax : a+x < 0.
      have h := ler_norm x; lra.
    have hx' : `|-x| < d by rewrite normrN.
    have h := hB (-x) Logic.I hx'.
    change (is_true (`|real_power (-a + -x) t - real_power (-a) t
      - t * real_power (-a) (t-1) * (-x)| <= e * `|-x|)) in h.
    change (is_true (`|F (a+x) - F a - x * c a| <= e * `|x|)).
    have eC : x * c a = t * real_power (-a) (t-1) * (-x).
      rewrite /signed_real_power (ltr0_norm ha) (ltr0_sg ha).
      by ring.
    rewrite (ltr0_norm hax) (ltr0_norm ha) opprD eC.
    by move: h; rewrite normrN.
  + have hD := @real_power_differential R t a ha.
    have [d [hd hB]] := norm_differential_remainder hD he.
    exists (Num.min d a); split; first by rewrite lt_min hd ha.
    move=> x _; rewrite lt_min=> /andP [hx hdA].
    have hax : 0 < a+x.
      have h := ler_norm (-x); rewrite normrN in h; lra.
    have h := hB x Logic.I hx.
    change (is_true (`|real_power (a+x) t - real_power a t
      - t * real_power a (t-1) * x| <= e * `|x|)) in h.
    change (is_true (`|F (a+x) - F a - x * c a| <= e * `|x|)).
    by rewrite (gtr0_norm hax) (gtr0_norm ha) /signed_real_power
      (gtr0_norm ha) (gtr0_sg ha) mulr1 [x * _]mulrC.
  + have [d [hd hBound]] := subgraph_power_bound he.
    have htN : t != 0 by rewrite (gt_eqF ht0).
    exists d; split=> // x _ hx.
    change (is_true (`|F (0+x) - F (0 : R^o) - x * c 0| <= e * `|x|)).
    rewrite add0r normr0 (real_power_zero_base htN) signed_real_power_zero !mulr0 !subr0
      (ger0_norm (real_power_nonnegative _ _)).
    case: (eqVneq x 0)=> [->|hx0].
      by rewrite normr0 (real_power_zero_base htN) mulr0 lexx.
    have hn0 : 0 < `|x| by rewrite normr_gt0.
    have hP := @real_power_add_exponents_positive R `|x| (t-1) 1 hn0.
    rewrite subrK (real_power_one_exponent (normr_ge0 x)) in hP.
    rewrite hP.
    have hX : real_power `|x| (t-1) <= e := ltW (hBound _ (normr_ge0 x) hx).
    have hM : real_power `|x| (t-1) * `|x| <= e * `|x| := ler_wpM2r (normr_ge0 x) hX.
    exact hM.
Qed.

Local Lemma subgraph_signed_power_local_control a e : 0 < e ->
  exists d, 0 < d /\ forall x : R, `|x| < d ->
    `|signed_real_power (t-1) (a+x) - signed_real_power (t-1) a| < e.
Proof.
move=> he; have ht' := subgraph_power_slope_positive.
case: (eqVneq a 0)=> [->|ha].
- have [d [hd hD]] := subgraph_power_bound he.
  exists d; split=> // x hx.
  rewrite add0r signed_real_power_zero subr0 signed_real_power_absolute //.
  exact: hD _ (normr_ge0 x) hx.
- have hn : 0 < `|a| by rewrite normr_gt0.
  have [d hd hD] := @real_power_local_bound R `|a| (t-1) e (normr_ge0 a) ht' he.
  exists (Num.min d `|a|); split; first by rewrite lt_min hd hn.
  move=> x; rewrite lt_min=> /andP [hx hs].
  have hDist : `|(`|a| - `|a+x|)| < d.
    apply: le_lt_trans (ler_dist_dist _ _) _.
    by rewrite opprD addrA subrr add0r normrN.
  have hNear := hD _ (normr_ge0 (a+x)) hDist.
  have hNear' : `|(real_power `|a+x| (t-1) - real_power `|a| (t-1))| < e.
    by rewrite -[real_power _ _ - _]opprB normrN.
  rewrite /signed_real_power.
  case: (ltgtP a 0)=> [ha0|ha0|e0]; last by rewrite e0 eqxx in ha.
  + have hax : a+x<0.
      have h := ler_norm x; rewrite (ltr0_norm ha0) in hs; lra.
    by rewrite (ltr0_sg ha0) (ltr0_sg hax) -mulrBl mulrN1 normrN.
  + have hax : 0<a+x.
      have h := ler_norm (-x); rewrite normrN in h; rewrite (gtr0_norm ha0) in hs; lra.
    by rewrite (gtr0_sg ha0) (gtr0_sg hax) !mulr1.
Qed.

(** Source for [subgraph_absolute_power_class_one]: the same
    substitution in Federer 4.5.15, p. 510, with continuous
    derivative as required by the level-set proof of 4.5.9(31). *)
Theorem subgraph_absolute_power_class_one :
  is_norm_class_one_field N N setT (fun x : R^o => (F x : R^o)) (fun a => D a).
Proof.
constructor.
- move=> a _; split; first exact: hT a.
  exact: (norm_differential_continuous_at hN (subgraph_absolute_power_differential a)).
- by move=> a _; exact: subgraph_absolute_power_differential.
- move=> a _ e he.
  have ht0 : 0<t := lt_trans ltr01 ht.
  have [d [hd hD]] := @subgraph_signed_power_local_control a (e/t) (divr_gt0 he ht0).
  exists d; split=> // x _ hx v.
  change (is_true (`|v * c (a+x) - v * c a| <= e * `|v|)).
  pose b := signed_real_power (t-1) (a+x) - signed_real_power (t-1) a.
  have hB : t * `|b| < e.
    by rewrite mulrC -(ltr_pdivlMr _ _ ht0); exact: hD x hx.
  have eL : `|v * c (a+x) - v * c a| = `|v| * (t * `|b|).
    by rewrite /b -!mulrBr !normrM (gtr0_norm ht0).
  rewrite eL [e * `|v|]mulrC.
  exact: (ler_wpM2l (normr_ge0 v) (ltW hB)).
Qed.
End SubgraphAbsolutePowerDerivative.
