(** Giusti (2003), Theorem 3.7, p. 92. The composition with
    x maps to |x|^(r+1) is continuously differentiable for r > 0.
    Its derivative is zero at zero, and its absolute coefficient is
    (r+1)|x|^r everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology normedtype lra ring.
From Federer Require Import Hom RealNormUP NormMetric LocalUniquenessExample RealMetricBackground
  NormClassOneUP NormHigherCurveDerivativeUP NormClassZeroWhole NormOpenDomainLaws NormDifferentialUP NormDifferentialLinear
  NormDifferentialLocalAgreement NormDifferentialChain NormDifferentialLocal
  RealPower RealPowerDifferential RealPowerContinuity RealPowerSuccessor.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevAbsolutePower.
Variables (R : realType) (r : R).
Hypothesis hr : 0 < r.
Local Notation p := (r+1).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation S := (real_norm_metric_space GS).
Local Notation T := (real_line_metric R).
Local Notation A x := (real_power `|x| r).

Definition giusti_3_7_absolute_power (x : R^o) : R^o := real_power `|x| p.
Definition giusti_3_7_absolute_power_coefficient (x : R^o) : R :=
  if x < 0 then -(p*A x) else p*A x.
Definition giusti_3_7_absolute_power_linear (x : R^o) : Hom R^o R^o :=
  scalar_coefficient_linear_map (giusti_3_7_absolute_power_coefficient x).
Local Notation f := giusti_3_7_absolute_power.
Local Notation c := giusti_3_7_absolute_power_coefficient.
Local Notation D := giusti_3_7_absolute_power_linear.

Local Lemma power_exponent_positive : 0 < p.
Proof. exact: addr_gt0 hr ltr01. Qed.
Local Lemma positive_power_length_zero : A (0:R^o) = 0.
Proof. by rewrite normr0 real_power_zero_base ?gt_eqF. Qed.

Local Lemma absolute_real_power_class_zero a : 0 < a ->
  norm_class_zero NS NS setT (fun x : R^o => real_power `|x| a).
Proof.
move=> ha.
apply: (@norm_continuous_whole_class_zero R R^o R^o NS NS GS GS _)=> x.
have hC := @real_power_continuous_comp R T (fun x => Num.norm x) a
  norm_continuous (fun y : T => normr_ge0 y) ha.
exact: (continuous_comp
  (continuous_comp (@scalar_norm_to_line_continuous R x) (hC x))
  (@scalar_line_to_norm_continuous R (real_power `|x| a))).
Qed.

Lemma giusti_3_7_absolute_power_coefficient_norm x : `|c x| = p*A x.
Proof.
have hN : 0 <= p*A x := mulr_ge0 (ltW power_exponent_positive) (real_power_nonnegative _ _).
by rewrite /c; case: (x < 0); rewrite ?normrN (ger0_norm hN).
Qed.

Local Lemma absolute_power_coefficient_class_zero : norm_class_zero NS NS setT c.
Proof.
move=> a _; split; first exact: norm_full_domain_interior.
move=> eps he.
have hp := power_exponent_positive.
have ht : 0 < eps/p by rewrite divr_gt0.
have hR := (@absolute_real_power_class_zero r hr a Logic.I).2 _ ht.
have [d [hd hNear]] := hR.
case: (eqVneq a 0)=> [ha|ha].
- subst a.
  exists d; split=> // h _ hh.
  have he0 : c 0=0 by rewrite /c ltxx positive_power_length_zero mulr0.
  have hClose := hNear h Logic.I hh.
  rewrite add0r positive_power_length_zero subr0 (ger0_norm (real_power_nonnegative _ _)) in hClose.
  rewrite (@ltr_pdivlMr R p _ _ hp) mulrC in hClose.
  by rewrite add0r he0 subr0 giusti_3_7_absolute_power_coefficient_norm.
have hAbs : 0 < `|a| by rewrite normr_gt0.
exists (Order.min d `|a|); split; first by rewrite lt_min hd hAbs.
move=> h _; rewrite lt_min=> /andP[hh hsmall].
have hSign : (a+h<0) = (a<0).
  have hL := ler_norm h.
  have hR' := ler_norm (-h); rewrite normrN in hR'.
  case: (ltP a 0)=> hA.
  - rewrite (ler0_norm (ltW hA)) in hsmall.
    have hp0 : a+h<0 by lra.
    by rewrite hp0.
  rewrite (ger0_norm hA) in hsmall.
  have hn : 0 <= a+h by lra.
  by rewrite (le_gtF hn).
have hClose := hNear h Logic.I hh.
rewrite (@ltr_pdivlMr R p _ _ hp) mulrC in hClose.
rewrite /c.
have eDiff : p * A (a+h) - p * A a = p * (A (a+h) - A a) by rewrite mulrBr.
rewrite hSign; case: (a<0).
- have eNeg : -(p * A (a+h)) - -(p * A a) = -(p * (A (a+h) - A a)) by ring.
  by rewrite eNeg normrN normrM (ger0_norm (ltW hp)).
by rewrite eDiff normrM (ger0_norm (ltW hp)).
Qed.

Theorem giusti_3_7_absolute_power_differential a : has_norm_differential NS NS setT f a (D a).
Proof.
have hp := power_exponent_positive.
have ep : p-1=r by rewrite addrK.
case: (ltgtP a 0)=> ha.
- pose N : Hom R^o R^o := scalar_coefficient_linear_map (-1:R^o).
  have eN x : N x = -x.
    change (x * (-1) = -x).
    by rewrite mulrN1.
  have hN : norm_bounded_linear NS NS N.
    by exists 1; split; [exact: ler01|move=> x; rewrite eN normrN mul1r].
  have hDN := @norm_differential_linear R R^o R^o NS NS GS GS setT a N
    (@norm_full_domain_interior R R^o NS a) hN.
  have hPow := @real_power_differential R p (N a) ltac:(by rewrite eN oppr_gt0).
  have hChain := norm_differential_chain GS GS GS hDN hPow.
  have hWhole := @norm_differential_restrict R R^o R^o NS NS _ setT _ a _
    (fun _ _ => conj Logic.I Logic.I) (@norm_full_domain_interior R R^o NS a) hChain.
  have eD : hom_comp (real_power_linear_term p (N a)) N = D a.
    apply: hom_ext=> x.
    rewrite hom_compE /D /c ha (ler0_norm (ltW ha)) !eN.
    change ((p * real_power (-a) (p-1))*(-x) = x * -(p * real_power (-a) r)).
    by rewrite ep; ring.
  rewrite eD in hWhole.
  have hAgree t : `|t| < -a -> (real_power (N (a+t)) p : R^o)=f (a+t).
    move=> ht.
    have hAt : a+t <= 0 by have h := ler_norm t; lra.
    by rewrite /f eN (ler0_norm hAt).
  exact: (@norm_differential_local_agreement R R^o R^o NS NS GS setT setT _ f a (D a) (-a)
    ltac:(by rewrite oppr_gt0) (fun _ _ => iff_refl _) (fun t ht _ => @hAgree t ht) hWhole).
- have hPow := @real_power_differential R p a ha.
  have eD : real_power_linear_term p a = D a.
    apply: hom_ext=> x.
    rewrite /D /c (le_gtF (ltW ha)) (ger0_norm (ltW ha)).
    change ((p * real_power a (p-1))*x = x*(p*real_power a r)).
    by rewrite ep mulrC.
  rewrite eD in hPow.
  have hAgree t : `|t| < a -> (real_power (a+t) p : R^o)=f (a+t).
    move=> ht.
    have hAt : 0 <= a+t by have h := ler_norm (-t); rewrite normrN in h; lra.
    by rewrite /f (ger0_norm hAt).
  exact: (@norm_differential_local_agreement R R^o R^o NS NS GS setT setT _ f a (D a) a
    ha (fun _ _ => iff_refl _) (fun t ht _ => @hAgree t ht) hPow).
have eZero (t : R^o) : D 0 t=0.
  rewrite /D /c ltxx positive_power_length_zero mulr0.
  change (t*0=0).
  by rewrite mulr0.
rewrite ha; constructor.
- exact: norm_full_domain_interior.
- exists 1; split; first exact: ler01.
  by move=> x; rewrite eZero normr0 mul1r normr_ge0.
move=> eps he.
have [d [hd hNear]] := (@absolute_real_power_class_zero r hr 0 Logic.I).2 eps he.
exists d; split=> // t _ ht.
rewrite add0r eZero subr0 /f
  normr0 real_power_zero_base ?gt_eqF // subr0 (ger0_norm (real_power_nonnegative _ _)).
case: (eqVneq t 0)=> [->|ht0]; first by rewrite normr0 real_power_zero_base ?gt_eqF // mulr0.
rewrite real_power_add_exponents_positive ?normr_gt0 // real_power_one_exponent ?normr_ge0 //.
have h := hNear t Logic.I ht.
rewrite add0r positive_power_length_zero subr0 (ger0_norm (real_power_nonnegative _ _)) in h.
exact: (@ler_wpM2r R `|t| (normr_ge0 _) _ _ (ltW h)).
Qed.

Theorem giusti_3_7_absolute_power_class_one : is_norm_class_one_field NS NS setT f D.
Proof.
constructor.
- exact: absolute_real_power_class_zero power_exponent_positive.
- by move=> a _; exact: giusti_3_7_absolute_power_differential.
move=> a _ eps he.
have [d [hd hD]] := (@absolute_power_coefficient_class_zero a Logic.I).2 eps he.
exists d; split=> // t _ ht w.
change (is_true (`|w*c (a+t)-w*c a| <= eps * `|w|)).
rewrite -mulrBr normrM [`|w| * `|c (a+t)-c a|]mulrC.
exact: (@ler_wpM2r R `|w| (normr_ge0 _) _ _ (ltW (hD t Logic.I ht))).
Qed.
End SobolevAbsolutePower.
