(** OpenAI (2026), Lemma 7.1. Uniqueness from the scalar averages *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal topology set_interval normedtype ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import RealTrigonometryUP CircularTrigonometryUP
  CircularTrigonometrySealed ComplexScalarCoordinateBounds.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import ContactAction ContactInterval ContactPrimitive
  FitPhase FitCurve FitContinuous FitIntegral FitOrthogonality FitFejer FitFejerIntegral.
From Federer Require Import CurveArcLength StieltjesIntegral StieltjesMonotone.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports.

Section FitFejerUniqueness.
Variable R : realType.
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation K := (@CircularTrigonometry.cosine R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation trig := (@CircularTrigonometry.laws R).
Local Notation basic := (circular_trig_basic trig).
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation c := (@aer_fit_complex R).
Local Notation P := (@aer_fit_phase R).
Local Notation ct := (@aer_fit_continuous R).
Local Notation dc := (@aer_fit_derivative R).
Local Notation sc f := (continuous (f : line -> line)).
Local Notation len := (pi+pi).
Local Notation up := (pi+len).
Local Notation J := (@aer_fit_integral R pi up).
Local Notation pp := (real_trigonometry_pi_positive basic).
Local Notation F := (@aer_fit_fejer R).
Local Notation ab := (@aer_fit_period_order R).
Local Notation I := (@aer_contact_integral R pi up).
Local Notation act := (@aer_contact_interval_action R pi up ab).
Local Notation diff := (@aer_contact_action_sub R line _ _ _ act).
Local Notation times := (@aer_contact_action_scale R line _ _ _ act).

(** Source for [aer_fit_fejer_continuous]: blueprint eq:ce:inverse.
    The kernel is continuous, nonnegative and has mass n times the period. *)
Lemma aer_fit_fejer_continuous n x :
  sc (fun t => F n (x-t)) /\ I (fun t => F n (x-t)) = n%:R*len /\
  forall t, 0 <= F n (x-t).
Proof.
have [[cf _] intF] := @aer_fit_fejer_mass R n x.
have same : (fun t => re (emb (F n (x-t)))) = (fun t => F n (x-t))
  by apply: funext=> t; rewrite re_embed.
rewrite same in cf.
have eqn := congr1 re intF.
rewrite aer_fit_integral_real same re_embed in eqn.
split=> //; split=> // t; exact: sqr_ge0.
Qed.

(** Source for [aer_fit_fejer_nonpositive]: blueprint eq:ce:inverse.
    Let a bounded continuous scalar function have zero average
    against every kernel centred at an interior point. If it
    were positive there, its contribution on a neighbourhood
    would grow linearly in n. The contribution from outside
    the neighbourhood is bounded independently of n. *)
Lemma aer_fit_fejer_nonpositive (g : R -> R) x M :
  sc g -> (forall t, pi <= t <= up -> `|g t| <= M) ->
  pi < x < up ->
  (forall n, I (fun t => g t*F n (x-t)) = 0) ->
  g x <= 0.
Proof.
move=> cont bound /andP[left right] zero.
case: (lerP (g x) 0)=> [//|gp].
exfalso.
pose z := g x/2.
have zp : 0 < z by rewrite /z divr_gt0.
have below : z < g x by rewrite /z; lra.
have near : nbhs (g x : line) [set y : line | z < y].
  have op : @open line [set y | z < y] := @open_gt R z.
  by rewrite openE in op; exact: op (g x) below.
have [r rp low] := proj1 (metricType_numDomainType.nbhs_mdistP (x : line) _)
  (cont x _ near).
pose d := Num.min r (Num.min (x-pi) (up-x)).
have dp : 0 < d by rewrite /d !lt_min !subr_gt0 left right !andbT.
have dr : d <= r by rewrite /d ge_min lexx.
have dl : d <= x-pi by rewrite /d !ge_min lexx orbT.
have du : d <= up-x by rewrite /d !ge_min lexx !orbT.
pose e := (2/(1-K d))^+2.
pose B := (z+M)*e.
have hx : pi <= x <= up by apply/andP; split; exact: ltW.
have mx := bound x hx.
have mp := le_trans (normr_ge0 _) mx.
have ep : 0 <= e := sqr_ge0 _.
have sp := addr_ge0 (ltW zp) mp.
have bp : 0 <= B := mulr_ge0 sp ep.
pose n := Num.Def.archi_bound (B/z).
have growth : B < z*n%:R.
  have le : B/z < n%:R := archi_boundP (divr_ge0 bp (ltW zp)).
  by move: le; rewrite ltr_pdivrMr // mulrC.
have [cf [intF pos]] := aer_fit_fejer_continuous n x.
have cz := aer_fit_scalar_product (@aer_fit_scalar_constant R z) cf.
have cg := aer_fit_scalar_product cont cf.
have cv := aer_fit_scalar_difference cz cg.
have upper (t : R) (hit : pi <= t <= up) :
    z*F n (x-t)-g t*F n (x-t) <= B.
  rewrite -mulrBl.
  case: (ltrP `|x-t| d)=> dist.
  - have h : mdist (x : line) t < r
      by rewrite real_line_metric_distanceE; exact (lt_le_trans dist dr).
    have lt : z < g t := low t h.
    apply: le_trans _ bp.
    by rewrite mulrC; apply: mulr_ge0_le0 (pos t) _; rewrite subr_le0 ltW.
  have tail : `|x-t| <= len-d.
    move/andP: hit=> [lo hi]; rewrite ler_norml; apply/andP; split; lra.
  have gt := bound t hit.
  have cap := aer_fit_fejer_away n dp dist tail.
  have hi : -g t <= M by apply: le_trans (ler_norm _) _; rewrite normrN.
  apply: le_trans (ler_wpM2r (pos t) (lerD (le_refl z) hi)) _.
  exact (ler_wpM2l sp cap).
have mono : forall v w : R, v <= w -> v <= w by [].
have var : curve_locally_finite_variation ((fun x : R => x) : R -> line).
  exact (monotone_locally_finite_variation mono).
have eqn : I (fun t => z*F n (x-t)-g t*F n (x-t)) <= B*(up-pi) :=
  @stieltjes_integral_upper_bound R _ var mono _ B pi up cv ab upper.
rewrite (diff cz cg) (times _ cf) intF zero subr0 [up]addrC addrK mulrA in eqn.
have lp := addr_gt0 pp pp.
by move: eqn; rewrite (ler_pM2r lp) leNgt growth.
Qed.

(** Source for [aer_fit_fejer_scalar]: blueprint eq:ce:inverse.
    Apply the one-sided estimate with both signs. *)
Theorem aer_fit_fejer_scalar (g : R -> R) x M :
  sc g -> (forall t, pi <= t <= up -> `|g t| <= M) ->
  pi < x < up ->
  (forall n, I (fun t => g t*F n (x-t)) = 0) ->
  g x = 0.
Proof.
move=> cont bound hit zero.
apply/eqP; rewrite eq_le (aer_fit_fejer_nonpositive cont bound hit zero) /=.
have cg := aer_fit_scalar_product (@aer_fit_scalar_constant R (-1)) cont.
have bd t (ht : pi <= t <= up) : `|-1*g t| <= M
  by rewrite mulN1r normrN; exact (bound t ht).
have neg n : I (fun t => -1*g t*F n (x-t)) = 0.
  have same : (fun t => -1*g t*F n (x-t)) = (fun t => -1*(g t*F n (x-t)))
    by apply: funext=> t; ring.
  have cf := (aer_fit_fejer_continuous n x).1.
  by rewrite same (times _ (aer_fit_scalar_product cont cf)) zero mulr0.
by move: (aer_fit_fejer_nonpositive cg bd hit neg); rewrite mulN1r oppr_le0.
Qed.
(** Source for [aer_fit_fourier_unique]: blueprint eq:ce:inverse.
    Vanishing Fourier coefficients force a bounded continuous
    function to vanish in the interior of the period. *)
Theorem aer_fit_fourier_unique f x M :
  ct f -> (forall t, pi <= t <= up -> N (f t) <= M) ->
  (forall k : int, J (fun t => f t*P (k%:~R*t)) = 0) ->
  pi < x < up -> f x = 0.
Proof.
move=> cf bound vanish hit.
have all n : J (fun t => f t*emb (F n (x-t))) = 0.
  have moments k : J (fun t => f t*P (k%:~R*t)) =
      if k == 0 then (0:C) else 0 by rewrite vanish if_same.
  by rewrite (aer_fit_fejer_moment n x cf moments).2 mulr0.
apply: coordinates_injective.
- rewrite re_zero.
  have rb t (inT : pi <= t <= up) :=
    le_trans (complex_modulus_real_part_bound _) (bound t inT).
  apply: (aer_fit_fejer_scalar cf.1 rb hit)=> n.
  have eqn := congr1 re (all n).
  have same : (fun t => re (f t*emb (F n (x-t)))) =
      (fun t => re (f t)*F n (x-t)).
    by apply: funext=> t; rewrite ![_ * emb _]mulrC (complex_re_scale law) mulrC.
  by rewrite aer_fit_integral_real same re_zero in eqn.
rewrite im_zero.
have ib t (inT : pi <= t <= up) :=
  le_trans (complex_modulus_imaginary_part_bound _) (bound t inT).
apply: (aer_fit_fejer_scalar cf.2 ib hit)=> n.
have eqn := congr1 im (all n).
have same : (fun t => im (f t*emb (F n (x-t)))) =
    (fun t => im (f t)*F n (x-t)).
  by apply: funext=> t; rewrite ![_ * emb _]mulrC (complex_im_scale law) mulrC.
by rewrite aer_fit_integral_imaginary same im_zero in eqn.
Qed.
End FitFejerUniqueness.
