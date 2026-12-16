(** MK2, Corollary 3.17. Extend a curve with continuous
    endpoint derivatives by matching quadratic
    polynomials. The extension realises the one-sided
    derivatives used in the closed interval statement. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealMetricBackground RealNormUP NormedDerivativeRemainder
  NormedCurveDerivativeUP RealCurveDerivativeUP LebesgueScalarMeasure MeasureAlmostUP.
From MK2 Require Import ReachClosedScalarVelocity ReachContinuousVelocity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachScalarPatch.
Variable R : realType.
Local Notation U := (real_line_metric R).
Local Notation I := (`[0,1] : set U).
Local Notation AE F := (measure_almost_everywhere_on (@lebesgue_scalar_measure R) I F).
Local Notation Lip f L := (forall s t : U, `|f s-f t|<=L*`|s-t|).
Local Notation CtsAt f x :=
  (forall e : R, 0<e -> exists r : R, 0<r /\
    forall y : U, 0<=y<=1 -> `|y-x|<r -> `|f y-f x|<e).

Definition mk2_quadratic_endpoint (x a b c t : R) :=
  a+b*(t-x)+c*(t-x)^+2/2.

Definition mk2_scalar_endpoint_patch (f v : U -> R) (c0 c1 : R) (t : U) :=
  if t<0 then mk2_quadratic_endpoint 0 (f 0) (v 0) c0 t
  else if 1<t then mk2_quadratic_endpoint 1 (f 1) (v 1) c1 t
  else f t.

Definition mk2_scalar_endpoint_patch_velocity (v : U -> R) (c0 c1 : R) (t : U) :=
  if t<0 then v 0+c0*t
  else if 1<t then v 1+c1*(t-1)
  else v t.

Local Lemma scalar_displacement_error_derivative (f : U->R) t z :
  (forall eps : R, 0<eps -> exists r : R, 0<r /\
    forall h : R, `|h|<r -> `|f (t+h)-f t-z*h|<=eps*`|h|) ->
  has_real_curve_derivative f t z.
Proof.
move=> hErr; apply/(scalar_normed_curve_derivative f t z).
apply: (normed_derivative_from_displacement_error (@scalar_absolute_value_norm R)).
move=> eps he; have [d [hd hB]] := hErr eps he.
exists d; split=> // h hh.
change (`|f (t+h)-f t-h*z|<=eps*`|h|).
by rewrite [h*z]mulrC; exact: hB.
Qed.

Local Lemma quadratic_endpoint_approximation (x a b c t : R) eps :
  0<eps -> exists d : R, 0<d /\ forall h, `|h|<d ->
    `|mk2_quadratic_endpoint x a b c (t+h)-mk2_quadratic_endpoint x a b c t
      -(b+c*(t-x))*h| <= eps*`|h|.
Proof.
move=> he.
pose M := `|c|+1.
have hM : 0<M by have h := normr_ge0 c; rewrite /M; lra.
pose d := eps/M.
have hd : 0<d by rewrite /d divr_gt0.
exists d; split=> // h hh.
have heq : mk2_quadratic_endpoint x a b c (t+h)-mk2_quadratic_endpoint x a b c t
    -(b+c*(t-x))*h = (c*h/2)*h.
  rewrite /mk2_quadratic_endpoint.
  have hTwo : (2:R)^-1*2 = 1 by rewrite mulVf ?pnatr_eq0.
  nra.
have hN2 : (0:R)<=2^-1 by rewrite invr_ge0 ler0n.
have hHalf : (2:R)^-1<=1 by rewrite invf_le1 ?ler1n.
rewrite heq !normrM (ger0_norm hN2).
apply: (ler_wpM2r (normr_ge0 h)).
have hAbs : `|h|*M<eps by move: hh; rewrite /d ltr_pdivlMr.
apply: le_trans _ (ltW hAbs).
have hCap : `|c|*`|h|*2^-1<=`|c|*`|h|.
  have hB := ler_wpM2l (mulr_ge0 (normr_ge0 c) (normr_ge0 h)) hHalf.
  by rewrite mulr1 in hB.
have hC0 : `|c|<=M by rewrite /M lerDl ler01.
have hCap2 := ler_wpM2l (normr_ge0 h) hC0.
have hB : `|c|*`|h|<=`|h|*M by rewrite mulrC; exact: hCap2.
exact: le_trans hCap hB.
Qed.

Local Lemma scalar_curve_derivative_local_equal (F f:U->R) x z d :
  0<d -> (forall h, `|h|<d -> F (x+h)=f (x+h)) ->
  has_real_curve_derivative f x z -> has_real_curve_derivative F x z.
Proof.
move=> hd hEq hDer eps he.
have hx : F x=f x by have h := hEq 0; rewrite addr0 normr0 in h; exact: h hd.
have [r [hr hB]] := hDer eps he.
exists (Num.min d r); split; first by rewrite lt_min hd hr.
move=> h /andP [hh0 hh].
have /andP [hhd hhr] : (`|h|<d) && (`|h|<r) by move: hh; rewrite lt_min.
by rewrite hx hEq; [apply: hB; rewrite hh0 hhr|].
Qed.

Theorem mk2_scalar_endpoint_patch_derivative (f v : U -> R) (L c0 c1 : R) :
  0<=L -> Lip f L -> AE [set t | has_real_curve_derivative f t (v t)] ->
  (forall x, 0<=x<=1 -> CtsAt v x) ->
  forall t : U, has_real_curve_derivative (mk2_scalar_endpoint_patch f v c0 c1) t
    (mk2_scalar_endpoint_patch_velocity v c0 c1 t).
Proof.
move=> hL hLip hDer hC t.
pose F := mk2_scalar_endpoint_patch f v c0 c1.
pose V := mk2_scalar_endpoint_patch_velocity v c0 c1.
pose Q0 := mk2_quadratic_endpoint 0 (f 0) (v 0) c0.
pose Q1 := mk2_quadratic_endpoint 1 (f 1) (v 1) c1.
have hLeft x : x<0 -> F x=Q0 x by move=> hx; rewrite /F /mk2_scalar_endpoint_patch hx.
have hRight x : 1<x -> F x=Q1 x.
  move=> hx; have hx0 : 0<=x := le_trans ler01 (ltW hx).
  by rewrite /F /mk2_scalar_endpoint_patch (le_gtF hx0) hx.
have hMid x (hx : 0<=x<=1) : F x=f x.
  by have /andP [h0 h1] := hx; rewrite /F /mk2_scalar_endpoint_patch (le_gtF h0) (le_gtF h1).
have hQ0 x : has_real_curve_derivative Q0 x (v 0+c0*x).
  apply: scalar_displacement_error_derivative=> eps he.
  have h := @quadratic_endpoint_approximation 0 (f 0) (v 0) c0 x eps he.
  by rewrite /Q0 subr0 in h.
have hQ1 x : has_real_curve_derivative Q1 x (v 1+c1*(x-1)).
  apply: scalar_displacement_error_derivative=> eps he.
  exact: (@quadratic_endpoint_approximation 1 (f 1) (v 1) c1 x eps he).
change (has_real_curve_derivative F t (V t)).
case: (ltP t 0)=> [ht|ht0].
- have hV : V t=v 0+c0*t by rewrite /V /mk2_scalar_endpoint_patch_velocity ht.
  rewrite hV; apply: (@scalar_curve_derivative_local_equal F Q0 t _ (-t)).
  + by rewrite oppr_gt0.
  + move=> h hh; apply: hLeft.
    have hMax := le_lt_trans (ler_norm h) hh; lra.
  + exact: hQ0.
case: (ltP 1 t)=> [ht|ht1].
- have hV : V t=v 1+c1*(t-1).
    by rewrite /V /mk2_scalar_endpoint_patch_velocity (le_gtF ht0) ht.
  rewrite hV; apply: (@scalar_curve_derivative_local_equal F Q1 t _ (t-1)).
  + by rewrite subr_gt0.
  + move=> h hh; apply: hRight.
    have hMax := le_lt_trans (ler_norm (-h)) (ltac:(by rewrite normrN) : `|-h|<t-1).
    lra.
  + exact: hQ1.
have hIn : 0<=t<=1 by rewrite ht0 ht1.
have hV : V t=v t.
  by rewrite /V /mk2_scalar_endpoint_patch_velocity (le_gtF ht0) (le_gtF ht1).
rewrite hV.
case: (eqVneq t 0) hIn ht0 ht1=> [->|ht0ne] hIn ht0 ht1.
- apply: scalar_displacement_error_derivative=> eps he.
  have [d [hd hD]] := @mk2_closed_scalar_velocity_error R f v L 0 hL hLip hDer hIn (hC _ hIn) eps he.
  have [d0 [hd0 hD0]] := @quadratic_endpoint_approximation 0 (f 0) (v 0) c0 0 eps he.
  pose r := Num.min 1 (Num.min d d0).
  exists r; split; first by rewrite /r !lt_min ltr01 hd hd0.
  move=> h; rewrite /r !lt_min=> /andP [hh1 /andP [hhD hhD0]].
  rewrite add0r (hMid 0 hIn).
  case: (ltP h 0)=> [hh|hh].
  + rewrite hLeft //.
    have hAt : Q0 0=f 0 by rewrite /Q0 /mk2_quadratic_endpoint subr0 expr0n // !mulr0 mul0r !addr0.
    have hb := hD0 h hhD0.
    change (is_true (`|Q0 (0+h)-Q0 0-(v 0+c0*(0-0))*h|<=eps*`|h|)) in hb.
    by rewrite hAt add0r subrr mulr0 addr0 in hb.
  + have hh' : 0<=h<=1.
      rewrite hh; apply: ltW; exact: le_lt_trans (ler_norm h) hh1.
    rewrite (hMid h hh').
    by move: (hD h hh' (ltac:(by rewrite subr0))); rewrite subr0.
case: (eqVneq t 1) hIn ht0 ht1=> [->|ht1ne] hIn ht0 ht1.
- apply: scalar_displacement_error_derivative=> eps he.
  have [d [hd hD]] := @mk2_closed_scalar_velocity_error R f v L 1 hL hLip hDer hIn (hC _ hIn) eps he.
  have [d1 [hd1 hD1]] := @quadratic_endpoint_approximation 1 (f 1) (v 1) c1 1 eps he.
  pose r := Num.min 1 (Num.min d d1).
  exists r; split; first by rewrite /r !lt_min ltr01 hd hd1.
  move=> h; rewrite /r !lt_min=> /andP [hh1 /andP [hhD hhD1]].
  rewrite (hMid 1 hIn).
  case: (ltP 1 (1+h))=> [hh|hh].
  + rewrite hRight //.
    have hb := hD1 h hhD1.
    have hAt : Q1 1=f 1 by rewrite /Q1 /mk2_quadratic_endpoint subrr expr0n // !mulr0 mul0r !addr0.
    change (is_true (`|Q1 (1+h)-Q1 1-(v 1+c1*(1-1))*h|<=eps*`|h|)) in hb.
    by rewrite hAt subrr mulr0 addr0 in hb.
  + have hh' : 0<=1+h<=1.
      apply/andP; split; last exact hh.
      have hb := le_lt_trans (ler_norm (-h)) (ltac:(by rewrite normrN) : `|-h|<1).
      lra.
    rewrite (hMid (1+h) hh').
    have hOff : 1+h-1=h by rewrite addrAC subrr add0r.
    have hb := hD (1+h) hh' (ltac:(by rewrite hOff)).
    by rewrite hOff in hb.
have ht : 0<t<1 by rewrite 2!lt_neqAle [0==t]eq_sym ht0ne ht1ne ht0 ht1.
apply: (@scalar_curve_derivative_local_equal F f t _ (Num.min t (1-t))).
- by rewrite lt_min (andP ht).1 subr_gt0 (andP ht).2.
- move=> h; rewrite lt_min=> /andP [hh0 hh1].
  apply: hMid; apply/andP; split.
  + have hn := ler_norm (-h); rewrite normrN in hn; lra.
  + have hn := ler_norm h; lra.
- exact: (@mk2_lipschitz_curve_derivative_continuous_representative R f v L t hL hLip hDer ht (hC _ hIn)).
Qed.
End ReachScalarPatch.
