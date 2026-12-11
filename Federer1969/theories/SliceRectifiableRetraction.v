(** Federer (1969), 4.3.8 (1), p. 444, supplied proof detail for "every
    bounded Baire form phi of degree n on R^n": the radial retraction
    r_B(v) = (B / max(B, N(v))) v of a normed space onto the closed
    ball {v : N(v) <= B}, with B > 0.  It is 2-Lipschitzian, hence
    continuous (2.2.7, p. 64), fixes the ball, and maps into it.  It
    truncates Baire forms in the induction over the Baire class
    (2.2.15, p. 70) used for 4.3.8 (1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import RealNormUP NormMetric NormMetricContinuity
  LipschitzUP MetricLocalLipschitzContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableRetraction.
Variable R:realType.
Variable V:lmodType R.
Variable N:V->R.
Hypothesis hN:is_real_norm N.
Variable B:R.
Hypothesis hB:0<B.
Local Notation s t:=(B/Num.max B t).

(** Source for [slice_rectifiable_retraction]: the radial retraction
    onto the ball {v : N(v) <= B}, a supplied detail of the induction
    over bounded Baire forms in Federer 4.3.8 (1), p. 444 (Baire
    functions, 2.2.15, p. 70).  Definition. *)
Definition slice_rectifiable_retraction (v:V):V:=s (N v)*:v.
Local Notation r:=slice_rectifiable_retraction.

(** Source for [slice_rectifiable_retraction_factor_unit]: the factor
    B / max(B, t) of the retraction lies in [0, 1], supplied detail
    for Federer 4.3.8 (1), p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_retraction_factor_unit t:0<=s t<=1.
Proof.
have hM:B<=Num.max B t by rewrite le_max lexx.
have hM0:0<Num.max B t by exact:(lt_le_trans hB hM).
rewrite divr_ge0 ?(ltW hB) ?(ltW hM0) //=.
by rewrite ler_pdivrMr // mul1r.
Qed.

(** Source for [slice_rectifiable_retraction_factor_bound]: for
    0 <= a <= b, 0 <= s(a) - s(b) and (s(a) - s(b)) a <= b - a with
    s(t) = B / max(B, t), supplied detail for Federer 4.3.8 (1),
    p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_retraction_factor_bound a b:0<=a->a<=b->
  0<=s a-s b /\ (s a-s b)*a<=b-a.
Proof.
move=>ha hab.
have[hbB|hBb]:=leP b B.
  have haB:a<=B:=le_trans hab hbB.
  by rewrite !max_l // subrr mul0r subr_ge0.
have hb0:0<b:=lt_trans hB hBb.
have hq:B/b*b=B by rewrite divfK // gt_eqF.
have hq1:B/b<=1 by rewrite ler_pdivrMr // mul1r ltW.
have hq0:0<=B/b by rewrite divr_ge0 // ltW.
have[haB|hBa]:=leP a B.
  rewrite divff ?gt_eqF //.
  split;first by rewrite subr_ge0.
  move:hq hq1 hq0;set q:=B/b=>hq hq1 hq0;nra.
have ha0:0<a:=lt_trans hB hBa.
have hp:B/a*a=B by rewrite divfK // gt_eqF.
move:hq hq1 hq0 hp;set q:=B/b;set p:=B/a=>hq hq1 hq0 hp.
have hp0:0<=p by rewrite /p divr_ge0 // ltW.
by split;nra.
Qed.

(** Source for [slice_rectifiable_retraction_bound]: N(r_B(v)) <= B,
    supplied detail for Federer 4.3.8 (1), p. 444.  Supporting
    lemma. *)
Lemma slice_rectifiable_retraction_bound v:N (r v)<=B.
Proof.
have/andP[h0 _]:=slice_rectifiable_retraction_factor_unit (N v).
rewrite /r (real_seminorm_scale hN.1) ger0_norm //.
have hM:B<=Num.max B (N v) by rewrite le_max lexx.
have hM0:0<Num.max B (N v) by exact:(lt_le_trans hB hM).
rewrite mulrAC ler_pdivrMr // ler_pM2l //.
by rewrite le_max lexx orbT.
Qed.

(** Source for [slice_rectifiable_retraction_fixed]: r_B(v) = v
    whenever N(v) <= B, supplied detail for Federer 4.3.8 (1), p. 444.
    Supporting lemma. *)
Lemma slice_rectifiable_retraction_fixed v:N v<=B->r v=v.
Proof.
by move=>hv;rewrite /r max_l // divff ?gt_eqF // scale1r.
Qed.

(** Source for [slice_rectifiable_retraction_lipschitz]:
    N(r_B(v) - r_B(w)) <= 2 N(v - w), supplied detail for Federer
    4.3.8 (1), p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_retraction_lipschitz v w:
  N (r v-r w)<=2*N (v-w).
Proof.
have hS:=hN.1.
suff hKey:forall v w,N w<=N v->N (r v-r w)<=2*N (v-w).
  have[hwv|hvw]:=leP (N w) (N v);first exact:hKey.
  rewrite real_seminorm_subtract // [N (v-w)]real_seminorm_subtract //.
  exact:(hKey w v (ltW hvw)).
move=>{}v {}w hwv.
have[hd1 hd2]:=slice_rectifiable_retraction_factor_bound
  (real_seminorm_nonnegative hS w) hwv.
have[hv0 hv1]:=andP (slice_rectifiable_retraction_factor_unit (N v)).
have->:r v-r w=s (N v)*:(v-w)-(s (N w)-s (N v))*:w.
  by rewrite /r scalerBr scalerBl opprB addrA subrK.
apply:(le_trans (real_seminorm_triangle hS _ _)).
rewrite real_seminorm_negate // !(real_seminorm_scale hS).
rewrite (ger0_norm hv0) (ger0_norm hd1).
have hD:=real_norm_difference_bound hN v w.
have hvw0:=real_seminorm_nonnegative hS (v-w).
have:s (N v)*N (v-w)<=N (v-w) by rewrite ler_piMl.
lra.
Qed.

(** Source for [slice_rectifiable_retraction_continuous]: r_B is
    continuous on the normed space, Federer 2.2.7, p. 64 (Lipschitzian
    maps), supplied detail for 4.3.8 (1), p. 444.  Supporting
    lemma. *)
Lemma slice_rectifiable_retraction_continuous:
  continuous (fun v:real_norm_metric_space hN=>
    (r v:real_norm_metric_space hN)).
Proof.
apply:metric_local_lipschitz_continuous_whole=>x _.
exists setT;split;first exact:filterT.
exists 2;split=>//;split=>// y z _ _.
rewrite !real_norm_metric_distanceE.
exact:slice_rectifiable_retraction_lipschitz.
Qed.
End SliceRectifiableRetraction.
