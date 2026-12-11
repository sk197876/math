(** Federer (1969), 4.1.32, p. 392: the
    displayed central projection is projective on its
    original positive last-coordinate halfspace. Its
    parameter is the positive denominator-weighted ratio.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra ring.
From Federer Require Import GrassmannAbbreviations ProjectiveSegmentMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [projective_central_projection]: the
    original f(x)=(x_1/x_(n+1),...,x_n/x_(n+1)),
    Federer 4.1.32, p. 392. Only values on
    the positive last-coordinate halfspace are used. *)
Definition projective_central_projection (R:realType) n
    (x:R_n R n.+1):R_n R n:=
  [ffun i=>x (lift ord_max i)/x ord_max].

(** Source for [projective_central_positive_segment]:
    every original segment stays in the positive
    source halfspace, Federer 4.1.32, p. 392. *)
Lemma projective_central_positive_segment (R:realType) n
    (u v:R_n R n.+1) s:
  0<u ord_max->0<v ord_max->0<=s->s<=1->
    0<((1-s)*:u+s*:v) ord_max.
Proof.
move=>hu hv hs0 hs1.
rewrite !ffunE.
change (is_true (0 < (1-s)*u ord_max+s*v ord_max)).
case hS:(s==1).
- move/eqP:hS=>->;by rewrite subrr mul0r mul1r add0r.
- have hsLt:s<1 by rewrite lt_neqAle hS hs1.
  have hPositive:0<1-s by rewrite subr_gt0.
  have hFirst:=mulr_gt0 hPositive hu.
  have hSecond:=mulr_ge0 hs0 (ltW hv).
  lra.
Qed.

(** Source for [central_projection_projective]: every
    central projection displayed in Federer 4.1.32,
    p. 392, satisfies the original segment-image
    inclusion. No local Lipschitz conclusion is inferred
    from the segment predicate. Dimension zero is included. *)
Theorem central_projection_projective (R:realType) n:
  is_projective_on (fun x:R_n R n.+1=>0<x ord_max)
    (@projective_central_projection R n).
Proof.
move=>u v hu hv s hs0 hs1.
pose d:=(1-s)*u ord_max+s*v ord_max.
have hD:0<d.
  have h:=@projective_central_positive_segment R n u v s hu hv hs0 hs1.
  rewrite !ffunE in h.
  exact h.
pose t:=s*v ord_max/d.
have hNumerator:0<=s*v ord_max:=mulr_ge0 hs0 (ltW hv).
have hLeft:0<=(1-s)*u ord_max.
  apply:mulr_ge0;[by rewrite subr_ge0|exact:ltW hu].
exists t;split.
- exact:divr_ge0 hNumerator (ltW hD).
- split.
  + rewrite /t ler_pdivrMr // mul1r /d;lra.
  + apply/ffunP=>i; rewrite /projective_central_projection !ffunE.
    change (((1-s)*u (lift ord_max i)+s*v (lift ord_max i))/d =
      (1-t)*(u (lift ord_max i)/u ord_max)+t*(v (lift ord_max i)/v ord_max)).
    rewrite /t /d.
    field; by rewrite ?(gt_eqF hu) ?(gt_eqF hv) ?(gt_eqF hD).
Qed.
