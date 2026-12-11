(** Federer (1969), 4.1.32, p. 392: every
    monotone real map is projective, even when it
    has jumps. This is solely the original segment
    predicate; no local Lipschitz conclusion is asserted.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra ring.
From Federer Require Import ProjectiveSegmentMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [projective_scalar_between]: a number
    between the two endpoint values belongs to their
    original closed segment, supporting the monotone-map
    assertion in Federer 4.1.32, p. 392. *)
Lemma projective_scalar_between (R:realType) (a b z:R):
  ((a<=z /\z<=b)\/(b<=z /\z<=a))->
  exists t:R,0<=t /\t<=1 /\z=(1-t)*a+t*b.
Proof.
have hOrdered (lo hi y:R):lo<=y->y<=hi->
    exists t:R,0<=t /\t<=1 /\y=(1-t)*lo+t*hi.
  move=>ha hb;case hAB:(lo==hi).
  - move/eqP:hAB=>hEq.
    have hAZ:lo=y by apply/eqP;rewrite eq_le;apply/andP;split=>//;by rewrite hEq.
    exists 0;split;first exact:lexx.
    split;first exact:ler01.
    by rewrite subr0 mul1r mul0r addr0 hAZ.
  - have hLt:lo<hi by rewrite lt_neqAle hAB;exact:le_trans ha hb.
    have hDen:0<hi-lo by rewrite subr_gt0.
    exists ((y-lo)/(hi-lo));split.
    + have hNumerator:0<=y-lo by rewrite subr_ge0.
      exact:divr_ge0 hNumerator (ltW hDen).
    + split.
      * by rewrite ler_pdivrMr // mul1r lerD2r.
      * field; by rewrite (gt_eqF hDen).
move=>[[ha hb]|[hb ha]].
- exact:hOrdered a b z ha hb.
- have [t [ht0 [ht1 hValue]]]:=hOrdered b a z hb ha.
  exists (1-t);split;first by rewrite subr_ge0.
  split;first by lra.
  rewrite hValue;ring.
Qed.

(** Source for [projective_nondecreasing_scalar]: an
    arbitrary nondecreasing real function preserves endpoint
    segments, Federer 4.1.32, p. 392. *)
Theorem projective_nondecreasing_scalar (R:realType) (f:R^o->R^o):
  (forall a b,a<=b->f a<=f b)->is_projective_on (fun _:R^o=>True) f.
Proof.
move=>hMonotone u v _ _ s hs0 hs1.
pose w:=(1-s)*u+s*v.
have hBetween:(u<=w /\w<=v)\/(v<=w /\w<=u).
  have hOne : 0<=1-s by rewrite subr_ge0.
  case: (leP u v)=>hUV.
  - have hLower := ler_wpM2l hs0 hUV.
    have hUpper := ler_wpM2l hOne hUV.
    left; split; rewrite /w; nra.
  - have hLower := ler_wpM2l hOne (ltW hUV).
    have hUpper := ler_wpM2l hs0 (ltW hUV).
    right; split; rewrite /w; nra.
have hImageBetween:(f u<=f w /\f w<=f v)\/(f v<=f w /\f w<=f u).
  case:hBetween=>[[huw hwv]|[hvw hwu]].
  - left;split;exact:hMonotone.
  - right;split;exact:hMonotone.
have [t [ht0 [ht1 hValue]]]:=projective_scalar_between hImageBetween.
exists t;split=>//;split=>//;exact:hValue.
Qed.

(** Source for [projective_nonincreasing_scalar]: the
    decreasing alternative of monotone is retained as well,
    Federer 4.1.32, p. 392. *)
Theorem projective_nonincreasing_scalar (R:realType) (f:R^o->R^o):
  (forall a b,a<=b->f b<=f a)->is_projective_on (fun _:R^o=>True) f.
Proof.
move=>hMonotone.
have hNegative:is_projective_on (fun _:R^o=>True) (fun a=>-f a).
  apply:projective_nondecreasing_scalar=>a b hab.
  by rewrite lerN2;exact:hMonotone a b hab.
move=>u v hu hv s hs0 hs1.
have [t [ht0 [ht1 hValue]]]:=hNegative u v hu hv s hs0 hs1.
exists t;split=>//;split=>//.
have h:=congr1 -%R hValue.
rewrite !scalerN opprD !opprK in h.
exact:h.
Qed.

(** Source for [projective_monotone_scalar]: both
    original monotone alternatives give the projective
    condition, Federer 4.1.32, p. 392. *)
Theorem projective_monotone_scalar (R:realType) (f:R^o->R^o):
  ((forall a b,a<=b->f a<=f b)\/(forall a b,a<=b->f b<=f a))->
    is_projective_on (fun _:R^o=>True) f.
Proof.
case=>hMonotone;[exact:projective_nondecreasing_scalar hMonotone|
  exact:projective_nonincreasing_scalar hMonotone].
Qed.
