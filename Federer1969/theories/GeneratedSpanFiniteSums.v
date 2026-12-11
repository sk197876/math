(** Federer (1969), 4.1.32, p. 393: the
    real polyhedral version starts from a finite
    real combination of original integral chains.
    Derive finite expressions from the independently
    specified least-span law of 4.1.22, p. 379;
    do not inspect the opaque span witness.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets.
From Federer Require Import ModuleQuotient GeneratedLinearSubspaceUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [has_finite_real_generator_sum]: the
    finite real coefficient expression used as a
    witness in the last proposition of 4.1.32,
    p. 393. It does not define the
    original span or any topological closure. *)
Definition has_finite_real_generator_sum (R:fieldType) (V:lmodType R)
    (D:set V) (v:V):Prop:=
  exists s:seq (R*V),(forall p,p\in s->D p.2) /\
    v=\sum_(p<-s) p.1*:p.2.

(** Source for [generated_linear_span_finite_real_sum]:
    the original least real span consists exactly
    of finite real generator combinations, supporting
    the real-cell conclusion in Federer 4.1.32,
    p. 393. Coefficients may be zero or
    negative before the geometric refinement. *)
Theorem generated_linear_span_finite_real_sum (R:fieldType) (V:lmodType R)
    (D:set V) (S:subspace V) (hSpan:is_generated_linear_subspace D S):
  forall v,S v<->has_finite_real_generator_sum D v.
Proof.
pose Good:=has_finite_real_generator_sum D.
have hZero:Good 0.
  exists [::];split;first by move=>p;rewrite in_nil.
  by rewrite big_nil.
have hAdd:forall x y:V,Good x->Good y->Good (x+y).
  move=>x y [s [hS hX]] [t [hT hY]].
  exists (s++t);split.
  - move=>p;rewrite mem_cat=>/orP [hs|ht].
    + exact:hS p hs.
    + exact:hT p ht.
  - by rewrite big_cat -hX -hY.
have hScale:forall (c:R) (x:V),Good x->Good (c*:x).
  move=>c x [s [hS hX]].
  exists [seq (c * p.1, p.2) | p <- s]; split.
  - move=>p /mapP [q hq ->];exact:hS q hq.
  - rewrite big_map /= hX scaler_sumr.
    apply: eq_bigr=> p _; by rewrite scalerA.
pose GoodSpace:=@Subspace R V Good hZero hAdd hScale.
have hContains:D `<=` GoodSpace.
  move=>d hd;exists [::(1,d)];split.
  - move=>p;rewrite in_cons in_nil orbF=>/eqP ->;exact:hd.
  - by rewrite big_cons big_nil addr0 scale1r.
move=> v; split; first exact: (@generated_linear_subspace_least R V D S hSpan GoodSpace hContains v).
move=>[s [hD ->]].
elim: s hD=> [|[c x] s ih] hD.
- rewrite big_nil; exact: subspace_zero.
- rewrite big_cons /=; apply: subspace_add.
  + have hx : D x := @hD (c,x) (mem_head _ _).
    exact: (@subspace_scale R V S c x (@generated_linear_subspace_contains R V D S hSpan x hx)).
  + apply: ih=> p hp; apply: (@hD p).
    by rewrite in_cons hp orbT.
Qed.
