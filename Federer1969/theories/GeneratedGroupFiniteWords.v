(** Federer (1969), 4.1.32, p. 393: the
    finite cell refinement starts from finitely many
    actual simplex generators and their signs.
    The independently specified generated subgroup of
    4.1.22, p. 379, has such finite witnesses
    by its least-subgroup law. This theorem does
    not replace the original opaque subgroup by a
    word construction.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets.
From Federer Require Import TopologicalGroupUP GeneratedAdditiveSubgroupUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [is_signed_generator_letter]: one
    original generator or its additive inverse,
    supporting finite refinements in 4.1.32,
    p. 393. This is a witness predicate,
    not a new polyhedral carrier. *)
Definition is_signed_generator_letter (V:zmodType) (D:set V) (v:V):Prop:=
  D v \/exists d,D d /\v= -d.

(** Source for [has_finite_signed_generator_sum]: a
    finite witness for membership in an original
    generated additive group, supporting 4.1.32,
    p. 393. The empty word sums to zero. *)
Definition has_finite_signed_generator_sum (V:zmodType) (D:set V) (v:V):Prop:=
  exists s:seq V,(forall w,w\in s->is_signed_generator_letter D w) /\
    v=\sum_(w<-s) w.

(** Source for [generated_additive_group_finite_signed_sum]:
    every member of the original independently specified
    generated group has a finite signed generator
    expression, supporting Federer's final finite cell
    decomposition in 4.1.32, p. 393. *)
Theorem generated_additive_group_finite_signed_sum (V:zmodType)
    (D G:set V) (hG:is_generated_additive_subgroup D G):
  forall v,G v<->has_finite_signed_generator_sum D v.
Proof.
have hWords:is_subgroup (fun x y:V=>x+y) (fun x=>-x) 0
    (has_finite_signed_generator_sum D).
  constructor.
  - exists [::];split;first by move=>w;rewrite in_nil.
    by rewrite big_nil.
  - move=>x y [s [hS hX]] [t [hT hY]].
    exists (s++t);split.
    + move=>w;rewrite mem_cat=>/orP [hs|ht].
      * exact:hS w hs.
      * exact:hT w ht.
    + by rewrite big_cat -hX -hY.
  - move=>x [s [hS hX]].
    exists [seq -w|w<-s];split.
    + move=>w /mapP [v hv ->].
      case:(hS v hv)=>[hD|[d [hd ->]]].
      * right;exists v;by split.
      * left;by rewrite opprK.
    + by rewrite big_map /= sumrN -hX.
have hContains:D `<=` has_finite_signed_generator_sum D.
  move=>d hd;exists [::d];split.
  - move=>v;rewrite in_cons in_nil orbF=>/eqP ->;by left.
  - by rewrite big_cons big_nil addr0.
move=>v;split.
- exact (@generated_additive_subgroup_least V D G hG
    (has_finite_signed_generator_sum D) hWords hContains v).
- move=>[s [hS ->]].
  have hLetter w:is_signed_generator_letter D w->G w.
    move=>[hD|[d [hD ->]]].
    + exact:generated_additive_subgroup_contains hG w hD.
    + exact (@TopologicalGroupUP.subgroup_inv V (fun x y:V=>x+y) (fun x=>-x)
        0 G (generated_additive_subgroup_subgroup hG) d
        (@generated_additive_subgroup_contains V D G hG d hD)).
  have hAll:all (fun w=>asbool (G w)) s.
    apply/allP=>w hw;apply/asboolP;exact:hLetter (hS w hw).
  clear hS; move:hAll; elim:s=>[|w s ih] /=.
  * move=>_;rewrite big_nil;exact:subgroup_unit (generated_additive_subgroup_subgroup hG).
  * move/andP=>[/asboolP hw hs];rewrite big_cons.
    exact (@TopologicalGroupUP.subgroup_mul V (fun x y:V=>x+y) (fun x=>-x)
      0 G (generated_additive_subgroup_subgroup hG) w _ hw (ih hs)).
Qed.
