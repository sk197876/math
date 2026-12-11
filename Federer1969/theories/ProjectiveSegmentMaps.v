(** Federer (1969), 4.1.32, p. 392: the original
    projective condition is preservation of each closed
    segment as a subset of the endpoint segment.
    It is independent of continuity or local Lipschitz
    regularity.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import AffineMaps InnerConvex ConvexHull.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [is_projective_on]: the displayed segment
    inclusion immediately before the definition of projective
    on A in Federer 4.1.32, p. 392. The
    output parameter may differ from the input parameter. *)
Definition is_projective_on (R:realType) (X Y:lmodType R)
    (A:set X) (f:X->Y):Prop:=
  forall u v,A u->A v->forall s:R,0<=s->s<=1->
    exists t:R,0<=t /\t<=1 /\
      f ((1-s)*:u+s*:v)=(1-t)*:f u+t*:f v.

(** Source for [projective_affine_map]: every affine
    map is projective on its domain, as stated
    in Federer 4.1.32, p. 392. *)
Theorem projective_affine_map (R:realType) (X Y:lmodType R)
    (A:set X) (f:X->Y):
  is_affine_map f->is_projective_on A f.
Proof.
move=>hAffine u v hu hv s hs0 hs1;exists s;split=>//;split=>//.
apply:hAffine;exact:subrK.
Qed.

(** Source for [projective_map_restriction]: restricting
    A preserves the original segment condition, supporting
    each simplex of 4.1.32, p. 392. No
    regularity condition is introduced. *)
Lemma projective_map_restriction (R:realType) (X Y:lmodType R)
    (A B:set X) (f:X->Y):
  B `<=` A->is_projective_on A f->is_projective_on B f.
Proof. move=>hBA hF u v hu hv;exact:hF u v (hBA u hu) (hBA v hv). Qed.

(** Source for [projective_map_composition]: segment
    inclusions compose, supporting the projective simplex
    argument of Federer 4.1.32, p. 392. *)
Theorem projective_map_composition (R:realType) (X Y Z:lmodType R)
    (A:set X) (B:set Y) (f:X->Y) (g:Y->Z):
  f @` A `<=` B->is_projective_on A f->is_projective_on B g->
    is_projective_on A (fun x=>g (f x)).
Proof.
move=>hImage hF hG u v hu hv s hs0 hs1.
have [t [ht0 [ht1 hValue]]]:=hF u v hu hv s hs0 hs1.
have huB:B (f u) by apply:hImage;exists u.
have hvB:B (f v) by apply:hImage;exists v.
have [r [hr0 [hr1 hResult]]]:=hG (f u) (f v) huB hvB t ht0 ht1.
exists r;split=>//;split=>//;by rewrite hValue.
Qed.

(** Source for [projective_convex_hull_image]: the
    original map sends the convex hull of its vertices
    into the convex hull of their images, as used
    in the proof of Federer 4.1.32, p. 392.
    The proof uses the preceding least-convex-superset law
    and includes an empty generator set. *)
Theorem projective_convex_hull_image (R:realType) (X Y:lmodType R)
    (A S:set X) (f:X->Y):
  is_inner_convex A->S `<=` A->is_projective_on A f->
    f @` convex_hull S `<=` convex_hull (f @` S).
Proof.
move=>hA hSA hF.
pose H:=convex_hull (f @` S).
pose C:set X:=[set x|A x /\H (f x)].
have hSC:S `<=` C.
  move=>x hx;split;first exact:hSA x hx.
  apply:convex_hull_includes;by exists x.
have hC:is_inner_convex C.
  move=>u v [hu hFu] [hv hFv] s hs0 hs1;split.
  - exact:hA u v hu hv s hs0 hs1.
  - have [t [ht0 [ht1 hValue]]]:=hF u v hu hv s hs0 hs1.
    rewrite hValue;exact:(@convex_hull_convex R Y (f @` S)
      (f u) (f v) hFu hFv t ht0 ht1).
have hHull:=convex_hull_least hSC hC.
move=>y [x hx <-];exact:(hHull x hx).2.
Qed.
