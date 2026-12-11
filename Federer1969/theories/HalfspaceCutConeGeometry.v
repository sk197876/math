(** Federer (1969), 4.1.32, p. 393: choose
    the cut point v in K intersect {a=c}
    only when K meets both sides. The affine
    cone from v preserves the closed halfspace
    and its strict complement for positive time.
    Empty and one-sided K need no point choice.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra.
From Federer Require Import Hom InnerConvex PolyhedralHalfspaceGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [halfspace_cut_segment_point]: an
    actual segment between opposite halfspace sides
    meets the original cutting hyperplane, the point
    selection in Federer 4.1.32, p. 393. *)
Theorem halfspace_cut_segment_point (R:realType) (X:lmodType R)
    (a:Hom X R^o) (c:R) (K:set X) (hConvex:is_inner_convex K)
    (u v:X):
  K u->K v->a u<=c->c<a v->exists w,K w /\a w=c.
Proof.
move=>hu hv huSide hvSide.
pose d:=a v-a u.
have hd:0<d by rewrite /d; nra.
pose t:=(c-a u)/d.
have hNumerator : 0<=c-a u by rewrite subr_ge0.
have ht0 : 0<=t := divr_ge0 hNumerator (ltW hd).
have ht1:t<=1.
  rewrite /t ler_pdivrMr // mul1r /d;nra.
pose w:=(1-t)*:u+t*:v.
exists w;split;first exact:hConvex u v hu hv t ht0 ht1.
have hParameter:t*d=c-a u by rewrite /t divfK ?gt_eqF.
rewrite /w linearD !linearZ.
change ((1-t)*a u+t*a v=c).
rewrite /d in hParameter;nra.
Qed.

(** Source for [halfspace_cut_point_or_side]: the
    original convex hull K either lies on one
    side, or contains an actual cut point.
    This supplies the unstated one-sided cases of
    the simplex reduction in 4.1.32, p. 393. *)
Theorem halfspace_cut_point_or_side (R:realType) (X:lmodType R)
    (a:Hom X R^o) (c:R) (K:set X):
  is_inner_convex K->
  (forall x,K x->a x<=c) \/
    (forall x,K x->c<a x) \/exists v,K v /\a v=c.
Proof.
move=>hConvex.
case:(pselect (forall x,K x->a x<=c))=>hInside;first by left.
right;case:(pselect (forall x,K x->c<a x))=>hOutside;first by left.
right.
have hexOutside:exists v,K v /\c<a v.
  apply:contrapT=>hNo;apply:hInside=>x hx.
  rewrite leNgt;apply/negP=>hStrict;apply:hNo;by exists x.
have hexInside:exists u,K u /\a u<=c.
  apply:contrapT=>hNo;apply:hOutside=>x hx.
  rewrite ltNge;apply/negP=>hWeak;apply:hNo;by exists x.
have[v [hv hvSide]]:=hexOutside.
have[u [hu huSide]]:=hexInside.
exact (@halfspace_cut_segment_point R X a c K hConvex u v hu hv huSide hvSide).
Qed.

(** Source for [halfspace_cut_cone_closed_side]: the
    original homotopy from the cutting point to
    identity preserves A for every closed time
    0<=t<=1, as used in 4.1.32, p. 393.
    The exact boundary equality a(v)=c is retained. *)
Theorem halfspace_cut_cone_closed_side (R:realType) (X:lmodType R)
    (a:Hom X R^o) (c:R) (v x:X) (t:R):
  a v=c->a x<=c->0<=t->t<=1->a ((1-t)*:v+t*:x)<=c.
Proof.
move=>hCut hInside ht0 ht1; rewrite linearD !linearZ.
change (is_true ((1-t)*a v+t*a x<=c)).
rewrite hCut.
have hScaled := ler_wpM2l ht0 hInside.
nra.
Qed.

(** Source for [halfspace_cut_cone_strict_side]: the
    original positive-time cone preserves the strict
    complementary side K minus A, exactly the
    second containment used in Federer 4.1.32,
    p. 393. Time zero is excluded here. *)
Theorem halfspace_cut_cone_strict_side (R:realType) (X:lmodType R)
    (a:Hom X R^o) (c:R) (K:set X) (hConvex:is_inner_convex K)
    (v x:X) (t:R):
  K v->a v=c->K x->c<a x->0<t->t<=1->
    K ((1-t)*:v+t*:x) /\c<a ((1-t)*:v+t*:x).
Proof.
move=>hv hCut hx hOutside ht0 ht1;split.
- exact:hConvex v x hv hx t (ltW ht0) ht1.
- rewrite linearD !linearZ.
  change (is_true (c<(1-t)*a v+t*a x)).
  rewrite hCut.
  have hScaled : t*c<t*a x by rewrite (ltr_pM2l ht0).
  nra.
Qed.
