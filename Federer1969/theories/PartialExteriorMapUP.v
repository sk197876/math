(** Federer (1969), 4.1.30, p. 388:
    Lambda_m ap Dg acts only on the exterior
    power of its actual tangent domain. The
    supporting universal property is 1.3.1, p. 13.
    Specify the least linear relation containing the
    original exterior-word images; choose no ambient
    differential or off-domain values in this specification. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets.
From Federer Require Import Hom ModuleQuotient PartialFunctionUP
  PartialFunctionExtensionality ExteriorGrading FiniteExteriorPowers.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PartialExteriorMapUP.
Variable K:fieldType.
Variables V W:lmodType K.
Variable m:nat.
Variable d:partial_function V W.
Local Notation E := (exterior_power V m).
Local Notation F := (exterior_power W m).
Local Notation P := [the lmodType K of (E*F)%type].

(** Source for [has_partial_linear_representative]: the linear
    representative restricted to the actual approximate tangent
    cone in 3.2.16, p. 253, used in
    4.1.30, p. 388. Only agreement on defined
    values is required; the representative is not selected. *)
Definition has_partial_linear_representative:Prop:=
  exists D:Hom V W,forall v w,partial_function_graph d v w->D v=w.

(** Source for [partial_exterior_word_generators]: the exterior-word
    values of Lambda_m ap Dg in 4.1.30,
    p. 388, by 1.3.1, p. 13. Every
    factor must lie in the original partial graph. *)
Definition partial_exterior_word_generators:set P:=
  [set p|exists v:'I_m->V,exists w:'I_m->W,
    p.1=e_lambda v (ord_tuple m) /\
    p.2=e_lambda w (ord_tuple m) /\
    forall i,partial_function_graph d (v i) (w i)].

(** Source for [is_partial_exterior_map]: the original induced
    exterior map on the actual partial domain,
    4.1.30, p. 388. The zero, addition,
    scalar and word laws and the least-relation
    property specify it independently of any generated-space witness. *)
Record is_partial_exterior_map (f:partial_function E F):Prop:={
  (** Source: linear maps preserve zero, 1.3.1,
      p. 13, used in 4.1.30, p. 388. *)
  partial_exterior_map_zero:partial_function_graph f 0 0;
  (** Source: the induced exterior map is linear,
      1.3.1, p. 13, used in 4.1.30, p. 388. *)
  partial_exterior_map_add:forall x y a b,
    partial_function_graph f x a->partial_function_graph f y b->
    partial_function_graph f (x+y) (a+b);
  (** Source: the same linearity in 1.3.1,
      p. 13, used in 4.1.30, p. 388. *)
  partial_exterior_map_scale:forall c x y,
    partial_function_graph f x y->partial_function_graph f (c*:x) (c*:y);
  (** Source: Lambda_m d sends each admissible exterior
      word to the word of its images,
      1.3.1, p. 13, and 4.1.30, p. 388. *)
  partial_exterior_map_word:forall (v:'I_m->V) (w:'I_m->W),
    (forall i,partial_function_graph d (v i) (w i))->
    partial_function_graph f (e_lambda v (ord_tuple m))
      (e_lambda w (ord_tuple m));
  (** Source: words span the exterior power, 1.3.1,
      p. 13. The actual partial exterior graph
      in 4.1.30, p. 388, is the least
      linear relation containing its defined word values. *)
  partial_exterior_map_least:forall H:subspace P,
    partial_exterior_word_generators `<=` H->
    forall x y,partial_function_graph f x y->H (x,y)
}.

(** Source for [partial_exterior_map_graph_subspace]: the linear
    graph specified above, supporting Lambda_m ap Dg
    in 4.1.30, p. 388. It is derived
    from the public laws and introduces no choice. *)
Definition partial_exterior_map_graph_subspace
    (f:partial_function E F) (hf:is_partial_exterior_map f):subspace P.
Proof.
refine (@Subspace K P (fun p=>partial_function_graph f p.1 p.2) _ _ _).
- exact:partial_exterior_map_zero hf.
- move=>[x a] [y b] hX hY.
  exact:(@partial_exterior_map_add f hf x y a b hX hY).
- move=>c [x y] hX.
  exact:(@partial_exterior_map_scale f hf c x y hX).
Defined.

(** Source for [partial_exterior_map_unique]: the least-relation
    laws determine the actual partial exterior map,
    supporting 4.1.30, p. 388. No ambient
    extension is compared outside the original domain. *)
Theorem partial_exterior_map_unique (f g:partial_function E F):
  is_partial_exterior_map f->is_partial_exterior_map g->f=g.
Proof.
move=> hf hg.
have included (s t : partial_function E F)
    (hs : is_partial_exterior_map s) (ht : is_partial_exterior_map t)
    x y (hxy : partial_function_graph s x y) : partial_function_graph t x y.
  pose H := @partial_exterior_map_graph_subspace t ht.
  have hWords : partial_exterior_word_generators `<=` H.
    move=> [a b] [v [w [ha [hb hVW]]]].
    change (a = e_lambda v (ord_tuple m)) in ha.
    change (b = e_lambda w (ord_tuple m)) in hb.
    change (partial_function_graph t a b); rewrite ha hb.
    exact: (@partial_exterior_map_word t ht v w hVW).
  exact: (@partial_exterior_map_least s hs H hWords x y hxy).
apply: partial_function_graph_extensionality=> x y; split.
- exact: (@included f g hf hg x y).
- exact: (@included g f hg hf x y).
Qed.
End PartialExteriorMapUP.
