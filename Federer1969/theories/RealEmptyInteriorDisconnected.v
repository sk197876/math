(** Federer (1969), 4.1.29, p. 386, compact-subset example:
    a real set with empty interior has no connected subset containing
    two points. These general-topology facts are conditional statements;
    no positive-measure set is constructed, and no omitted example from
    another subsection is resumed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology set_interval num_normedtype
  pseudometric_normed_Zmodule normed_module.
From Federer Require Import HomeomorphismUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [real_empty_interior_connected_points]: the
    interval property of connected real sets, used for the compact
    K in 4.1.29, p. 386. A nontrivial interval would give
    a point of the interior of K. Compactness is not needed here. *)
Lemma real_empty_interior_connected_points (R : realType)
    (K C : set R) :
  @interior R^o K = set0 -> C `<=` K -> @connected R^o C ->
    forall x y, C x -> C y -> x = y.
Proof.
move=> hEmpty hCK hC.
have hInterval := (proj1 (connected_intervalP C)) hC.
have hNoIncrease (a b : R) : C a -> C b -> a < b -> False.
  move=> ha hb hAB.
  pose z := (a + b) / 2.
  have hAZ : a < z := (midf_lt hAB).1.
  have hZB : z < b := (midf_lt hAB).2.
  have hOpen : @open R^o `]a,b[ := itv_open a b.
  have hZO : `]a,b[ z by rewrite set_itvoo /= hAZ hZB.
  have hOK : `]a,b[ `<=` K.
    move=> t; rewrite set_itvoo /= => /andP [hAT hTB].
    apply: hCK.
    apply: (@hInterval a b ha hb t).
    by apply/andP; split; exact: ltW.
  have hInterior : @interior R^o K z.
    exact: (filterS hOK (open_nbhs_nbhs (conj hOpen hZO))).
  by rewrite hEmpty in hInterior.
move=> x y hx hy; case: (ltgtP x y)=> hXY.
- exfalso; exact: (@hNoIncrease x y hx hy hXY).
- exfalso; exact: (@hNoIncrease y x hy hx hXY).
- exact: hXY.
Qed.

(** Source for [homeomorphic_real_empty_interior_image]:
    the identification R^1 = R in the compact-subset example of
    4.1.29, p. 386, preserves empty interior. The maps
    are arbitrary proved inverse homeomorphisms; no choice of points
    or new Euclidean topology is used. *)
Lemma homeomorphic_real_empty_interior_image (R : realType)
    (X : topologicalType) (e : R^o -> X) (p : X -> R^o)
    (hHomeo : is_homeomorphism_with_inverse e p) (K : set X) :
  @interior X K = set0 -> @interior R^o (p @` K) = set0.
Proof.
move=> hEmpty.
have hImageInside : e @` @interior R^o (p @` K) `<=` K.
  move=> x [t ht <-].
  have [y hy hY] := @interior_subset R^o (p @` K) t ht.
  rewrite -hY (@homeomorphism_right_inverse R^o X e p hHomeo y).
  exact: hy.
have hImageOpen : @open X (e @` @interior R^o (p @` K)).
  exact: (@homeomorphism_with_inverse_open_map R^o X e p hHomeo
    (@interior R^o (p @` K)) (@open_interior R^o (p @` K))).
apply: funext=> t; apply: propext; split; last by case.
move=> ht.
have hPointImage : (e @` @interior R^o (p @` K)) (e t) by exists t.
have hPoint : @interior X K (e t).
  exact: (filterS hImageInside
    (open_nbhs_nbhs (conj hImageOpen hPointImage))).
by rewrite hEmpty in hPoint.
Qed.

(** Source for [homeomorphic_real_empty_interior_connected_points]:
    the same connectedness obstruction on the actual Euclidean-line
    topology used by currents, supporting 4.1.29, p. 386. *)
Lemma homeomorphic_real_empty_interior_connected_points (R : realType)
    (X : topologicalType) (e : R^o -> X) (p : X -> R^o)
    (hHomeo : is_homeomorphism_with_inverse e p) (K C : set X) :
  @interior X K = set0 -> C `<=` K -> connected C ->
    forall x y, C x -> C y -> x = y.
Proof.
move=> hEmpty hCK hC x y hx hy.
have hEmptyImage := @homeomorphic_real_empty_interior_image
  R X e p hHomeo K hEmpty.
have hProjection : continuous p := homeomorphism_inverse_continuous hHomeo.
have hConnected : @connected R^o (p @` C).
  exact: (@connected_continuous_connected X R^o C p hC
    (continuous_subspaceT hProjection)).
have hImageSubset : p @` C `<=` p @` K.
  move=> t [a ha <-]; exists a; first exact: hCK a ha.
  reflexivity.
have hX : (p @` C) (p x) by exists x.
have hY : (p @` C) (p y) by exists y.
have hSame := @real_empty_interior_connected_points R (p @` K)
  (p @` C) hEmptyImage hImageSubset hConnected (p x) (p y) hX hY.
exact: (can_inj (@homeomorphism_right_inverse R^o X e p hHomeo) hSame).
Qed.

(** Source for [homeomorphic_real_empty_interior_totally_disconnected]:
    every connected component of the compact real set in
    4.1.29, p. 386, is one point. This is derived
    from empty interior, rather than added to the example's hypotheses. *)
Theorem homeomorphic_real_empty_interior_totally_disconnected
    (R : realType) (X : topologicalType) (e : R^o -> X)
    (p : X -> R^o) (hHomeo : is_homeomorphism_with_inverse e p)
    (K : set X) :
  @interior X K = set0 -> totally_disconnected K.
Proof.
move=> hEmpty x hx; apply: funext=> y; apply: propext; split.
- move=> hy.
  exact: (esym (@homeomorphic_real_empty_interior_connected_points
    R X e p hHomeo K (connected_component K x) hEmpty
    (@connected_component_sub X K x) (@component_connected X K x)
    x y (@connected_component_refl X K x hx) hy)).
- move=> ->; exact: connected_component_refl hx.
Qed.
