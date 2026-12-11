(** Giusti (2003), Lemma 3.4, p. 96. Reflection reverses the
    normal derivative and preserves each of the other derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP Hom OrthogonalMaps EuclideanCoordinateMetric EllipticSymbolOperator
  NormDifferentialUP NormDifferentialLinear NormDifferentialChain NormDifferentialLocal.
From Giusti2003 Require Import BoundaryReflectionGeometry.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryReflectionPartial.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation Q := (@giusti_3_4_flat_reflection R n).
Local Notation e := (@coordinate_basis R m).
Local Notation sign i := (if i == ord0 then (-1:R) else 1).

Lemma giusti_3_4_reflection_basis (i : 'I_m) : Q (e i) = sign i*:e i.
Proof.
apply/ffunP=> j.
rewrite giusti_3_4_flat_reflection_coordinate.
have eScale : (sign i*:e i) j = sign i*e i j by rewrite ffunE.
rewrite eScale.
case: (eqVneq i ord0)=> [->|hi].
- rewrite ?eqxx mulN1r /coordinate_basis ffunE.
  by case: (j == ord0); rewrite ?oppr0.
rewrite ?(negbTE hi) mul1r.
case: (eqVneq j ord0)=> [->|//].
by rewrite /coordinate_basis ffunE eq_sym (negbTE hi) oppr0.
Qed.

Theorem giusti_3_4_reflected_differential (v : X -> R^o) (U V : set X) (x : X) (D : Hom X R^o) :
  norm_domain_interior NX V x -> V `<=` (fun z => U (Q z)) ->
  has_norm_differential NX NS U v (Q x) D ->
  let L := hom_comp D (hom_of_linear Q) in
  has_norm_differential NX NS V (fun y => v (Q y)) x L /\
  forall i : 'I_m, L (e i) = sign i*D (e i).
Proof.
move=> hV hIn hD L.
pose J := hom_of_linear Q.
have hLinear : norm_bounded_linear NX NX J.
  exists 1; split; first exact: ler01.
  move=> y; rewrite /J hom_of_linearE mul1r.
  by rewrite (@orthogonal_map_norm R X X dot dot hX hX Q (@giusti_3_4_flat_reflection_orthogonal R n)).
have hQ := @norm_differential_linear R X X NX NX GX GX V x J hV hLinear.
have hC := @norm_differential_chain R X X R^o NX NX NS GX GX GS V U J v x J D hQ hD.
have hSub : V `<=` (fun z => V z /\ U (J z)) by move=> z hz; split=> //; exact: hIn z hz.
split.
- exact: (@norm_differential_restrict R X R^o NX NS _ V _ x _ hSub hV hC).
move=> i; rewrite /L hom_compE hom_of_linearE giusti_3_4_reflection_basis.
have h := hom_linear D (sign i) (e i) 0.
change (D (sign i*:e i+0) = sign i*:D (e i)+D 0) in h.
by rewrite !addr0 linear0 addr0 in h.
Qed.
End BoundaryReflectionPartial.
