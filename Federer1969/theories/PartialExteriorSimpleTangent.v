(** Federer (1969), 4.1.30, pp. 387–388:
    a simple multivector associated with the
    actual tangent plane lies in the domain
    of Lambda_m ap Dg. Use the original
    factor-space assertion of 1.6.1, pp. 23–24. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom ModuleQuotient RealNormUP PartialFunctionUP MeasureUP
  MeasureApproximateTangentUP MeasureApproximateDifferentialUP
  ExteriorGrading ExteriorMaps FiniteExteriorPowers AssociatedSubspace
  SimpleElementary SimpleProducts PartialExteriorMapUP PartialExteriorMapSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [partial_exterior_simple_tangent_value_exists]: the
    source-side meaning of Lambda_m ap Dg applied
    to xi(x) in 4.1.30, pp. 387–388.
    The actual tangent domain contains every simple
    factor; no ambient extension value is substituted. *)
Theorem partial_exterior_simple_tangent_value_exists
    (R:realType) (h2:(1+1:R)!=0) (X Y:lmodType R)
    m (NX:X->R) (NY:Y->R) (hNX:is_real_norm NX)
    (mu:set X->\bar R) (g:partial_function X Y) x
    (d:partial_function X Y) (hLinear:has_partial_linear_representative d)
    (xi:exterior_power X m):
  is_measure_approximate_differential NY hNX mu m g x d->
  simple xi->
  (forall v,FedererSimple.T xi v->measure_approximate_tangent_cone hNX mu m x v)->
  exists eta,partial_function_graph (@PartialExteriorMaps.value R X Y m d hLinear) xi eta.
Proof.
move=>hApprox [t hXi] hTangent.
pose v:=tnth t.
have hWord:xi=e_lambda v (ord_tuple m).
  rewrite hXi;exact:tuple_product.
have[D hD]:=hApprox.1.
pose w:=fun i=>D (v i).
exists (e_lambda w (ord_tuple m));rewrite hWord.
apply:(partial_exterior_map_word (@PartialExteriorMaps.laws R X Y m d hLinear))=>i.
apply:(hApprox.2 (v i) (w i)).2;split.
- apply:hTangent;rewrite hWord;exact:(@product_associated_generator R X m v i).
- exists D;split;first exact:hD;reflexivity.
Qed.
