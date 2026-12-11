(** Federer (1969), 4.1.30, p. 388:
    the first two transfer displays use the
    actual partial chain graph ap Dg composed
    with Df. Its exterior-power form follows
    from the earlier word-spanning and functor laws. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets.
From Federer Require Import Hom ModuleQuotient PartialFunctionUP
  ExteriorGrading ExteriorMaps ExteriorOperatorEstimate FiniteExteriorPowers
  ExteriorPowerWordSubspace PartialExteriorMapUP PartialExteriorMapSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [partial_exterior_chart_transfer]: the exterior
    consequence of D(G composed with f)=ap Dg
    composed with Df, the first two
    displays in 4.1.30, p. 388.
    No off-tangent extension value is used. *)
Theorem partial_exterior_chart_transfer (K:fieldType)
    (A V W:lmodType K) m (D:Hom A V) (H:Hom A W)
    (d:partial_function V W) (hLinear:has_partial_linear_representative d):
  (forall x,partial_function_graph d (D x) (H x))->
  forall zeta,partial_function_graph
    (@PartialExteriorMaps.value K V W m d hLinear)
    (exterior_power_map (hom_as_linear D) m zeta)
    (exterior_power_map (hom_as_linear H) m zeta).
Proof.
move=>hChain.
pose E:=exterior_power A m.
pose F:=@PartialExteriorMaps.value K V W m d hLinear.
pose hF:=@PartialExteriorMaps.laws K V W m d hLinear.
pose L:=exterior_power_map (hom_as_linear D) m.
pose M:=exterior_power_map (hom_as_linear H) m.
have hZero:partial_function_graph F (L 0) (M 0).
  rewrite !linear0;exact:partial_exterior_map_zero hF.
have hAdd:forall x y:E,
    partial_function_graph F (L x) (M x)->
    partial_function_graph F (L y) (M y)->
    partial_function_graph F (L (x+y)) (M (x+y)).
  move=>x y hx hy;rewrite !linearD.
  exact:(partial_exterior_map_add hF hx hy).
have hScale:forall c (x:E),
    partial_function_graph F (L x) (M x)->
    partial_function_graph F (L (c*:x)) (M (c*:x)).
  move=>c x hx;rewrite !linearZ.
  exact:(partial_exterior_map_scale hF c hx).
pose S:=@Subspace K E (fun zeta=>partial_function_graph F (L zeta) (M zeta))
  hZero hAdd hScale.
apply:(@exterior_power_subspace_contains_words K A m S)=>v.
change (partial_function_graph F (L (e_lambda v (ord_tuple m)))
  (M (e_lambda v (ord_tuple m)))).
rewrite /L /M !exterior_map_indexed_product.
apply:(partial_exterior_map_word hF)=>i.
exact:hChain.
Qed.
