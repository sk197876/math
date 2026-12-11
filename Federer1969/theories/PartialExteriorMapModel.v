(** Federer (1969), 4.1.30, p. 388:
    any linear representative computes the exterior
    image on its actual partial domain. The
    public least-relation law proves agreement without
    selecting or exposing an extension outside that domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets.
From Federer Require Import Hom ModuleQuotient PartialFunctionUP
  ExteriorGrading ExteriorMaps ExteriorOperatorEstimate FiniteExteriorPowers
  PartialExteriorMapUP PartialExteriorMapExistence PartialExteriorMapSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [partial_exterior_map_model_value]: Lambda_m ap Dg
    depends only on actual partial differential values,
    4.1.30, p. 388, by the exterior
    mapping property of 1.3.1, p. 13. *)
Theorem partial_exterior_map_model_value (K:fieldType) (V W:lmodType K) m
    (d:partial_function V W) (hLinear:has_partial_linear_representative d)
    (D:Hom V W):
  (forall v w,partial_function_graph d v w->D v=w)->
  forall xi eta,partial_function_graph
    (@PartialExteriorMaps.value K V W m d hLinear) xi eta->
    exterior_power_map (hom_as_linear D) m xi=eta.
Proof.
move=> hD xi eta hGraph.
have [g [hg hModel]] := @partial_exterior_map_exists_for_model K V W m d D hD.
have hSame := @partial_exterior_map_unique K V W m d
  (@PartialExteriorMaps.value K V W m d hLinear) g
  (@PartialExteriorMaps.laws K V W m d hLinear) hg.
rewrite hSame in hGraph; exact: (@hModel xi eta hGraph).
Qed.

(** Source for [partial_exterior_map_proof_independent]: the original
    partial exterior map in 4.1.30, p. 388,
    is independent of linear-model existence evidence.
    Its independently specified laws determine the graph. *)
Theorem partial_exterior_map_proof_independent (K:fieldType) (V W:lmodType K) m
    (d:partial_function V W) (hD hE:has_partial_linear_representative d):
  @PartialExteriorMaps.value K V W m d hD=
    @PartialExteriorMaps.value K V W m d hE.
Proof.
exact:(partial_exterior_map_unique (@PartialExteriorMaps.laws K V W m d hD)
  (@PartialExteriorMaps.laws K V W m d hE)).
Qed.
