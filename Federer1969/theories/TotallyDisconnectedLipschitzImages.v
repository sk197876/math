(** Federer (1969), 4.1.29, p. 386, compact-subset example:
    continuous images of connected simplex hulls in a totally disconnected
    target set are singletons. These supporting topology laws are used
    conditionally on the original compact set. They construct no example
    from any subsection that the user has omitted. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology subtype_topology.
From Federer Require Import LipschitzUP LipschitzNeighbourhoodRetractBasic
  MetricSubsetBackground LipschitzNeighbourhoodRetractionContinuous.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [totally_disconnected_connected_points]: the
    connected-image step supporting the last displayed example in
    4.1.29, p. 386. Use the existing general-topology connected
    component and total-disconnectedness definitions. *)
Lemma totally_disconnected_connected_points (X : topologicalType)
    (K C : set X) :
  totally_disconnected K -> C `<=` K -> connected C ->
    forall x y, C x -> C y -> x = y.
Proof.
move=> hK hCK hC x y hx hy.
have hComponent := @connected_component_max X K C x hx hCK hC y hy.
rewrite (hK x (hCK x hx)) in hComponent.
by move: hComponent=> ->.
Qed.

(** Source for [metric_local_lipschitz_connected_image]: the
    Lipschitz maps used in the approximation definition of 4.1.24,
    p. 380, have connected images on connected simplex hulls,
    supporting 4.1.29, p. 386. Relative continuity is derived,
    with no continuous extension outside the original domain D. *)
Lemma metric_local_lipschitz_connected_image (R : realType)
    (X Y : metricType R) (D C : set X) (f : X -> Y) :
  C `<=` D -> @is_locally_metric_lipschitz R X Y D f ->
  connected C -> connected (f @` C).
Proof.
move=> hCD hLocal hC.
have hContinuous : {within C, continuous f}.
  apply: (@subspace_sigL_continuousP X C Y f).2.
  change (continuous (fun x : metric_subset C => f (val x))).
  apply: metric_local_lipschitz_subdomain_continuous.
  exact: (@metric_local_lipschitz_on_subset R X Y D C f hCD hLocal).
exact: (@connected_continuous_connected X Y C f hC hContinuous).
Qed.

(** Source for [metric_local_lipschitz_disconnected_image_constant]:
    each connected source hull whose image lies in the compact
    empty-interior subset in 4.1.29, p. 386, has constant image.
    This supporting form isolates total disconnectedness; the real-line
    empty-interior consequence is proved separately. *)
Theorem metric_local_lipschitz_disconnected_image_constant
    (R : realType) (X Y : metricType R) (D C : set X)
    (K : set Y) (f : X -> Y) :
  C `<=` D -> @is_locally_metric_lipschitz R X Y D f ->
  connected C -> totally_disconnected K ->
  (forall x, C x -> K (f x)) ->
  forall x y, C x -> C y -> f x = f y.
Proof.
move=> hCD hLocal hC hK hImage x y hx hy.
have hImageK : f @` C `<=` K.
  by move=> z [a ha <-]; exact: hImage a ha.
have hConnected := @metric_local_lipschitz_connected_image
  R X Y D C f hCD hLocal hC.
apply: (@totally_disconnected_connected_points Y K (f @` C)
  hK hImageK hConnected (f x) (f y)).
- by exists x.
- by exists y.
Qed.
