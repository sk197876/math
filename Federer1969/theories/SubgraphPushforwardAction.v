(** Federer (1969), 4.5.9 (1), pp. 482 and 486: "If f is locally
    Lipschitzian, then ... S = g_# E^n", tested on a form psi in
    D^n(R^(n+1)): for every r > 0 with spt psi contained in U(0, r),
    S(psi) = [g~_#(E^n restricted (-r, r)^n)](psi), where g~ is the
    graph map of the Lipschitzian modification f~ of f, equal to f on
    B(0, r).  Proof of (1), p. 486, localised to the box of
    SubgraphBoxRegion. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading FiniteExteriorPowers AlternatingForms AlternatingPairing
  CurrentSpaces CurrentDensityUP CurrentTestExteriorDerivative CurrentBoundary
  CurrentDegreeTransport CurrentBoundarySupport CurrentSupportGeometry
  EuclideanCharacteristicCurrent OpenEuclideanCharacteristicCurrent
  EuclideanLebesgueDimensions MeasureUP LipschitzUP LipschitzBasic
  CurrentFlatLipschitzPushforwardSealed SmoothFunctionSupport NormalTopSlab
  NormalTopSlabForm SubgraphCurrentHead SubgraphCurrentRegionBorel
  SubgraphCurrentBoundary SubgraphGraphMap SubgraphLipschitzModification
  SubgraphBoxRegion SubgraphBoxAction SubgraphBoxBoundary SubgraphBoxProduct
  SubgraphBoxTop SubgraphBoxTopAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphPushforwardAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation hFullZ :=
  (fun (x : Z) (_ : True) => norm_full_domain_interior NZ x).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation DT h k := (@current_test_space R h2 (n + 1) setT h k).
Local Notation tv h k := (@current_test_value R h2 (n + 1) setT h k).
Local Notation Tr h := (@current_test_degree_transport R h2 (n + 1) setT h).

(** Source for [subgraph_test_transport_zero]: identifying equal degrees
    keeps the zero values of a form (4.1.7, p. 356), as used in Federer
    4.5.9, proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_test_transport_zero h k l (e : k = l) (phi : DT h k) y :
  tv h k phi y = 0 -> tv h l (Tr h e phi) y = 0.
Proof. by case: l / e. Qed.

(** Source for [subgraph_test_outside_zero]: phi(y) = 0 for y outside
    spt phi (4.1.7, p. 355), as used in Federer 4.5.9, proof of (1),
    p. 486.  Supporting lemma. *)
Lemma subgraph_test_outside_zero h k (phi : DT h k) y :
  ~ @current_test_support R h2 (n + 1) k setT h phi y -> tv h k phi y = 0.
Proof.
move=> hy; apply: contrapT => hne; apply: hy; split=> //.
by apply: subset_closure.
Qed.

Local Notation hFullX :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).

(** Source for [federer_4_5_9_1_action]: "If f is locally Lipschitzian,
    then ... S = g_# E^n", Federer 4.5.9 (1), p. 482, with the proof of
    p. 486, tested on psi in D^n(R^(n+1)): if spt psi is contained in
    U(0, r), then S(psi) = [g~_#(E^n restricted (-r, r)^n)](psi), where
    g~ is the graph map of f~ = subgraph_lipschitz_modification f r
    (f~ = f on B(0, r)).  Direct formalisation (localised form). *)
Theorem federer_4_5_9_1_action (f : Z -> R)
    (hLip : @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
      (real_norm_metric_space hNA) setT f)
    (r : R) (hr : 0 < r)
    (hLocal : @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
      (real_norm_metric_space hNX) setT
      (subgraph_graph_map (subgraph_lipschitz_modification f r)))
    (psi : DT hU n) :
  (forall y, @current_test_support R h2 (n + 1) n setT hU psi y ->
    NX y < r) ->
  @current_value R h2 (n + 1) setT hU n (@subgraph_current_boundary R h2 n f)
    psi =
  @current_value R h2 (n + 1) setT hU n
    (@CurrentFlatLipschitzPushforward.value R h2 n (n + 1) n setT setT
      hFullZ hU (subgraph_graph_map (subgraph_lipschitz_modification f r))
      (fun _ _ => Logic.I) hLocal
      (@open_euclidean_characteristic_current R h2 n setT hFullZ
        (@subgraph_open_cube R n r) (@subgraph_open_cube_measurable R n r hr))
      (@subgraph_open_cube_flat R h2 n r hr)) psi.
Proof.
have [c hc] := subgraph_box_height_exists hLip hr.
have [L [hL hf]] := subgraph_lipschitz_modification_lipschitz hLip hr.
rewrite (Prop_irrelevance hLocal (@metric_lipschitz_is_local R
  (real_norm_metric_space hNZ) (real_norm_metric_space hNX) setT _
  (subgraph_graph_metric_lipschitz hL hf))).
rewrite subgraph_current_boundary_value.
rewrite /subgraph_current_region_current /subgraph_current_characteristic.
rewrite /subgraph_current_characteristic_cast.
move: (Prop_irrelevance hFullX hU) psi.
move: (@normal_top_whole_interior R n) => hV e; case: hV / e => psi hpsi.
rewrite (@subgraph_box_boundary_action R h2 n f hLip r hr c hc L hL hf psi).
  rewrite (@subgraph_box_boundary_top R h2 n f r hr c hc L hL hf psi hpsi).
  by rewrite mulrA -exprD addnn -mul2n exprM sqrrN !expr1n mul1r.
move=> y hy; apply: subgraph_test_transport_zero.
apply: subgraph_test_outside_zero.
by move=> /current_test_exterior_support_subset /hpsi; rewrite ltNge hy.
Qed.

End SubgraphPushforwardAction.
