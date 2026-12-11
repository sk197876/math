(** Federer (1969), 4.5.9, pp. 486–487. In the locally Lipschitz case
    S is supported on the graph of f. Projection onto the base is
    proper there, so the projected currents have their ordinary
    proper-pushforward interpretation of 4.1.7. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenTopology NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP
  MetricLocalLipschitzContinuity ContinuousClosedGraph TopologicalProductMaps
  SmoothCompactSet CurrentSpaces CurrentSupportGeometry CurrentProperSupport
  CurrentProperSupportRestriction FunctionalSupportUP
  FunctionalSupportRelativeClosed AlternatingForms AlternatingPairing Bilinear
  EuclideanLebesgueDimensions MeasureIntegralUniqueness MeasureIntegralUP
  SummableRealFunctionUP LatticeL1ApproximationLaws
  NormalTopSlab NormalTopSlabForm NormalTopCoefficient SubgraphCurrentBoundary
  SubgraphShearLipschitz SubgraphGraphMap SubgraphPushforwardAction
  SubgraphGraphOrientation SubgraphGraphLebesgueAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphGraphSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation EX := (real_norm_metric_space hNX).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation D := (@current_test_space R h2 (n + 1) setT hU n).
Local Notation tv := (@current_test_value R h2 (n + 1) setT hU n).
Local Notation spt := (@current_test_support R h2 (n + 1) n setT hU).
Local Notation cv := (@current_value R h2 (n + 1) setT hU n).
Local Notation p := (@normal_top_projection R n).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation g := (subgraph_graph_map f).
Local Notation sptS := (@current_support R h2 (n + 1) setT hU n S).

(** Source for [subgraph_projection_continuous]: continuity of the
    coordinate projection in Federer 4.5.8, p. 481, and 4.5.9, p. 487,
    including the zero-dimensional base. Supporting lemma. *)
Lemma subgraph_projection_continuous : continuous (p : EX -> EZ).
Proof.
apply: norm_bounded_linear_continuous.
by exists 1; split => // y; rewrite mul1r; exact: subgraph_projection_norm.
Qed.

(** Source for [subgraph_graph_image_closed]: the graph used to compute
    the variation in Federer 4.5.9 (1), pp. 486–487, is closed when f is
    locally Lipschitz. It is the inverse image of the closed graph
    relation under y |-> (y,p(y)). Supporting lemma. *)
Lemma subgraph_graph_image_closed : @closed EX (g @` setT).
Proof.
have hg : continuous (g : EZ -> EX) := metric_local_lipschitz_continuous_whole
  (federer_4_5_9_1_lipschitz hLip).
have e : g @` setT = (fun y : EX => (y, (p y : EZ))) @^-1`
    [set a : EX * EZ | a.1 = g a.2].
  apply/seteqP; split=> [_ [x _ <-]|y hy].
    by change (g x = g (p (g x))); rewrite subgraph_graph_projection.
  by exists (p y).
have hPair : continuous (fun y : EX => (y, (p y : EZ))).
  apply: (@topological_pair_continuous EX EX EZ);
    last exact: subgraph_projection_continuous.
  by move=> y; exact: cvg_id.
rewrite e; apply: preimage_closed; first by move=> y _; exact: hPair y.
exact: continuous_map_closed_graph (@metric_hausdorff R EX) hg.
Qed.

(** Source for [subgraph_boundary_graph_support]: the action of S
    vanishes off the graph in Federer 4.5.9 (1), proof on pp. 486–487,
    by the support definition in 4.1.1, p. 344. Supporting lemma. *)
Lemma subgraph_boundary_graph_support : sptS `<=` g @` setT.
Proof.
move=> y [_ hSpt]; apply: contrapT => hy.
apply: hSpt; exists (~` (g @` setT)); split=> //.
split; first exact: closed_openC subgraph_graph_image_closed.
move=> psi hpsi.
have hVal x : tv psi (g x) = 0.
  apply: subgraph_test_outside_zero => hx.
  by apply: (hpsi _ hx); exists x.
have hI := subgraph_graph_lebesgue_action hLip psi.
have e : (fun x => pairing (subgraph_graph_orientation f x) (tv psi (g x))) =
    (fun _ : Z => (0 : R)).
  by apply: funext => x;
    rewrite hVal (lin0 ((@pairing_bilinear R X R^o n).2 _)).
rewrite e in hI.
apply: EFin_inj.
apply: (measure_integral_unique hI).
exact: real_total_zero_integral (euclidean_lebesgue_is_measure R n).
Qed.

(** Source for [subgraph_boundary_projection_proper]: the projection
    of the graph onto the base in Federer 4.5.9, p. 487, takes compact
    inverse images on spt S. This verifies 4.1.7 properness for the
    Lipschitz case (supplied proof detail). *)
Lemma subgraph_boundary_projection_proper :
  @is_current_proper_on_support R h2 (n + 1) n n setT hU setT S p
    (fun _ _ => Logic.I).
Proof.
apply/current_proper_support_compact_loci => K.
have hg : continuous (g : EZ -> EX) := metric_local_lipschitz_continuous_whole
  (federer_4_5_9_1_lipschitz hLip).
have hK : @compact EX (g @` smooth_compact_carrier K).
  exact: continuous_compact (continuous_subspaceT hg)
    (smooth_compact_is_compact K).
have [F [hF eF]] := @functional_support_relative_closed R X (A_m X R^o n)
  NX hNX setT D tv (cv S).
have eS : sptS = F by rewrite /current_support eF setTI.
have e : [set y | sptS y /\ smooth_compact_carrier K (p y)] =
    (g @` smooth_compact_carrier K) `&` F.
  apply/seteqP; split.
    move=> y [hy hKy]; split; last by rewrite -eS.
    have [x _ ex] := subgraph_boundary_graph_support hy.
    exists x => //; by move: hKy; rewrite -ex subgraph_graph_projection.
  move=> _ [[x hx <-] hFx]; split; first by rewrite eS.
  by rewrite subgraph_graph_projection.
by rewrite e; exact: compact_closedI hK hF.
Qed.

End SubgraphGraphSupport.
