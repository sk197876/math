(** Federer (1969), 4.5.9, p. 487. In the locally Lipschitz case the
    projected last-coordinate contraction has test action -dT. This
    supporting calculation uses the finite cutoff identity of 4.5.8. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentSpaces CurrentBoundary CurrentTestExteriorDerivative
  EuclideanLebesgueDimensions MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP LatticeL1ApproximationLaws
  ExteriorGrading ExteriorMaps AlternatingPairing
  AlternatingDual AlternatingZero Bilinear OneCovectorInterior LipschitzUP
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopStatement
  NormalTopCoefficient NormalTopPullbackField NormalTopCutoffIdentity
  NormalTopCutoffLifts NormalTopBoundaryValue SubgraphCurrentStatement
  SubgraphCurrentBoundary SubgraphGraphMap SubgraphGraphOrientation
  SubgraphGraphCutoffValues SubgraphBoundaryCycle SubgraphLowerContraction
  SubgraphVerticalContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphBaseBoundaryAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation D := (@current_test_space R h2 n setT hV d).
Local Notation tv := (@current_test_value R h2 n setT hV d).
Local Notation baseval k := (@current_value R h2 n setT hV k).
Local Notation graphval k := (@current_value R h2 (n + 1) setT hU k).
Local Notation baseboundary := (@current_boundary R h2 n d setT hV).
Local Notation dtest := (@current_test_exterior_derivative R h2 n d setT hV).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation p := (@normal_top_projection R n).
Local Notation last := (@normal_top_last_covector R n).
Local Notation lifted x := (exist _ x (mem_set Logic.I)).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation g := (subgraph_graph_map f).
Local Notation rho x := (positive_one_covector_interior h2
  (subgraph_graph_orientation f x) last).
Local Notation projrho x := (exterior_power_map (hom_as_linear p) d (rho x)).
Local Notation low := (@normal_top_lower_current R h2 n S).
Local Notation vert := (@normal_top_last_current R h2 d S).

(** Source for [subgraph_lipschitz_boundary_density_action]: the
    boundary density behind the comparison with \lVert\partial T\rVert
    in Federer 4.5.9, p. 487. A cutoff from 4.5.8 is one over the test
    support on the graph. The signed boundary of the subgraph is a
    cycle, so only the negative last-coordinate contraction remains. *)
Lemma subgraph_lipschitz_boundary_density_action (T : C) :
  @subgraph_current_restriction R h2 n T f -> forall psi : D,
  is_measure_integral Leb
    (real_total_integrand (fun x => pairing (projrho x) (tv psi x)))
    (- baseval d (baseboundary T) psi)%:E.
Proof.
move=> hT psi.
have [j hj] := subgraph_graph_cutoffs_on_test hLip psi.
pose th := @normal_top_theta R h2 d psi j.
pose om := @normal_top_omega R h2 d psi j.
pose lo := @normal_top_lower_test R h2 d psi j.
have hLow := subgraph_graph_height_contraction_action hLip lo.
have eLow : (fun x => f x * zero_form_value
    (@current_test_value R h2 (n + 1) setT hU 0 lo (g x))) =
    (fun x => @normal_top_coefficient R h2 n (dtest psi) x * f x).
  apply: funext => x; have [_ _ hLower] := hj x.
  by rewrite hLower mulrC.
rewrite eLow in hLow.
have eLowVal := EFin_inj (measure_integral_unique hLow (hT (dtest psi))).
have hTh := subgraph_graph_vertical_contraction_action hLip th.
have eTh : (fun x => pairing (rho x)
    (@current_test_value R h2 (n + 1) setT hU d th (g x))) =
    (fun x => pairing (projrho x) (tv psi x)).
  apply: funext => x; have [hTheta _ _] := hj x.
  rewrite hTheta.
  change (pairing (rho x) (A_m_dual (hom_as_linear p) (tv psi (p (g x)))) =
    pairing (projrho x) (tv psi x)).
  by rewrite subgraph_graph_projection A_m_dual_pairing.
rewrite eTh in hTh.
have hOm := subgraph_graph_vertical_contraction_action hLip om.
have eOm : (fun x => pairing (rho x)
    (@current_test_value R h2 (n + 1) setT hU d om (g x))) =
    (fun _ : Z => (0 : R)).
  apply: funext => x; have [_ hOmega _] := hj x.
  by rewrite hOmega (lin0 ((@pairing_bilinear R X R^o d).2 _)).
rewrite eOm in hOm.
have eOmVal := EFin_inj (measure_integral_unique hOm
  (real_total_zero_integral (euclidean_lebesgue_is_measure R n))).
have eCut := @normal_top_cutoff_identity R h2 d psi S j.
fold th om lo in eCut.
rewrite subgraph_boundary_height_zero linear0 hom_zeroE sub0r in eCut.
change (graphval d vert om = 0) in eOmVal.
rewrite eOmVal subr0 eLowVal -current_boundary_evaluation in eCut.
rewrite eCut opprK.
exact: hTh.
Qed.

End SubgraphBaseBoundaryAction.
