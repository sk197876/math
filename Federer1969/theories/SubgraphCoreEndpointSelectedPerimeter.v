(** Federer (1969), 4.5.9(5), pp. 491–493. The selected open cut
    gives the projected characteristic perimeter bound. Its
    finite boundary mass also yields the integer current needed
    in the one-dimensional case. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormMetric NormOpenDomainLaws HilbertFormCompactness
  CurrentSpaces CurrentBoundary CurrentMassSealed CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentFiniteMassRepresentation IntegralCurrentClassesUP SmoothCompactSet
  EuclideanLebesgueDimensions EuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicFull MetricClosedBalls MeasureUP TopologicalBorel
  BoundaryRectifiabilityLocalReplacement NormalTopSlabForm NormalTopCoefficient
  SubgraphCurrentHead SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphBoundaryCycle SubgraphNormalTopInputs SubgraphHeightLevelRectifiable
  SubgraphCoreRelativeBallGeometry SubgraphCoreEndpointProjectedCurrent
  SubgraphCoreEndpointContentComparison
  SubgraphCoreEndpointSelectedBallBoundary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreEndpointSelectedPerimeter.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation N := (n+1)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation H := (@euclidean_inner_productP R N).
Local Notation NX := (inner_norm H).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm H)).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hFull := (fun (x : Z) (_ : True) =>
  @norm_full_domain_interior R (R_n R n)
    (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation rep :=
  (@is_integration_representable_current R h2 N n setT hU).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation bd := (@current_boundary R h2 n d setT hFull).
Local Notation M := (@CurrentMass.value R h2 n d setT hFull).
Local Notation Char V hV := (@euclidean_characteristic_current R h2 n V hV).
Local Notation Rect := (@is_locally_rectifiable_current R h2 n setT hFull d).

Variables (T : C) (f : Z -> R).
Hypothesis hHyp : @subgraph_current_hypotheses R h2 n T f.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Hypothesis hS : rep S.
Local Notation gamma :=
  (@CurrentOpenAmbientVariation.value R h2 N n setT hU S hS).
Hypothesis hCarried : gamma (~` subgraph_current_core f) = 0%E.
Variable Nbad : set Z.
Hypotheses (hNBorel : borel_set Nbad) (hNE : Nbad `<=` subgraph_current_jump f).
Local Notation P a s := (@subgraph_core_endpoint_projected_ball R n f Nbad a s).

(** Source for [subgraph_core_endpoint_select_projected_perimeter]:
    the selected projected perimeter inequality on p. 492. The
    radius slack is of higher order than the ambient density,
    and the projected boundary is locally rectifiable. *)
Theorem subgraph_core_endpoint_select_projected_perimeter (a : X) (r : R) :
  0 < r -> exists s : R, r < s < 2 * r /\
    exists hP : measure_measurable L (P a s),
      Rect (bd (Char (P a s) hP)) /\
      (r%:E * M (bd (Char (P a s) hP)) <=
       gamma (metric_closed_ball a (2 * r)) + (r^+n.+1)%:E)%E.
Proof.
move=> hr.
have [hNormal _] := @subgraph_normal_top_inputs R h2 d f T hHyp.
have hCycle := @subgraph_boundary_cycle R h2 d f.
have hE : 0 < r^+n := exprn_gt0 _ hr.
have [hFin [s [hs [hB hSBound]]]] :=
  @subgraph_core_endpoint_selected_ball_boundary_open_ambient R h2 N d
    hU S hS a r (r^+n) hNormal hCycle hr hE.
pose W := [set y : XT | NX (y-a) < s].
pose K := @closed_ball_index R N a (2 * r).
have hW := @subgraph_core_norm_ball_open R N a s.
have hWK : W `<=` smooth_compact_carrier K.
  move=> y hy; exact: ltW (lt_trans hy (andP hs).2).
have [hP hM] := @subgraph_core_endpoint_projected_perimeter R h2 d
  T f hHyp hS hCarried W hW hB K hWK Nbad hNBorel hNE.
pose V := P a s.
pose Bdy := bd (Char V hP).
have hrE : (0 <= r%:E)%E by rewrite lee_fin ltW.
have hMass := le_trans (lee_wpmul2l hrE hM) hSBound.
have eSlack : r * r^+n = r^+n.+1 by rewrite [r^+n.+1]exprS.
have eBall : [set y : XT | NX (y-a) <= 2 * r] =
    @metric_closed_ball R X a (2 * r).
  apply: funext=> y; apply: propext.
  change (is_true (NX (y-a) <= 2 * r) <->
    is_true (NX (a-y) <= 2 * r)).
  by rewrite -[a-y]opprB inner_normN.
rewrite eBall eSlack in hMass.
have hFinBound := lte_add_pinfty hFin (ltry (r^+n.+1)).
rewrite eBall in hFinBound.
have hRFin : (M Bdy < +oo)%E.
  have h := le_lt_trans hMass hFinBound.
  change (is_true ((r%:E * M Bdy) < +oo)%E) in h.
  case: (ltP (M Bdy) (+oo%E)) => // hInf.
  have eInf : M Bdy = +oo%E by apply/eqP; rewrite eq_le leey hInf.
  by move: h; rewrite eInf gt0_muley ?lte_fin ?ltxx.
have hRep := @current_finite_mass_representation R h2 n d setT hFull Bdy hRFin.
have hRect := @characteristic_boundary_locally_rectifiable R h2 d hFull V hP.
rewrite open_euclidean_characteristic_current_full in hRect.
exists s; split; first exact hs.
exists hP; split; first exact: hRect hRep.
exact hMass.
Qed.
End SubgraphCoreEndpointSelectedPerimeter.
