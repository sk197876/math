(** Federer (1969), 4.5.9 (7), pp. 482 and 489. The base boundary
    acts by the negative projected last-coordinate contraction of
    S. Apply 4.5.8 to S and use that its boundary vanishes. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentBoundary CurrentMassRepresentation
  CurrentMassFiniteAlgebra CurrentRepresentableLinear
  CurrentIntegrationCriterion
  CurrentZeroCovectorMaps MultivectorDualSealed NormalisedCurrentSealed
  MeasureUP MeasureBasic MeasureAlmostUP MeasureIntegralUP
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  SummableRealFunctionUP LatticeL1ApproximationLaws
  NormalTopSlabForm NormalTopForms NormalTopCoefficient NormalTopStatement
  NormalTopFunctional NormalTopIntegrable NormalTopBoundaryValue
  NormalTopBoundary
  NormalTopPullbackField SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphBoundaryCycle SubgraphNormalTopInputs SubgraphTopProjectedAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphBoundaryProjectedAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation CX := (@current_space R h2 (n + 1) setT hU d).
Local Notation DB := (@current_test_space R h2 n setT hV d).
Local Notation cv m := (@current_value R h2 n setT hV m).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation Qv f := (@normal_top_last_current R h2 d (S f)).
Local Notation var Q := (@normal_top_variation R h2 n d Q).
Local Notation den Q := (@normal_top_density R h2 n d Q).
Local Notation ed := (@MultivectorDual.evaluation R X d).
Local Notation field := (@normal_top_pullback_field R h2 n d).
Local Notation paired Q psi := (real_total_integrand
  (fun y : UT => ed (den Q y) (field psi y))).

(** Source for [subgraph_zero_contraction_variation]: the zero current
    in the boundary formula of Federer 4.5.9 (7), p. 489, has zero
    variation on the open domain of the normalized representation. *)
Local Lemma subgraph_zero_contraction_variation :
  var (0 : CX) = (fun _ => 0%E).
Proof.
have hZ := @represented_current_zero R h2 (n + 1) d setT hU.
rewrite (normal_top_variation_represented hZ).
pose mu := @NormalisedCurrent.measure R h2 (n + 1) d setT hU (0 : CX) hZ.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws
    R h2 (n + 1) d setT hU (0 : CX) hZ)).
have e : mu setT = 0%E by rewrite /mu -current_represented_mass_total
  current_mass_zero.
apply: funext => A.
change (mu A = 0%E).
apply/eqP; rewrite eq_le; apply/andP; split.
  rewrite -e.
  exact: (@measure_mono R UT mu hm A setT (subsetT A)).
exact: (@measure_nonnegative R UT mu hm A).
Qed.

(** Source for [federer_4_5_9_7]: the boundary identity of Federer
    4.5.9 (7), p. 482, follows from (6) and 4.5.8 on p. 489. The
    right-hand side is the negative of the actual pairing integral
    of the vertical contraction of S on the pulled-back base test. *)
Theorem federer_4_5_9_7 (f : Z -> R) (T : C) :
  @subgraph_current_hypotheses R h2 n T f -> forall psi : DB,
  is_measure_integral (var (Qv f)) (paired (Qv f) psi)
    (- cv d (bd T) psi)%:E.
Proof.
move=> hHyp psi.
have [hS hR] := @subgraph_normal_top_inputs R h2 d f T hHyp.
have h6 phi := (@federer_4_5_9_6 R h2 n f T hHyp phi).1.
have [h7 _] := @federer_4_5_8_boundary R h2 d (S f) T hS hR h6.
have [_ _ hI0 hIV] := @normal_top_boundary_side_integrals R h2 d
  (S f) psi hS hR.
rewrite subgraph_boundary_height_zero in hI0.
have hZ := @represented_current_zero R h2 (n + 1) d setT hU.
have hm : is_measure (var (0 : CX)).
  rewrite (normal_top_variation_represented hZ).
  exact: (distribution_representation_measure
    (normalised_distribution_representation_laws (@NormalisedCurrent.laws
      R h2 (n + 1) d setT hU (0 : CX) hZ))).
have hEq : measure_almost_equal (var (0 : CX))
    (real_total_integrand (fun _ : UT => 0)) (paired (0 : CX) psi).
  by rewrite /measure_almost_equal /measure_almost_everywhere
    subgraph_zero_contraction_variation.
have hIZ := measure_integral_almost_equal hm (real_total_zero_integral hm) hEq.
have eZ := EFin_inj (measure_integral_unique hI0 hIZ).
have e := h7 psi.
rewrite -current_boundary_evaluation /normal_top_boundary_side
  subgraph_boundary_height_zero eZ sub0r in e.
by rewrite e opprK.
Qed.

End SubgraphBoundaryProjectedAction.
