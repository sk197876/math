(** Federer (1969), 4.3.18, p. 459. The trace of the
    boundary on the time-zero section is analytic. It is
    the difference between the boundary and its positive cut. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormAnalyticUP RealMetricBackground CovariantMeasureOpenMeasurability CurrentDomain CurrentSpaces
  CurrentBoundary CurrentBoundarySupport CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentIntegrationCriterion CurrentMeasurableRestriction CurrentSlicesUP
  TopologicalGroupUP AnalyticChainUP AnalyticChainGroup AnalyticChainLocalPositiveCut
  AnalyticChainCutLocalSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainBoundaryTrace.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation UT := (current_domain R n U).
Local Notation spt d := (@current_support R h2 n U hU d).
Local Notation Ana d := (@is_analytic_chain R h2 n U hU d).
Local Notation Rep := (@is_integration_representable_current R h2 n m U hU).
Local Notation bd := (@current_boundary R h2 n m U hU).
Variable u : X -> R.
Hypothesis hCont : continuous (u : XT -> real_line_metric R).
Hypothesis hAna : @norm_analytic R X R^o N (fun z : R^o => `|z|) hN
  (@scalar_absolute_value_norm R) U u.
Local Notation A := (@current_slice_strict_superlevel R n U u 0).
Local Notation hA Q hQ := (@current_slice_strict_superlevel_measurable R h2 n U hU u hCont m Q hQ 0).
Local Notation cut Q hQ := (@current_measurable_restriction R h2 n m U hU Q hQ A (hA Q hQ)).

(** Source for [analytic_chain_boundary_trace]: the chain
    (∂S) restricted to the zero level in Federer 4.3.18,
    p. 459, since the current and its boundary have support
    on the nonnegative side. *)
Theorem analytic_chain_boundary_trace (S : C m.+1) (hB : Rep (bd S)) :
  Ana m.+1 S -> (forall x, spt m.+1 S x -> 0 <= u x) ->
  Ana m (bd S - cut (bd S) hB) /\ spt m (bd S - cut (bd S) hB) `<=` [set x | u x=0].
Proof.
move=> hS hSup.
have hAB := @federer_4_2_28_boundary R h2 n U hU m S hS.
have hCut := @analytic_chain_local_positive_cut R h2 n m U hU u hCont hAna (bd S) hB hAB.
split.
  exact: (@subgroup_mul (C m) _ _ _ (Ana m) (@federer_4_2_28_subgroup R h2 n U hU m)
    (bd S) (-cut (bd S) hB) hAB (analytic_chain_negate hCut)).
pose O := [set x : XT | 0 < u x].
have hO : @open XT O := @real_strict_upper_level_open R XT u 0 hCont.
have hOut := @analytic_chain_cut_interior_agreement R h2 n m U hU (bd S) hB A (hA (bd S) hB)
  O hO (fun x hx=> hx).
have hIn := @current_measurable_restriction_support_subset R h2 n m U hU (bd S) hB A (hA (bd S) hB).
have hSupport := @current_support_linear_union R h2 n m U hU (-1) (cut (bd S) hB) (bd S).
rewrite scaleN1r addrC in hSupport.
move=> x hx.
have hn : 0 <= u x.
  apply: hSup; apply: (@current_boundary_support_subset R h2 n m U hU S x).
  by case: (hSupport x hx); [exact: hIn x|].
have hp : u x <= 0 by rewrite leNgt; apply/negP; exact: (hOut x hx).2.
by apply/eqP; rewrite eq_le hp hn.
Qed.
End AnalyticChainBoundaryTrace.
