(** Federer (1969), 4.5.9 (6), pp. 482 and 489. The two projected
    actions are the signed integrals of the compact top coefficients
    against the lower-coordinate contractions of S. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentConstantFields CurrentContraction
  CurrentDegreeTransport CurrentZeroCovectorMaps MultivectorDualSealed
  MeasureIntegralUP SummableRealFunctionUP ExtendedRealOrderLimit
  ExtendedIncreasingLimitSupremum NormalTopSlab NormalTopSlabForm NormalTopForms
  NormalTopStatement NormalTopCoefficient NormalTopFunctional
  NormalTopIntegrable
  NormalCurrentsUP SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphSmoothingLowerVariation SubgraphNormalTopInputs
  SubgraphCutoffScalarProjection SubgraphBetaBaseLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphTopProjectedAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation DB := (@current_test_space R h2 n setT hV n).
Local Notation cv := (@current_value R h2 n setT hV n).
Local Notation cvX m := (@current_value R h2 (n + 1) m setT hU).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation p := (@normal_top_projection R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation ed := (@MultivectorDual.evaluation R X 0).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation var Q := (@normal_top_variation R h2 n 0 Q).
Local Notation den Q := (@normal_top_density R h2 n 0 Q).
Local Notation Qh f := (@normal_top_lower_current R h2 n (S f)).
Local Notation const := (@current_constant_form R h2 (n + 1) setT hU n
  (@normal_top_lower_covector R h2 n)).
Local Notation Q0 f := (@current_contraction R h2 (n + 1) n 0 setT hU const
  (@current_degree_transport R h2 (n + 1) setT hU n (n + 0)
    (esym (addn0 n)) (S f))).
Local Notation paired Q phi := (real_total_integrand (fun y : UT =>
  ed (den Q y) (zf (coef phi (p (set_val y)))))).
Local Notation theta := (@subgraph_projection_scalar_test R h2 n).

(** Source for [federer_4_5_9_6]: the two identities for every test
    phi in Federer 4.5.9 (6), p. 482. Read the projected action of
    each contraction by its actual normalized pairing integral,
    as in 4.5.8, p. 482. The finite cutoff actions have the same
    limits on the ambient and base sides (p. 489). *)
Theorem federer_4_5_9_6 (f : Z -> R) (T : C) :
  @subgraph_current_hypotheses R h2 n T f -> forall phi : DB,
  is_measure_integral (var (Qh f)) (paired (Qh f) phi) (cv T phi)%:E /\
  is_measure_integral (var (Q0 f)) (paired (Q0 f) phi)
    (cv (@subgraph_base_euclidean_current R h2 n) phi)%:E.
Proof.
move=> hHyp phi; have [_ _ hN] := hHyp.
have [h0 [hH _]] := @subgraph_smoothing_lower_projected_bounds
  R h2 n f T hN.1 hHyp.
have [hR0 hRH] := @subgraph_lower_projected_radon R h2 n f T hHyp.
have [L0 LH] := @subgraph_beta_base_limits R h2 n f T phi hHyp.
have [b0 [hb0 hL0]] := @subgraph_scalar_projection_cutoff_limit
  R h2 n phi (Q0 f) h0 hR0.
have [bH [hbH hLH]] := @subgraph_scalar_projection_cutoff_limit
  R h2 n phi (Qh f) hH hRH.
have e0 j := (@subgraph_projection_scalar_top_test_actions R h2 n
  phi (S f) j).1.
have eH j := (@subgraph_projection_scalar_top_test_actions R h2 n
  phi (S f) j).2.
rewrite (funext (fun j => congr1 (fun a : R => a%:E) (e0 j))) in hL0.
rewrite (funext (fun j => congr1 (fun a : R => a%:E) (eH j))) in hLH.
have eb0 := extended_order_limit_unique hL0 L0.
have ebH := extended_order_limit_unique hLH LH.
by rewrite -eb0 -ebH; split.
Qed.

End SubgraphTopProjectedAction.
