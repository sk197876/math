(** Federer (1969), 4.2.12, printed p. 409, supporting lemma: inverse
    images of product null sets under product maps. Let alpha_i, beta_i
    be measures over spaces X_i, Y_i (i = 1, 2) whose cartesian products
    (2.6.1, p. 114) are Borel regular, and let F : X_1 -> X_2 and
    Q : Y_1 -> Y_2 be continuous maps such that F^{-1}(S) is alpha_1
    null whenever S is alpha_2 null, and Q^{-1}(T) is beta_1 null
    whenever T is beta_2 null. Then (F x Q)^{-1}(N) is alpha_1 x beta_1
    null whenever N is alpha_2 x beta_2 null. The proof replaces N by a
    Borel superset of measure zero, whose inverse image is a Borel set,
    and applies Fubini's theorem 2.6.2(2), p. 115, to its vertical
    sections. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic ProductMeasure ProductSections ProductNullSections
  CountablyMeasurableUP CountablyMeasurableSubsets BorelRegularMeasureUP
  TopologicalBorel
  BorelFunctionBasic TopologicalProductMaps ProjectionNullImageFubini.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ProductNullPullback.
Variable R : realType.
Variables X1 X2 Y1 Y2 : topologicalType.
Variables (alpha1 : set X1 -> \bar R) (alpha2 : set X2 -> \bar R).
Variables (beta1 : set Y1 -> \bar R) (beta2 : set Y2 -> \bar R).
Hypotheses (ha1 : is_measure alpha1) (ha2 : is_measure alpha2).
Hypotheses (hb1 : is_measure beta1) (hb2 : is_measure beta2).
Local Notation P1 := (product_measure ha1 hb1).
Local Notation P2 := (product_measure ha2 hb2).
Hypothesis hP1 : is_measure P1.
Hypothesis hr1 : is_borel_regular_measure P1.
Hypothesis hw1 : measure_countably_measurable P1 setT.
Hypothesis hr2 : is_borel_regular_measure P2.
Variables (F : X1 -> X2) (Q : Y1 -> Y2).
Hypothesis hFc : continuous F.
Hypothesis hQc : continuous Q.
Hypothesis hF : forall S, alpha2 S = 0 -> alpha1 (F @^-1` S) = 0.
Hypothesis hQ : forall T, beta2 T = 0 -> beta1 (Q @^-1` T) = 0.

(** Source for [product_null_pullback]: (F x Q)^{-1}(N) is
    alpha_1 x beta_1 null whenever N is alpha_2 x beta_2 null, by 2.2.3,
    p. 61, and 2.6.2(2), p. 115; supporting Federer 4.2.12, p. 409. *)
Lemma product_null_pullback (N : set (X2 * Y2)) :
  P2 N = 0 -> P1 ((fun z => (F z.1, Q z.2)) @^-1` N) = 0.
Proof.
move=> hN.
have [N' [hNN' [hBN' hval]]] := borel_regular_cover hr2 N.
have hN'0 : P2 N' = 0 by rewrite -hval.
pose Phi := fun z : X1 * Y1 => (F z.1, Q z.2).
have hPhi : continuous Phi.
  apply: topological_pair_continuous=> z.
    apply: (@continuous_comp _ _ _ fst F z); last exact: hFc.
    exact: first_projection_continuous.
  apply: (@continuous_comp _ _ _ snd Q z); last exact: hQc.
  exact: second_projection_continuous.
have hB : borel_set (Phi @^-1` N').
  exact: (borel_function_preimage (continuous_borel_function hPhi) hBN').
have hm : measure_measurable P1 (Phi @^-1` N').
  exact: (borel_regular_borel_measurable hP1 hr1 hB).
have hc := measurable_subset_countably_measurable hP1 hm (@subsetT _ _) hw1.
apply: (measure_null_subset hP1 (preimage_subset hNN')).
apply: (measurable_product_null_vertical hc).
have hv := product_null_vertical_sections hN'0.
have hv1 : measure_almost_everywhere alpha1
    [set t | beta2 (product_vertical_section N' (F t)) = 0].
  exact: (hF hv).
apply: (measure_almost_everywhere_mono ha1 _ hv1)=> t ht.
exact: (hQ ht).
Qed.

End ProductNullPullback.
