(** Federer (1969), 4.2.25(g), p. 423. Reversing the orientation
    replaces the scalar top density by its negative. An integer
    density whose positive and negative unit layers are null gives
    the zero current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentRepresentableLinear CurrentPointEvaluation CurrentMassSealed
  CurrentMassZeroDetection NormalCurrentsUP EuclideanLebesgueDimensions
  NormalTopCoefficient SubgraphCurrentStatement SubgraphHeightSliceGeometry
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasurableFunctionUP PartialFunctionUP
  MeasureIntegralUniqueness MeasureConullZeroIntegral
  SummableRealFunctionUP SummableRealArithmetic MeasurableExtendedParts
  MeasureIntegralNegation SlicePropertiesMassIdentity VitaliNonmeasurableSet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IndecomposableTopNegateDensity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C m := (@current_space R h2 n setT hV m).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation cv := (@current_value R h2 n setT hV n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation rep m :=
  (@is_integration_representable_current R h2 n m setT hV).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation hyp f T := (@subgraph_current_hypotheses R h2 n T f).

(** Source for [indecomposable_top_negated_density]: the signed
    interpretation of Federer 4.2.25(g), p. 423, uses the negative
    density for -T. This is the original action of 4.1.7 and the
    local normality hypothesis of 4.5.9. *)
Lemma indecomposable_top_negated_density (f : X -> R) (T : C n) :
  hyp f T -> hyp (fun x => - f x) (- T).
Proof.
move=> [hf hRes hNorm]; split.
- have hN := @measurable_extended_negation R X Leb hm _ hf.
  change (is_measure_measurable_function Leb
    (partial_extended_function_negate (real_total_integrand f))) in hN.
  by rewrite slice_real_negate_graph in hN.
- move=> phi.
  have hI := @real_total_integral_scale R X Leb hm
    (fun x => coef phi x * f x) (cv T phi) (-1) (hRes phi).
  rewrite current_value_negate.
  have e : (fun x : X => (-1) * (coef phi x * f x)) =
      (fun x => coef phi x * (- f x)).
    by apply: funext => x; rewrite mulN1r mulrN.
  by rewrite e mulN1r in hI.
split.
- have h := @represented_current_difference R h2 n n setT hV 0 T
    (@represented_current_zero R h2 n n setT hV) hNorm.1.
  by rewrite sub0r in h.
change (rep d (bd (- T))).
rewrite linearN.
have h := @represented_current_difference R h2 n d setT hV 0 (bd T)
  (@represented_current_zero R h2 n d setT hV) hNorm.2.
by rewrite sub0r in h.
Qed.

(** Source for [indecomposable_top_two_null_layers]: for the scalar
    integer density of Federer 4.2.25(g), p. 423, both signed unit
    layers being null forces the original current to vanish. Use
    the exact top-degree mass of 4.1.7, p. 358. *)
Lemma indecomposable_top_two_null_layers (f : X -> R) (T : C n) :
  measure_almost_everywhere Leb [set x | @real_integers R (f x)] ->
  is_measure_integral Leb (real_total_integrand (fun x => `|f x|))
    (@CurrentMass.value R h2 n n setT hV T) ->
  Leb (@subgraph_height_superlevel R n f 1) = 0%E ->
  Leb (@subgraph_height_superlevel R n (fun x => - f x) 1) = 0%E ->
  T = 0.
Proof.
move=> hZ hMass hPos hNeg.
have hP : measure_almost_everywhere Leb
    (~` @subgraph_height_superlevel R n f 1).
  by rewrite /measure_almost_everywhere setCK.
have hN : measure_almost_everywhere Leb
    (~` @subgraph_height_superlevel R n (fun x => - f x) 1).
  by rewrite /measure_almost_everywhere setCK.
have hAE := measure_almost_everywhere_and hm hZ
  (measure_almost_everywhere_and hm hP hN).
have h0 : measure_almost_everywhere Leb
    [set x | partial_function_graph (real_total_integrand (fun y => `|f y|))
      x 0%E].
  apply: (measure_almost_everywhere_mono hm _ hAE) => x [hI [hp hn]].
  have hup : f x < 1 by rewrite ltNge; exact/negP.
  have hdown : - f x < 1 by rewrite ltNge; exact/negP.
  have hLo : -1 < f x by lra.
  have hSmall : `|f x| < 1 by rewrite ltr_norml hLo hup.
  change (partial_function_graph
    (real_total_integrand (fun y => `|f y|)) x 0%E).
  by rewrite real_total_integrand_graph (real_integers_small hI hSmall) normr0.
apply: current_mass_zero_implies_zero.
exact: measure_integral_unique hMass (measure_almost_zero_integral hm h0).
Qed.

End IndecomposableTopNegateDensity.
