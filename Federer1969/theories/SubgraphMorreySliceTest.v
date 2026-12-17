(** Federer (1969), 4.5.15, p. 511. Evaluate the original
    identity slices on a scalar test equal to one near their
    compact support. Its flat test seminorm on that support
    is at most one by 4.1.12, p. 367. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet SmoothFunctionSpaceLaws
  ScalarCoefficients AlternatingZero CurrentSpaces CurrentScalarCutoffs
  CurrentCoefficientNorms CurrentZeroCovectorMaps CurrentConstantFields
  CurrentConstantExteriorDerivative CurrentTestExteriorAgreement
  CurrentTestExteriorDerivative CurrentFlatNorm CurrentFlatFormSeminormLaws
  CurrentFlatTestLeastBound CurrentPointEvaluation SliceHolderFlatLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreySliceTest.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Variable K : smooth_compact_set hN U.
Local Notation DT := (@current_test_space R h2 n U hU 0).
Local Notation C := (@current_space R h2 n U hU 0).
Local Notation val := (@current_value R h2 n U hU 0).
Local Notation tv d := (@current_test_value R h2 n U hU d).
Local Notation Q := (@current_flat_test_seminorm R h2 n 0 U hU K).
Local Notation FK := (@current_flat_norm R h2 n 0 U hU K).

(** Source for [subgraph_morrey_compact_scalar_test]: the
    unit scalar test for the zero-dimensional slices of
    Federer 4.5.9(24), p. 484. Use the scalar localizations
    of 4.1.7, p. 358, the constant exterior derivative
    formula of 4.1.7, p. 356, and the seminorm of 4.1.12,
    p. 367. *)
Lemma subgraph_morrey_compact_scalar_test :
  exists chi : DT, Q chi <= 1 /\
    forall x, smooth_compact_carrier K x -> zero_form_value (tv 0 chi x) = 1.
Proof.
have [chi [W [hW [hKW [hWU hOne]]]]] :=
  @current_compact_scalar_cutoff R h2 n U hU K.
pose one := @zero_form R X R^o 1.
pose phi := @current_constant_form R h2 n U hU 0 one.
have hAgreement x : W x -> tv 0 chi x = @current_smooth_value R h2 n U hU 0 phi x.
  move=> hx; by rewrite (hOne x hx) current_constant_form_values //; exact: hWU x hx.
have hExterior := @current_test_exterior_local_agreement R h2 n 0 U hU
  chi phi W hW hWU hAgreement.
exists chi; split.
- apply: (@current_flat_test_least_pointwise_bound R h2 n 0 U hU K chi 1 ler01).
  move=> x hx; have hxW := hKW x hx; split.
  + rewrite (hOne x hxW) current_zero_form_coefficient_norm.
    by change (is_true (`|zero_form_value one| <= 1)); rewrite /one zero_formK normr1.
  + rewrite hExterior // current_constant_form_exterior_zero.
    rewrite (smooth_function_zero_value (@current_smooth_space_laws R h2 n U hU 1)).
    by rewrite (real_seminorm_zero (@current_form_comass_real_norm R h2 n 1).1) ler01.
- by move=> x hx; rewrite hOne ?zero_formK //; exact: hKW x hx.
Qed.

(** Source for [subgraph_morrey_evaluate_slice_bound]: the
    dual seminorm formula in Federer 4.1.12, p. 367,
    applied to the difference of the slices bounded in
    4.3.10, pp. 447–448. *)
Lemma subgraph_morrey_evaluate_slice_bound (chi : DT) (A B : C) (c : R) :
  Q chi <= 1 -> 0 <= c -> (FK (A-B) <= c%:E)%E ->
  `|val A chi - val B chi| <= c.
Proof.
move=> hQ hc hAB.
have h := @slice_holder_flat_test_bound R h2 n 0 U hU K (A-B) c chi hAB.
have hEval : val (A-B) chi = val A chi-val B chi.
  change (@current_point_evaluation R h2 n 0 U hU chi (A-B) =
    @current_point_evaluation R h2 n 0 U hU chi A -
    @current_point_evaluation R h2 n 0 U hU chi B).
  exact: linearB.
rewrite hEval in h.
have hBound := ler_wpM2l hc hQ.
rewrite mulr1 in hBound.
exact: (le_trans h hBound).
Qed.
End SubgraphMorreySliceTest.
