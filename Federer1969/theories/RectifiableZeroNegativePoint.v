(** Federer (1969), 4.1.28, pp. 384–385:
    degree-zero check of the literal five-condition
    assertion. The actual negative unit point
    current is rectifiable and compactly supported,
    but fails the literal simplicity requirement
    in condition (4). This is a proposed
    source correction, not an assertion proved
    by Federer. It uses the earlier original
    integer zero-current class and the retained
    empty-product definition of 1.6.1, p. 23. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ZeroDimensionalCoefficients AlternatingForms AlternatingZero CurrentSpaces
  SmoothCompactSet CurrentDirac DiracCurrentBounds CurrentSupportGeometry
  IntegralCurrentClassesUP RectifiableCurrentApproximationUP RectifiableCurrentNegate
  RectifiableZeroPolyhedral IntegralPolyhedralZeroLipschitzImage
  RectifiableCurrentCharacterisationUP RectifiableZeroTangentDensityPositive.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section NegativePointBoundary.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Local Notation X := (R_n R 0%N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 0%N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R 0%N)).
Local Notation U := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C := (@current_space R h2 0%N U hU 0%N).
Local Notation DT := (@current_test_space R h2 0%N U hU 0%N).
Local Notation ev := (@current_test_value R h2 0%N U hU 0%N).
Local Notation action := (@current_value R h2 0%N U hU 0%N).
Local Notation P := (@dirac_current R h2 0%N U hU (0 : X)).
Local Notation support := (@current_support R h2 0%N U hU 0%N).

(** Source for [rectifiable_zero_negative_point]: the
    degree-zero failure of (1) implying the
    literal (4) in 4.1.28, pp. 384–385.
    The first condition holds in its original
    integer additive group, the support is
    compact, and a genuine unit test rules
    out the fourth condition. *)
Theorem rectifiable_zero_negative_point :
  @is_rectifiable_current R h2 0%N U hU 0%N (-P) /\
  @compact (real_norm_metric_space hNX) (support (-P)) /\
  ~ @is_integer_tangent_density_current R h2 0%N 0%N U hU (-P).
Proof.
pose K := @Build_smooth_compact_set R X NX hNX U [set (0 : X)]
  (fun _ _ => Logic.I) (@compact_set1 (real_norm_metric_space hNX) (0 : X)).
have hP : @is_rectifiable_current_supported_in R h2 0%N 0%N U hU K P.
  apply: (@rectifiable_zero_polyhedral_iff R h2 0%N U hU K P).2.
  exact: (@integral_polyhedral_dirac_in_index R h2 0%N U hU K (0 : X) (erefl _)).
split; first by exists K; exact: rectifiable_current_negate hP.
split.
- apply: (@current_support_compact_bound R h2 0%N 0%N U hU K (-P)) => x _.
  change (x = 0); exact: zero_coordinate_vector.
- move=> hDensity.
  have [phi hPhi] := @dirac_current_unit_test R h2 0%N U hU (0 : X) Logic.I.
  have hUnit : forall x : X, zero_form_value (ev phi x) = 1.
    move=> x; rewrite (zero_coordinate_vector x).
    by rewrite dirac_current_evaluation in hPhi.
  have hPositive : (0 <= action (-P) phi)%R.
    apply: (@rectifiable_zero_tangent_density_positive_action R h2 0%N U hU
      (-P) phi hDensity) => x.
    by rewrite hUnit; exact: ler01.
  have hNegative : action (-P) phi = -1.
    rewrite linearN.
    change (- (action P phi) = - (1 : R)).
    by rewrite hPhi.
  by rewrite hNegative ler0N1 in hPositive.
Qed.
End NegativePointBoundary.
