(** Federer (1969), 5.2.6, p. 541. The square-norm
    bound against the distributional tests passes to
    the regularized gradient. Finite summation and
    the scalar contraction give the printed constant. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness EuclideanLebesgueDimensions
  RealNormUP NormDifferentialUP Distributions MeasureSubsetIntegral MeasureIntegralUniqueness
  SummableRealFunctionUP EllipticDistributionSystem EllipticFiniteTestIntegrals.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticGradientTestTransfer.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables U V : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS U hU).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation dv := (@distribution_value R X R^o NX NS GX GS U hU).
Local Notation diff i := (@distribution_directional_derivative R X R^o NX NS GX GS U hU
  E ev hE D hD (@coordinate_basis R m i)).

(** Source for [elliptic_gradient_test_bound_after_convolution]:
    the second sequence of displays on p. 541 of Federer
    5.2.6. A convolution test that contracts each scalar
    square norm preserves the common array bound. *)
Theorem elliptic_gradient_test_bound_after_convolution (T : 'I_k -> DD)
    (F : 'I_m -> 'I_k -> X -> R) (M : R)
    (w : 'I_m -> 'I_k -> DT V hV) (Q : 'I_m -> 'I_k -> DT U hU) :
  @has_elliptic_distributional_gradient_bound R m k U hU T M ->
  (forall i j, is_measure_subset_integral mu V
    (real_total_integrand (fun x => F i j x * tv V hV (w i j) x))
    (dv (diff i (T j)) (Q i j))%:E) ->
  (forall i j, exists a b : R, 0 <= b /\ b <= a /\
    is_measure_subset_integral mu V (real_total_integrand (fun x => (tv V hV (w i j) x)^+2)) a%:E /\
    is_measure_subset_integral mu U (real_total_integrand (fun x => (tv U hU (Q i j) x)^+2)) b%:E) ->
  exists a t : R, 0 <= t /\
    is_measure_subset_integral mu V (real_total_integrand (fun x =>
      \sum_(i < m) \sum_(j < k) (F i j x * tv V hV (w i j) x))) a%:E /\
    is_measure_subset_integral mu V (real_total_integrand (fun x =>
      \sum_(i < m) \sum_(j < k) (tv V hV (w i j) x)^+2)) (t^+2)%:E /\
    a <= M*t.
Proof.
move=> [hM hBound] hInt hContraction.
pose I := [the finType of ('I_m*'I_k)%type].
have hSelect (s : I) := hContraction s.1 s.2.
have hPairs (s : I) : exists p : R*R, 0 <= p.2 /\ p.2 <= p.1 /\
    is_measure_subset_integral mu V (real_total_integrand (fun x => (tv V hV (w s.1 s.2) x)^+2)) p.1%:E /\
    is_measure_subset_integral mu U (real_total_integrand (fun x => (tv U hU (Q s.1 s.2) x)^+2)) p.2%:E.
  have [a [b h]] := hSelect s.
  by exists (a,b).
have [d hd] := choice hPairs.
pose a i j := (d (i,j)).1.
pose b i j := (d (i,j)).2.
pose sqA := \sum_(i < m) \sum_(j < k) a i j.
pose sqB := \sum_(i < m) \sum_(j < k) b i j.
have hAB : sqB <= sqA.
  apply: ler_sum=> i _; apply: ler_sum=> j _; exact: (hd (i,j)).2.1.
have hB0 : 0 <= sqB.
  apply: sumr_ge0=> i _; apply: sumr_ge0=> j _; exact: (hd (i,j)).1.
have hIA : is_measure_subset_integral mu V (real_total_integrand (fun x =>
      \sum_(i < m) \sum_(j < k) (tv V hV (w i j) x)^+2)) sqA%:E.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> i.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> j.
  exact: (hd (i,j)).2.2.1.
have hIB : is_measure_subset_integral mu U (real_total_integrand (fun x =>
      \sum_(i < m) \sum_(j < k) (tv U hU (Q i j) x)^+2)) sqB%:E.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> i.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> j.
  exact: (hd (i,j)).2.2.2.
have [s [hs [hsI hsBound]]] := hBound Q.
have hsEq : s^+2 = sqB := congr1 (@fine R) (measure_integral_unique hsI hIB).
pose t := Num.sqrt sqA.
have ht : 0 <= t := sqrtr_ge0 _.
have htEq : t^+2 = sqA := sqr_sqrtr (le_trans hB0 hAB).
have hS : s <= t by rewrite -(ler_sqr hs ht) hsEq htEq.
pose c := \sum_(i < m) \sum_(j < k) dv (diff i (T j)) (Q i j).
exists c,t; split=> //; split.
- apply: (elliptic_finite_test_subset_integrals_sum hm)=> i.
  apply: (elliptic_finite_test_subset_integrals_sum hm)=> j.
  exact: hInt.
- split; first by rewrite htEq.
  exact: (le_trans hsBound (ler_wpM2l hM hS)).
Qed.
End EllipticGradientTestTransfer.
