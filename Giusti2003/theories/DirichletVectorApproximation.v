(** Giusti (2003), section 10.4, equations (10.61) and (10.62),
    pp. 369–370. The assembled smooth tests converge to the
    solution and its weak gradient in quadratic mean. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP CurrentMapDifferential EuclideanLebesgueDimensions MeasureUP MeasureRestriction
  MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality AdmissibleDeformationRectifiableRestriction MeasureIntegralAlmostEquality SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  SymmetricMonomialTuples Distributions DistributionIteratedDerivative EllipticSystemForms ExtendedRealOrderLimit.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevCompactTestLp.
From Giusti2003 Require Import DirichletGradientAssembly DirichletVectorTestAssembly
  DirichletCoordinateSquareConvergence.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVectorApproximation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set E)).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set E)).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation derive := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation word i := (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation diff phi := (@current_map_differential R m k setT phi).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation norm := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Variables (u : X -> Y) (F : X -> 'I_m -> 'I_k -> R^o).
Variable p : nat -> {ffun 'I_k -> DT}.
Local Notation Du := (fun x => @giusti_10_61_assemble_gradient R m k (F x)).
Local Notation phi := (fun l => @giusti_10_61_assemble_vector_test R m k U hU (p l)).
Local Notation ev_err l j := (fun x => tv (p l j) x-u x j).
Local Notation grad_err l ij := (fun x => tv (derive (word ij.1) (p l ij.2)) x-F x ij.1 ij.2).

Theorem giusti_10_62_dirichlet_vector_approximation :
  (forall j : 'I_k, L (fun x => u x j) /\ Lim (fun l => norm (ev_err l j))) ->
  (forall ij : I, L (fun x => F x ij.1 ij.2) /\ Lim (fun l => norm (grad_err l ij))) ->
  (forall l, is_elliptic_system_test U (phi l)) /\
  exists a b : nat -> R,
    (forall l, Int (fun x => (NY (phi l x-u x))^+2) (a l)) /\
    (forall l, Int (fun x => (NH (diff (phi l) x-Du x))^+2) (b l)) /\ Lim a /\ Lim b.
Proof.
move=> hu hF.
split; first by move=> l; exact: giusti_10_61_assemble_vector_test_compact.
have hTest (t : DT) : L (tv t) := @gt_7_24_smooth_test_lp R m U hU t 2 (ler1n R 2).
have hVal l j : L (ev_err l j).
  exact: (@total_scalar_lp_subtract R E mu hm (2:R)%:E _ _ (hTest (p l j)) (hu j).1).
have hGrad l (ij : I) : L (grad_err l ij).
  exact: (@total_scalar_lp_subtract R E mu hm (2:R)%:E _ _
    (hTest (derive (word ij.1) (p l ij.2))) (hF ij).1).
have [a [ha hA]] := @giusti_10_62_coordinate_square_convergence R E [the finType of 'I_k] mu hm
  (fun l j => ev_err l j) hVal (fun j => (hu j).2).
have [b [hb hB]] := @giusti_10_62_coordinate_square_convergence R E I mu hm
  (fun l ij => grad_err l ij) hGrad (fun ij => (hF ij).2).
exists a,b; split.
- move=> l.
  have eVal : (fun x => (NY (phi l x-u x))^+2) = fun x => \sum_(j < k) (ev_err l j x)^+2.
    apply: funext=> x; rewrite inner_norm_sqr /euclidean_inner_product.
    by apply: eq_bigr=> j _; rewrite /giusti_10_61_assemble_vector_test !ffunE expr2.
  by rewrite eVal.
split; last by split.
move=> l.
apply: (@measure_integral_almost_equal R E mu hm _ _ _ (hb l)).
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _
  (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
exists (((NH (diff (phi l) x-Du x))^+2)%:E).
rewrite !real_total_integrand_graph; split=> //.
rewrite giusti_10_61_gradient_difference_square; congr (_%:E).
apply: eq_bigr=> -[i j] _ /=.
by rewrite (@giusti_10_61_assembled_gradient_entry R m k U hU (p l) x i j hx).
Qed.
End DirichletVectorApproximation.
