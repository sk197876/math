(** Giusti (2003), section 10.3, Theorem 10.15.
    The gradient operator chosen from the quadratic divergence
    solutions is additive almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology cardinality.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  EuclideanCoordinateMetric EuclideanCoordinateTopology FiniteCoordinates Hom NormDifferentialUP RealNormUP NormMetric HilbertFormCompactness
  CoveringFamilyUP EllipticSystemForms CurrentMapDifferential FiniteNormMetricPolish
  MeasurableTotalBasic MeasureUP MeasureRestriction MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionBasic MeasurableFunctionUP ClassOneWeakHarmonic MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic Bilinear BilinearNegation.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import DirichletGradientAssembly BoundaryLocalWeakDerivativeUnique
  BoundaryWeakDerivativeAgreement BoundaryActualTraceErrors InteriorHomogeneousComparison.
From Giusti2003 Require Import DirichletBallPoissonData DirichletVolumeGradientLinearity.
From Giusti2003 Require Import DirichletDivergenceData DirichletDivergenceGradientLinearity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletDivergenceDataAdditive.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NX := (inner_norm hX).
Local Notation e := (@coordinate_basis R m).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (z : E) (r : R).
Local Notation U := [set x : E | inner_norm hX (x-z)<r].
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation D f := (@giusti_10_57_divergence_data R n k z r f).
Local Notation AE := (measure_almost_everywhere mu).
Local Notation F P := (divergence_gradient P).
Variables (f g : X -> H).
Local Notation sum := (fun x => f x+g x).
Variables (Pf : D f) (Pg : D g) (Ps : D sum).
Theorem giusti_10_57_divergence_data_additive_gradient :
  AE [set x : E | F Ps x = F Pf x+F Pg x].
Proof.
pose J := [the finType of ('I_1 + bool)%type].
pose load (j : J) := match j with inl _ => sum | inr true => f | inr false => g end.
pose data (j : J) : D (load j) :=
  match j as t return D (load t) with inl _ => Ps | inr true => Pf | inr false => Pg end.
pose lambda (j : J) : R := if j is inl _ then 1 else -1.
have hSum (V : lmodType R) (a b c : V) :
  (\sum_(j : J) lambda j *: (match j with inl _ => a | inr true => b | inr false => c end)) = a-(b+c).
  by rewrite big_sumType /= big_ord_recl big_ord0 big_bool scale1r addr0 !scaleN1r opprD.
have hZero x : \sum_j lambda j *: load j x = 0.
  have e0 j : load j x = match j with inl _ => f x+g x | inr true => f x | inr false => g x end.
    by case: j=> [i|[]].
  by under eq_bigr do rewrite e0; rewrite hSum subrr.
have hAe := @giusti_10_57_divergence_gradient_zero_combination R m k J U
  (fun j => F (data j)) load (fun j => divergence_test (data j))
  (fun j => divergence_gradient_moment (data j)) (fun j => divergence_load_moment (data j))
  (fun j => divergence_gradient_error (data j)) lambda
  (fun j => divergence_gradient_quadratic (data j))
  (fun j => divergence_load_quadratic (data j))
  (fun j => divergence_equation (data j)) (fun j => divergence_smooth_test (data j))
  (fun j => divergence_gradient_convergence (data j)) (fun j => (divergence_convergence (data j)).2)
  hZero.
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAe)=> x hx.
have e0 j : F (data j) x = match j with inl _ => F Ps x | inr true => F Pf x | inr false => F Pg x end.
  by case: j=> [i|[]].
change ((\sum_j lambda j *: F (data j) x)=0) in hx.
apply: subr0_eq.
rewrite -(@hSum H (F Ps x) (F Pf x) (F Pg x)).
by under eq_bigr do rewrite -e0.
Qed.
End DirichletDivergenceDataAdditive.
