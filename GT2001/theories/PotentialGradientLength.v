(** Gilbarg and Trudinger (2001), Lemmas 7.12 and 7.14, pp. 159–161.
    The Euclidean length of the classical gradient is Borel and
    gives the pointwise bound on the signed potential integrand. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerNormInequalities InnerMetric Hom FiniteCoordinates FieldCoordinateExpansion
  NormClassOneUP RealMetricBackground BorelFunctionUP BorelFunctionBasic
  BorelFiniteRealProduct EllipticFrozenProductMeasurable TopologicalProductMaps
  RealPower SobolevSquareIntegral.
From GT2001 Require Import SobolevClassicalGradient.
From GT2001 Require Import PotentialDifferentialBorel PotentialPowerBorel.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialGradientLength.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation M := (real_line_metric R).
Local Notation ex := (@coordinate_basis R n).
Variable D : X -> Hom X R^o.
Local Notation G := (@gt_classical_gradient R n D).
Local Notation F := (fun x : T => (NX (G x) : M)).

Lemma gt_7_14_differential_dot_gradient x w :
  D x w = euclidean_inner_product (G x) w.
Proof.
  have h := congr1 (hom_as_linear (D x)) (@field_coordinate_expansion R n w).
rewrite linear_sum hom_as_linearE in h.
rewrite -{1}h /euclidean_inner_product.
apply: eq_bigr=> i _; by rewrite linearZ hom_as_linearE /gt_classical_gradient ffunE mulrC.
Qed.

Lemma gt_7_14_gradient_length_bound x w :
  `|D x w| <= NX (G x)*NX w.
Proof.
by rewrite gt_7_14_differential_dot_gradient; exact: inner_cauchy.
Qed.

Variable u : X -> R^o.
Hypothesis hD : is_norm_class_one_field NX NS setT u D.

Theorem gt_7_14_gradient_length_borel : is_borel_function F.
Proof.
pose E i := (fun x : T => (D x (ex i) : M)).
have hE i : is_borel_function (E i).
  refine (@borel_function_composition T [the topologicalType of (T*T)%type] M
    (fun z : T => (z,(ex i : T))) (fun p : T*T => (D p.1 p.2 : M)) _
    (@gt_7_14_differential_evaluation_borel R n u D hD)).
  apply: continuous_borel_function.
  apply: (@topological_pair_continuous T T T id (fun _ => ex i)); last exact: cst_continuous.
  by move=> z; exact: cvg_id.
pose sq x := \sum_(i < n) (E i x)^+2.
have hSq : is_borel_function (sq : T -> M).
  apply: elliptic_borel_finite_scalar_sum=> i.
  have -> : (fun x : T => ((E i x)^+2 : M)) = (fun x : T => (E i x*E i x : M)).
    by apply: funext=> x; rewrite expr2.
  exact: borel_finite_real_product (hE i) (hE i).
have hSq0 x : 0 <= sq x by apply: sumr_ge0=> i _; exact: sqr_ge0.
have h := @gt_7_12_power_borel R T sq hSq hSq0 (2:R)^-1.
have e x : sq x = (F x)^+2.
  rewrite /sq inner_norm_sqr /euclidean_inner_product.
  by apply: eq_bigr=> i _; rewrite /gt_classical_gradient ffunE expr2.
have hEq : (fun x : T => (real_power (sq x) (2:R)^-1 : M)) = F.
  apply: funext=> x; rewrite sobolev_square_root_power ?hSq0 // e.
  by rewrite sqrtr_sqr ger0_norm ?inner_norm_nonnegative.
by rewrite hEq in h.
Qed.
End PotentialGradientLength.
