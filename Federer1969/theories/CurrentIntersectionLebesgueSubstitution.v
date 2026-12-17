(** Federer (1969), 4.3.20, p. 461. The change of variables
    y = x-z preserves the second Lebesgue integral for each x.
    Fubini's theorem identifies the two product integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom Bilinear BilinearNegation TensorUP GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP OrthogonalMaps EuclideanLebesgueDimensions EuclideanAdditiveGroup
  EuclideanLebesgueLinear EuclideanLebesgueTranslation MeasureUP MeasurePushforward
  MeasureBijectionUP MeasureBijectionLaws MeasureBijectionIntegralTransport
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  ProductMeasure ProductSummableFubini PartialFunctionUP PartialFunctionBasic
  PartialFunctionPrecomposition PartialProductSections ParameterizedIntegral
  SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionLebesgueSubstitution.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation Pair := (product_measure hm hm).
Local Notation opp := (hom_as_linear (- (hom_of_linear (linear_id X)))).

(** Source for [current_intersection_subtraction_measure]: the
    section y maps to x-y in Federer 4.3.20, p. 461, combines
    translation and orthogonal covariance of Lebesgue measure
    in 2.7.16, pp. 134–135. *)
Lemma current_intersection_subtraction_measure (x : X) :
  is_measure_bijection mu mu (fun y => x-y) (fun y => x-y).
Proof.
have hNeg : is_measure_bijection mu mu opp opp.
  constructor=> [y|y|]; try exact: opprK.
  apply: funext=> A.
  apply: (@euclidean_orthogonal_pushforward R n opp)=> y z.
  change (euclidean_inner_product (-y) (-z) = euclidean_inner_product y z).
  by rewrite (bilNl (inner_bilinear (@euclidean_inner_productP R n)))
    (bilNr (inner_bilinear (@euclidean_inner_productP R n))) opprK.
have h := measure_bijection_compose hNeg (@euclidean_lebesgue_translation_bijection R n x).
apply: (measure_bijection_ext h)=> y; first by [].
change (-(-x+y) = x-y).
by rewrite opprD opprK.
Qed.

(** Source for [current_intersection_lebesgue_substitution]: the
    second equality between double integrals in Federer 4.3.20,
    p. 461, by the summable case of Fubini in 2.6.2(4), p. 115,
    and the section substitution given by 2.7.16, pp. 134–135. *)
Theorem current_intersection_lebesgue_substitution (a : X*X -> R) b c :
  is_measure_integral Pair (real_total_integrand a) b%:E ->
  is_measure_integral Pair (real_total_integrand (fun p => a (p.1,p.1-p.2))) c%:E -> b = c.
Proof.
move=> ha hb.
pose A := partial_product_vertical_section (real_total_integrand a).
pose B := partial_product_vertical_section (real_total_integrand (fun p => a (p.1,p.1-p.2))).
have hA : is_measure_integral mu (parameterized_integral mu A) b%:E :=
  (@product_summable_fubini R X X mu mu hm hm (real_total_integrand a) b ha).1.
have hB : is_measure_integral mu (parameterized_integral mu B) c%:E :=
  (@product_summable_fubini R X X mu mu hm hm
    (real_total_integrand (fun p => a (p.1,p.1-p.2))) c hb).1.
have eInner x z : partial_function_graph (parameterized_integral mu B) x z <->
    partial_function_graph (parameterized_integral mu A) x z.
  rewrite !parameterized_integral_specification.
  change (is_measure_integral mu (partial_function_precompose (fun y => x-y) (A x)) z <->
    is_measure_integral mu (A x) z).
  exact: (@measure_bijection_integral_iff R X X mu mu hm (fun y => x-y) (fun y => x-y)
    (current_intersection_subtraction_measure x) (A x) z).
have hC := @measure_integral_graph_equivalent R X mu (parameterized_integral mu B)
  (parameterized_integral mu A) c%:E eInner hB.
exact: (EFin_inj (measure_integral_unique hA hC)).
Qed.
End CurrentIntersectionLebesgueSubstitution.
