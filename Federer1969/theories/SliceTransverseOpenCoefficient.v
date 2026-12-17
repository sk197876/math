(** Federer (1969), 4.3.11, p. 449: the weighted fibre
    coefficient on the original open domain. Both the
    variation and pointwise orientation use the original
    normalized representation of 4.1.7, pp. 355–358. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  EuclideanLinearMaps ExteriorGrading ExteriorNorm AlternatingDual
  CurrentVectorContraction MapSliceBallForm CurrentSpaces CurrentDomain CurrentSupportGeometry
  CurrentIntegrationCriterion CurrentOrientationSealed CurrentOpenAmbientVariationSealed
  MetricDensities PartialFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OpenCoefficient.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation m := (n+k)%N.
Local Notation E a := (R_n R a).
Local Notation X := (E N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R N))).
Variable U : set XT.
Hypothesis hU : forall x,U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R N U).
Local Notation C := (@current_space R h2 N U hU m).
Local Notation VN := (@exterior_norm R (euclidean_two_nonzero R) X
  (@euclidean_inner_product R N) (@euclidean_inner_productP R N) k).
Variables (T : C) (hT : @is_integration_representable_current R h2 N m U hU T).
Local Notation G := (@CurrentOpenAmbientVariation.value R h2 N m U hU T hT).
Local Notation Ori := (@CurrentOrientation.value R h2 N m U hU T hT).

(** Source for [slice_transverse_open_multiplicity]: supporting step for the
    variation density and orientation in the original fibre coefficient of
    Federer 4.3.11, p. 449. *)
Definition slice_transverse_open_multiplicity x : R :=
  xget 0 [set b:R | partial_function_graph (@metric_density R XT m G) x b%:E].
(** Source for [slice_transverse_open_orientation]: supporting step for the
    variation density and orientation in the original fibre coefficient of
    Federer 4.3.11, p. 449. *)
Definition slice_transverse_open_orientation x : exterior_power X m :=
  xget 0 [set v | exists b:UT,set_val b=x /\ partial_function_graph Ori b v].

Variables (f : X->E n) (D : X->Hom X (E n)) (z : E n) (alpha : X->R).
Let contract (x:X) := @current_vector_contraction R h2 X n k
  (slice_transverse_open_orientation x) (A_m_dual (hom_as_linear (D x)) (@map_slice_volume_form R h2 n)).

(** Source for [slice_transverse_open_fibre_field]: the
    signed weighted density of Federer 4.3.11, p. 449. *)
Definition slice_transverse_open_fibre_field x : exterior_power X k :=
  if pselect (f x=z /\ @current_support R h2 N U hU m T x) then
    alpha x*:(slice_transverse_open_multiplicity x*:( (VN (contract x))^-1*:contract x))
  else 0.
End OpenCoefficient.
