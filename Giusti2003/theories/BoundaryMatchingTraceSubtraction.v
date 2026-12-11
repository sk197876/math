(** Giusti (2003), section 10.2, equations (10.32) and (10.38).
    Subtract the zero-trace comparison from the inhomogeneous
    field. Equal weak loads cancel and the difference has the
    homogeneous trace approximants on the upper half-space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom HomSpaceNormTopology FiniteNormMetricPolish VectorDaniellHypotheses
  NormDifferentialUP NormDifferentialSubtraction CurrentMapDifferential
  NormRegularity NormRegularityOperations EllipticSystemForms EllipticTestExtension
  SymmetricForms Bilinear MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  ExtendedRealOrderLimit SummableRealFunctionUP SummableRealArithmetic
  MeasurableFunctionUP PartialFunctionBasic.
From Giusti2003 Require Import BoundaryTangentialDerivativeIteration.
From Giusti2003 Require Import BoundaryTraceDifferenceMoment BoundaryTraceSubtraction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryMatchingTraceSubtraction.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation MY f a := (M YT f /\ I (fun x => (NY (f x))^+2) a).
Local Notation MH f a := (M HT f /\ I (fun x => (NH (f x))^+2) a).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Variable A : S_m H R^o 2.
Variable domain : nat -> set E.
Variable j : nat.
Local Notation TD := (@giusti_10_5_homogeneous_trace_data R n k A domain j).

Definition giusti_10_32_flat_trace (u : X -> Y) (F : X -> H) :=
  exists (psi : nat -> X -> Y) (a b : R) (a_j b_j : nat -> R),
    MY u a /\ MH F b /\ (forall i, is_elliptic_system_test half (psi i)) /\
    (forall i, MY (fun x => psi i x-u x) (a_j i)) /\
    (forall i, MH (fun x => D (psi i) x-F x) (b_j i)) /\ Lim a_j /\ Lim b_j.

Theorem giusti_10_32_matching_trace_subtraction (u v : X -> Y) (F G : X -> H) :
  (forall phi, is_elliptic_system_test (half `&` domain j) phi ->
    exists b : R, I (fun x => elliptic_form_value A (F x) (D phi x)) b /\
      I (fun x => elliptic_form_value A (G x) (D phi x)) b) ->
  giusti_10_32_flat_trace u F -> giusti_10_32_flat_trace v G ->
  TD (fun x => u x-v x) (fun x => F x-G x).
Proof.
move=> hWeak [psi [a [b [a_j [b_j [hU [hF [hPsi [hUA [hFA [hLA hLB]]]]]]]]]]]
  [phi [a0 [b0 [a0_j [b0_j [hV [hG [hPhi [hVA [hGA [hLA0 hLB0]]]]]]]]]]].
split.
- move=> theta hTheta.
  have [d [hEq hEq0]] := hWeak theta hTheta.
  have h := @real_total_integral_subtract R E mu hm _ _ _ _ hEq hEq0.
  rewrite subrr in h.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite !real_total_integrand_graph (bilBl (elliptic_form_symmetric_bilinear A).1).
have hSepY := @finite_norm_metric_separable R Y NY GY k (@coordinate_basis R k) (@coordinate_basisP R k).
have hSepH : is_separable_normed_space GH.
  have [l [basis hBasis]] := @hom_space_finite_basis R X Y m (@coordinate_basis R m) (@coordinate_basisP R m)
    k (@coordinate_basis R k) (@coordinate_basisP R k).
  exact (@finite_norm_metric_separable R H NH GH l basis hBasis).
pose w_j i x := psi i x-phi i x.
have hW i := @giusti_10_25_test_subtraction R n k half (psi i) (phi i) (hPsi i) (hPhi i).
have [p [hP _]] := @giusti_10_25_field_difference_moment R E Y _ hY mu hm hSepY u v a a0 hU hV.
have [q [hQ _]] := @giusti_10_25_field_difference_moment R E H _ hH mu hm hSepH F G b b0 hF hG.
have [p_j [hPA hPL]] := @giusti_10_25_field_difference_limit R E Y _ hY mu hm hSepY u v psi phi a_j a0_j
  hUA hVA hLA hLA0.
have [q_j [hQA hQL]] := @giusti_10_25_field_difference_limit R E H _ hH mu hm hSepH F G
  (fun i => D (psi i)) (fun i => D (phi i)) b_j b0_j hFA hGA hLB hLB0.
exists w_j,p,q,p_j,q_j; split=> //; split=> //; split; first by move=> i; exact: (hW i).1.
split; first exact: hPA.
split; last by split.
move=> i; split.
- have e0 : (fun x => D (w_j i) x-(F x-G x))=
    (fun x => (D (psi i) x-D (phi i) x)-(F x-G x)).
    by apply: funext=> x; rewrite (hW i).2.
  by rewrite e0; exact: (hQA i).1.
apply: (measure_integral_graph_equivalent _ (hQA i).2)=> x z.
by rewrite !real_total_integrand_graph (hW i).2.
Qed.
End BoundaryMatchingTraceSubtraction.
