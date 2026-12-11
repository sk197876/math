(** Giusti (2003), section 10.2, equations (10.25) and (10.32).
    Subtract the approximating sequences of two trace fields.
    The actual differentials subtract and the signed weak
    equations can be subtracted on the common patch. *)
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
From Giusti2003 Require Import BoundaryTraceDifferenceMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTraceSubtraction.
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

Lemma giusti_10_25_test_subtraction (U : set E) (theta phi : X -> Y) :
  is_elliptic_system_test U theta -> is_elliptic_system_test U phi ->
  is_elliptic_system_test U (fun x => theta x-phi x) /\
  forall x, D (fun y => theta y-phi y) x=D theta x-D phi x.
Proof.
move=> hTheta hPhi.
split.
- split; first by move=> l; exact: (norm_class_subtract (hTheta.1 l) (hPhi.1 l)).
  have [C [hC [hCU hOffC]]] := hTheta.2.
  have [K [hK [hKU hOffK]]] := hPhi.2.
  exists (C `|` K); split; first exact: compactU.
  split; first by move=> x [hx|hx]; [exact: hCU|exact: hKU].
  move=> x hx.
  by rewrite hOffC ?hOffK ?subrr //; [move=> h; exact: hx (or_intror h)|move=> h; exact: hx (or_introl h)].
move=> x.
have hT := (@elliptic_test_whole_extension R m k U theta hTheta).1.
have hP := (@elliptic_test_whole_extension R m k U phi hPhi).1.
have hDT := @current_map_differential_actual R m k setT theta hT x Logic.I.
have hDP := @current_map_differential_actual R m k setT phi hP x Logic.I.
exact: (@current_map_differential_unique R m k setT _ x _
  (norm_differential_subtract GX GY hDT hDP)).
Qed.

Theorem giusti_10_25_homogeneous_trace_subtraction (u v : X -> Y) (F G : X -> H) :
  TD u F -> TD v G -> TD (fun x => u x-v x) (fun x => F x-G x).
Proof.
move=> [hEq [psi [a [b [a_j [b_j [hU [hF [hPsi [hUA [hFA [hLA hLB]]]]]]]]]]]]
  [hEq0 [phi [a0 [b0 [a0_j [b0_j [hV [hG [hPhi [hVA [hGA [hLA0 hLB0]]]]]]]]]]]].
split.
- move=> theta hTheta.
  have h := @real_total_integral_subtract R E mu hm _ _ _ _ (hEq theta hTheta) (hEq0 theta hTheta).
  rewrite subrr in h.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite !real_total_integrand_graph (bilBl (elliptic_form_symmetric_bilinear A).1).
have hSepY := @finite_norm_metric_separable R Y NY GY k (@coordinate_basis R k) (@coordinate_basisP R k).
have hSepH : is_separable_normed_space GH.
  have [l [basis hBasis]] := @hom_space_finite_basis R X Y m (@coordinate_basis R m) (@coordinate_basisP R m)
    k (@coordinate_basis R k) (@coordinate_basisP R k).
  exact (@finite_norm_metric_separable R H NH GH l basis hBasis).
pose w_j i x := psi i x-phi i x.
have hW i := @giusti_10_25_test_subtraction half (psi i) (phi i) (hPsi i) (hPhi i).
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
End BoundaryTraceSubtraction.
