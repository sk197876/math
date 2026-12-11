(** Giusti (2003), section 8.5 and Theorem 10.3. Restrict
    the localised smooth approximants to a finite-mass patch and
    identify their limit gradient by the signed weak identities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom NormDifferentialUP DifferenceQuotientBasics
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP VectorDaniellPairingMeasurability RadialHolderExtensionPolar
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From Federer Require Import NormClassOneUP NormClassOneRestriction NormRegularity CurrentMapDifferential
  EllipticSystemForms EllipticTestExtension ExtendedRealOrderLimit RealErrorOrderLimit.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundarySquareRestriction BoundarySmoothTestMoments.
From Giusti2003 Require Import BoundaryWeakGradientApproximation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryWeakGradientOnPatch.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NY := (inner_norm hY).
Local Notation YT := (inner_metric_space hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation normal := (@coordinate_head R n).
Local Notation e := (@coordinate_basis R n.+1).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U) (hUH : U `<=` half).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation nu := (measure_restrict Leb half).
Local Notation I gamma g a := (is_measure_integral gamma (real_total_integrand g) a%:E).
Local Notation M gamma T f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation d f := (@current_map_differential R n.+1 k setT f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Theorem giusti_10_3_weak_gradient_on_patch (u : X -> Y) (F : X -> H)
    (phi : nat -> X -> Y) (mass a b : R) (a_j b_j : nat -> R) :
  0 <= mass -> mu setT=mass%:E ->
  M nu YT u -> I nu (SqY u) a -> M nu HT F -> I nu (SqH F) b ->
  (forall j, is_elliptic_system_test half (phi j)) ->
  (forall j, M nu YT (fun x => phi j x-u x) /\ I nu (SqY (fun x => phi j x-u x)) (a_j j)) ->
  (forall j, M nu HT (fun x => d (phi j) x-F x) /\ I nu (SqH (fun x => d (phi j) x-F x)) (b_j j)) ->
  Lim a_j -> Lim b_j ->
  forall i j, @has_weak_derivative R n.+1 U hU 1%N (gt_one_coordinate_multiindex i)
    (fun x => u x j) (fun x => F x (e i) j).
Proof.
move=> hm0 hmE hu ha hF hb hPhi hA hB hLA hLB.
have restrict (V : lmodType R) (dot : V -> V -> R) (hV : is_inner_product dot)
    (f : E -> V) a0 :
    M nu (inner_metric_space hV) f -> I nu (fun x => (inner_norm hV (f x))^+2) a0 ->
    exists b0, (M mu (inner_metric_space hV) f /\ I mu (fun x => (inner_norm hV (f x))^+2) b0) /\
      0 <= b0 <= a0.
  move=> hf ha0.
  have [hM [r [hr hR]]] := @giusti_10_3_square_moment_restrict R E V dot hV Leb
    hLeb half U hUH hUM f a0 hf ha0.
  have h0 := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (inner_norm hV (f x))) hr.
  exists r; split; first by split.
  by move: h0; rewrite lee_fin=> h0; rewrite h0 hR.
have [a0 [hU0 _]] := @restrict Y dotY hY u a hu ha.
have [b0 [hF0 _]] := @restrict H dotH hH F b hF hb.
have hOwn j := @giusti_10_3_smooth_test_quadratic_moments R n.+1 k half (phi j) (hPhi j).
have hOwnU j : exists r, M mu YT (phi j) /\ I mu (SqY (phi j)) r.
  have [[r [hP hI]] _] := hOwn j.
  have [p [hp _]] := @restrict Y dotY hY (phi j) r hP hI.
  by exists p.
have hOwnF j : exists s, M mu HT (d (phi j)) /\ I mu (SqH (d (phi j))) s.
  have [_ [s [hP hI]]] := hOwn j.
  have [q [hq _]] := @restrict H dotH hH (d (phi j)) s hP hI.
  by exists q.
have [r hr] := choice hOwnU.
have [s hs] := choice hOwnF.
have hEF j := @restrict H dotH hH (fun x => d (phi j) x-F x) (b_j j) (hB j).1 (hB j).2.
have hEU j := @restrict Y dotY hY (fun x => phi j x-u x) (a_j j) (hA j).1 (hA j).2.
have [pa hpa] := choice hEU.
have [pb hpb] := choice hEF.
have hPa : Lim pa.
  apply: (@real_integral_error_comparison_limit R pa a_j 0 _ hLA)=> j.
  have /andP[h0 hLe] := (hpa j).2.
  by rewrite subr0 (ger0_norm h0).
have hPb : Lim pb.
  apply: (@real_integral_error_comparison_limit R pb b_j 0 _ hLB)=> j.
  have /andP[h0 hLe] := (hpb j).2.
  by rewrite subr0 (ger0_norm h0).
have hClass j : is_norm_class_one_field NX NY U (phi j) (d (phi j)).
  have hFull := (@elliptic_test_whole_extension R n.+1 k half (phi j) (hPhi j)).1.
  exact: (@norm_class_one_field_open_restriction R X Y NX NY setT U
    (phi j) (d (phi j)) (fun _ _ => Logic.I) hU
    (@current_map_differential_class_one_field R n.+1 k setT (phi j) (hFull 1%N))).
exact: (@giusti_10_3_weak_gradient_of_quadratic_approximation R n.+1 k U hU mass hm0 hmE
  u F phi (fun j => d (phi j)) a0 b0 pa pb r s hU0 hF0 hClass
  (fun j => conj (hr j) (hs j)) (fun j => (hpa j).1) (fun j => (hpb j).1) hPa hPb).
Qed.
End BoundaryWeakGradientOnPatch.
