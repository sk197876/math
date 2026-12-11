(** Giusti (2003), section 8.5 and Theorem 10.3. On a bounded
    patch, quadratic convergence of the localised values and
    first gradients gives the signed weak first derivative. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates EuclideanCoordinateMetric GradientKernelConvolution InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom NormDifferentialUP NormClassOneUP NormClassOneDirectionalField NormClassOneLinearPostcompose HomSpaceNormTopology
  FieldCoordinateFunctional EllipticIntegrationByParts
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP VectorDaniellPairingMeasurability RadialHolderExtensionPolar
  TotalScalarLpUP ExtendedRealOrderLimit.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevLocalIntegrability SobolevClassicalDerivative.
From Giusti2003 Require Import BoundaryLocalMeanConvergence.
From Giusti2003 Require Import BoundaryScalarProjectionMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryWeakGradientApproximation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation MY f a := (M YT f /\ I (SqY f) a).
Local Notation MH f a := (M HT f /\ I (SqH f) a).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation e := (@coordinate_basis R m).
Local Notation Local f := (@locally_integrable R m U f).
Variable mass : R.
Hypotheses (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).

Local Lemma giusti_10_3_projected_local_convergence
    (V : lmodType R) (dot : V -> V -> R) (hV : is_inner_product dot)
    (p : V -> R^o) (hP : linear p) (hBound : forall x, `|p x| <= inner_norm hV x)
    (f : X -> V) (f_j : nat -> X -> V) (a : nat -> R) :
  (forall j, M (inner_metric_space hV) (fun x => f_j j x-f x) /\
    I (fun x => (inner_norm hV (f_j j x-f x))^+2) (a j)) ->
  Lim a -> @locally_lone_converges R m U (fun j x => p (f_j j x)) (fun x => p (f x)).
Proof.
move=> hErr hA.
pose P := @HomMap R V R^o p (introT (asboolP _) hP).
have eErr j : (fun x => p (f_j j x)-p (f x)) = (fun x => p (f_j j x-f x)).
  apply: funext=> x.
  symmetry; exact: (linearB (hom_as_linear P)).
apply: (@giusti_10_3_square_error_local_lone R m U mass hMass0 hMass
  (fun j x => p (f_j j x)) (fun x => p (f x))
  (fun j x => (inner_norm hV (f_j j x-f x))^+2) a (fun j => (hErr j).2) _ _ _ hA).
- move=> j; rewrite eErr.
  exact: (@giusti_10_3_scalar_projection_measurable R E V dot hV mu hm p hP hBound _ (hErr j).1).
- move=> j.
  have eSq : (fun x => (p (f_j j x)-p (f x))^+2) = (fun x => (p (f_j j x-f x))^+2).
    by apply: funext=> x; rewrite (congr1 (fun f : X -> R^o => f x) (eErr j)).
  rewrite eSq.
  exact: (@giusti_10_3_scalar_projection_square_measurable R E V dot hV mu hm p hP hBound _ (hErr j).1).
move=> j x; rewrite (congr1 (fun f : X -> R^o => f x) (eErr j)).
have h := hBound (f_j j x-f x).
rewrite -(ler_sqr (normr_ge0 _) (inner_norm_nonnegative hV _)) -normrX
  (ger0_norm (sqr_ge0 _)) in h.
exact: h.
Qed.

Theorem giusti_10_3_weak_gradient_of_quadratic_approximation (u : X -> Y) (F : X -> H)
    (u_j : nat -> X -> Y) (F_j : nat -> X -> H) a b (a_j b_j r_j s_j : nat -> R) :
  MY u a -> MH F b ->
  (forall j, is_norm_class_one_field NX NY U (u_j j) (F_j j)) ->
  (forall j, MY (u_j j) (r_j j) /\ MH (F_j j) (s_j j)) ->
  (forall j, MY (fun x => u_j j x-u x) (a_j j)) ->
  (forall j, MH (fun x => F_j j x-F x) (b_j j)) ->
  Lim a_j -> Lim b_j ->
  forall i l, @has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i)
      (fun x => u x l) (fun x => F x (e i) l).
Proof.
move=> hu hF hSmooth hOwn hUerr hFerr hA hB i l.
pose p := @field_coordinate_functional R k l.
pose q := hom_comp p (@hom_evaluation R m k (e i)).
have hp x : `|p x| <= NY x := @euclidean_coordinate_norm_bound R k l x.
have hq x : `|q x| <= NH x by rewrite /q hom_compE /p; exact: @hom_entry_le_norm R m k x i l.
have hgt : (1:R) < 2 by rewrite ltr1n.
have loc (V : lmodType R) (dot : V -> V -> R) (hV : is_inner_product dot)
    (P : Hom V R^o) (hBound : forall z, `|P z| <= inner_norm hV z) (v : X -> V) c :
    M (inner_metric_space hV) v -> I (fun x => (inner_norm hV (v x))^+2) c ->
    Local (fun x => P (v x)).
  move=> hv hc.
  have [d [_ [_ hLP]]] := @giusti_10_3_scalar_projection_square R E V dot hV mu hm P
    (hom_linear P) hBound v c hv hc.
  exact: (@gt_7_22_lp_locally_integrable R m U 2 mass _ hgt hMass0 hMass hLP).
have hPU := @loc Y dotY hY p hp u a hu.1 hu.2.
have hPF := @loc H dotH hH q hq F b hF.1 hF.2.
have hLu := @giusti_10_3_projected_local_convergence Y dotY hY p (hom_linear p) hp u u_j a_j hUerr hA.
have hLF := @giusti_10_3_projected_local_convergence H dotH hH q (hom_linear q) hq F F_j b_j hFerr hB.
apply: (@gt_7_4_weak_derivative_of_local_lone_limit R m U hU 1%N
  (gt_one_coordinate_multiindex i) (fun x => p (u x)) (fun x => q (F x))
  (fun j x => p (u_j j x)) (fun j x => q (F_j j x)) hPU hPF hLu hLF)=> j.
have hP : norm_bounded_linear NY NS p.
  exists 1; split; first exact: ler01.
  by move=> y; rewrite mul1r; exact: hp y.
have hpC := @norm_class_one_linear_postcompose R X Y R^o NX NY NS GX GS U
  (u_j j) (F_j j) p (hSmooth j) hP.
apply: (@gt_7_22_classical_first_weak_derivative_on R m U hU _ _ i _ hpC).
- exact: (@loc Y dotY hY p hp (u_j j) (r_j j) (hOwn j).1.1 (hOwn j).1.2).
- exact: (@loc H dotH hH q hq (F_j j) (s_j j) (hOwn j).2.1 (hOwn j).2.2).
by move=> x hx; rewrite /q !hom_compE hom_evaluationE.
Qed.
End BoundaryWeakGradientApproximation.
