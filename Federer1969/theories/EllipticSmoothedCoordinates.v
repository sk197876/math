(** Federer (1969), 5.2.6, pp. 540–541. Localize
    each scalar distribution in one fixed compact
    subset and assemble its regularized densities
    into the original smooth vector field. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom CurrentMapDifferential GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanLebesgueDimensions HilbertFormCompactness InnerNorm RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLocal NormOpenDomainLaws NormClassOneUP
  NormRegularity NormRegularityOperations Distributions MeasureIntegralUP MeasureSubsetIntegral RealSubsetIntegralAgreement SummableRealFunctionUP
  EllipticGlobalSmoothing EllipticLocalSmoothing EllipticLocalConvolutionTests
  EllipticCoordinateVector EllipticScalarGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticSmoothedCoordinates.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation e := (@coordinate_basis R m).
Variables U V : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x).
Local Notation E W hW := (@distribution_smooth_space R X R^o NX NS GX GS W hW).
Local Notation ev W hW := (@distribution_smooth_value R X R^o NX NS GX GS W hW).
Local Notation hE W hW := (@distribution_smooth_laws R X R^o NX NS GX GS W hW).
Local Notation D W hW := (@distribution_smooth_derivatives R X R^o NX NS GX GS W hW).
Local Notation hD W hW := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS W hW).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation DD W hW := (@distribution_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation dv W hW := (@distribution_value R X R^o NX NS GX GS W hW).
Local Notation dW W hW v := (@distribution_directional_derivative R X R^o NX NS GX GS
  W hW (E W hW) (ev W hW) (hE W hW) (D W hW) (hD W hW) v).
Variable K : set X.
Hypotheses (hK : @compact XT K) (hKU : K `<=` U).
Variables (T : 'I_k -> DD U hU) (A : 'I_k -> DD setT hFull).
Local Notation d := (@current_map_differential R m k V).

(** Source for [elliptic_smooth_coordinates_of_densities]:
    the definitions of g_epsilon and H_j,epsilon in
    Federer 5.2.6, pp. 540–541. The two action laws give
    the original test and derivative pairings. The same
    fixed extension is available for every small radius. *)
Theorem elliptic_smooth_coordinates_of_densities eps
    (g : 'I_k -> X -> R^o) (G : 'I_k -> X -> Hom X R^o) :
  0 < eps -> (forall x y, V y -> NX (x-y) <= eps -> K x) ->
  (forall (j : 'I_k) (q : DT setT hFull) (p : DT U hU),
    (forall x, ~ K x -> tv setT hFull q x = 0) ->
    (forall x, U x -> tv U hU p x = tv setT hFull q x) ->
    dv setT hFull (A j) q = dv U hU (T j) p) ->
  (forall j, norm_class_all_orders GX GS setT (g j)) ->
  (forall j, is_norm_class_one_field NX NS setT (g j) (G j)) ->
  (forall j (p : DT setT hFull), is_measure_integral mu
    (real_total_integrand (fun x => g j x*tv setT hFull p x))
    (dv setT hFull (A j) (@elliptic_scalar_test_smoothing R m eps p))%:E) ->
  (forall j v (p : DT setT hFull), is_measure_integral mu
    (real_total_integrand (fun x => G j x v*tv setT hFull p x))
    (dv setT hFull (dW setT hFull v (A j)) (@elliptic_scalar_test_smoothing R m eps p))%:E) ->
  exists (f : X -> Y) (Q : 'I_k -> DT V hV -> DT U hU),
    norm_class_all_orders GX GY V f /\
    (forall x j, f x j = g j x) /\
    (forall j p, @is_elliptic_local_test_convolution R m U V hU hV eps p (Q j p)) /\
    (forall j p, is_measure_subset_integral mu V
      (real_total_integrand (fun x => f x j * tv V hV p x))
      (dv U hU (T j) (Q j p))%:E) /\
    forall (j : 'I_k) p v, is_measure_subset_integral mu V
      (real_total_integrand (fun x => d f x v j * tv V hV p x))
      (dv U hU (dW U hU v (T j)) (Q j p))%:E.
Proof.
move=> he hThick hA hGlob hGS hAction hActionD.
have hLocal j : norm_class_all_orders GX GS V (g j).
  move=> p; exact: (@norm_class_open_restriction R X R^o NX NS GX GS setT V (g j)
    p (fun _ _ => Logic.I) hV (hGlob j p)).
have [f [hf [hValues hCoordinates]]] := @elliptic_vector_of_scalar_fields R m k V g hV hLocal.
have hDer j x (hx : V x) : elliptic_scalar_gradient V (g j) x = G j x.
  have hd := @norm_class_one_differential R X R^o NX NS setT (g j) (G j) (hGS j) x Logic.I.
  have hRestricted := @norm_differential_restrict R X R^o NX NS setT V (g j) x (G j x)
    (fun _ _ => Logic.I) (@hV x hx) hd.
  exact: (@elliptic_scalar_gradient_correct R m V (g j) x (G j x) hRestricted).
have hTest (j : 'I_k) (p : DT V hV) : exists q : DT U hU,
    @is_elliptic_local_test_convolution R m U V hU hV eps p q /\
    is_measure_subset_integral mu V (real_total_integrand (fun x => g j x*tv V hV p x))
      (dv U hU (T j) q)%:E /\
    forall v, is_measure_subset_integral mu V (real_total_integrand (fun x => G j x v*tv V hV p x))
      (dv U hU (dW U hU v (T j)) q)%:E.
  have [q [hQ [_ [_ [hI hDens]]]]] :=
    @elliptic_local_smoothing_actions R m U V hU hV K hK hKU eps he hThick
      (T j) (A j) (g j) (G j) (hA j) (hAction j) (hActionD j) p.
  by exists q.
have hFunction (j : 'I_k) : exists Q : DT V hV -> DT U hU, forall p,
    @is_elliptic_local_test_convolution R m U V hU hV eps p (Q p) /\
    is_measure_subset_integral mu V (real_total_integrand (fun x => g j x*tv V hV p x))
      (dv U hU (T j) (Q p))%:E /\
    forall v, is_measure_subset_integral mu V (real_total_integrand (fun x => G j x v*tv V hV p x))
      (dv U hU (dW U hU v (T j)) (Q p))%:E.
  have [Q hQ] := choice (hTest j).
  by exists Q.
have [Q hQ] := choice hFunction.
exists f,Q; split=> //; split=> //; split; first exact: (fun j p => (hQ j p).1).
split.
- move=> j p.
  apply: (@real_subset_integral_agreement R X mu V _ _ _ _ (hQ j p).2.1)=> x _.
  by rewrite hValues.
- move=> j p v.
  apply: (@real_subset_integral_agreement R X mu V _ _ _ _ ((hQ j p).2.2 v))=> x hx.
  by rewrite (hCoordinates x hx) (hDer j x hx).
Qed.
End EllipticSmoothedCoordinates.
