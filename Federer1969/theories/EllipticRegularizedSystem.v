(** Federer (1969), 5.2.6, pp. 540–541. Assemble one
    regularized vector map, its coordinate words, and
    the original weak equation. The simultaneous test
    estimate bounds its genuine gradient on smaller balls. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness EuclideanLebesgueDimensions RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLocal NormClassOneUP NormRegularity NormRegularityOperations NormOpenDomainLaws
  SymmetricForms Distributions CurrentMapDifferential CoveringFamilyUP MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic EllipticL2 ConstantEllipticHarmonic
  EllipticDistributionSystem EllipticRegularizedScalarWords EllipticSmoothedCoordinates
  EllipticCoordinateVector EllipticScalarGradient EllipticLocalConvolutionTests
  EllipticGlobalSmoothing EllipticSmoothingWeakEquation EllipticGradientTestTransfer
  EllipticSmoothedGradientEstimate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularizedSystem.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation e := (@coordinate_basis R m).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Variable b : T.
Variable rho : R.
Local Notation V := (metric_open_ball b rho).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation DD W hW := (@distribution_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation dv W hW := (@distribution_value R X R^o NX NS GX GS W hW).
Variable K : set X.
Hypotheses (hK : @compact XT K) (hKU : K `<=` U).
Variables (A : S_m H R^o 2) (T0 : 'I_k -> DD U hU) (T1 : 'I_k -> DD setT hFull).
Local Notation D := (@current_map_differential R m k V).

(** Source for [elliptic_regularized_system_exists]:
    all the assertions about the regularized maps in
    Federer 5.2.6, pp. 540–541. The weak equation and
    gradient norm hold with the original constants. The
    test actions for every higher coordinate word use
    the same whole-space extension and the same radius. *)
Theorem elliptic_regularized_system_exists (eps M : R) :
  0 < eps -> (forall x y, V y -> NX (x-y)<=eps -> K x) ->
  @is_elliptic_distributional_equation R m k U hU A T0 ->
  @has_elliptic_distributional_gradient_bound R m k U hU T0 M ->
  (forall j (q : DT setT hFull) (p : DT U hU),
    (forall x, ~ K x -> tv setT hFull q x=0) ->
    (forall x, U x -> tv U hU p x=tv setT hFull q x) ->
    dv setT hFull (T1 j) q=dv U hU (T0 j) p) ->
  exists f : seq 'I_m -> X -> Y,
    (forall s, norm_class_all_orders GX GY V (f s)) /\
    (forall s x, V x -> forall i, D (f s) x (e i)=f (i::s) x) /\
    is_constant_elliptic_harmonic V A (f [::]) /\
    (forall r, 0<r -> r<rho ->
      (elliptic_ball_l2_norm b r (partial_function_total
        (fun x : T => (D (f [::]) x : inner_metric_space hH))) <= M%:E)%E) /\
    forall s j (p : DT setT hFull),
      is_measure_integral mu (real_total_integrand (fun x => f s x j*tv setT hFull p x))
        (dv setT hFull (@elliptic_distribution_word R m (T1 j) s)
          (@elliptic_scalar_test_smoothing R m eps p))%:E.
Proof.
move=> he hThick hEq hNorm hExt.
pose P := ((seq 'I_m -> X -> R^o)*(seq 'I_m -> X -> Hom X R^o))%type.
have hSelect (j : 'I_k) : exists S : P,
    (forall s, norm_class_all_orders GX GS setT (S.1 s)) /\
    (forall s, is_norm_class_one_field NX NS setT (S.1 s) (S.2 s)) /\
    (forall s (p : DT setT hFull), is_measure_integral mu
      (real_total_integrand (fun x => S.1 s x*tv setT hFull p x))
      (dv setT hFull (@elliptic_distribution_word R m (T1 j) s)
        (@elliptic_scalar_test_smoothing R m eps p))%:E) /\
    (forall s v (p : DT setT hFull), is_measure_integral mu
      (real_total_integrand (fun x => S.2 s x v*tv setT hFull p x))
      (dv setT hFull
        (@distribution_directional_derivative R X R^o NX NS GX GS setT hFull _ _ _ _ _ v
          (@elliptic_distribution_word R m (T1 j) s))
        (@elliptic_scalar_test_smoothing R m eps p))%:E) /\
    forall s x i, S.2 s x (e i)=S.1 (i::s) x.
  have [g [G h]] := @elliptic_regularized_scalar_words_exist R m (T1 j) eps he.
  by exists (g,G).
have [S hS] := choice hSelect.
pose g (j : 'I_k) s := (S j).1 s.
pose G (j : 'I_k) s := (S j).2 s.
have hLocal j s : norm_class_all_orders GX GS V (g j s).
  move=> q; exact (@norm_class_open_restriction R X R^o NX NS GX GS setT V (g j s)
    q (fun _ _ => Logic.I) hV ((hS j).1 s q)).
have hChoose s := @elliptic_vector_of_scalar_fields R m k V (fun j => g j s) hV (fun j => hLocal j s).
have [f hf] := choice hChoose.
have hDer j s x (hx : V x) : elliptic_scalar_gradient V (g j s) x=G j s x.
  have hd := @norm_class_one_differential R X R^o NX NS setT (g j s) (G j s)
    ((hS j).2.1 s) x Logic.I.
  have hRestricted := @norm_differential_restrict R X R^o NX NS setT V (g j s) x (G j s x)
    (fun _ _ => Logic.I) (@hV x hx) hd.
  exact: (@elliptic_scalar_gradient_correct R m V (g j s) x (G j s x) hRestricted).
have hCompatibility s x (hx : V x) i : D (f s) x (e i)=f (i::s) x.
  apply/ffunP=> j.
  by rewrite ((hf s).2.2 x hx) (hDer j s x hx) ((hS j).2.2.2.2 s x i) ((hf (i::s)).2.1 x j).
have [f0 [Q [hF0 [hValues [hQ [_ hInt]]]]]] :=
  @elliptic_smooth_coordinates_of_densities R m k U V hU hV K hK hKU T0 T1 eps
    (fun j => g j [::]) (fun j => G j [::]) he hThick hExt
    (fun j => (hS j).1 [::]) (fun j => (hS j).2.1 [::])
    (fun j => (hS j).2.2.1 [::]) (fun j => (hS j).2.2.2.1 [::]).
have hF : f0=f [::].
  apply: funext=> x; apply/ffunP=> j.
  by rewrite hValues ((hf [::]).2.1 x j).
rewrite hF in hF0 hInt.
have hH := @elliptic_smoothed_system_harmonic R m k U V hU hV A T0 eps (f [::]) Q
  he hF0 hEq hQ (fun i j p => hInt j p (e i)).
exists f; split; first exact: (fun s => (hf s).1).
split; first exact: hCompatibility.
split; first exact: hH.
split.
- move=> r hr hrR.
  apply: (@elliptic_smoothed_gradient_smaller_ball R m k b rho hV (f [::]) M r
    hr hrR hNorm.1 hF0)=> w.
  exact: (@elliptic_gradient_test_bound_after_convolution R m k U V hU hV T0
    (fun i j x => D (f [::]) x (e i) j) M w (fun i j => Q j (w i j)) hNorm
    (fun i j => hInt j (w i j) (e i))
    (fun i j => @elliptic_local_test_convolution_square R m U V hU hV eps
      (w i j) (Q j (w i j)) he (hQ j (w i j)))).
- move=> s j p.
  have heq : (fun x => f s x j*tv setT hFull p x) =
      (fun x => g j s x*tv setT hFull p x).
    by apply: funext=> x; rewrite ((hf s).2.1 x j).
  by rewrite heq; exact: ((hS j).2.2.1 s p).
Qed.
End RegularizedSystem.
