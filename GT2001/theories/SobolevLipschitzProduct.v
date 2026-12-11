(** Gilbarg and Trudinger (2001), §7.3, (7.18), pp. 150–151.
    The product rule for a bounded Lipschitz multiplier on the
    original open domain with its classical partial almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  LocalUniquenessExample NormDifferentialUP NormDifferentialLocalAgreement
  NormRegularity NormRegularityOperations NormClassOneUP NormClassOneRestriction
  EuclideanLebesgueDimensions MeasureUP MeasureSplit MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  RestrictedFunctionMeasurability AdmissibleDeformationRectifiableRestriction
  MeasurableFunctionUP MeasurableTotalBasic TotalScalarLpUP TotalScalarLpClosure
  MeasureLpAlmostEquality BoundedSupportLp MeasureLpCountableMeasurability NormClassOneLinear
  RealSubsetIntegralAgreement.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevLocalIntegrability SobolevClassicalDerivative.
From GT2001 Require Import SobolevSmoothProduct.
From GT2001 Require Import SobolevLipschitzExtension SobolevLipschitzSmoothing
  SobolevWeakProductLimit.

Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LipschitzWeakProduct.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation SS := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hm (U : set T)).
Local Notation M f := (@is_measure_measurable_function R T [the topologicalType of SS]
  mu (total_scalar_function f)).
Local Notation M0 f := (@is_measure_measurable_function R T [the topologicalType of SS]
  Leb (total_scalar_function f)).
Local Notation Lp p := (total_scalar_lp mu p%:E).
Local Notation ex := (@coordinate_basis R m).
Variable i : 'I_m.
Local Notation Weak := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation value a u := (fun x : X => a x*u x).
Local Notation derivative a b u w := (fun x : X => a x*w x+b x*u x).

Local Lemma gt_7_18_lp_equal_on_domain (p : R) (f g : X -> R) :
  Lp p f -> (forall x, U x -> f x = g x) -> Lp p g.
Proof.
move=> hf he.
have hEq : measure_almost_equal mu (total_scalar_function f) (total_scalar_function g).
  apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hm U))=> x hx.
  by exists (g x); split=> //; change (f x = g x); exact: he x hx.
apply: (@total_scalar_lp_finite_equivalence R T mu hMu p _).2.
exact: (@measure_lp_function_almost_equal R T R^o NS GS mu hMu p _ _
  ((@total_scalar_lp_finite_equivalence R T mu hMu p _).1 hf) hEq).
Qed.

Theorem gt_7_18_weak_lipschitz_coefficient_product (a : X -> R^o) (B C : R) :
  0 <= B -> 0 <= C ->
  (forall x, U x -> `|a x| <= B) ->
  (forall x y, U x -> U y -> `|a x-a y| <= C*NX (x-y)) ->
  exists b : X -> R^o, M b /\ (forall x, `|b x| <= C) /\
    measure_almost_everywhere mu [set x : T |
      U x /\ exists D : Hom X R^o, has_norm_differential NX NS U a x D /\ b x = D (ex i)] /\
    forall (p mass : R) (u w : X -> R), 1 < p -> 0 <= mass -> mu setT=mass%:E ->
      Lp p u -> Lp p w -> Weak u w ->
      Lp p (value a u) /\ Lp p (derivative a b u w) /\
      Weak (value a u) (derivative a b u w).
Proof.
move=> hB hC hA hLip.
have [A [hExt [hAb hAl]]] := @gt_7_18_bounded_coefficient_extension R m U a B C hB hC hA hLip.
have [b [aj [Dj [ha [hb [hBnd [hApprox [hConvA hConvB]]]]]]]] :=
  @gt_7_18_lipschitz_coefficient_smoothing R m A B C hC hAb hAl i.
have hLocal (f : X -> R) (hf : M0 f) : M f :=
  @measurable_function_for_restricted_measure R T SS Leb hm U (total_scalar_function f) hf.
have hR := @measure_restrict_almost_everywhere R T Leb hm U _ hConvB.
exists b; split; first exact: hLocal _ hb.
split=> //; split.
- have hOn := @measure_restrict_almost_everywhere_set R T Leb hm U.
  have hBoth := @measure_almost_everywhere_and R T mu hMu _ _ hOn hR.
  apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _ hBoth)=> x [hx [D [hD [he _]]]].
  split=> //; exists D; split=> //.
  have [r [hr hUr]] := @hU x hx.
  apply: (@norm_differential_local_agreement R X R^o NX NS GX setT U
    A a x D r hr _ _ hD).
  - by move=> y hy; split=> _ //; exact: (@hUr y hy).
  by move=> y hy _; apply: hExt; exact: (@hUr y hy).
move=> p mass u w hp hm0 hMass hu hw hWeak.
have hApproxLocal n : M (aj n) /\ M (fun x => Dj n x (ex i)) /\ Lp p (value (aj n) u) /\
    Lp p (derivative (aj n) (fun x => Dj n x (ex i)) u w) /\
    Weak (value (aj n) u) (derivative (aj n) (fun x => Dj n x (ex i)) u w).
  have [hSmooth [hDiff [hMeas [hDMeas [hAj hDj]]]]] := hApprox n.
  have hSm : norm_class_all_orders GX GS U (aj n).
    move=> k; exact: (@norm_class_open_restriction R X R^o NX NS GX GS setT U
      (aj n) k (fun _ _ => Logic.I) hU (hSmooth k)).
  have hDf : is_norm_class_one_field NX NS U (aj n) (Dj n).
    exact: (@norm_class_one_field_open_restriction R X R^o NX NS setT U
      (aj n) (Dj n) (fun _ _ => Logic.I) hU hDiff).
  split; first exact: hLocal _ hMeas.
  split; first exact: hLocal _ hDMeas.
  exact: (@gt_7_18_weak_smooth_coefficient_product R m U hU hUM p mass hp hm0 hMass
    (aj n) u w (Dj n) i B C hSm hDf hB hC hAj hDj (hLocal _ hMeas) (hLocal _ hDMeas)
    hu hw hWeak).
have hCA : measure_almost_everywhere mu [set x : T |
    (fun n => (aj n x : SS)) @ \oo --> (A x : SS)].
  apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _ (measure_almost_everywhere_true hMu)).
  by move=> x _; apply: hConvA.
have hCB : measure_almost_everywhere mu [set x : T |
    (fun n => (Dj n x (ex i) : SS)) @ \oo --> (b x : SS)].
  apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _ hR).
  by move=> x [D [_ [_ h]]].
have [hU0 [hU1 [_ _ hTest]]] :=
  @gt_7_18_weak_coefficient_product_of_bounded_approximation R m U hU p mass hp hm0 hMass
    i u w A b aj (fun n x => Dj n x (ex i)) B C hB hC hu hw hApproxLocal
    (hLocal _ ha) (hLocal _ hb) (fun n => (hApprox n).2.2.2.2.1) hAb
    (fun n => (hApprox n).2.2.2.2.2) hBnd hCA hCB.
have hVal x : U x -> value A u x = value a u x by move=> hx; rewrite hExt.
have hDer x : U x -> derivative A b u w x = derivative a b u w x by move=> hx; rewrite hExt.
have hP := gt_7_18_lp_equal_on_domain hU0 hVal.
have hQ := gt_7_18_lp_equal_on_domain hU1 hDer.
split=> //; split=> //; split.
- exact: (@gt_7_22_lp_locally_integrable R m U p mass _ hp hm0 hMass hP).
- exact: (@gt_7_22_lp_locally_integrable R m U p mass _ hp hm0 hMass hQ).
move=> theta; have [c [h1 h2]] := hTest theta; exists c; split.
- apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ h1).
  by move=> x hx; rewrite hVal.
apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ h2).
by move=> x hx; rewrite hDer.
Qed.
(** Section 7.3, p. 151: the actual partial of a Lipschitz
    function on its differentiability set represents the weak partial. *)
Theorem gt_7_3_lipschitz_classical_first_weak_derivative
    (a : X -> R^o) (p mass B C : R) :
  1 < p -> 0 <= mass -> mu setT=mass%:E -> 0 <= B -> 0 <= C ->
  (forall x, U x -> `|a x| <= B) ->
  (forall x y, U x -> U y -> `|a x-a y| <= C*NX (x-y)) ->
  exists b : X -> R^o, Lp p a /\ Lp p b /\ (forall x, `|b x| <= C) /\
    measure_almost_everywhere mu [set x : T |
      U x /\ exists D : Hom X R^o, has_norm_differential NX NS U a x D /\ b x = D (ex i)] /\
    Weak a b.
Proof.
move=> hp hm0 hMass hB hC hA hLip.
have [b [_ [hBnd [hAE hProd]]]] := gt_7_18_weak_lipschitz_coefficient_product hB hC hA hLip.
pose one (_ : X) : R^o := 1.
pose zero (_ : X) : R^o := 0.
have hFin : (mu setT < +oo)%E by rewrite hMass ltry.
have hOneM : M one := @measurable_total_constant R T SS mu hMu 1.
have hOneN := @bounded_finite_support_lp_norm R T mu hMu p 1 setT one
  (ltW hp) ltr01 (measure_measurable_whole hMu) hFin hOneM
  (fun x hx => False_rect _ (hx Logic.I)) (fun x => ltac:(by rewrite /one normr1)).
have hOne : Lp p one.
  split; first by rewrite lee_fin ltW.
  split=> //; split=> //.
  exact: (@finite_lp_norm_countably_measurable R T R^o NS GS mu hMu p _ (ltW hp) hOneM hOneN).
have hZero : Lp p zero by apply: (@total_scalar_lp_zero R T mu hMu); rewrite lee_fin ltW.
have hOneWeak : Weak one zero.
  have hC1 := @norm_class_one_constant_field R X R^o NX NS GX GS U 1 hU.
  have e0 : (fun x : X => (0 : Hom X R^o) (ex i)) = zero.
    by apply: funext=> x; rewrite hom_zeroE.
  rewrite -e0.
  apply: (@gt_7_22_classical_first_weak_derivative R m U hU _ _ i hC1).
  - exact: (@gt_7_22_lp_locally_integrable R m U p mass _ hp hm0 hMass hOne).
  rewrite e0; exact: (@gt_7_22_lp_locally_integrable R m U p mass _ hp hm0 hMass hZero).
have h := hProd p mass one zero hp hm0 hMass hOne hZero hOneWeak.
have e1 : value a one = a by apply: funext=> x; rewrite /one mulr1.
have e2 : derivative a b one zero = b by apply: funext=> x; rewrite /one /zero mulr0 mulr1 add0r.
rewrite e1 e2 in h.
have [hLa [hLb hWeak]] := h.
exists b; exact: (conj hLa (conj hLb (conj hBnd (conj hAE hWeak)))).
Qed.
End LipschitzWeakProduct.
