(** Zero-degree extension check for Federer (1969),
    4.1.28(3)–(4), pp. 384–385. A
    fixed actual bounded nonnegative test equals
    one at both distinct source atoms.
    Every exact unsigned R^0 chart contributes
    at most one, giving an actual MASS
    gap for every approximating chart. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct FiniteCoordinates AlternatingForms AlternatingZero
  CurrentSpaces CurrentDirac CurrentPointEvaluation CurrentZeroCovectorMaps
  CurrentMassSealed CurrentMassFiniteAlgebra CurrentGlobalComassSealed CurrentGlobalComassBound
  CurrentBoundedNeighbourhoodTest SmoothCompactSet UnsignedCurrentChartUP
  UnsignedZeroChartPositive FiniteUnitPointCurrentDensity RectifiableCurrentCharacterisationUP
  CurrentFlatLipschitzPushforwardSealed OpenEuclideanCharacteristicCurrent LipschitzBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [distinct_unit_point_pair_unsigned_chart_mass_gap]:
    an actual unit-comass test gives a
    mass gap at least one from
    the two-point current to every exact
    unsigned R^0 chart. This is an
    approximation obstruction, not an inference that
    a merely approximated current equals a chart.
    Degree-zero comparison with Federer 4.1.28(3)–(4), pp. 384–385. *)
Theorem distinct_unit_point_pair_unsigned_chart_mass_gap
    (R : realType) (h2 : (1+1:R)!=0) n (a b : R_n R n) :
  let U := fun _ : R_n R n => True in
  let hU := fun (x : R_n R n) (_ : True) => norm_full_domain_interior
    (inner_norm (@euclidean_inner_productP R n)) x in
  let T := @dirac_current R h2 n U hU a+@dirac_current R h2 n U hU b in
  forall Q : @current_space R h2 n U hU 0%N,
    @is_unsigned_current_chart R h2 n 0%N U hU Q ->
    (1<=@CurrentMass.value R h2 n 0%N U hU ((T-Q)%R))%E.
Proof.
move=> U hU T Q hQ.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose B := [set a] `|` [set b].
pose K := @Build_smooth_compact_set R X NX hNX U B (fun _ _ => Logic.I)
  (@compactU XT [set a] [set b] (@compact_set1 XT a) (@compact_set1 XT b)).
have [phi [_ [hRange hOne]]] := @current_bounded_neighbourhood_test_exists R h2 n K U
  (@openT XT) (fun _ _ => Logic.I).
pose E := @current_point_evaluation R h2 n 0%N U hU phi.
pose ev := @current_test_value R h2 n U hU 0%N.
have hAtA : zero_form_value (ev phi a)= 1.
  have hEval : ev phi a=@zero_form R X R^o 1 := hOne a (or_introl erefl).
  by rewrite hEval zero_formK.
have hAtB : zero_form_value (ev phi b)= 1.
  have hEval : ev phi b=@zero_form R X R^o 1 := hOne b (or_intror erefl).
  by rewrite hEval zero_formK.
have hTValue : E T= 2.
  rewrite /T (linD (hom_linear E)).
  have hDirac (x : X) : E (@dirac_current R h2 n U hU x)=zero_form_value (ev phi x).
    exact: (@dirac_current_evaluation R h2 n U hU x phi).
  by rewrite !hDirac hAtA hAtB.
have hQBound : E Q<=1.
  have [->|[y [_ ->]]] := @unsigned_zero_chart_zero_or_point R h2 n U hU Q hQ.
  - by rewrite (lin0 (hom_linear E)); exact: ler01.
  - change (is_true (@current_value R h2 n U hU 0%N (@dirac_current R h2 n U hU y) phi<=1)).
    rewrite dirac_current_evaluation; exact: (andP (hRange y)).2.
have hUnit : (@CurrentGlobalComass.value R h2 n 0%N U (ev phi)<=1)%E.
  apply: (@current_global_comass_bound R h2 n 0%N U (ev phi) 1).2=> x _.
  rewrite current_zero_form_coefficient_norm.
  change (is_true (`|zero_form_value (ev phi x)|<=1)).
  have hR := andP (hRange x); rewrite (ger0_norm hR.1); exact: hR.2.
have hMass := @current_mass_unit_absolute R h2 n 0%N U hU (T-Q) phi hUnit.
have hGap : 1<=`|E (T-Q)|.
  rewrite (linB (hom_linear E)) hTValue.
  have hPositive : 0<=2-E Q by lra.
  rewrite (ger0_norm hPositive); by lra.
have hEmbedded : (1<=`|E (T-Q)|%:E)%E by rewrite lee_fin; exact: hGap.
exact: le_trans hEmbedded hMass.
Qed.

(** Source for [distinct_unit_point_pair_not_unsigned_approximable]:
    the original mass-error quantifier in condition
    (3) fails for the actual positive
    pair. Together with its literal condition4
    zero-extension this qualifies an attempted extension
    of the full characterization to degree zero.
    Degree-zero comparison with Federer 4.1.28(3)–(4), pp. 384–385. *)
Theorem distinct_unit_point_pair_not_unsigned_approximable
    (R : realType) (h2 : (1+1:R)!=0) n (a b : R_n R n) :
  a!=b ->
  let U := fun _ : R_n R n => True in
  let hU := fun (x : R_n R n) (_ : True) => norm_full_domain_interior
    (inner_norm (@euclidean_inner_productP R n)) x in
  let T := @dirac_current R h2 n U hU a+@dirac_current R h2 n U hU b in
  @compact (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (@current_support R h2 n U hU 0%N T) /\
  @is_integer_tangent_density_current R h2 n 0%N U hU T /\
  ~@is_single_chart_mass_approximable_current R h2 n 0%N U hU T.
Proof.
move=> hAB U hU T.
have [hCompact hFour] := @distinct_unit_point_pair_integer_zero_extension R h2 n a b hAB.
split; first exact: hCompact; split; first exact: hFour.
move=> hApprox.
have hHalf : (0<(1/2:R)) by rewrite divr_gt0 // ltr0n.
have [Z [hZ [A [hA [f [hImage [hLip [hFlat hError]]]]]]]] := hApprox (1/2) hHalf.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 0%N n 0%N Z U hZ hU
  f hImage (metric_lipschitz_is_local hLip)
  (@open_euclidean_characteristic_current R h2 0%N Z hZ (smooth_compact_carrier A) hA) hFlat.
have hChart : @is_unsigned_current_chart R h2 n 0%N U hU Q.
  by exists Z,hZ,A,hA,f,hImage,hLip,hFlat.
have hGap := @distinct_unit_point_pair_unsigned_chart_mass_gap R h2 n a b Q hChart.
have hBad := le_lt_trans hGap hError.
rewrite lte_fin in hBad; by lra.
Qed.
