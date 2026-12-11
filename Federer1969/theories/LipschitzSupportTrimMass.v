(** Federer (1969), 4.1.28, p. 385:
    restrict a characteristic source above an original
    compact support set without increasing the mass
    approximation error. The proof uses actual smooth
    cutoff test products, the first action formula
    and bounded convergence. It does not assume
    integer rectifiability of measurable contractions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingZero CurrentSpaces
  CurrentOpenRestriction SmoothFunctionSpaceUP SmoothTestSpaces SmoothTestEvaluation
  SmoothCompactSet SmoothCompactCutoffUP CompactSupportFunctionUP
  CurrentTestFormProduct CurrentScalarProductZeroExtension CurrentMassSealed
  LipschitzUP LipschitzBasic FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed
  CompactSummableMultivectors CompactSummableMultivectorDensity CompactSummableMultivectorAmbient
  CurrentLipschitzLebesgueActionDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  ExtendedRealOrderTopology ExtendedRealOrderLimit
  CurrentCompactShrinkingScalarTests CurrentMassCutoffComparison
  LipschitzCharacteristicCutoffLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LipschitzSupportTrimMass.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m n : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hX := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Variable U : set Y.
Hypothesis hU : forall y, U y -> norm_domain_interior NY U y.
Local Notation DT := (@current_test_space R h2 n U hU m).
Local Notation DT0 := (@current_test_space R h2 n U hU 0%N).
Local Notation EF0 := (@current_smooth_space R h2 n FullY hY 0%N).
Local Notation hEU0 := (@current_smooth_space_laws R h2 n U hU 0%N).
Local Notation hEF0 := (@current_smooth_space_laws R h2 n FullY hY 0%N).
Local Notation E0 := (@current_smooth_space R h2 n U hU 0%N).
Local Notation extend j := (@current_open_test_extension R h2 n j U FullY hU hY
  (fun _ _ => Logic.I)).
Local Notation restrict := (@current_open_restriction R h2 n m U FullY hU hY
  (fun _ _ => Logic.I)).
Local Notation Omega := (@compact_summable_multivector_space R h2 m m FullX hX).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 m m FullX hX).
Local Notation density := (@compact_summable_multivector_current R h2 m m FullX hX).
Local Notation flat := (@current_lipschitz_lebesgue_action_density_flat R h2 m m FullX hX).
Variable f : X -> Y.
Hypothesis hLip : @is_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) FullX f.
Local Notation hLocal := (@metric_lipschitz_is_local R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) FullX f hLip).
Local Notation image := (fun _ : X => fun _ : True => Logic.I).
Local Notation Q xi := (@CurrentFlatLipschitzPushforward.value R h2 m n m
  FullX FullY hX hY f image hLocal (density xi) (flat xi)).
Local Notation M := (@CurrentMass.value R h2 n m U hU).

(** Source for [lipschitz_support_trim_mass]: the
    exact original error estimate for the support
    trimming in 4.1.28, p. 385. The
    source fields are actual compact summable fields;
    their characteristic relation is pointwise, and
    all finite-mass evidence needed here follows
    from the original approximation error itself. *)
Theorem lipschitz_support_trim_mass
    (xi zeta : Omega) (K : smooth_compact_set hNY U)
    (T : @current_space R h2 n U hU m)
    (hSupport : @current_support R h2 n U hU m T `<=` smooth_compact_carrier K)
    (hTrim : forall x, raw zeta x=
      (@CharacteristicFunction.value R Y (smooth_compact_carrier K) (f x))*:raw xi x) :
  (M (T-restrict (Q xi))< +oo)%E ->
  (M (T-restrict (Q zeta))<=M (T-restrict (Q xi)))%E.
Proof.
move=> hFinite.
have [chi [gamma [hChi [hBounds [hOff hValues]]]]] :=
  @current_compact_shrinking_scalar_tests_exists R h2 n U hU K.
pose gammaU i : E0 := smooth_test_inclusion hEU0 (gamma i).
pose gammaF i : EF0 := smooth_test_inclusion hEF0 (extend 0%N (gamma i)).
have hValuesU i y (hy : U y) :
    @current_smooth_value R h2 n U hU 0%N (gammaU i) y=
      @zero_form R Y R^o (chi i y).
  exact: (@hValues i y hy).
have hValuesF i y : @current_smooth_value R h2 n FullY hY 0%N (gammaF i) y=
    @zero_form R Y R^o (chi i y).
  change (@current_test_value R h2 n FullY hY 0%N (extend 0%N (gamma i)) y=
    @zero_form R Y R^o (chi i y)).
  rewrite current_open_test_extension_values.
  case: (pselect (U y))=> hy; first exact: (@hValues i y hy).
  have hZero : chi i y=0.
    apply: (@real_function_zero_off_support R (real_norm_metric_space hNY) (chi i) y).
    move=> hMember; apply: hy.
    exact: (@smooth_cutoff_support_in_domain R Y NY hNY U
      (smooth_compact_carrier K) (chi i) (hChi i) y hMember).
  have hOutside : @current_test_value R h2 n U hU 0%N (gamma i) y = 0 :=
    smooth_test_value_outside hEU0 (gamma i) hy.
  by rewrite hOutside hZero linear0.
have hEventually y : exists N, forall i, (N <= i)%N ->
    chi i y=@CharacteristicFunction.value R Y (smooth_compact_carrier K) y.
  case: (pselect (smooth_compact_carrier K y))=> hy.
  - exists 0%N=> i _.
    have [W [_ [hKW hOne]]] := smooth_cutoff_neighbourhood_plateau (hChi i).
    rewrite (@hOne y (@hKW y hy)).
    symmetry; exact: (@characteristic_on_set R Y (smooth_compact_carrier K)
      (@CharacteristicFunction.value R Y (smooth_compact_carrier K))
      (@CharacteristicFunction.laws R Y (smooth_compact_carrier K)) y hy).
  - have [N hN] := @hOff y hy; exists N=> i hi.
    rewrite (@hN i hi); symmetry.
    exact: (@characteristic_off_set R Y (smooth_compact_carrier K)
      (@CharacteristicFunction.value R Y (smooth_compact_carrier K))
      (@CharacteristicFunction.laws R Y (smooth_compact_carrier K)) y hy).
have hFullLimit := @lipschitz_characteristic_cutoff_action_limit R h2 m n f hLip
  xi zeta (smooth_compact_carrier K) hTrim chi gammaF hBounds hValuesF hEventually.
have hOpenLimit (phi : DT) : extended_order_limit
    (fun i => (@current_value R h2 n U hU m (restrict (Q xi))
      (@current_test_form_product R h2 n 0%N m U hU (gammaU i) phi))%:E)
    (@current_value R h2 n U hU m (restrict (Q zeta)) phi)%:E.
  have h := hFullLimit (extend m phi).
  have hProducts i := @current_scalar_product_zero_extension R h2 n m U FullY
    hU hY (fun _ _ => Logic.I) (gamma i) phi.
  change (extended_order_limit
    (fun i => (@current_value R h2 n FullY hY m (Q xi)
      (@current_test_form_product R h2 n 0%N m FullY hY (gammaF i) (extend m phi)))%:E)
    (@current_value R h2 n FullY hY m (Q zeta) (extend m phi))%:E) in h.
  have hSame i : @current_test_form_product R h2 n 0%N m FullY hY
      (gammaF i) (extend m phi)=
    extend m (@current_test_form_product R h2 n 0%N m U hU (gammaU i) phi) := hProducts i.
  have hSequence : (fun i => (@current_value R h2 n U hU m (restrict (Q xi))
      (@current_test_form_product R h2 n 0%N m U hU (gammaU i) phi))%:E) =
    (fun i => (@current_value R h2 n FullY hY m (Q xi)
      (@current_test_form_product R h2 n 0%N m FullY hY (gammaF i) (extend m phi)))%:E).
    apply: funext=> i; by rewrite current_open_restriction_evaluation (hSame i).
  by rewrite hSequence current_open_restriction_evaluation.
exact: (@current_mass_cutoff_comparison R h2 n m U hU T
  (restrict (Q xi)) (restrict (Q zeta)) K hSupport chi gammaU hChi hBounds hValuesU
  hFinite hOpenLimit).
Qed.
End LipschitzSupportTrimMass.
