(** Federer (1969), 4.2.5, p. 402, with 4.1.25, p. 383: the oriented
    cube L_z#(E^m restricted W) of CubicalSkeletonCurrentCube.v is the
    current H^m wedge eta, where eta(y) = e_lambda for y in W'(z) and
    eta(y) = 0 otherwise.  Here z is in Z^n_m with m = k + 1, and lambda
    in Lambda(n,m) has im lambda = {i : z_i is even}.  The proof applies
    the second assertion of 4.1.25 to the univalent chart L_z: its
    differential D satisfies J_m D = 1 and
    [wedge_m D](e_1 wedge ... wedge e_m) = e_lambda
    (CubicalSkeletonCurrentFrame.v), and the fibre sum defining the
    density has at most one nonzero summand. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient SubspaceCarrier RealNormUP
  NormMetric NormDifferentialUP NormDifferentialLinear
  NormDifferentialArithmetic NormOpenDomainLaws
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanLinearMaps CurrentEuclideanLinearSmooth
  ExteriorGrading ExteriorMaps ExteriorNorm FiniteExteriorPowers
  GradedComponents ExteriorAlgebra ExteriorIndices
  ExteriorOperatorEstimate EuclideanLinearJacobian AssociatedSubspace
  AlternatingForms AlternatingPairing
  CurrentCoefficientNorms LipschitzUP LipschitzBasic
  CurrentDomain CurrentSpaces CurrentEvaluation
  CurrentDensityUP CurrentDensityAction CurrentDensitySealed
  CompactSummableMultivectors CompactSummableMultivectorDensity
  CompactSummableMultivectorAmbient CurrentLipschitzLebesgueActionDensity
  CurrentBoundedCharacteristicCurrent
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentAreaNormalisedImageUP CurrentAreaNormalisedImageSealed
  CurrentAreaFibreSumUP CurrentAreaFibreDensityUP
  CurrentAreaFibreDensitySealed CurrentAreaFibreOutsideSupport
  CurrentAreaFibreSingleSupport CurrentLipschitzHausdorffAction
  CurrentLipschitzHausdorffDensity
  PartialFunctionUP PartialFunctionExtensionUP
  CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure MeasureUP MeasureRestriction MeasurePushforward
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  SummableRealFunctionUP TotalScalarCutoff RestrictedTotalLone
  OpenSubspaceMeasure SubspaceBorelRegularMeasure
  InjectivePushforwardIntegral CovariantMeasureImage
  EuclideanFullDomainMeasure EuclideanCharacteristicCurrent
  EuclideanCharacteristicRestriction EuclideanOpenCoordinateBoxUP
  EuclideanOpenBoxMeasurability
  EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentSealed
  FlatBoxRigidityRetraction FlatBoxRigiditySpace FlatBoxRigidityBox
  FlatBoxRigidityProduct FlatBoxRigidityAffine
  CubicalSkeletonParity CubicalSkeleton CubicalSkeletonTopology
  CubicalSkeletonStrata CubicalRetractionGeometry
  CubicalSkeletonCurrentChart CubicalSkeletonCurrentCube
  CubicalSkeletonCurrentFrame CubicalSkeletonCurrentCell.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalSkeletonCurrentDensity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation IX := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation IY := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Local Notation V := (exterior_power X m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Local Notation C j := (@current_space R h2 n FullX hFullX j).
Variable z : X.
Hypothesis hz : cubical_lattice n m z.
Variable lam : Lambda n m.
Hypothesis hlam : forall i : 'I_n, (i \in val lam) = cubical_even (z i).
Local Notation e_lam := (e_lambda (@coordinate_basis R n) (val lam)).
Local Notation L := (@cubical_cube_chart R n m z).
Local Notation B := (cubical_cell z).
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Local Notation W := (@cubical_unit_box R m).
Local Notation hW := (@cubical_unit_box_coordinate R m).
Local Notation hWm := (open_coordinate_box_measurable hW).
Local Notation H := (@hausdorff_measure R IX m).
Local Notation hH := (@hausdorff_measure_is_measure R IX m).
Local Notation hBorel :=
  (@current_area_hausdorff_measure_open_measurable R n m).
Local Notation top := (e_lambda (@coordinate_basis R m) (ord_tuple m)).
Local Notation D := (@cubical_chart_linear R n m lam).
Local Notation w := (fun y : X =>
  @CharacteristicFunction.value R X B y *: e_lam).

Section Raw.
Variable raw : Y -> exterior_power Y m.
Hypothesis hRaw : forall x,
  raw x = @CharacteristicFunction.value R Y W x *: top.
Local Notation u := (@CurrentAreaNormalisedImage.value R m n L raw).

(** Source for [cubical_cube_area_summand_inside]: supporting lemma; at x in W
    the normalised summand [wedge_m DL_z(x)] xi(x) / J_m L_z(x) of 4.1.25, p.
    383, equals e_lambda, Federer 4.2.5, p. 402. *)
Lemma cubical_cube_area_summand_inside x :
  W x -> partial_function_graph u x e_lam.
Proof.
move=> hx.
apply: (@CurrentAreaNormalisedImage.laws R m n L raw x e_lam).2.
exists D; split.
  have hD := @norm_differential_add R Y X NY NX hNX FullY
    (fun _ => z) (fun v => D v) x 0 D
    (@norm_differential_constant R Y X NY NX hNY hNX FullY x z
      (@norm_full_domain_interior R Y NY x))
    (@norm_differential_linear R Y X NY NX hNY hNX FullY x D
      (@norm_full_domain_interior R Y NY x)
      (@current_euclidean_linear_bounded R m n D)).
  rewrite add0r in hD.
  have -> : L = (fun v => z + D v).
    by apply: funext=> v;
      exact: (@cubical_chart_decomposition R n m z lam hlam v).
  exact: hD.
split; first by rewrite (@cubical_chart_linear_jacobian R n m lam) oner_eq0.
rewrite /current_area_normalised_image_coefficient hRaw.
rewrite (characteristic_on_set (@CharacteristicFunction.laws R Y W) hx).
rewrite scale1r (@cubical_chart_linear_jacobian R n m lam) invr1 scale1r.
rewrite exterior_map_indexed_product.
exact: (@cubical_chart_linear_word R n m lam).
Qed.

(** Source for [cubical_cube_area_summand_outside]: supporting lemma; outside W
    the normalised summand of 4.1.25, p. 383, vanishes, Federer 4.2.5, p. 402.
    *)
Lemma cubical_cube_area_summand_outside x a :
  ~ W x -> partial_function_graph u x a -> a = 0.
Proof.
move=> hx hGraph.
have [D' [_ [_ hFormula]]] :=
  (@CurrentAreaNormalisedImage.laws R m n L raw x a).1 hGraph.
rewrite -hFormula /current_area_normalised_image_coefficient hRaw.
rewrite (characteristic_off_set (@CharacteristicFunction.laws R Y W) hx).
by rewrite scale0r linear0 scaler0.
Qed.

(** Source for [cubical_cube_area_density_extension]: supporting lemma; the
    fibre-sum density of 4.1.25, p. 383, for L_z and E^m restricted W equals
    eta, where eta = e_lambda on W'(z) and eta = 0 elsewhere, Federer 4.2.5, p.
    402. *)
Lemma cubical_cube_area_density_extension :
  is_partial_function_total_extension
    (@CurrentAreaFibreDensity.value R h2 Y n m L u) w.
Proof.
move=> y eta hEta.
have hSum := (@CurrentAreaFibreDensity.laws R h2 Y n m L u y eta).1 hEta.
case: (pselect (B y))=> hy.
- rewrite (characteristic_on_set (@CharacteristicFunction.laws R X B) hy).
  rewrite scale1r.
  have [x hx hValue] : (L @` W) y by rewrite (cubical_cube_chart_image hz).
  symmetry; apply: (@current_area_fibre_sum_single_support R h2 Y n m L u
    y eta x e_lam hSum hValue (cubical_cube_area_summand_inside hx)).
  move=> x' a hx' hne hGraph.
  case: (pselect (W x'))=> hx'W; last first.
    exact: (cubical_cube_area_summand_outside hx'W hGraph).
  have hEq : x' = x.
    by apply: (cubical_cube_chart_injective hz); rewrite hx' hValue.
  by rewrite hEq eqxx in hne.
- rewrite (characteristic_off_set (@CharacteristicFunction.laws R X B) hy).
  rewrite scale0r.
  symmetry; apply: (@current_area_fibre_outside_support R h2 m n L raw W y eta).
  + move=> x hx; rewrite hRaw.
    by rewrite (characteristic_off_set (@CharacteristicFunction.laws R Y W)
      hx) scale0r.
  + by rewrite (cubical_cube_chart_image hz).
  + exact: hSum.
Qed.

End Raw.

(** Source for [cubical_oriented_cube_hausdorff_density]: supporting theorem;
    L_z#(E^m restricted W) = H^m wedge eta, where eta = e_lambda on W'(z) and
    eta = 0 elsewhere, by the second assertion of 4.1.25, p. 383; Federer 4.2.5,
    p. 402. *)
Theorem cubical_oriented_cube_hausdorff_density :
  exists hField : @is_locally_integrable_current_density R h2 n m H w,
    @cubical_oriented_cube R h2 k n z =
      @CurrentDensity.value R h2 n m H hH hBorel w hField.
Proof.
have [xi [hValues [hCurrent _]]] :=
  @current_bounded_characteristic_current_exists R h2 m W hWm
    (@cubical_unit_box_bounded R k).
pose raw :=
  @compact_summable_multivector_ambient_value R h2 m m FullY hFullY xi.
have hRaw : forall x, raw x = @CharacteristicFunction.value R Y W x *: top.
  move=> x.
  have hInside := @compact_summable_multivector_ambient_inside R h2 m m
    FullY hFullY xi (@euclidean_full_domain_point R m x).
  change (raw x = @compact_summable_multivector_value R h2 m m FullY hFullY xi
    (@euclidean_full_domain_point R m x)) in hInside.
  exact: eq_trans hInside (hValues (@euclidean_full_domain_point R m x)).
have hExt := cubical_cube_area_density_extension hRaw.
have hLip := @cubical_cube_chart_inner_lipschitz R k n z hz.
have [hField hDensity] :=
  @current_lipschitz_hausdorff_density R h2 m n xi L hLip w hExt.
pose TXi := @compact_summable_multivector_current R h2 m m FullY hFullY xi.
pose hTXi := @current_lipschitz_lebesgue_action_density_flat R h2 m m
  FullY hFullY xi.
pose lB := @metric_lipschitz_is_local R YT XT setT L hLip.
have hT : TXi = @euclidean_fundamental_restricted_current R h2 m W hWm.
  exact: eq_trans hCurrent
    (@euclidean_characteristic_current_restriction R h2 m W hWm).
have hBox := proj1 (@flat_box_product_space R h2 k _ _ W hW hWm).
have hPush := @current_flat_lipschitz_pushforward_congruence R h2 m n m
  FullY FullX hFullY hFullX L (fun _ _ => Logic.I) lB TXi _ hTXi hBox hT.
exists hField; rewrite -hDensity.
rewrite hPush /cubical_oriented_cube /flat_box_affine_box_image.
by f_equal; exact: Prop_irrelevance.
Qed.

End CubicalSkeletonCurrentDensity.
