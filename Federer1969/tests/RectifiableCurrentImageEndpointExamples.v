(** Federer (1969), 4.1.30, pp. 387–388:
    actual empty-source and nonzero R^0 regressions
    for the final current-image statements. They
    use the original opaque source and
    density currents, with no implementation witness. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct ExteriorGrading
  CurrentSpaces CurrentEvaluation CurrentDirac CurrentDiracDensity DiracCurrentBounds
  SmoothCompactSet LipschitzUP LipschitzBasic FlatCurrentsUP
  CurrentFlatPushforwardZero CurrentFlatIdentityPushforward CurrentFlatConstantPushforward
  CurrentNormalOriginalFlat CurrentFlatDiracPushforward FlatCurrentUnion
  RectifiableCurrentCharacterisationUP FiniteUnitPointCurrentDensity DoubleZeroPointDensityObstruction
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  PartialFunctionUP PartialFunctionExtensionSealed CurrentDensityUP CurrentDensitySealed
  HausdorffMeasure CurrentLipschitzHausdorffDensity
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP CurrentRectifiableSourceSealed
  CurrentRectifiableSimpleDensityFlat CurrentRectifiableZeroField
  CurrentRectifiableZeroDimensionalPoint CurrentRectifiableImageDensity
  CurrentRectifiableHausdorffDensity CurrentRectifiableHausdorffAction
  CurrentRectifiableImageDensityDomain CurrentPointEvaluation ZeroAmbientCurrentPointData
  FiniteZeroHausdorffPointData PartialFunctionBasic PointMassIntegral PointMassPartialIntegral
  ExteriorPowers SimpleZeroDegree AssociatedSubspace Bilinear AlternatingForms AlternatingZero AlternatingPairing
  CurrentDensityAction MeasureAlmostUP MeasureIntegralUniqueness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [rectifiable_empty_source_final_image_density]:
    4.1.30, pp. 387–388, allows
    empty U and K in every
    degree. The final actual image-density theorem
    gives the literal zero current there. *)
Theorem rectifiable_empty_source_final_image_density
    (R:realType) (h2:(1+1:R)!=0) n nu m:
  let X:=R_n R n in
  let Y:=R_n R nu in
  let NX:=inner_norm (@euclidean_inner_productP R n) in
  let NY:=inner_norm (@euclidean_inner_productP R nu) in
  let hNX:=inner_norm_real_norm (@euclidean_inner_productP R n) in
  let hNY:=inner_norm_real_norm (@euclidean_inner_productP R nu) in
  let U:set X:=set0 in
  let hU:=fun (x:X) (hx:U x)=>False_rect (norm_domain_interior NX U x) hx in
  let K:=@smooth_compact_empty R X NX hNX U in
  let G:=fun _:X=>(0:Y) in
  let hLocal:@is_locally_metric_lipschitz R
    (real_norm_metric_space hNX) (real_norm_metric_space hNY) U G:=
      fun (x:X) (hx:U x)=>False_rect _ hx in
  let eta:=@current_rectifiable_image_density R h2 n nu m
    (@current_rectifiable_field_locus R n m (fun _:X=>0)) G (fun _:X=>0) in
  let w:=@PartialFunctionExtension.value Y (exterior_power Y m) eta 0%R in
  exists hField:@is_locally_integrable_current_density R h2 nu m
      (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m) w,
    @CurrentDensity.value R h2 nu m
      (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m)
      (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m)
      (@current_area_hausdorff_measure_open_measurable R nu m) w hField=0.
Proof.
move=>X Y NX NY hNX hNY U hU K G hLocal eta w.
pose hXi:=@current_rectifiable_zero_field R h2 n m U K.
pose hT:=@current_rectifiable_zero_source R h2 n m U hU.
pose hFlat:=@current_rectifiable_simple_density_flat R h2 n m
  U hU K (fun _:X=>0) 0 hXi hT.
have[hField hImage]:=@current_rectifiable_hausdorff_density R h2 n nu m
  U hU K (fun _:X=>0) 0 hXi hT G hLocal w
  (@PartialFunctionExtension.laws Y (exterior_power Y m) eta 0%R).
exists hField;apply:(eq_trans (esym hImage)).
exact:(@current_flat_lipschitz_pushforward_zero R h2 n nu m U (fun _:Y=>True)
  hU (fun (y:Y) (_:True)=>norm_full_domain_interior NY y)
  G (fun _ _=>Logic.I) hLocal hFlat).
Qed.

(** Source for [rectifiable_positive_constant_final_image_density]:
    the positive-degree critical-map endpoint of 4.1.30,
    p. 388, gives the zero
    density current under a constant map.
    The actual original source current retains
    every compact real simple-tangent field input. *)
Theorem rectifiable_positive_constant_final_image_density
    (R:realType) (h2:(1+1:R)!=0) n j
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) j.+1)
    (hXi:@is_current_rectifiable_field R h2 n j.+1 U K xi):
  let X:=R_n R n in
  let G:=fun _:X=>(0:X) in
  let eta:=@current_rectifiable_image_density R h2 n n j.+1
    (current_rectifiable_field_locus xi) G xi in
  let w:=@PartialFunctionExtension.value X (exterior_power X j.+1) eta 0%R in
  exists hField:@is_locally_integrable_current_density R h2 n j.+1
      (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) j.+1) w,
    @CurrentDensity.value R h2 n j.+1
      (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) j.+1)
      (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) j.+1)
      (@current_area_hausdorff_measure_open_measurable R n j.+1) w hField=0.
Proof.
move=>X G eta w.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose hY:=fun (x:X) (_:True)=>norm_full_domain_interior NX x.
have hLocal:@is_locally_metric_lipschitz R
    (real_norm_metric_space hNX) (real_norm_metric_space hNX) U G.
  apply:metric_lipschitz_is_local;apply:metric_lipschitz_of_bound.
  exact:(@least_metric_lipschitz_bound R
    (real_norm_metric_space hNX) (real_norm_metric_space hNX) U G 0
    (@metric_lipschitz_constant_map R
      (real_norm_metric_space hNX) (real_norm_metric_space hNX) U 0)).
pose T:=@CurrentRectifiableSource.value R h2 n j.+1 U hU K xi hXi.
pose hT:=@CurrentRectifiableSource.laws R h2 n j.+1 U hU K xi hXi.
pose hFlat:=@current_rectifiable_simple_density_flat R h2 n j.+1
  U hU K xi T hXi hT.
have[hField hImage]:=@current_rectifiable_hausdorff_density R h2 n n j.+1
  U hU K xi T hXi hT G hLocal w
  (@PartialFunctionExtension.laws X (exterior_power X j.+1) eta 0%R).
exists hField;apply:(eq_trans (esym hImage)).
exact:(@current_flat_constant_positive_pushforward R h2 n U (fun _:X=>True)
  hU hY 0 (fun _ _=>Logic.I) hLocal j T hFlat).
Qed.

Section ActualPointImage.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Local Notation X:=(R_n R 0%N).
Local Notation XT:=(inner_metric_space (@euclidean_inner_productP R 0%N)).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R 0%N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R 0%N)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>norm_full_domain_interior NX x).
Local Notation K:=( @smooth_compact_singleton R X NX hNX Full 0 Logic.I).
Local Notation xi:=(fun _:X=>@current_scalar_multivector_unit R 0%N).
Local Notation hXi:=( @current_rectifiable_rzero_unit_field R h2).
Local Notation T:=( @dirac_current R h2 0%N Full hFull 0).
Local Notation hT:=( @current_rectifiable_rzero_unit_dirac_action R h2).
Local Notation hFlat:=( @current_rectifiable_simple_density_flat R h2 0%N 0%N
  Full hFull K xi T hXi hT).
Local Notation H:=( @hausdorff_measure R XT 0%N).

(** Source for [rectifiable_rzero_identity_local_lipschitz]:
    the identity endpoint of 4.1.30,
    p. 388, has least Lipschitz
    bound zero on R^0. The original
    locally Lipschitz input retains this boundary. *)
Lemma rectifiable_rzero_identity_local_lipschitz:
  @is_locally_metric_lipschitz R (real_norm_metric_space hNX)
    (real_norm_metric_space hNX) Full (fun x=>x).
Proof.
apply:metric_lipschitz_is_local.
apply:(@metric_lipschitz_of_bound R (real_norm_metric_space hNX)
  (real_norm_metric_space hNX) Full (fun x=>x) 0%R).
split;first exact:lexx.
move=>x y _ _.
change (is_true (NX (x-y)<=0*NX (x-y))).
by rewrite (@coordinate_zero R x) (@coordinate_zero R y) subrr
  inner_norm0 mulr0.
Qed.
Local Notation hLocal:=(rectifiable_rzero_identity_local_lipschitz).

(** Source for [rectifiable_rzero_actual_source_nonzero]:
    the final source-current interface of 4.1.30,
    p. 387, retains a genuine
    nonzero unit point in degree zero. *)
Theorem rectifiable_rzero_actual_source_nonzero:
  @CurrentRectifiableSource.value R h2 0%N 0%N Full hFull K xi hXi=T /\ T!=0.
Proof.
split.
- exact:(current_rectifiable_source_unique
    (@CurrentRectifiableSource.laws R h2 0%N 0%N Full hFull K xi hXi) hT).
- apply/eqP=>hZero.
  have[phi hPhi]:=@dirac_current_unit_test R h2 0%N Full hFull 0 Logic.I.
  rewrite hZero in hPhi.
  change (@current_point_evaluation R h2 0%N 0%N Full hFull phi 0 = 1) in hPhi.
  rewrite linear0 in hPhi.
  by move:(@oner_neq0 R);rewrite -hPhi eqxx.
Qed.

(** Source for [rectifiable_rzero_final_image_density_nonzero]:
    apply the complete final density-current identity
    in 4.1.30, p. 388, to
    the actual unit R^0 point. The
    resulting opaque density current is the
    same nonzero Dirac current under identity. *)
Theorem rectifiable_rzero_final_image_density_nonzero:
  let eta:=@current_rectifiable_image_density R h2 0%N 0%N 0%N
    (current_rectifiable_field_locus xi) (fun x:X=>x) xi in
  let w:=@PartialFunctionExtension.value X (exterior_power X 0%N) eta 0%R in
  exists hField:@is_locally_integrable_current_density R h2 0%N 0%N H w,
    @CurrentDensity.value R h2 0%N 0%N H
      (@hausdorff_measure_is_measure R XT 0%N)
      (@current_area_hausdorff_measure_open_measurable R 0%N 0%N) w hField=T /\ T!=0.
Proof.
move=>eta w.
have[hField hImage]:=@current_rectifiable_hausdorff_density R h2 0%N 0%N 0%N
  Full hFull K xi T hXi hT (fun x:X=>x) hLocal w
  (@PartialFunctionExtension.laws X (exterior_power X 0%N) eta 0%R).
exists hField;split;last exact:rectifiable_rzero_actual_source_nonzero.2.
apply:(eq_trans (esym hImage)).
exact:(@current_flat_lipschitz_identity_pushforward R h2 0%N 0%N Full hFull
  (fun _ _=>Logic.I) hLocal T hFlat).
Qed.
End ActualPointImage.

Section CollapsedPointPair.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R 0%N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 0%N)).
Local Notation MX := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation MY := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 0%N))).
Local Notation U := (fun _ : X => True).
Local Notation H := (fun _ : Y => True).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hH := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation G := (fun _ : X => (0:Y)).
Local Notation hImage := (fun (x : X) (_ : True) => Logic.I).
Local Notation D := (@dirac_current R h2 n U hU).
Local Notation P := (@dirac_current R h2 0%N H hH 0).
Local Notation Flat := (@is_flat_current R h2 n 0%N U hU).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 n 0%N 0%N U H hU hH G hImage).

(** Source for [rectifiable_collapsed_point_pair_image]: in 4.1.30,
    p. 388, two distinct positive unit point currents can have a
    single image point. The source satisfies 4.1.28(4). Its actual
    pushforward to R^0 is twice the positive Dirac current and fails
    (4) under the empty-product simplicity convention of 1.6.1. *)
Theorem rectifiable_collapsed_point_pair_image (a b : X) (hab : a!=b) :
  @is_integer_tangent_density_current R h2 n 0%N U hU (D a+D b) /\
  exists hLocal : @is_locally_metric_lipschitz R MX MY U G,
  exists hFlat : Flat (D a+D b),
    Push hLocal (D a+D b) hFlat=(2:R)*:P /\
    ~@is_integer_tangent_density_current R h2 0%N 0%N H hH (Push hLocal (D a+D b) hFlat).
Proof.
split; first exact: (@distinct_unit_point_pair_integer_zero_extension R h2 n a b hab).2.
pose hLocal := metric_lipschitz_is_local (metric_lipschitz_of_bound
  (least_metric_lipschitz_bound (@metric_lipschitz_constant_map R MX MY U (0:Y)))).
have hD (x : X) : Flat (D x) := @current_normal_original_flat R h2 n 0%N U hU
  (D x) (@dirac_current_normal R h2 n U hU x Logic.I).
pose hLin := @flat_current_linear_combination R h2 n 0%N U hU 1 (D a) (D b) (hD a) (hD b).
have e : (1:R)*:D a+D b=D a+D b by rewrite scale1r.
have hSum : Flat (D a+D b) by rewrite -e; exact: hLin.
exists hLocal,hSum.
have hEqual := @current_flat_lipschitz_pushforward_congruence R h2 n 0%N 0%N U H hU hH
  G hImage hLocal _ _ hLin hSum e.
have hAdd := @current_flat_lipschitz_pushforward_linear R h2 n 0%N 0%N U H hU hH
  G hImage hLocal 1 (D a) (D b) (hD a) (hD b).
have hPoint x : Push hLocal (D x) (hD x) = P :=
  @current_flat_lipschitz_dirac_pushforward R h2 n 0%N U H hU hH G hImage hLocal x Logic.I (hD x).
have hDouble : Push hLocal (D a+D b) hSum=(2:R)*:P.
  rewrite -hEqual hAdd (hPoint a) (hPoint b).
  change ((1:R)*:P+P=(1+1:R)*:P); by rewrite scalerDl scale1r.
split; first exact: hDouble.
rewrite hDouble; exact: (@double_zero_point_not_integer_zero_extension R h2).
Qed.

(** Source for [rectifiable_collapsed_point_pair_density_two]: Federer
    4.1.30, p. 388. Both points of a positive unit pair map to the sole
    point of R^0. For the specified source field, the actual full-fibre
    density η at that point is the scalar two. It is nonzero and fails
    the empty-product definition of simplicity in 1.6.1, pp. 23–24. *)
Theorem rectifiable_collapsed_point_pair_density_two (a b : X) (hab : a!=b) :
  let B := [set a] `|` [set b] in
  let xi := fun x => if pselect (B x) then @current_scalar_multivector_unit R n else 0 in
  let eta := @current_rectifiable_image_density R h2 n 0%N 0%N
    (current_rectifiable_field_locus xi) G xi in
  let two := exterior_zeroth_inclusion Y (2:R) in
  partial_function_graph eta (0:Y) two /\ two!=0 /\ ~simple two /\
  ~measure_almost_everywhere
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R 0%N)) 0%N)
    [set y | exists v, partial_function_graph eta y v /\ (v=0 \/ simple v)].
Proof.
move=> B xi eta two.
have [K [hXi hSource]] := @current_rectifiable_unit_pair_field R h2 n a b hab.
have [_ [hLocal [hSum [hDouble _]]]] := @rectifiable_collapsed_point_pair_image a b hab.
pose T := D a+D b.
pose hFlat := @current_rectifiable_simple_density_flat R h2 n 0%N U hU K xi T hXi hSource.
have hEqual : Push hLocal T hFlat=(2:R)*:P.
  exact: (eq_trans (@current_flat_lipschitz_pushforward_proof_independent R h2 n
    0%N 0%N U H hU hH G hImage hLocal T hFlat hSum) hDouble).
pose w := @PartialFunctionExtension.value Y (exterior_power Y 0%N) eta 0%R.
pose hW := @PartialFunctionExtension.laws Y (exterior_power Y 0%N) eta 0%R.
have hDom := @current_rectifiable_image_density_conull_domain R h2 n 0%N 0%N
  U hU K xi G hXi hLocal.
rewrite (@zero_dimensional_hausdorff_point_mass R) in hDom.
have [v hv] := (@point_mass_almost_iff R Y (0:Y) _).1 hDom.
have [phi [hForm _]] := @zero_ambient_current_unit_test R h2.
pose ev := @current_test_value R h2 0%N H hH 0%N phi.
have hAct := @current_rectifiable_hausdorff_action R h2 n 0%N 0%N U hU K
  xi T hXi hSource G hLocal w hW phi.
rewrite hEqual (@zero_dimensional_hausdorff_point_mass R) in hAct.
have hAt := @point_mass_real_integral R Y (0:Y) (fun y => pairing (w y) (ev y)).
have he := EFin_inj (measure_integral_unique hAct hAt).
change (@current_value R h2 0%N H hH 0%N ((2:R)*:P) phi=pairing (w 0) (ev 0)) in he.
have hw : w 0=v := hW 0 v hv.
pose c := exterior_zeroth_inverse Y v.
have hScale : v=c*:(@current_scalar_multivector_unit R 0%N).
  have hi : exterior_zeroth_inclusion Y c=v := exterior_zeroth_inverseK v.
  rewrite -hi.
  change (exterior_zeroth_inclusion Y c=c*:exterior_zeroth_inclusion Y 1).
  by rewrite -linearZ; change (exterior_zeroth_inclusion Y c=
    exterior_zeroth_inclusion Y (c*1)); rewrite mulr1.
rewrite current_value_scale dirac_current_evaluation hw hScale /ev (hForm 0)
  (bilZl (@pairing_bilinear R Y R^o 0%N)) current_scalar_multivector_unit_pairing
  zero_formK mulr1 in he.
have hc : (2:R)=c.
  change (2=c*1) in he; by rewrite mulr1 in he.
have hvTwo : v=two.
  rewrite /two hc; exact: esym (exterior_zeroth_inverseK v).
have hGraph : partial_function_graph eta (0:Y) two by rewrite -hvTwo.
have hn : two!=0 := @scalar_mvector_nonzero R Y 2 h2.
have hs : ~simple two.
  apply: (@scalar_not_simple R Y 2).
  by change (is_true (((2%N)%:R:R)!=((1%N)%:R:R))); rewrite eqr_nat.
split; first exact: hGraph.
split; first exact: hn.
split; first exact: hs.
move=> hAlmost; rewrite (@zero_dimensional_hausdorff_point_mass R) in hAlmost.
have [v' [hv' hEither]] := (@point_mass_almost_iff R Y (0:Y) _).1 hAlmost.
have e := partial_function_single_valued hv' hGraph.
rewrite e in hEither; case: hEither=> h; last exact: hs h.
by rewrite h eqxx in hn.
Qed.
End CollapsedPointPair.
